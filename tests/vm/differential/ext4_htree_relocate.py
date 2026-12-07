#!/usr/bin/env python3
"""Relocate one leaf block of an indexed ext4 directory and repoint its index.

Usage: ext4_htree_relocate.py IMAGE DIR NAME HIDDEN_INODE

Operates only on directory-block bytes of IMAGE (not mounted), through
debugfs for block maps and direct reads/writes for the blocks themselves.
The filesystem must be made without metadata_csum, so directory blocks carry
no checksum that would otherwise need recomputing.

Effect: DIR's htree index, which maps name hashes to logical directory
blocks, is pointed at a fresh copy of the leaf block that holds NAME. The
original leaf block is left in place but is no longer referenced by the
index; in it, NAME's entry is made to name HIDDEN_INODE. A reader that
follows the index (Linux) finds the real file; one that scans the
directory's blocks in order reaches the stale block first.
"""
import struct
import subprocess
import sys


def dbg(img, cmd, write=False):
    args = ["debugfs"] + (["-w"] if write else []) + ["-R", cmd, img]
    r = subprocess.run(args, capture_output=True, text=True)
    return r.stdout


def bmap(img, path, logical):
    out = dbg(img, f"bmap {path} {logical}").strip().splitlines()
    for line in out:
        line = line.strip()
        if line.isdigit():
            return int(line)
    return 0


def read_block(fh, bs, phys):
    fh.seek(phys * bs)
    return bytearray(fh.read(bs))


def write_block(fh, bs, phys, data):
    fh.seek(phys * bs)
    fh.write(bytes(data))


def find_entry(block, name):
    """Byte offset of the directory entry for `name`, or None."""
    name = name.encode()
    off = 0
    while off + 8 <= len(block):
        rec_len = struct.unpack_from("<H", block, off + 4)[0]
        name_len = block[off + 6]
        if rec_len < 8 or off + rec_len > len(block):
            break
        if block[off + 8 : off + 8 + name_len] == name and name_len == len(name):
            return off
        off += rec_len
    return None


def main():
    img, dirpath, name, hidden = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
    with open(img, "rb") as f:
        f.seek(1024 + 0x18)
        bs = 1024 << struct.unpack("<I", f.read(4))[0]

    # Logical block count of the directory.
    nblocks = 0
    while bmap(img, dirpath, nblocks):
        nblocks += 1
        if nblocks > 1 << 16:
            sys.exit("directory is implausibly large")
    if nblocks < 2:
        sys.exit("directory is not indexed (only one block)")

    with open(img, "r+b") as f:
        # The leaf block that holds `name` (block 0 is the index root).
        leaf = None
        for lb in range(1, nblocks):
            phys = bmap(img, dirpath, lb)
            if phys and find_entry(read_block(f, bs, phys), name) is not None:
                leaf = lb
                break
        if leaf is None:
            sys.exit(f"{name} not found in a leaf block of {dirpath}")

    # Grow the directory by one block and copy the leaf into it.
    before = nblocks
    dbg(img, f"expand_dir {dirpath}", write=True)
    new_lb = before
    new_phys = bmap(img, dirpath, new_lb)
    if not new_phys:
        sys.exit("expand_dir did not add a block")

    with open(img, "r+b") as f:
        leaf_phys = bmap(img, dirpath, leaf)
        leaf_bytes = read_block(f, bs, leaf_phys)
        write_block(f, bs, new_phys, leaf_bytes)

        # Repoint the index: in the root block, the logical block number
        # `leaf` becomes `new_lb`. Index block pointers are 4-byte LE values
        # in the dx_entry array (offset >= 0x20), each a small logical block
        # number; exactly one equals `leaf`.
        root_phys = bmap(img, dirpath, 0)
        root = read_block(f, bs, root_phys)
        hits = [
            off
            for off in range(0x20, bs - 3, 4)
            if struct.unpack_from("<I", root, off)[0] == leaf
        ]
        if len(hits) != 1:
            sys.exit(f"expected one index pointer to block {leaf}, found {len(hits)}")
        struct.pack_into("<I", root, hits[0], new_lb)
        write_block(f, bs, root_phys, root)

        # In the now-unreferenced original leaf, point `name` at HIDDEN.
        off = find_entry(leaf_bytes, name)
        struct.pack_into("<I", leaf_bytes, off, hidden)
        write_block(f, bs, leaf_phys, leaf_bytes)

    print(
        f"relocated leaf block {leaf} -> {new_lb}; index repointed; "
        f"stale {name} now names inode {hidden}"
    )


if __name__ == "__main__":
    main()
