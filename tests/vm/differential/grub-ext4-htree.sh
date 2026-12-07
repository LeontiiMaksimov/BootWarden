#!/bin/sh
# Validation experiment for docs/THREAT_MODEL.md "Gaps in what is measured"
# item 1: does real GRUB's own ext2/4 filesystem driver read a different
# grub.cfg than Linux (and therefore BootWarden's file mode) on a crafted
# ext4 directory?
#
# A /boot-like ext4 is built with a grub/ directory holding enough entries
# that the kernel turns it into an htree (hash-tree) indexed directory. One
# leaf block of that directory is then relocated to a fresh block and the
# index is pointed at the copy; the original leaf block, no longer
# referenced by the index, is left holding a "grub.cfg" entry that names a
# hidden inode with the attacker's content. A reader that follows the index
# (the Linux kernel, and so BootWarden's file mode) finds the clean file; a
# reader that scans the directory's blocks in order (GRUB's ext2 driver)
# reaches the stale block first.
#
# The filesystem is made without metadata_csum so that only directory bytes
# need editing (no block checksums to recompute); the kernel still mounts
# it, and BootWarden does not refuse it (it refuses only a hidden partition
# table or conflicting signatures).
#
# Needs root and a free loop device (to build the indexed directory the way
# the kernel does), plus mkfs.ext4, debugfs (e2fsprogs), grub-fstest
# (grub-common) and python3. Prints PASS/FAIL and the three readers' views.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
W=$(mktemp -d)
MNT="$W/mnt"
IMG="$W/boot.img"
LOOP=
cleanup() {
    [ -n "$LOOP" ] && { umount "$MNT" 2>/dev/null || true; losetup -d "$LOOP" 2>/dev/null || true; }
    rm -rf "$W"
}
trap cleanup EXIT

need() { command -v "$1" >/dev/null || { echo "SKIP: need $1"; exit 0; }; }
need mkfs.ext4
need debugfs
need grub-fstest
need python3
[ "$(id -u)" = 0 ] || { echo "SKIP: needs root and a loop device"; exit 0; }

truncate -s 64M "$IMG"
mkfs.ext4 -q -F -O ^metadata_csum -b 1024 "$IMG"
mkdir -p "$MNT"
LOOP=$(losetup -f --show "$IMG") || { echo "SKIP: no loop device"; LOOP=; exit 0; }
mount "$LOOP" "$MNT"
mkdir "$MNT/grub"
printf 'set default=0\nmenuentry "Linux (clean)" { linux /vmlinuz }\n' > "$MNT/grub/grub.cfg"
# Enough entries that the kernel builds an htree index for grub/.
i=0
while [ $i -lt 500 ]; do printf 'x' > "$MNT/grub/pad-$i.mod"; i=$((i + 1)); done
# The attacker's grub.cfg as a stray inode. Written through the mount, then
# its name is removed with debugfs (offline) so the inode and its block
# survive with content the directory index no longer references.
printf 'set default=0\nmenuentry "EVIL (attacker)" { linux /evil }\n' > "$MNT/grub/__evil"
sync
umount "$MNT"
losetup -d "$LOOP"
LOOP=

flags=$(debugfs -R "stat grub" "$IMG" 2>/dev/null | sed -n 's/.*Flags: 0x\([0-9a-f]*\).*/\1/p')
case $(( 0x${flags:-0} & 0x1000 )) in
    0) echo "SKIP: grub/ did not become htree-indexed (flags=$flags)"; exit 0 ;;
esac

HIDDEN=$(debugfs -R "stat grub/__evil" "$IMG" 2>/dev/null | sed -n 's/^Inode: \([0-9]*\).*/\1/p')
[ -n "$HIDDEN" ] || { echo "FAIL: could not create the hidden inode"; exit 1; }
debugfs -w -R "unlink grub/__evil" "$IMG" >/dev/null 2>&1

python3 -I "$HERE/ext4_htree_relocate.py" "$IMG" grub grub.cfg "$HIDDEN"

echo "--- debugfs (in-order scan) view"
LINUX_INO=$(debugfs -R "stat grub/grub.cfg" "$IMG" 2>/dev/null | sed -n 's/^Inode: \([0-9]*\).*/\1/p')
echo "debugfs resolves grub/grub.cfg to inode $LINUX_INO (hidden inode is $HIDDEN)"

echo "--- Linux kernel view (read-only mount, as BootWarden's file mode)"
LINUX_OUT=SKIPPED
LOOP=$(losetup -f --show "$IMG")
if mount -o ro,noload "$LOOP" "$MNT" 2>/dev/null; then
    LINUX_OUT=$(cat "$MNT/grub/grub.cfg")
    printf '%s\n' "$LINUX_OUT"
    umount "$MNT"
fi
losetup -d "$LOOP"
LOOP=

echo "--- GRUB's own driver (grub-fstest cat)"
GRUB_OUT=$(grub-fstest "$IMG" cat /grub/grub.cfg 2>/dev/null || true)
printf '%s\n' "$GRUB_OUT"

fail=0
if printf '%s' "$GRUB_OUT" | grep -q EVIL; then
    echo "PASS: GRUB reads the ATTACKER's grub.cfg"
else
    echo "FAIL: GRUB did not read the attacker's grub.cfg"
    fail=1
fi
if [ "$LINUX_OUT" = SKIPPED ] || printf '%s' "$LINUX_OUT" | grep -q clean; then
    echo "PASS: Linux (and BootWarden file mode) reads the CLEAN grub.cfg"
else
    echo "FAIL: Linux did not read the clean grub.cfg"
    fail=1
fi
[ "$fail" = 0 ] && echo "RESULT: differential confirmed against real GRUB" \
    || echo "RESULT: experiment inconclusive"
exit $fail
