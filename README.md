# BootWarden

BootWarden checks whether the unencrypted boot material on a disk has
changed since you recorded it: boot loader, kernel, initramfs, partition
tables, LUKS headers.

Full-disk encryption leaves that code unencrypted, so someone with physical
access can replace it with a version that records your passphrase (an evil
maid attack). You boot a live USB stick that carries BootWarden, run
`bootwarden verify`, and type your passphrase only if it prints
`RESULT: MATCH`.

It is meant for setups where `/boot` cannot live on a removable stick, for
example Qubes OS with a USB qube. Linux only.

## Limits

- Not tested on real hardware yet, only loop devices and a QEMU/OVMF VM.
  See [What has been tested](#what-has-been-tested).
- It detects changes. It does not prevent or repair them, and it cannot
  tell whether the state you enrolled was clean. Enroll right after
  installing the OS.
- It cannot see firmware implants, hardware keyloggers or a tampered live
  USB.
- The default configuration trusts that the boot loader reads a filesystem
  the same way Linux does. The strict configuration closes that gap, see
  [Harden the installed system](#harden-the-installed-system).
- UEFI boot entries are only checked if you enroll the optional `efivars`
  target.
- Boot material on software RAID or LVM is not supported.

The full list is in [docs/THREAT_MODEL.md](docs/THREAT_MODEL.md).

## Build

Needs Rust 1.88 or newer. For the live USB, build a static binary:

```sh
rustup target add x86_64-unknown-linux-musl
cargo build --release --locked --target x86_64-unknown-linux-musl
```

`cargo build --release --locked` builds for the current machine. Add
`--no-default-features` for a command-line-only build without the
interactive interface.

At run time it needs root, a mounted `/proc`, and `lsblk`, `blkid` and
`blockdev` from util-linux (the BusyBox versions are not enough).

`cargo test --release` overwrites `target/release/bootwarden` with a test
binary that refuses to touch real devices. Build again before copying it.

## Setup

BootWarden keeps its baselines in an encrypted file, the store. Keep the
store on the stick, never on the disk being checked, and on a partition
that survives a reboot. Use a live system that does not automount the
internal disk.

On the live USB, as root, with nothing from the internal disk mounted:

```sh
mount /dev/sdb2 /mnt/bw                          # the stick's data partition
export BOOTWARDEN_STORE=/mnt/bw/bootwarden.store

bootwarden init                                  # choose the store password
bootwarden devices                               # find the internal disk
bootwarden enroll --recommended /dev/nvme0n1     # record the baseline
bootwarden verify                                # must print RESULT: MATCH
```

The store path comes from `--store PATH`, then `BOOTWARDEN_STORE`, then
`/var/lib/bootwarden/bootwarden.store`. The store password needs at least
10 characters and cannot be recovered.

Running `bootwarden` with no command opens an interactive interface that
does the same things with menus.

Before relying on it, make it fail on purpose: `touch /boot/bw-test` in the
installed system, boot the stick, and check that `verify` reports a
`MISMATCH` that lists the file.

## Before every boot

1. Shut down completely. Do not resume from suspend.
2. Boot the stick. Mount its data partition and nothing from the internal
   disk.
3. Run `bootwarden verify`.
4. Check that the verification counter and last verification time are what
   you remember. Lower or older values mean the store may have been
   replaced with an old copy.
5. `RESULT: MATCH`: power off, remove the stick, boot normally. Anything
   else: do not type your passphrase.

## Results and exit codes

| Result | Meaning | Exit code |
|--------|---------|-----------|
| `MATCH` | Every enrolled target was measured and equals its baseline. | 0 |
| `MISMATCH` | At least one target differs. The differences are listed. | 1 |
| `NOT VERIFIED` | A target could not be measured, or nothing is enrolled. | 3 |
| `PARTIAL MATCH` | The targets you named match, the others were not checked. | 3 |
| `MATCH, BUT NOT TRUSTWORTHY` | A filesystem of the checked disk is mounted, or a disk with no enrolled target is attached. | 3 |

Other exit codes: 2 for a bad command line or a missing confirmation, 4
when the store cannot be opened, 130 when interrupted. Only 0 means go
ahead:

```sh
bootwarden verify --quiet || echo "DO NOT ENTER YOUR PASSPHRASE"
```

## What to do on a mismatch

Do not type your disk passphrase, in the installed system or the live one.
Look at what changed:

```sh
bootwarden diff boot        # every change of one target, with SHA-256 digests
bootwarden verify --full    # the same for all targets
bootwarden log              # history of baseline changes and verifications
```

If you can explain every line (you updated the kernel, you reinstalled
GRUB), accept the new state as described below. If you cannot, assume the
machine was tampered with: do not boot it, treat any passphrase typed since
the last `MATCH` as known to the attacker, and recover the data from a
different machine.

Treat `NOT VERIFIED`, `PARTIAL MATCH` and `MATCH, BUT NOT TRUSTWORTHY` the
same way until the cause is fixed. Do not remove and re-enroll a target to
make an error go away, because a new baseline trusts whatever is on the
disk now.

## After a kernel or boot loader update

An update changes the boot material, so the next `verify` reports a
mismatch.

1. Right after the update, in the installed system, note the hashes:
   `sha256sum /boot/vmlinuz-* /boot/initramfs-*`
2. Shut down, boot the stick, run `bootwarden verify`.
3. Run `bootwarden diff boot` and compare the digests with the ones you
   noted. Every other line must be explained by the update.
4. Run `bootwarden accept boot` (or `accept --changed`) and type `ACCEPT`.
5. Run `bootwarden verify` again. It must print `RESULT: MATCH`.

`accept` trusts whatever is on the disk at that moment, so go straight from
the update to the stick.

## Harden the installed system

By default BootWarden compares files as the Linux kernel shows them. A boot
loader reads `/boot` and the ESP with its own driver, and a crafted
filesystem can show it different files. This was reproduced with ext4 and
GRUB.

`--strict` adds a raw target that covers every byte of each boot
filesystem. Any write to the filesystem then counts as a mismatch, and a
read-write mount of ext4 writes to it every time, so this only works if the
installed system mounts `/boot` and the ESP read-only.

1. Add `ro` to both entries in `/etc/fstab`, reboot, and check with
   `findmnt -no OPTIONS /boot`.
2. For updates, remount read-write and back:

   ```sh
   mount -o remount,rw /boot
   mount -o remount,rw /boot/efi
   # run the update, note the sha256sums
   mount -o remount,ro /boot/efi
   mount -o remount,ro /boot
   ```

3. Boot the stick and run
   `bootwarden enroll --recommended --strict /dev/nvme0n1`.

After an update, accept the raw targets (`boot-raw`, `esp-raw`) together
with the file targets. If only a raw target differs while the files match
and nothing was mounted read-write, treat it as tampering.

`bootwarden enroll --efivars` also records the UEFI boot order, boot
entries and Secure Boot state. It is noisy, because firmware edits these on
its own.

## Commands

```
bootwarden [--store PATH] [--password-file FILE | --password-fd FD] [COMMAND]
```

| Command | What it does |
|---------|--------------|
| *(none)* or `tui` | Interactive interface. |
| `init` | Create a new store. `--kdf-memory-mib N` lowers the Argon2id memory (default 256). |
| `devices` | List disks and what can be enrolled. |
| `enroll --recommended [--strict] DISK` | Enroll everything recommended on a disk. |
| `enroll DEVICE [--kind KIND] [--name NAME]` | Enroll one device. Kinds: `files`, `raw`, `disk-head`, `backup-gpt`, `luks-header`. |
| `enroll --efivars` | Enroll the UEFI variables. |
| `verify [TARGET...]` | Compare targets with their baselines. Never changes a baseline. |
| `diff TARGET` | Show every difference of one target with digests. |
| `accept TARGET...` / `accept --changed` | Store the current state as the new baseline after you type `ACCEPT`. |
| `remove TARGET` | Remove a target. |
| `status`, `show TARGET`, `log` | Inspect the store. |
| `passwd` | Change the store password. |

`verify` options: `--quiet`, `--full`, `--min-verify-count N` (exit 4 if
the counter is lower, a rollback check for scripts), `--no-record`,
`--allow-untrusted-env`. `bootwarden COMMAND --help` has examples.

File mode (`files`) supports vfat, exfat, ext2/3/4, xfs and btrfs. It
records path, type, size and SHA-256 of every entry, not permissions,
owners or timestamps.

## What has been tested

- Unit tests and end-to-end tests against simulated devices, plus root-only
  tests on a real loop device.
- A QEMU VM with OVMF firmware, a FAT ESP, an ext4 `/boot`, a LUKS2 header
  and real UEFI variables: first-time setup, reboots, tampering scenarios,
  the strict configuration and the interactive interface
  ([tests/vm](tests/vm)).
- ext4, btrfs, xfs and vfat were mounted for real. exfat and ext2/3 are
  untested.
- Not tested: physical disks, non-OVMF firmware, real Qubes OS
  installations.

## Tests

```sh
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo test --locked
cargo test --locked --no-default-features
cargo test --locked --lib -- --ignored     # optional, as root: real loop device
```

## More

- [docs/THREAT_MODEL.md](docs/THREAT_MODEL.md)
- [docs/DESIGN.md](docs/DESIGN.md)
- [SECURITY.md](SECURITY.md)
- [CHANGELOG.md](CHANGELOG.md)

Earlier versions were called `efisigner`. Their `uuid.aes` and `hashes.db`
files are not read. Create a new store and enroll again.

## License

GPL-3.0. See [LICENSE](LICENSE).
