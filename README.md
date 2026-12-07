# BootWarden

BootWarden tells you whether the unencrypted parts of a disk that are used
to boot a machine have changed since you last looked.

Full-disk encryption protects your data, but the code that asks for your
passphrase (boot loader, kernel, initramfs) has to be stored unencrypted.
Someone with a few minutes of physical access can replace that code with a
version that records the passphrase. This is called an *evil maid* attack.

BootWarden is the check you run **before** you type the passphrase:

1. Boot a trusted live USB stick that carries BootWarden and its store.
2. BootWarden measures the boot material on the internal disk and compares
   it with the baseline you recorded earlier.
3. `RESULT: MATCH`: remove the stick and boot the internal disk.
   Anything else: do not type your passphrase until you know why.

It is meant for setups where moving `/boot` to a removable stick is not an
option, for example Qubes OS with a USB qube.

## Contents

- [What it is not, and limitations](#what-it-is-not-and-limitations)
- [Building](#building)
- [The live USB and where the store lives](#the-live-usb-and-where-the-store-lives)
- [Quick start](#quick-start)
- [What is checked](#what-is-checked)
- [The routine before every boot](#the-routine-before-every-boot)
- [What the results mean](#what-the-results-mean)
- [What to do on a mismatch](#what-to-do-on-a-mismatch)
- [After a kernel or boot loader update](#after-a-kernel-or-boot-loader-update)
- [The interactive interface](#the-interactive-interface)
- [Troubleshooting](#troubleshooting)
- [The store and its password](#the-store-and-its-password)
- [Command reference](#command-reference)
- [Exit codes](#exit-codes)
- [Field card](#field-card)
- [Upgrading from the old version](#upgrading-from-the-old-version)
- [Tests](#tests)
- [Documentation](#documentation)
- [License](#license)

## What it is not, and limitations

Read this before you rely on a `MATCH`.

- **Not tested on real hardware.** Version 0.2 is a rewrite. It is covered
  by automated tests, was exercised by hand in a container against a
  GPT-partitioned loop device (ext4 `/boot`, a synthetic LUKS1 header), and
  was booted in a QEMU virtual machine with UEFI firmware (OVMF) against an
  emulated NVMe/SATA/virtio disk with a FAT EFI system partition, an ext4
  `/boot`, a cryptsetup LUKS2 header and real UEFI variables, driven through
  the whole first-boot flow and a set of tampering scenarios
  ([tests/vm](tests/vm)). Real physical disks, real (non-OVMF) firmware and
  real Qubes OS installations have not been tried. Most sample output in
  this file comes from a loop device, so device names such as `/dev/loop0`
  will be `/dev/nvme0n1` or `/dev/sda` on a real machine.
- **It only detects.** It does not prevent tampering and it repairs
  nothing.
- **File mode trusts that the boot loader reads a filesystem the way Linux
  does, and that is not guaranteed.** An adversarial review reproduced a
  crafted ext4 `/boot` on which BootWarden reports `MATCH` while a reader
  that scans directories the way GRUB does loads a different `grub.cfg`.
  Raw mode closes this but reports every write to the filesystem; it is
  practical when the installed system mounts `/boot` and the ESP
  read-only. Details: [Gaps in what is measured](docs/THREAT_MODEL.md#gaps-in-what-is-measured).
- **UEFI boot entries are not checked by default.** An attacker can make
  the firmware boot from the network or another device without touching
  the disk. Only the optional `efivars` target notices that.
- **A second disk** that no target is on makes a match `NOT TRUSTWORTHY`,
  but only if the live system can see it.
- **It cannot see** firmware implants, hardware keyloggers, a tampered
  live USB stick, or anything else listed in
  [docs/THREAT_MODEL.md](docs/THREAT_MODEL.md). If the stick was tampered
  with, BootWarden on it can lie.
- **It cannot judge the state you enroll.** It tells you that something
  changed after you recorded the baseline, not that the baseline was
  clean. Enroll right after installing the operating system.
- **Filesystems.** ext4, btrfs, vfat and xfs have been mounted read-only
  for real: ext4 and btrfs on container loop devices, the vfat EFI system
  partition in the QEMU VM (kernel 6.8), xfs on a container loop device.
  The mount options for exfat and ext2/3 are implemented from the kernel
  documentation and are untested (the test container has no exfat driver).
  A mount that fails is an error; there is no fallback to weaker options.
- **LUKS.** The header parsers were tested against synthetic headers built
  by the test suite, against default LUKS1 and LUKS2 headers written by
  cryptsetup 2.7 on loop devices, and against a LUKS2 header on the QEMU
  VM's NVMe disk (the measured region ended exactly at the data offset, and
  adding a keyslot with `cryptsetup luksAddKey` was reported as a mismatch).
- **UEFI variables** were tested against a directory of fake variables and
  against real efivarfs in the QEMU VM (OVMF firmware). In that firmware the
  tracked variables did not change across plain reboots; only the untracked
  monotonic counter (`MTC`) did. Noise appeared when hardware changed (the
  firmware adds a `Boot####` entry for a newly attached disk) and would
  appear on firmware updates. Other firmware may be noisier.
- **FAT file names** depend on the kernel's code page and `iocharset`
  settings. In the VM (kernel default code page 437, `iocharset=iso8859-1`,
  the usual build-time defaults) the ESP's short, long and non-ASCII names
  enumerated stably and the manifest was reproducible across reboots.
  A live system built with different defaults may show the same files under
  other names, which appears as a mismatch: enroll and verify with the same
  live system.
- **Not supported:** boot material on software RAID or LVM; the boot
  records of extended and logical MBR partitions (added or moved logical
  partitions are not noticed); `disk-head` on a disk without a partition
  table. `devices` and `enroll --recommended` name unencrypted LVM and
  RAID members, and filesystems too large to be taken for `/boot`, as not
  covered.
- **Mounting has a cost.** File mode lets the kernel parse a filesystem an
  attacker may have crafted. See the threat model.
- **Rollback of the store** (an attacker puts back an older copy) is
  detected only by you, through the counters shown at every unlock, or by
  `verify --min-verify-count`.
- **Timestamps** come from the live system's clock, in UTC. No security
  decision depends on them.
- **Linux only.**

## Building

You need a Rust toolchain (1.88 or newer) on Linux.

For the live USB, build a static binary. It needs no libraries, so it runs
on musl-based systems such as Void Linux musl and on glibc systems alike:

```sh
rustup target add x86_64-unknown-linux-musl
cargo build --release --locked --target x86_64-unknown-linux-musl
# result: target/x86_64-unknown-linux-musl/release/bootwarden (about 2 MB)
file target/x86_64-unknown-linux-musl/release/bootwarden
# ... ELF 64-bit LSB pie executable, x86-64, ... static-pie linked, ... stripped
```

A dynamically linked build for the machine you build on:

```sh
cargo build --release --locked
# result: target/release/bootwarden
```

Without the interactive interface (command line only, about half the
dependencies), add `--no-default-features` to either command.

At run time BootWarden needs:

- root privileges (to read block devices and to mount);
- `lsblk`, `blkid` and `blockdev` from util-linux. The BusyBox versions
  lack options BootWarden uses. On Void Linux: `xbps-install util-linux`;
- a mounted `/proc`;
- kernel support for the filesystems you enroll in file mode.

Never use a binary built with the `test-seams` feature. That feature exists
for the test suite, prints a warning on every run and refuses to work on
real devices. `cargo build --release` does not contain it, but
`cargo test --release` writes such a binary to `target/release/bootwarden`:
build again before you copy the binary.

## The live USB and where the store lives

BootWarden needs two things on the stick: the binary, and the **store**,
the encrypted file that holds your baselines. The store must

- **survive a reboot**: a live system's root filesystem is usually in RAM
  and forgotten at power-off;
- **be on the stick, never on the disk being checked**: an attacker with
  access to the internal disk could otherwise replace both the boot code
  and the baseline;
- **stay with you**, like the stick itself.

One way to set this up. *This procedure is a suggestion and has not been
tried on real hardware*:

1. Write a live system you trust to the stick, and check the image's
   signature or checksum before you do.
2. Give the stick a second, writable partition (for example ext4 in the
   free space after the live image), or use the live system's own
   persistence feature if it has one. A second small stick works too.
3. Copy the static `bootwarden` binary to that partition.
4. Each time you boot the stick, as root:

   ```sh
   mkdir -p /mnt/bw
   mount /dev/sdb2 /mnt/bw            # the stick's data partition; find it with lsblk
   export BOOTWARDEN_STORE=/mnt/bw/bootwarden.store
   cp /mnt/bw/bootwarden /usr/local/bin/    # or run /mnt/bw/bootwarden directly
   ```

Choose a live system that does **not** mount or activate the internal
disk's contents on its own (desktop live systems often automount
filesystems, and many assemble LVM and RAID volumes at boot). A
read-write mount replays journals and writes to the very disk you are
about to check; BootWarden then reports that filesystem as mounted and
refuses or distrusts the result. A minimal console live system is best.

The store location is taken from `--store PATH`, else the environment
variable `BOOTWARDEN_STORE` (if set and not empty), else
`/var/lib/bootwarden/bootwarden.store`. If the chosen place is in RAM,
`init` says so:

```
WARNING: /dev/shm is on an in-memory filesystem (tmpfs). The store will be LOST at power-off. Put it on the USB stick's persistent storage with --store.
```

Because the data partition is mounted, `bootwarden devices` lists the
stick under "Nothing is recommended on these disks", so it is not enrolled
by mistake.

## Quick start

On the live USB, as root, with **nothing** on the internal disk mounted,
and `BOOTWARDEN_STORE` set as above. Four commands:

```sh
bootwarden init                                # choose the store password
bootwarden devices                             # find the internal disk
bootwarden enroll --recommended /dev/nvme0n1   # record its baseline
bootwarden verify                              # must print RESULT: MATCH
```

What that looked like on the test loop device (the password was typed at
a hidden prompt; the device list is shortened):

```
# bootwarden init
Creating a NEW store at /tmp/bwtest/usb/bootwarden.store.
This is right for a first setup. If you already had a store, stop (Ctrl-C): it is not at this path, and you need to find out why before you trust anything.
Choose a password of at least 10 characters, different from your disk passphrase. There is no recovery if you forget it.
Created new store /tmp/bwtest/usb/bootwarden.store (Argon2id 256 MiB, 3 passes).
Next: `bootwarden devices` to find the internal disk, then
      `bootwarden enroll --recommended DISK` to record its baseline.

# bootwarden devices
Disks and partitions:
  /dev/loop0 (loop, 200.0 MiB)  PTUUID=b947e227-4564-4bbe-83ce-0a0e4e69e293
    /dev/loop0p1 (part, 1.0 MiB, "BIOS boot")  PARTUUID=45207a2e-5bc5-4632-8f3a-b0e3695cf3e6
    /dev/loop0p2 (part, 64.0 MiB, ext4, "boot")  UUID=653701ea-6e80-4b0c-9ac8-08020cd4e4c9 PARTUUID=c7fd9425-4dba-410a-b84d-bf7cf3faa6f0
    /dev/loop0p3 (part, 134.0 MiB, crypto_LUKS, "root")  UUID=500d99e7-111c-4d7c-9ce5-a13f83bc7fda PARTUUID=ec5f1761-a80d-477d-bd40-8e82bd12c327
  /dev/loop1 (loop, 64.0 MiB, ext4, "LIVEUSB")  UUID=6315b491-b363-4b20-8b1d-08efffa62022  [MOUNTED at /tmp/bwtest/usb]

What can be enrolled (* = recommended):
  * /dev/loop0           --kind disk-head    MBR boot code, partition table and the gap before the first partition
  * /dev/loop0           --kind backup-gpt   backup partition table at the end of the disk
  * /dev/loop0p1         --kind raw          BIOS boot partition (bootloader core image)
  * /dev/loop0p2         --kind files        small ext4 filesystem, probably /boot
    /dev/loop0p2         --kind raw          every byte of the partition (strict; changes on any read-write mount)
  * /dev/loop0p3         --kind luks-header  LUKS header and keyslots
    /dev/loop1           --kind files        small ext4 filesystem, probably /boot

Nothing is recommended on these disks:
  /dev/loop1: it has mounted filesystems: either this system runs from it (the live USB?), or something on it is mounted and must be unmounted first.

Next step: record the baseline of the internal disk (check that it is the right one):
  bootwarden enroll --recommended /dev/loop0

# bootwarden enroll --recommended /dev/loop0
Enrolled 'disk-head' (disk-head): /dev/loop0 (loop, 200.0 MiB)
    covers:        MBR boot code, partition table and the gap before the first partition
    baseline:      1.0 MiB at offset 0 of a 200.0 MiB device
    identified by: disk PTUUID=b947e227-4564-4bbe-83ce-0a0e4e69e293
Enrolled 'backup-gpt' (backup-gpt): /dev/loop0 (loop, 200.0 MiB)
    ...
Enrolled 'bios-boot' (raw): /dev/loop0p1 (part, 1.0 MiB, "BIOS boot")
    ...
Enrolled 'boot' (files): /dev/loop0p2 (part, 64.0 MiB, ext4, "boot")
    covers:        small ext4 filesystem, probably /boot
    baseline:      5 entries, 488.3 KiB in files, ext4
    identified by: PARTUUID=c7fd9425-4dba-410a-b84d-bf7cf3faa6f0 UUID=653701ea-6e80-4b0c-9ac8-08020cd4e4c9
Enrolled 'luks-header' (luks-header): /dev/loop0p3 (part, 134.0 MiB, crypto_LUKS, "root")
    ...

note: the disk reports no WWN or serial number, so this target is recognised only by identifiers stored on the disk itself; a cloned copy on another disk could not be told apart from the original
note: file mode compares the files as the Linux kernel shows them. Boot loaders and firmware read the filesystem with their own drivers, and a crafted filesystem can show them different files than Linux sees (docs/THREAT_MODEL.md, "Gaps in what is measured"). If the installed system mounts this filesystem read-only, enroll it with --kind raw as well: raw mode covers every byte

Saved. Run `bootwarden verify` now to confirm everything matches.

# bootwarden verify
Store: /tmp/bwtest/usb/bootwarden.store
  Store created 2026-12-07 02:33:04 UTC, saved 2 times.
  Verification counter: 0. Last verification: never.
  Targets: 5. Last baseline change: 2026-12-07 02:33:09 UTC.
  If these numbers are lower or older than you remember, the store may have been
  replaced with an old copy.

[MATCH   ] disk-head (disk-head, /dev/loop0): 1.0 MiB at offset 0 of a 200.0 MiB device
[MATCH   ] backup-gpt (backup-gpt, /dev/loop0): 16.5 KiB at offset 209698304 of a 200.0 MiB device
[MATCH   ] bios-boot (raw, /dev/loop0p1): 1.0 MiB at offset 0 of a 1.0 MiB device
[MATCH   ] boot (files, /dev/loop0p2): 5 entries, 488.3 KiB in files, ext4
[MATCH   ] luks-header (luks-header, /dev/loop0p3): 2.0 MiB at offset 0 of a 134.0 MiB device

RESULT: MATCH
All 5 targets were measured completely and equal to their baselines.
You can power off, remove the stick and boot the internal disk.
```

The target names (`disk-head`, `boot`, `luks-header` ...) are what you type
later in `diff`, `accept` and `remove`. Choose your own with
`enroll DEVICE --name NAME`.

Running `bootwarden` without a command opens the
[interactive interface](#the-interactive-interface), which does the same
things with menus.

## What is checked

Each thing BootWarden watches is a *target*. There are two ways to measure:

**File mode** (`--kind files`, the default for filesystems). The filesystem
is mounted read-only and every file, directory and symbolic link is
recorded: path, type, size and SHA-256 of the content (for a symbolic link,
its target). A mismatch says which files were added, removed or modified.
Use it for the EFI system partition and `/boot`.

**Raw mode** (`raw`, `disk-head`, `backup-gpt`, `luks-header`). Bytes are
read straight from the block device; nothing is mounted. A mismatch says
which byte ranges changed.

| Kind          | What is measured |
|---------------|------------------|
| `files`       | Every file, directory and symlink of a filesystem (vfat, exfat, ext2/3/4, xfs, btrfs). |
| `disk-head`   | The disk from byte 0 to the start of the first partition: MBR boot code, partition table, primary GPT, and the gap where BIOS boot loaders embed code. |
| `backup-gpt`  | The backup GPT at the end of a GPT disk. |
| `raw`         | Every byte of a partition. Suggested for the BIOS boot partition; available for any partition as the strict option. |
| `luks-header` | The header and keyslot area of a LUKS1 or LUKS2 device. |
| `efivars`     | Selected UEFI variables (boot order and entries, Secure Boot state and key databases). Optional and noisy. |

`bootwarden devices` suggests (marks with `*`) the disk head and backup GPT,
the EFI system partition and a small `/boot` in file mode, a BIOS boot
partition in raw mode, and every LUKS header. It never suggests anything on
a removable or USB disk, or on a disk with mounted filesystems: that is
probably the live USB itself.

File mode or raw mode for a filesystem? File mode stays quiet when nothing
meaningful changed and explains what did. Raw mode covers every byte,
including free space, filesystem metadata and the partition's boot sector,
but it can only say *where* bytes changed, and whether it is stable depends
on how the installed system mounts the filesystem. Measured in the QEMU VM
across clean mount/unmount cycles with no file changes:

- **Mounted read-only** (`ro` in `/etc/fstab`): both the ext4 `/boot` and
  the vfat ESP stayed byte-identical. Raw mode is stable; use it.
- **Mounted read-write, no file changes:** the ext4 `/boot` changed on
  every mount (mount count and time, journal); the vfat ESP did **not**
  change (this kernel's vfat driver wrote nothing on a clean read-only
  read through a read-write mount). So on a read-write-mounted ext4 `/boot`,
  expect to accept a new raw baseline after every boot; a read-write-mounted
  vfat ESP may stay stable, but do not rely on it — any file write changes
  it, and another kernel's vfat driver may set the dirty bit.

File mode does **not** cover permissions, owners, timestamps and extended
attributes; free space and deleted data; the filesystem's own boot sector
and reserved areas; and the directory structures that decide which file a
name refers to. The last point matters: a boot loader reads the filesystem
with its own driver, and a crafted filesystem can show it other files than
Linux sees (reproduced for ext4 and GRUB's way of reading directories; see
[Gaps in what is measured](docs/THREAT_MODEL.md#gaps-in-what-is-measured)).
If your machine boots through a partition boot record (BIOS
chainloading), enroll that partition in raw mode as well.

For the strongest check, have the installed system mount `/boot` and the
ESP read-only (`ro` in `/etc/fstab`; `mount -o remount,rw /boot` only for
updates) and enroll both in raw mode in addition to file mode, for example
`bootwarden enroll /dev/nvme0n1p2 --kind raw --name boot-raw`. Raw mode
leaves nothing for two readers to disagree about. Confirm over a few boots
that the raw targets stay `MATCH`; if they do not, something still writes
to the filesystem.

Targets are found again by partition UUID, filesystem UUID and the WWN or
serial number of the disk, never by names such as `/dev/sda1`. If two
devices carry the same identifiers (a cloned disk is attached), BootWarden
refuses to guess.

The LUKS header changes when you change a passphrase, add or remove a
keyslot, or re-encrypt. The optional `efivars` target changes when the
firmware edits boot entries on its own (for example when a stick is
plugged in) and on firmware updates; enroll it only if you are prepared to
read its differences each time.

## The routine before every boot

1. Shut the machine down completely. Do not resume from suspend.
2. Plug in the stick and boot it from the firmware's one-time boot menu.
   Do not mount anything of the internal disk.
3. Run `bootwarden verify` (or `bootwarden` for the interactive interface)
   and type the store password.
4. Read the freshness lines:

   ```
   Store created 2026-12-07 02:33:04 UTC, saved 3 times.
   Verification counter: 1. Last verification: 2026-12-07 02:33:10 UTC (MATCH).
   Targets: 5. Last baseline change: 2026-12-07 02:33:09 UTC.
   ```

   If the counter is lower than last time, or the last verification is not
   the one you remember, the store may have been replaced with an older
   copy. Treat that like a mismatch.
5. `RESULT: MATCH`: power off, remove the stick, boot the internal disk.
   Anything else: read on.

## What the results mean

The last block of every verification starts with `RESULT:`, followed by
what to do. The command line prints no colour at all, and the interactive
interface never relies on colour alone: every result is spelled out.

| Result | Meaning | Exit code |
|--------|---------|-----------|
| `MATCH` | Every enrolled target was measured completely and equals its baseline. **The only result that means go ahead.** | 0 |
| `MISMATCH` | At least one target differs from its baseline. The differences are listed. | 1 |
| `NOT VERIFIED` | At least one target could not be measured completely (device missing, read error, mount failure, interrupted), or nothing is enrolled. Nothing is known about those targets. | 3 |
| `PARTIAL MATCH` | You named targets on the command line and they match, but the other enrolled targets were not checked. | 3 |
| `MATCH, BUT NOT TRUSTWORTHY` | The measurements match, but either a filesystem of the disk under test is mounted, so this system may be running from it, and a compromised system can fake what it reads; or a disk that no enrolled target is on is attached, and the firmware could boot that disk instead of the one that was checked. | 3 |

Per target, the status is `MATCH`, `MISMATCH` or `ERROR`. An error never
counts as a match. A mismatch is reported on every run until you restore
the old state or accept the new one: verifying never changes a baseline.

The store records `MATCH`, `MISMATCH` or `NOT VERIFIED` for each run.
`PARTIAL MATCH` and `MATCH, BUT NOT TRUSTWORTHY` are recorded as
`NOT VERIFIED`, so the "Last verification" line at the next unlock never
shows a `MATCH` that was not one. The log keeps the title you saw.

Two of these rules are strict on purpose
([docs/DESIGN.md](docs/DESIGN.md), section 5):

- **Naming targets never exits 0.** A script or a tired person reading
  "exit 0" must not mistake one checked target for a checked machine. To
  look at one target, use `bootwarden diff NAME`.
- **A mounted filesystem on the disk under test spoils a match.** On the
  intended setup (booted from the stick, internal disk not mounted) this
  never happens. When it does, BootWarden cannot tell "the live system
  mounted it" from "this system runs from the disk it checks", so it lists
  the mounts and asks you to unmount them and verify again.
  `verify --allow-untrusted-env` exits 0 anyway, for trying BootWarden out
  from an installed system; the warning is still printed.

## What to do on a mismatch

A real example: the kernel was updated, and in addition 4 bytes of the MBR
boot code were overwritten.

```
# bootwarden verify
...
[MISMATCH] disk-head (disk-head, /dev/loop0): 1 changed byte range
    changed   MBR boot code: bytes 0x0..0x1b8 (440 bytes)
    (SHA-256 digests of these changes: `bootwarden diff disk-head`)
[MATCH   ] backup-gpt (backup-gpt, /dev/loop0): 16.5 KiB at offset 209698304 of a 200.0 MiB device
[MATCH   ] bios-boot (raw, /dev/loop0p1): 1.0 MiB at offset 0 of a 1.0 MiB device
[MISMATCH] boot (files, /dev/loop0p2): 2 added, 2 removed, 1 modified (files and directories)
    modified  grub/grub.cfg  (content changed, 43 bytes -> 43 bytes)
    removed   initramfs-6.6.1.img  (was file, 195.3 KiB)
    added     initramfs-6.6.2.img  (file, 205.1 KiB)
    removed   vmlinuz-6.6.1  (was file, 293.0 KiB)
    added     vmlinuz-6.6.2  (file, 302.7 KiB)
    (SHA-256 digests of these changes: `bootwarden diff boot`)
[MATCH   ] luks-header (luks-header, /dev/loop0p3): 2.0 MiB at offset 0 of a 134.0 MiB device

RESULT: MISMATCH
2 of 5 targets differ from the baseline: disk-head, boot.
What to do now:
  - Do NOT type your disk passphrase on this machine.
  - If you made every one of these changes yourself, review them with `bootwarden diff NAME` and store them with `bootwarden accept NAME`.
  - If you cannot explain every change, assume the machine was tampered with (README: "What to do on a mismatch").
What legitimately causes such changes:
  - A disk-head target changes when the boot loader is reinstalled (for example grub-install) or the disk is repartitioned. A kernel update alone does not change it.
  - A files target changes when a kernel, initramfs or boot loader update writes new files.
```

The kernel update explains `boot`. Nothing the user did explains
`disk-head`: that is the attack.

1. **Do not type your disk passphrase on this machine**, neither in the
   installed system nor in the live system.
2. Look at what changed, with digests:

   ```sh
   bootwarden diff boot          # every change of one target, with SHA-256 digests
   bootwarden verify --full      # every change of every target, with digests
   bootwarden show boot          # the complete baseline
   bootwarden log                # history of baseline changes and verifications
   ```

3. Ask whether you can explain **every** line. A kernel or initramfs
   update changes files on `/boot` or the ESP. It does not change the MBR
   boot code or add unrelated files.
4. If every change is yours, accept it (next section).
5. If not, assume the machine was tampered with:
   - Do not boot the internal disk and do not type the passphrase.
   - If you typed your passphrase on this machine since the last `MATCH`,
     assume the attacker has it.
   - Other parts of the machine (firmware, hardware) may be modified too.
     BootWarden cannot check those.
   - Recovery is outside the scope of this tool. In general: get the data
     out using a different, trusted machine, reinstall, and re-encrypt
     with a new passphrase. Get help if you need it.

`NOT VERIFIED`, `PARTIAL MATCH` and `MATCH, BUT NOT TRUSTWORTHY` are
handled like a mismatch until the cause is fixed: read the `ERROR` or
`NOT TRUSTWORTHY` lines, fix the cause, and run `bootwarden verify` again
without target names. Do not remove and re-enroll a target to make an
error go away: an error you cannot explain (a duplicate UUID, a disk
that is suddenly not found, a filesystem with a million entries) is what
an attacker who cannot get past the check would cause, and a new
baseline trusts whatever is on the disk now.

## After a kernel or boot loader update

Updates change the boot material, so the next verification reports a
mismatch. That is expected. The routine:

1. Right after the update, while the installed system still runs, write
   down the SHA-256 of the new kernel and initramfs:
   `sha256sum /boot/vmlinuz-* /boot/initramfs-*`.
2. Shut down, boot the stick, run `bootwarden verify`. It reports a
   `MISMATCH` for the targets the update touched.
3. Review with digests: `bootwarden diff boot`.

   ```
   Baseline of 'boot' (files): accepted 2026-12-07 02:33:09 UTC (revision 1).
   File digests are SHA-256, the same values `sha256sum` prints.
   [MISMATCH] boot (files, /dev/loop0p2): 2 added, 2 removed, 1 modified (files and directories)
       modified  grub/grub.cfg  (content changed, 43 bytes -> 43 bytes)
         old    41fa98bef8b6b04d90b75b7ba8a8dacd3fce04dbaf82fe4dc6d14d533d7ff784
         new    6df78fdf2fe71654d9021ed27b871423b27c58b58ecc8325d399d184575bd01c
       removed   initramfs-6.6.1.img  (was file, 200000 bytes)
         sha256 c4cf17ea3ace6af2d9835d704d81eb78b44ddd79ecca52db95303fba725162dd
       added     initramfs-6.6.2.img  (file, 210000 bytes)
         sha256 a936010bfca5cf7c4e10db47e321a1433795845ee9304b34c756948574310ca8
       ...

   A files target changes when a kernel, initramfs or boot loader update writes new files.
   If you made every change listed above yourself, store them with `bootwarden accept boot`. Nothing has been changed.
   ```

   The digests of the new files must equal the ones you wrote down.
4. Store the new baseline. One target, several, or every changed one:

   ```sh
   bootwarden accept boot
   bootwarden accept boot esp
   bootwarden accept --changed
   ```

   `accept` measures again, shows every difference with digests, and
   stores nothing until you type `ACCEPT`. If any named target cannot be
   measured, nothing is stored.

   ```
   Store the current state of 'boot' as the new baseline? Every change listed above will be trusted from now on.
   Only do this for changes you made yourself.
   Type ACCEPT (in capitals) to confirm, anything else to cancel: ACCEPT
   New baseline stored for 'boot'.
   Run `bootwarden verify` now: it must print RESULT: MATCH.
   ```

5. Run `bootwarden verify` again. It must print `RESULT: MATCH`.

The weak spot of this routine: `accept` trusts whatever is on the disk at
that moment. If the machine was out of your sight between the update and
the `accept`, a change made by someone else hides among the update's
changes. Go straight from the update to the stick, and compare the
digests. `accept --changed` is a convenience, not a shortcut past the
review: read every line before you type `ACCEPT`.

## The interactive interface

`bootwarden` without a command (or `bootwarden tui`) asks for the store
password (the characters you type are not shown, and neither is their
number), verifies every target and shows one large verdict with what to do
next. Keys are shown on the bottom line; `?` shows a help screen that
explains every result.

| Key | Action |
|-----|--------|
| `v` | verify all targets |
| Up/Down, Enter | select a target, show its details and every difference |
| `a` | measure the selected target and, after you type `ACCEPT`, store it as the new baseline |
| `e` | enroll new targets (on an empty store the recommended ones are preselected) |
| `d` | remove the selected target (you type `REMOVE`) |
| `?` | help |
| `q`, Esc | quit or go back; Ctrl-C quits from anywhere |

When you quit, the last verdict is printed on the terminal in the same
words as `bootwarden verify`, and the exit code follows the same table.

The interface is laid out for 80x24. Smaller than 60x20 it shows a compact
list (verdict, per-target result, keys); smaller than 30x8 only the
verdict. With `NO_COLOR` set it uses no colours; the verdict banner is
drawn in reverse video instead.

## Troubleshooting

These are the messages BootWarden prints, with what to do.

**`this command reads block devices and mounts filesystems, so it must run as root`**
Run as root on the live system, or prefix the command with `sudo`.

**`no store found at PATH`**
On a first setup, run `bootwarden init`. If you used BootWarden on this
stick before, the store was deleted, moved, or you point at the wrong
path: check `--store` and `BOOTWARDEN_STORE`, and treat an unexplained
loss as suspicious.

**`PATH is a directory. Give the path of the store file itself`**
`--store` takes the file, for example `/mnt/bw/bootwarden.store`.

**`cannot unlock the store: wrong password, or the store file has been modified or corrupted`**
The two cannot be told apart. See [The store and its password](#the-store-and-its-password).

**`the store PATH is in use by another BootWarden process`**
Another BootWarden (often the interactive interface in another terminal)
has the store open. Finish or close it and try again.

**`there is no terminal to ask for the password on`**
You ran BootWarden from a script or with input redirected. Use
`--password-file FILE` or `--password-fd FD`.

**`not enough memory for the key derivation, which needs 256 MiB`**
Close other programs, or give the live system more RAM. When creating a
store, choose less: `bootwarden init --kdf-memory-mib 64`. When opening
an existing store, the amount comes from the store's header: if it is more
than you chose when you created the store, someone changed the header.
Treat the stick as tampered with; do not create a new store to get past
the error, because a new store trusts whatever is on the disk now.

**``the program `lsblk` was not found``**
Install util-linux on the live system (`xbps-install util-linux` on Void
Linux). The BusyBox tools lack options BootWarden uses.

**`no block device matches '/dev/sdz'`**
Check the name with `bootwarden devices`.

**`N block devices match 'SPEC'`** / **`N devices match (...). Refusing to pick one`**
A copy of the disk (clone, backup) is probably attached. Name the device
by its path when enrolling; when verifying, disconnect every disk except
the one under test.

**`/dev/... is a partition, not a whole disk`**
`--recommended` takes the disk (`/dev/nvme0n1`, not `/dev/nvme0n1p2`). To
enroll one partition: `bootwarden enroll /dev/nvme0n1p2`.

**`nothing is recommended on /dev/...: it is a removable or USB disk`** or **`...: it has mounted filesystems`**
This is probably the live USB, and enrolling it would be pointless. If it
really is the internal disk, unmount its filesystems, or enroll its
devices one by one with `bootwarden enroll DEVICE`.

**`this device is already enrolled as target 'NAME'`**
To record its current state, use `bootwarden accept NAME`.

**`no target named 'boto'. Did you mean 'boot'?`**
The message lists the enrolled names; `bootwarden status` does too.

**`filesystem type 'X' ... is not supported in file mode`**
Enroll that partition as a raw target: `bootwarden enroll DEVICE --kind raw`.

**`[ERROR   ] ... is mounted read-write at PATH`**
Something has that filesystem mounted and may be writing to it. Run from
the live USB; if you are on it, `umount` the device and verify again.

**`NOT TRUSTWORTHY: disk /dev/... has mounted filesystems (PATH)`**, result `MATCH, BUT NOT TRUSTWORTHY`
Unmount every filesystem of the disk under test, or boot the live USB,
then verify again. Do not type the disk passphrase until then.

**`NOT TRUSTWORTHY: disk /dev/... is attached, but no enrolled target is on it`**, result `MATCH, BUT NOT TRUSTWORTHY`
A disk other than the checked one (and other than the live USB, which is
recognised by its mounted filesystems) is connected. The firmware could
boot it instead of the disk you checked, and nothing on it is measured.
If you did not plug it in yourself, treat it as a sign of tampering and do
not type the disk passphrase. If it belongs to the machine (a second
internal disk), enroll it as well (`bootwarden enroll --recommended
DISK`), then verify again. A stick you booted from that is no longer
mounted (a live system copied to RAM) is reported too: unplug it.

**`note: the disk reports no WWN or serial number`**
Common for loop devices, some USB adapters and virtual machines. The
target is still recognised, by identifiers stored on the disk itself; a
clone of the disk could not be told apart from the original.

**`WARNING: ... is on an in-memory filesystem`**
The store would be lost at power-off. Put it on the stick's persistent
storage (see [The live USB](#the-live-usb-and-where-the-store-lives)).

**`not confirmed (you did not type ACCEPT); nothing was changed`**
Confirmations need the word in capitals. Ctrl-C at the prompt cancels at
once.

## The store and its password

All baselines and the history live in one encrypted, authenticated file.
Without the password it cannot be read, and it cannot be modified without
BootWarden noticing.

- The password must have at least 10 characters. Use a passphrase of
  several words, different from your disk passphrase.
- There is no recovery. If you forget the password, create a new store and
  enroll again.
- `wrong password, or the store file has been modified or corrupted`:
  BootWarden never resets, renames or overwrites a store it cannot open.
  If you are sure the password is right, the file was damaged or tampered
  with. A copy of the previous version is kept next to the store as
  `<store>.bak`; you can look at it with
  `bootwarden --store <store>.bak status` and decide whether to trust it.
- A store is created only by `bootwarden init`, or by typing a new
  password twice in the interactive interface, and both say clearly that
  the store is NEW.
- The store is written atomically. An interrupted write leaves the old
  store in place.
- For scripts, the password can come from a file or an inherited file
  descriptor (`--password-file`, `--password-fd`). Anyone who can read
  that file can forge baselines, so do not keep it on the stick.

## Command reference

```
bootwarden [--store PATH] [--password-file FILE | --password-fd FD] [COMMAND]
```

| Command | What it does |
|---------|--------------|
| *(none)* or `tui` | Interactive interface. |
| `init [--kdf-memory-mib N] [--kdf-passes N]` | Create a new, empty store (Argon2id, default 256 MiB and 3 passes). Refuses if one exists. |
| `devices` | List disks and partitions, what could be enrolled, and the next step. Needs no store. |
| `enroll --recommended DISK` | Enroll everything marked `*` on a disk. |
| `enroll DEVICE [--kind KIND] [--name NAME]` | Enroll one device. `DEVICE` is a path, `UUID=...` or `PARTUUID=...`. |
| `enroll --efivars` | Enroll the UEFI variables target. |
| `remove TARGET [--yes]` | Remove a target and its baseline after you type `REMOVE`. |
| `verify [TARGET...]` | Measure targets and compare them with their baselines. Never changes a baseline. Naming targets gives at best `PARTIAL MATCH` (exit 3). |
| `diff TARGET` | Measure one target and list every difference with SHA-256 digests. Changes nothing. Exit 0 if equal, 1 if different. |
| `accept TARGET... [--yes]` | Measure the targets, show every difference, and after you type `ACCEPT` store the results as new baselines. |
| `accept --changed [--yes]` | The same, for every target that differs from its baseline. |
| `status` | Counters, targets and their last results. |
| `show TARGET` | The complete baseline: every path and digest, or every measured byte range. |
| `log [-n N]` | History of enrollments, baseline changes and verifications (default 30 shown; the last 500 are kept). |
| `passwd [--new-password-file FILE]` | Change the store password. |

Options of `verify`:

| Option | Effect |
|--------|--------|
| `-q`, `--quiet` | Print only the final `RESULT:` line. |
| `--full` | Print every difference with SHA-256 digests, instead of what changed (at most 20 lines per target). |
| `--min-verify-count N` | Exit 4 if the store's verification counter is below N (rollback check for scripts). |
| `--no-record` | Do not write the result into the store (for read-only media). Without it, failing to record the run is an error. |
| `--allow-untrusted-env` | Exit 0 on a match even when the disk under test is in use. The warning is still printed. |

Confirmations (`accept`, `remove`) are typed on the terminal; without a
terminal they fail unless `--yes` is given. `--yes` skips your review: do
not use it for `accept` unless you have compared the digests another way.

`bootwarden --help` and `bootwarden COMMAND --help` show examples. The
command line prints no colour; when its output is not a terminal it also
prints no progress line, so logs stay plain.

## Exit codes

| Code | Meaning |
|------|---------|
| 0    | `MATCH`: every enrolled target equals its baseline. `diff`: the target equals its baseline. Other commands: success. |
| 1    | `MISMATCH`: at least one target differs from its baseline. |
| 2    | Invalid command line, or a confirmation was needed and not given. |
| 3    | `NOT VERIFIED`, `PARTIAL MATCH` or `MATCH, BUT NOT TRUSTWORTHY`; also: the result could not be recorded, or another error. |
| 4    | The store could not be opened (missing, wrong password, modified, unsupported, in use) or a password was not accepted. |
| 130  | Interrupted (Ctrl-C, SIGTERM, SIGHUP). |

Only 0 means go ahead. A script:

```sh
bootwarden verify --quiet || echo "DO NOT ENTER YOUR PASSPHRASE"
```

A mismatch takes precedence: the exit code is 1 if any target mismatched,
even if others had errors. The interactive interface exits 0 only if the
last verification of the session was a recorded `MATCH`, 1 for a
`MISMATCH`, and 3 otherwise (including when nothing was verified).

## Field card

Print this and keep it with the stick.

```
BOOTWARDEN - BEFORE EVERY BOOT
  1. Power off fully. Boot the stick from the one-time boot menu.
  2. Mount the stick's data partition; nothing of the internal disk.
  3. bootwarden verify            (or: bootwarden)
  4. Counter and last verification as you remember them?
  5. RESULT: MATCH                -> remove the stick, boot.
     anything else                -> do NOT type the disk passphrase.

AFTER AN UPDATE YOU MADE
  sha256sum new kernel/initramfs before shutting down, then on the stick:
  bootwarden verify  ->  bootwarden diff NAME  ->  compare digests
  bootwarden accept NAME   (or accept --changed)  ->  bootwarden verify

EXIT CODES  0 match  1 mismatch  2 usage  3 not verified  4 store  130 interrupted
```

## Upgrading from the old version

Earlier versions were called `efisigner` and kept two files, `uuid.aes` and
`hashes.db`, in the current directory. Those files are not read and not
imported: they were not authenticated, so they are not a trustworthy
baseline. BootWarden tells you when it finds them in the current directory
or next to the store. Create a new store, enroll again, and delete the old
files.

## Tests

```sh
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo clippy --no-default-features --all-targets -- -D warnings
cargo test --locked
cargo test --locked --lib -- --ignored     # optional, as root: real loop device and mount
```

The normal test run needs no privileges and touches no real device.

## Documentation

- [docs/THREAT_MODEL.md](docs/THREAT_MODEL.md): what BootWarden defends
  against, and what it does not.
- [docs/DESIGN.md](docs/DESIGN.md): store format, measurement procedures,
  failure semantics, and why the strict rules are strict.
- [SECURITY.md](SECURITY.md): reporting a vulnerability.
- [CHANGELOG.md](CHANGELOG.md)

## License

GNU General Public License, version 3. See [LICENSE](LICENSE).
