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
3. `MATCH`: remove the stick and boot the internal disk.
   Anything else: do not enter your passphrase until you know why.

It is meant for setups where moving `/boot` to a removable stick is not an
option, for example Qubes OS with a USB qube.

BootWarden only detects. It does not prevent tampering and it does not
repair anything. Read [docs/THREAT_MODEL.md](docs/THREAT_MODEL.md) before
you rely on it: it lists the attacks BootWarden does **not** detect
(firmware implants, hardware keyloggers, a tampered live USB and others).

**Status.** Version 0.2 is a rewrite. It is covered by automated tests and
was exercised by hand against a loop device in a container. It has **not**
been tested on real hardware, on a real Qubes OS installation or on real
UEFI firmware. See [Limitations](#limitations).

## Contents

- [Quick start](#quick-start)
- [What is checked](#what-is-checked)
- [Building](#building)
- [Putting it on a live USB](#putting-it-on-a-live-usb)
- [Enrolling](#enrolling)
- [The routine before every boot](#the-routine-before-every-boot)
- [What the results mean](#what-the-results-mean)
- [What to do on a mismatch](#what-to-do-on-a-mismatch)
- [After a kernel or boot loader update](#after-a-kernel-or-boot-loader-update)
- [The store and its password](#the-store-and-its-password)
- [Command reference](#command-reference)
- [Exit codes](#exit-codes)
- [Limitations](#limitations)
- [Upgrading from the old version](#upgrading-from-the-old-version)
- [Tests](#tests)
- [License](#license)

## Quick start

On the live USB system, as root, with the internal disk **not** mounted:

```sh
export BOOTWARDEN_STORE=/path/on/the/usb/stick/bootwarden.store

bootwarden init                               # create the store, choose a password
bootwarden devices                            # see what can be enrolled
bootwarden enroll --recommended /dev/nvme0n1  # record baselines for the internal disk
bootwarden verify                             # must print RESULT: MATCH
```

From then on, before every boot of the internal disk:

```sh
bootwarden verify
```

Running `bootwarden` without a command opens an interactive interface that
does the same things: it asks for the password, verifies everything and
shows one large verdict.

Enroll at a moment when you trust the machine, ideally right after
installing the operating system. BootWarden cannot tell whether the state
you enroll is clean. It can only tell you that it changed afterwards.

## What is checked

Each thing BootWarden watches is a *target*. There are two ways to measure:

**File mode** (`--kind files`, the default for filesystems). The filesystem
is mounted read-only and every file, directory and symbolic link is
recorded: path, type, size and SHA-256 of the content (for a symbolic link,
its target). On a mismatch you are told exactly which files were added,
removed or modified. Use it for the EFI system partition and `/boot`.

**Raw mode** (`--kind raw`, `disk-head`, `backup-gpt`, `luks-header`). Bytes
are read straight from the block device; nothing is mounted. On a mismatch
you are told which byte ranges changed.

| Kind          | What is measured |
|---------------|------------------|
| `files`       | Every file, directory and symlink of a filesystem (vfat, exfat, ext2/3/4, xfs, btrfs). |
| `disk-head`   | The disk from byte 0 to the start of the first partition: MBR boot code, partition table, primary GPT, and the gap where BIOS boot loaders embed code. |
| `backup-gpt`  | The backup GPT at the end of a GPT disk. |
| `raw`         | Every byte of a partition. Suggested for the BIOS boot partition. Available for any partition as the strict option. |
| `luks-header` | The header and keyslot area of a LUKS1 or LUKS2 device. |
| `efivars`     | Selected UEFI variables (boot order and entries, Secure Boot state and key databases). Optional and noisy. |

File mode or raw mode for a filesystem? File mode is the default because it
stays quiet when nothing meaningful changed and explains what did. Raw mode
covers every byte, including free space, filesystem metadata and the
partition's boot sector, but it reports a mismatch after almost any
read-write mount (the filesystem updates its own bookkeeping), and it can
only say *where* bytes changed, not which file. If you choose raw mode for
`/boot` or the ESP, expect to accept a new baseline after every boot of the
installed system that mounts them read-write.

File mode does **not** cover: permissions, owners, timestamps and extended
attributes; free space and deleted data; the filesystem's own boot sector
and reserved areas. If your machine boots through a partition boot record
(BIOS chainloading), enroll that partition in raw mode as well.

## Building

You need a Rust toolchain (1.88 or newer) and Linux.

```sh
cargo build --release --locked
# result: target/release/bootwarden
```

A static binary for musl-based live systems such as Void Linux musl (it
runs on glibc systems too):

```sh
rustup target add x86_64-unknown-linux-musl
cargo build --release --locked --target x86_64-unknown-linux-musl
# result: target/x86_64-unknown-linux-musl/release/bootwarden
```

A smaller build without the interactive interface (command line only,
about half the dependencies):

```sh
cargo build --release --locked --no-default-features
```

At run time BootWarden needs:

- root privileges (to read block devices and to mount);
- `lsblk` and `blkid` from util-linux (the BusyBox `blkid` lacks the
  options used), and `blockdev` (recommended; see
  [docs/DESIGN.md](docs/DESIGN.md));
- a mounted `/proc`;
- kernel support for the filesystems you enroll in file mode.

Never use a binary built with the `test-seams` feature. That feature exists
for the test suite, replaces real devices with files, prints a warning on
every run and refuses to work on real devices. A plain
`cargo build --release` does not contain it, but `cargo test --release`
writes such a binary to `target/release/bootwarden`: run
`cargo build --release --locked` again before copying the binary.

## Putting it on a live USB

1. Install or write a live system you trust to a USB stick. A small
   distribution with persistence works well. Verify the image you download.
2. Copy the `bootwarden` binary to the stick, for example to
   `/usr/local/bin` of the live system or to a data partition.
3. Decide where the store lives. It must be on storage that **survives a
   reboot** and that is **on the stick**, never on the disk being checked.
   BootWarden warns when the chosen location is an in-memory or overlay
   filesystem.

The store location is taken from, in this order:

1. `--store PATH`
2. the environment variable `BOOTWARDEN_STORE`
3. `/var/lib/bootwarden/bootwarden.store`

On most live systems the default path is in RAM unless persistence is set
up, so set `BOOTWARDEN_STORE` (for example in root's shell profile on the
stick) or pass `--store`.

Keep the stick with you. BootWarden cannot protect you from a stick that
was tampered with; see the threat model.

## Enrolling

```sh
bootwarden devices
```

lists every disk and partition with its stable identifiers and marks what
BootWarden suggests to enroll with `*`. For a typical encrypted
installation the suggestions are:

- the disk head and (on GPT disks) the backup GPT;
- the EFI system partition, in file mode;
- a small unencrypted filesystem such as `/boot`, in file mode;
- a BIOS boot partition, in raw mode;
- the LUKS header of each LUKS partition.

Removable disks are listed but never suggested, so the live USB does not
enroll itself. If your internal disk is reported as removable, enroll its
parts one by one.

```sh
bootwarden enroll --recommended /dev/nvme0n1     # everything marked with *
bootwarden enroll /dev/nvme0n1p2                 # one device, kind chosen automatically
bootwarden enroll /dev/nvme0n1p2 --kind raw --name boot-raw
bootwarden enroll PARTUUID=0a1b2c3d-...          # by identifier
bootwarden enroll --efivars                      # UEFI variables (optional)
bootwarden remove boot-raw                       # remove a target
```

Targets are recognised later by partition UUID and filesystem UUID, and by
the WWN or serial number of the disk they are on. Device names such as
`/dev/sda1` are never used as identity. If two devices carry the same
identifiers (for example a cloned disk is attached), BootWarden refuses to
guess and reports an error.

Check that the summary printed by `enroll` is what you expect, then run
`bootwarden verify` once to confirm that everything matches.

About the LUKS header target: it changes when you change a passphrase, add
or remove a keyslot, or re-encrypt. Accept a new baseline after you do.

About the optional `efivars` target: firmware changes boot entries on its
own (for example when a USB stick is plugged in), and firmware updates
change key databases. Expect mismatches that are not attacks. Enroll it
only if you are prepared to read the differences each time.

## The routine before every boot

1. Shut the machine down completely. Do not resume from suspend.
2. Plug in the stick and boot it. Use the firmware's one-time boot menu.
3. Run `bootwarden verify` (or just `bootwarden`).
4. Read the freshness lines printed after unlocking:

   ```
   Store created 2026-03-01 10:12:00 UTC, saved 41 times.
   Verification counter: 37. Last verification: 2026-04-02 07:55:10 UTC (MATCH).
   Targets: 5. Last baseline change: 2026-03-20 18:03:44 UTC.
   ```

   If the counter is lower than last time, or the last verification is not
   the one you remember, the store may have been replaced with an older
   copy. Treat that like a mismatch.
5. `RESULT: MATCH`: power off, remove the stick, boot the internal disk.

Do not mount the internal disk in the live system before verifying. If any
filesystem on the disk under test is mounted, BootWarden reports the result
as not trustworthy.

## What the results mean

| Result | Meaning |
|--------|---------|
| `MATCH` | Every target was measured completely and equals its baseline. |
| `MISMATCH` | At least one target differs from its baseline. The differences are listed. |
| `NOT VERIFIED` | At least one target could not be measured completely (device missing, read error, mount failure, interrupted), or there was nothing to verify. Nothing is known about those targets. |
| `MATCH, BUT NOT TRUSTWORTHY` | The measurements match, but they were taken while the disk under test was in use by the running system. A compromised system can fake them. |
| `PARTIAL MATCH` | You named some targets on the command line and they match, but other enrolled targets were not checked. |

Only `MATCH` means "go ahead". All the others mean "do not enter your
passphrase yet".

Per target, the status is `MATCH`, `MISMATCH` or `ERROR`. An error is never
counted as a match, and a mismatch is reported on every run until you
either restore the old state or explicitly accept the new one. Verifying
never changes a baseline.

## What to do on a mismatch

1. **Do not enter your disk passphrase on this machine.** Not in the
   installed system, and not in the live system either.
2. Look at what changed:

   ```sh
   bootwarden diff boot          # full list for the target named "boot"
   bootwarden show boot          # the complete baseline, with every digest
   bootwarden log                # history of baseline changes and verifications
   ```

3. Ask whether you can explain **every** line. Did you update the kernel,
   regenerate the initramfs, reinstall the boot loader, change a LUKS
   passphrase or repartition since the baseline was accepted? An update
   changes kernel, initramfs and boot loader files. It does not usually
   change the MBR boot code or add unrelated files.
4. If every change is explained by something you did, accept the new
   baseline (see the next section).
5. If not, assume the machine was tampered with:
   - Do not boot the internal disk and do not type the passphrase.
   - If you already typed your passphrase on this machine since the last
     `MATCH`, assume the attacker has it.
   - Assume that other parts of the machine may have been modified too
     (firmware, hardware). BootWarden cannot check those.
   - Recovery is outside the scope of this tool. In general: get the data
     out using a different, trusted machine, reinstall, and re-encrypt
     with a new passphrase. Get help if you need it.

`NOT VERIFIED`, `MATCH, BUT NOT TRUSTWORTHY` and `PARTIAL MATCH` are
handled the same way as a mismatch until the cause is fixed: unmount what
is mounted, boot from the stick instead of the installed system, check the
message printed for the failing target, and run `verify` again without
target names.

## After a kernel or boot loader update

Updates change the boot material, so the next verification reports a
mismatch. That is expected. The routine:

1. Install the update in the installed system as usual.
2. Shut down, boot the stick, run `bootwarden verify`.
3. Review the differences: `bootwarden diff <target>`.
4. If they are what the update should have changed, store the new
   baseline:

   ```sh
   bootwarden accept boot
   ```

   BootWarden measures the target again, shows the differences and asks
   for confirmation before it stores anything.
5. Run `bootwarden verify` again. It must print `MATCH`.

Be aware of the weak spot in this routine: `accept` trusts whatever is on
the disk at that moment. If the machine was out of your sight between the
update and the `accept`, a change made by someone else is hidden among the
changes made by the update. To narrow that gap:

- Go straight from the update to the stick: update, shut down, boot the
  stick, accept. Do not leave the machine unattended in between.
- Compare digests. The per-file digests BootWarden prints are plain
  SHA-256. Right after the update, while the installed system is still
  running, run `sha256sum` on the new kernel and initramfs and write the
  values down. `bootwarden diff` must show the same values.

## The store and its password

All baselines and the history live in one encrypted, authenticated file.
Without the password it cannot be read, and it cannot be modified without
BootWarden noticing.

- The password must have at least 10 characters. Use a passphrase of
  several words. It should be different from your disk passphrase.
- There is no recovery. If you forget the password, create a new store
  and enroll again.
- `wrong password, or the store file has been modified or corrupted`: these
  two cases cannot be told apart. BootWarden never resets, renames or
  overwrites a store it cannot open. If you are sure the password is
  right, the file was damaged or tampered with. A copy of the previous
  version is kept next to the store as `<store>.bak`; you can look at it
  with `bootwarden --store <store>.bak status`. Decide for yourself
  whether to trust it.
- `no store found`: if you had a store on this stick, it is gone, and that
  needs an explanation before you trust anything. BootWarden creates a
  store only when you run `bootwarden init` (or type a new password twice
  in the interactive interface), and says clearly that the store is NEW.
- The store is written atomically. An interrupted write leaves the old
  store in place.

For scripts, the password can be read from a file or an inherited file
descriptor (`--password-file`, `--password-fd`). Anyone who can read that
file can forge baselines, so do not keep it on the stick.

## Command reference

```
bootwarden [--store PATH] [--password-file FILE | --password-fd FD] [COMMAND]
```

| Command | What it does |
|---------|--------------|
| *(none)* or `tui` | Interactive interface. |
| `init [--kdf-memory-mib N] [--kdf-passes N]` | Create a new, empty store. Refuses if one exists. |
| `devices` | List disks and partitions and what could be enrolled. Needs no store. |
| `enroll DEVICE [--kind KIND] [--name NAME]` | Measure a device and record the result as its baseline. |
| `enroll --recommended DISK` | Enroll everything suggested on a disk. |
| `enroll --efivars` | Enroll the UEFI variables target. |
| `remove TARGET [--yes]` | Remove a target and its baseline. Asks for confirmation. |
| `verify [TARGET...]` | Measure targets (default: all) and compare with their baselines. Never changes a baseline. Naming targets checks only those; the result is then at best `PARTIAL MATCH` and the exit code is never 0. |
| `diff TARGET` | Measure one target and list every difference. Changes nothing in the store. Exit code 0 if there is no difference, 1 if there is. |
| `accept TARGET [--yes]` | Measure one target, show the differences, and after confirmation store the result as the new baseline. |
| `status` | Counters, targets and their last results. |
| `show TARGET` | The complete baseline: every path and digest, or every measured byte range. |
| `log [-n N]` | History of enrollments, baseline changes and verifications (the last 500 events are kept). |
| `passwd [--new-password-file FILE]` | Change the store password. |

Options of `verify`:

| Option | Effect |
|--------|--------|
| `-q`, `--quiet` | Print only the final `RESULT:` line. |
| `--full` | Print every difference instead of the first 20 per target. |
| `--min-verify-count N` | Fail with exit code 4 if the store's verification counter is below N (rollback check for scripts). |
| `--no-record` | Do not write the result into the store. Without it, failing to record the run is an error. |
| `--allow-untrusted-env` | Exit 0 on a match even when the disk under test is in use. The warning is still printed. Unsafe; meant for trying things out from the installed system. |

`DEVICE` is a path such as `/dev/sda1`, or `UUID=...`, or `PARTUUID=...`.
`TARGET` is the name shown by `status`.

Confirmations (`accept`, `remove`) are typed on the terminal. Without a
terminal the command fails unless `--yes` is given.

Every command has `--help`.

## Exit codes

| Code | Meaning |
|------|---------|
| 0    | `verify`: every enrolled target equals its baseline. `diff`: the target equals its baseline. Other commands: success. |
| 1    | `MISMATCH`: at least one target differs from its baseline. |
| 2    | Invalid command line, or a confirmation was needed and not given. |
| 3    | `NOT VERIFIED`: a target could not be measured completely, not every enrolled target was checked, the environment is not trustworthy, the result could not be recorded or printed, or another error occurred. |
| 4    | The store could not be opened (missing, wrong password, modified, unsupported, in use) or a password was not accepted. |
| 130  | Interrupted (Ctrl-C, SIGTERM, SIGHUP). |

A script should treat everything except 0 as "do not boot":

```sh
bootwarden verify --quiet || echo "DO NOT ENTER YOUR PASSPHRASE"
```

When targets disagree, a mismatch takes precedence: the exit code is 1 if
any target mismatched, even if others had errors.

The interactive interface exits with 0 only if the last verification of
the session was a `MATCH` and was recorded in the store, with 1 if it was
a `MISMATCH`, and with 3 otherwise (including when nothing was verified).

## Limitations

Stated plainly, so you can decide how much weight to put on a `MATCH`:

- **Not tested on real hardware.** Development and testing happened in a
  container: unit tests, end-to-end tests against simulated devices, and
  manual runs against a GPT-partitioned loop device with an ext4
  filesystem. Real disks, real firmware and real Qubes OS installations
  have not been tried.
- **Filesystems.** Only ext4 has been mounted for real. The mount options
  for vfat, exfat, ext2/3, xfs and btrfs are implemented from the kernel
  documentation and are untested. If a mount fails, BootWarden reports an
  error; it does not fall back to weaker options.
- **LUKS.** The header parsers were tested against synthetic headers
  built by the test suite, not against headers written by `cryptsetup`.
  A header that cannot be parsed is an error at enrollment.
- **UEFI variables** were tested against a directory of fake variables
  only.
- **FAT file names.** How the kernel presents FAT file names depends on
  its default code page settings. Use the same live system for enrolling
  and verifying. A different live system may show the same files under
  different names, which appears as a mismatch.
- **Not covered at all:** firmware, hardware, the live USB itself, and
  everything else listed in [docs/THREAT_MODEL.md](docs/THREAT_MODEL.md).
- **Not supported:** boot material on software RAID or LVM; the boot
  records of extended and logical MBR partitions; `disk-head` on a disk
  without a partition table.
- **Mounting has a cost.** File mode lets the kernel parse a filesystem an
  attacker may have crafted. See the threat model.
- **Rollback of the store** is detected only by you, through the counters
  shown at unlock (or by `--min-verify-count`).
- **Timestamps** come from the live system's clock, in UTC. If that clock
  is wrong, so are the timestamps. No security decision depends on them.
- **Linux only.**

## Upgrading from the old version

Earlier versions were called `efisigner` and kept two files, `uuid.aes` and
`hashes.db`, in the current directory. Those files are not read and not
imported: they were not authenticated, so they are not a trustworthy
baseline, and their hashes are not comparable. BootWarden tells you when
it finds them in the current directory or next to the store. Create a new
store, enroll again, and delete the old files.

## Tests

```sh
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo test --locked
cargo test --locked -- --ignored     # optional, as root: real loop device and mount
```

The normal test run needs no privileges and touches no real device.

## Documentation

- [docs/THREAT_MODEL.md](docs/THREAT_MODEL.md): what BootWarden defends
  against, and what it does not.
- [docs/DESIGN.md](docs/DESIGN.md): store format, measurement procedures,
  failure semantics.
- [SECURITY.md](SECURITY.md): reporting a vulnerability.
- [CHANGELOG.md](CHANGELOG.md)

## License

GNU General Public License, version 3. See [LICENSE](LICENSE).
