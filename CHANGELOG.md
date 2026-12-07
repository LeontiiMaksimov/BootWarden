# Changelog

## 0.2.0 (unreleased)

A rewrite. Nothing from 0.1 is compatible, and that is intentional: the
old store was not authenticated, so its contents cannot be trusted.

### Upgrading

- The program is now called `bootwarden` (it was `efisigner`).
- The old files `uuid.aes` and `hashes.db` are not read and not imported.
  BootWarden reports them when it finds them. Create a new store with
  `bootwarden init`, enroll again, then delete the old files.

### Security fixes

- **Baselines no longer change on their own.** 0.1 stored the new hash
  after every verification, including after a mismatch, so a tampered
  disk was reported once and trusted from then on, and newly seen devices
  were trusted silently. Now a baseline changes only through `enroll` or
  `accept`, and a mismatch is reported on every run until then.
- **Errors are no longer treated as success.** 0.1 measured whatever
  directory was there when a mount failed with "already mounted", and
  skipped files and directories it could not read. Now anything that
  prevents a complete measurement is an error, the overall result is
  `NOT VERIFIED`, and the exit code is not 0.
- **The store is authenticated.** 0.1 used AES-CBC without
  authentication and kept key derivation parameters outside the file. The
  store is now one file encrypted with XChaCha20-Poly1305 under a key
  derived with Argon2id; the header (version, parameters, salt, nonce) is
  authenticated; every write uses a fresh nonce.
- **A store that cannot be opened is left alone.** 0.1 renamed it away
  and started empty ("DB Reset"). Now a wrong password or a modified
  store is an error, and "no store found" is a different, explicit
  message. A store is created only by `init`.
- **Safer mounting.** Filesystems are mounted read-only without journal
  replay, with `nodev,nosuid,noexec`, on a block device set read-only, in
  a private mount namespace, at an unpredictable private mount point
  (0.1 used a predictable path under `/tmp`), and the mount is verified before
  anything is read. Cleanup runs on every path.
- **Unambiguous hashing.** 0.1 hashed a concatenation of relative paths
  and contents without length framing and converted paths lossily.
  Manifests now use a canonical length-prefixed encoding with raw path
  bytes.
- **Terminal output is escaped.** File names and labels from the disk
  under test can no longer inject control sequences.

### Adversarial review

Fixes from a review that attacked the tool as an evil maid would:

- **btrfs: the measured tree could differ from the one GRUB reads.**
  Mounting without options shows the default subvolume, a pointer stored
  on the disk. Pointing it at a clean snapshot made `verify` report
  `MATCH` while the top-level tree, which GRUB reads, held modified files.
  btrfs is now always mounted at its top level (`subvolid=5`), with every
  subvolume below it measured. A btrfs target whose default subvolume is
  not the top level shows as a mismatch once after upgrading.
- **A partition table hidden in a filesystem's boot sector went
  unnoticed.** GRUB looks for partition tables inside partitions and finds
  filesystems by UUID on whatever it finds; Linux ignores them, so a copy
  of `/boot` reachable that way was invisible to BootWarden. File mode now
  refuses, as an error, a filesystem whose first sector reads as a
  partition table or for which `blkid` reports one.
- **A second bootable disk went unnoticed.** Verification checked only the
  enrolled targets, so a disk or USB stick the attacker added, with a boot
  loader of its own placed first in the boot order, left the result at
  `MATCH`. A full run that matches now lists every whole disk that no
  enrolled target is on (other than the live USB, recognised by its
  mounted filesystems) and reports `MATCH, BUT NOT TRUSTWORTHY`, exit
  code 3, until the disk is disconnected or enrolled.
- **A copy of a reformatted filesystem was not noticed.** The check that
  no second device carries a target's filesystem UUID used the UUID
  recorded at enrollment. After `/boot` was reformatted and the new state
  accepted, a second device carrying the new UUID, which `search
  --fs-uuid` could pick, went unnoticed. The UUID the device carries now
  is checked as well.
- **More invisible characters are escaped** in names and labels from the
  disk: line and paragraph separators (U+2028, U+2029), the Arabic letter
  mark, soft hyphen, Hangul fillers, variation selectors and tag
  characters, besides the controls and bidirectional marks escaped
  before.
- **The out-of-memory message no longer suggests a new store** when an
  existing store is opened. Its memory requirement comes from the store's
  header; someone with brief access to the stick could raise it to make
  unlocking fail on a small live system, and "create a new store" would
  then lead to a fresh baseline of a possibly tampered disk. The message
  now says that a requirement higher than the one chosen at creation means
  the header was modified.
- **Documented what file mode cannot see**, prominently, in the threat
  model ("Gaps in what is measured"), the README and at enrollment: a
  crafted ext4 `/boot` was shown to give `MATCH` while a GRUB-style
  directory scan loads another `grub.cfg`; UEFI boot entries are not
  checked unless `efivars` is enrolled; logical MBR partitions are not
  covered. Raw targets on a `/boot` and ESP that the installed system
  mounts read-only close the first gap.
- `NOT VERIFIED` now also says not to remove and re-enroll a target to
  get rid of an error, and the errors for a filesystem with an absurd
  number of entries say to treat it as tampering. An attacker who cannot
  get past the check can still make it fail, and a fresh baseline would
  accept the tampering.
- The lock file next to the store is no longer followed if it is a
  symbolic link, and a FIFO there no longer hangs the program. Someone
  with brief access to the stick could otherwise make the root process
  create an empty file anywhere, or block forever.
- The Argon2 working memory and initial hash are wiped after the key is
  derived. The library freed them without wiping, and the key follows
  directly from either.
- Helper programs (`lsblk`, `blkid`, `blockdev`) are looked up only in
  the absolute directories of `PATH`; an entry such as `.` no longer makes
  the root process run a program from the current directory.
- The `efivars` target also measures boot, driver and system preparation
  entries whose number is written in lower-case hex (`Boot000a`), which
  firmware accepts; they were ignored before.
- `devices` and `enroll --recommended` say what the recommended targets
  leave out: unencrypted LVM physical volumes and software RAID members
  (a `/boot` inside them is not covered) and filesystems larger than
  4 GiB that might be `/boot`. Before, such a `/boot` was silently not
  enrolled.

### Added

- File-level manifests: a mismatch lists added, removed and modified
  files with sizes and SHA-256 digests. Symbolic links, directories and
  special files are recorded.
- Raw targets: disk head (MBR boot code, partition table, primary GPT,
  gap before the first partition), backup GPT, whole partitions (BIOS
  boot partition), LUKS headers. A mismatch lists the changed byte
  ranges.
- Optional UEFI variables target.
- Stable device identification by PARTUUID, filesystem UUID and the
  disk's WWN or serial number; ambiguous or relocated devices are errors,
  and so is a filesystem UUID that a second device also carries.
- History: when each baseline was accepted, last verification and
  result, a verification counter shown at every unlock, an event log.
- Command line interface: `init`, `devices`, `enroll`, `remove`,
  `verify`, `diff`, `accept`, `status`, `show`, `log`, `passwd`, with
  documented exit codes (0 match, 1 mismatch, 2 usage, 3 not verified or
  error, 4 store or password problem, 130 interrupted). Verifying only
  some of the enrolled targets is a partial match and never exits 0.
- Password from the terminal (hidden), a file or a file descriptor; new
  passwords are confirmed and must meet a minimum length.
- Store location from `--store`, `BOOTWARDEN_STORE` or
  `/var/lib/bootwarden/bootwarden.store`; a warning when that location
  does not survive a reboot.
- Warnings when the disk under test is in use by the running system; the
  result is then not trustworthy and the exit code is not 0.
- Atomic store writes with one backup copy, and a lock against concurrent
  use.
- Interactive interface rebuilt: one overall verdict, per-target status,
  detail view with the differences, enrollment, removal and acceptance
  with typed confirmation. The terminal is restored on errors, panics and
  signals; empty lists and very small terminals are handled.
- Documentation: README, threat model, design, security policy.
- Tests: unit tests, end-to-end tests of the command line against
  simulated devices, an optional root-only test with a real loop device.

### Usability

- **Fixed: Ctrl-C at an `ACCEPT` or `REMOVE` prompt was swallowed**, and
  the next line typed became the answer. It now cancels at once and
  nothing is changed.
- **Fixed: the live USB could be recommended for enrollment** when it was
  not reported as removable (for example a loop device or some USB
  adapters). Disks with mounted filesystems are no longer recommended, and
  `devices` says why.
- **Fixed: `MATCH, BUT NOT TRUSTWORTHY` was recorded as `MATCH`** in the
  "Last verification" line shown at the next unlock. It is recorded as
  `NOT VERIFIED`; the log keeps the title that was shown.
- Fixed: in the interactive interface the accept dialog could push the
  confirmation prompt off an 80x24 screen; Ctrl-U in the password field
  typed a `u`; an empty `BOOTWARDEN_STORE` gave a confusing error.
- Every result ends with what to do now, worded the same on the command
  line, in the interactive interface and in the README; a mismatch also
  says what legitimately causes that kind of change.
- Differences are readable by default (human sizes, no digests);
  `diff`, `accept` and `verify --full` add SHA-256 digests.
- `accept` takes several targets or `--changed`, with one review and one
  confirmation; nothing is stored if any of them cannot be measured.
- Suggested target names are `disk-head`, `backup-gpt`, `luks-header`
  instead of device names; a mistyped name gets "Did you mean ...?".
- `devices` ends with the exact next command; `init` and `enroll` say
  what to do next.
- Error messages give the cause and the next step: not root, no store,
  store is a directory, store in use, no terminal, not enough memory for
  Argon2 (with `--kdf-memory-mib`), missing util-linux programs, unknown
  or ambiguous devices, a partition given instead of a disk, a device
  already enrolled, a target mounted read-write.
- `--help` of every command has examples; the top level lists results,
  exit codes and the three routines. Plurals are correct.
- Interactive interface: key hints on every screen, a help overlay (`?`),
  progress for enrollment and acceptance, full-screen confirmations,
  password length hidden, a compact layout below 60x20, `NO_COLOR`
  support, and the verdict printed on the terminal on exit.
- README rewritten as the one document a new user needs: limitations
  first, static build, live USB and store placement, quick start, results,
  update routine, troubleshooting, reference, field card.

### Changed

- Split into a library and a thin binary; `unsafe` code is forbidden;
  release builds keep overflow checks.
- Device discovery reads `lsblk --json` and probes with `blkid` instead
  of parsing column output by hand.
- Dependencies replaced: SHA-256 instead of SHA3-512 for digests (so that
  values can be cross-checked with `sha256sum`), XChaCha20-Poly1305
  instead of AES-CBC.
- The duplicate `main.rs` in the repository root was removed.

### Validation (QEMU VM)

Booted the static musl binary in a QEMU VM with UEFI firmware (OVMF) and an
emulated NVMe/SATA/virtio disk (optional harness in `tests/vm`), exercising
paths the unit and CLI tests cannot: a real vfat EFI system partition, real
UEFI variables (efivarfs), real disk naming and WWN/serial reporting, and
the whole first-boot and tampering flow.

- **Fixed: disk identity depended on udev.** lsblk reads the WWN (and SATA
  and USB serial numbers) from the udev database, and reads sysfs serials
  with trailing padding. A store enrolled on a live system without udev
  then failed to match where udev ran, and the reverse stayed an error with
  misleading "different disk" wording. Hardware identifiers are now trimmed
  and compared trimmed; a recorded identifier that cannot be confirmed still
  fails closed but now says the disk is probably right with its WWN not yet
  reported. (`device.rs`.)
- Confirmed the ext4/GRUB directory differential against GRUB's own driver
  (`grub-fstest`), not only `debugfs`; recorded why a self-contained
  detector would be a redesign and left raw mode as the remedy.
- Measured raw-mode stability: ext4 and vfat are byte-identical across
  clean read-only mount cycles.
- vfat and xfs mounted read-only for real; LUKS2 on the VM disk; efivars
  noise characterised (quiet across plain reboots in OVMF).

### Not done

- Not tested on real physical hardware or non-OVMF firmware, and the TUI
  was not driven on a VM console. See the limitations in the README.

## 0.1.0

Initial version (`efisigner`).
