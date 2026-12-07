# Changelog

## 0.2.0 (unreleased)

A rewrite. Nothing from 0.1 is compatible, and that is intentional: the
old store was not authenticated, so its contents cannot be trusted.

### Upgrading from 0.1

- The program is now called `bootwarden` (it was `efisigner`).
- The old files `uuid.aes` and `hashes.db` are not read and not imported.
  BootWarden reports them when it finds them. Create a new store with
  `bootwarden init`, enroll again, then delete the old files.

### Security fixes over 0.1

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
  a private mount namespace, at an unpredictable private mount point (0.1
  used a predictable path under `/tmp`), and the mount is verified before
  anything is read. Cleanup runs on every path.
- **Unambiguous hashing.** 0.1 hashed a concatenation of relative paths
  and contents without length framing and converted paths lossily.
  Manifests now use a canonical length-prefixed encoding with raw path
  bytes.
- **Terminal output is escaped.** File names and labels from the disk
  under test cannot inject control sequences or invisible characters.

### What is measured

- File-level manifests of the EFI system partition and `/boot`: a mismatch
  lists added, removed and modified files with sizes and SHA-256 digests.
  Symbolic links, directories and special files are recorded.
- Raw targets: disk head (MBR boot code, partition table, primary GPT, gap
  before the first partition), backup GPT, whole partitions (BIOS boot
  partition), LUKS headers. A mismatch lists the changed byte ranges.
- **The strict configuration**: `enroll --recommended --strict DISK` (or
  `s` on the enrollment screen of the interactive interface) adds a raw
  target for each boot filesystem, which covers what file mode cannot
  see. It is quiet only when the installed system mounts `/boot` and the
  ESP read-only, so it is offered, not the default; the README section
  "Harden the installed system" describes the setup and update routine.
  When a raw target differs while the files of the same filesystem match,
  `verify` says so and still reports `MISMATCH`.
- An optional UEFI variables target (boot order and entries, Secure Boot
  state and key databases), including entries numbered in lower-case hex.
- Devices are found again by PARTUUID, filesystem UUID and the disk's WWN
  or serial number, never by kernel names. Hardware identifiers are
  compared trimmed, so a store works with and without udev. Ambiguous or
  relocated devices are errors, and so is a filesystem UUID (recorded or
  current) that a second device also carries. Enrollment applies the same
  rules and refuses a device it could not find again.
- `devices` and `enroll --recommended` say what the recommended targets
  leave out: unencrypted LVM physical volumes and software RAID members,
  and filesystems larger than 4 GiB that might be `/boot`.

### Against an evil maid

Fixes from an adversarial review that attacked the tool as an evil maid
would, and from testing in a VM:

- **btrfs is measured from its top level** (`subvolid=5`), with every
  subvolume below it. Mounting the default subvolume, a pointer stored on
  the disk, let a clean snapshot be measured while GRUB, which reads the
  top level, loaded modified files.
- **A partition table hidden in a filesystem's boot sector is refused** as
  an error. GRUB looks for partition tables inside partitions and finds
  filesystems by UUID on whatever it finds; Linux ignores them, so a copy
  of `/boot` reachable that way would be invisible.
- **A second bootable disk spoils a match.** A full run that matches lists
  every whole disk that no enrolled target is on (other than the live USB,
  recognised by its mounted filesystems) and reports `MATCH, BUT NOT
  TRUSTWORTHY`, exit code 3, until the disk is disconnected or enrolled.
  `diff` judges only the target it is given.
- **What file mode cannot see is documented** in the threat model ("Gaps
  in what is measured"), the README and at enrollment: a crafted ext4
  `/boot` was shown to give `MATCH` while GRUB's own driver loads another
  `grub.cfg`. The strict configuration closes this gap.
- `NOT VERIFIED` says not to remove and re-enroll a target to get rid of
  an error, and the errors for a filesystem with an absurd number of
  entries say to treat it as tampering: an attacker who cannot get past
  the check can still make it fail, and a fresh baseline would accept the
  tampering.
- The out-of-memory message for an existing store says that a memory
  requirement higher than the one chosen at creation means the header was
  modified, instead of suggesting a new store.
- The lock file next to the store is not followed if it is a symbolic
  link, and a FIFO there does not hang the program.
- The Argon2 working memory and initial hash are wiped after the key is
  derived.
- Helper programs (`lsblk`, `blkid`, `blockdev`) are looked up only in the
  absolute directories of `PATH`.

### Commands and results

- `init`, `devices`, `enroll`, `remove`, `verify`, `diff`, `accept`,
  `status`, `show`, `log`, `passwd`, with documented exit codes (0 match,
  1 mismatch, 2 usage, 3 not verified or error, 4 store or password
  problem, 130 interrupted).
- Fail-closed results: `MATCH`, `MISMATCH`, `NOT VERIFIED`, `PARTIAL
  MATCH` (only some targets named, never exit 0) and `MATCH, BUT NOT
  TRUSTWORTHY` (the disk under test is in use, or an unwatched disk is
  attached). Only a full `MATCH` is recorded as one.
- Every result ends with what to do now, worded the same on the command
  line, in the interactive interface and in the README; a mismatch also
  says what legitimately causes that kind of change.
- Differences are readable by default (human sizes, no digests); `diff`,
  `accept` and `verify --full` add SHA-256 digests.
- `accept` takes several targets or `--changed`, with one review and one
  typed confirmation; nothing is stored if any of them cannot be measured.
  Ctrl-C at a confirmation cancels at once.
- `enroll --recommended DISK` enrolls what is new and leaves existing
  targets as they are, so it can be run again (for example with
  `--strict`).
- Suggested target names (`disk-head`, `backup-gpt`, `boot`, `esp`,
  `luks-header`, `boot-raw`); a mistyped name gets "Did you mean ...?".
- History: when each baseline was accepted, last verification and
  result, a verification counter shown at every unlock, an event log, and
  `verify --min-verify-count` for scripts.
- Password from the terminal (hidden), a file or a file descriptor; new
  passwords are confirmed and must meet a minimum length.
- Store location from `--store`, `BOOTWARDEN_STORE` or
  `/var/lib/bootwarden/bootwarden.store`, with a warning when that
  location does not survive a reboot. Atomic writes with one backup copy,
  and a lock against concurrent use.
- Error messages give the cause and the next step; `--help` of every
  command has examples, and the top level lists results, exit codes and
  the routines.

### Interactive interface

- One overall verdict, per-target status, a detail view with every
  difference, enrollment (with the recommended and strict sets one key
  away), removal and acceptance with typed confirmation on a full-size
  screen, and a help screen.
- Laid out for an 80x24 console; a compact layout below 60x20 lists
  problem targets first, and after a verification the first problem is
  selected. `NO_COLOR` is honoured and meaning never depends on colour.
- On exit the verdict of the session's last verification is printed on
  the terminal, or `NOT VERIFIED` if nothing was verified or a baseline
  changed afterwards. The terminal is restored on errors, panics, signals
  and hang-ups.

### Changed

- Split into a library and a thin binary; `unsafe` code is forbidden;
  release builds keep overflow checks.
- Device discovery reads `lsblk --json` and probes with `blkid` instead of
  parsing column output by hand.
- SHA-256 instead of SHA3-512 for digests (so that values can be
  cross-checked with `sha256sum`), XChaCha20-Poly1305 instead of AES-CBC.
- The duplicate `main.rs` in the repository root was removed.
- Documentation: README, threat model, design, security policy.

### Testing

- Unit tests, end-to-end tests of the command line against simulated
  devices, and root-only tests with a real loop device.
- An optional QEMU harness (`tests/vm`): a VM with UEFI firmware (OVMF)
  and an emulated NVMe/SATA/virtio disk, a real vfat EFI system partition,
  real UEFI variables and a LUKS2 header, through the whole first-boot and
  tampering flow. It measured raw-mode stability (ext4 and vfat are
  byte-identical across clean read-only mount cycles; a read-write mount
  changes ext4), confirmed the ext4 directory differential against GRUB's
  own driver (`grub-fstest`), and was used to drive the interactive
  interface on the VM's serial console at 80x24 and 80x25.

### Known limitations

- Not tested on real physical hardware, non-OVMF firmware or a real Qubes
  OS installation, and not against a real attacker. See "What has been
  tested" in the README and docs/THREAT_MODEL.md.

## 0.1.0

Initial version (`efisigner`).
