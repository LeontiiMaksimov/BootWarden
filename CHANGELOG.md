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

### Changed

- Split into a library and a thin binary; `unsafe` code is forbidden;
  release builds keep overflow checks.
- Device discovery reads `lsblk --json` and probes with `blkid` instead
  of parsing column output by hand.
- Dependencies replaced: SHA-256 instead of SHA3-512 for digests (so that
  values can be cross-checked with `sha256sum`), XChaCha20-Poly1305
  instead of AES-CBC.
- The duplicate `main.rs` in the repository root was removed.

### Not done

- Not tested on real hardware. See the limitations in the README.

## 0.1.0

Initial version (`efisigner`).
