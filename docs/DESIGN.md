# Design

This document describes how BootWarden works internally: the rules it
follows when something goes wrong, how it measures, how it finds devices
again, and the format of the store. It is meant for reviewers and for
anyone who wants to check the tool's claims against the code.

Module names refer to files under `src/`.

## 1. Rules

These rules take precedence over convenience everywhere in the code.

1. **Fail closed.** A target is `MATCH` only if it was measured completely
   and the measurement is exactly equal to the baseline. Anything that
   prevents a complete measurement is an `ERROR`. An error is never
   reported as a match and never skipped. The overall result is `MATCH`
   only if there is at least one enrolled target and every enrolled
   target was checked and matched.
2. **Verification never changes a baseline.** Baselines are written by
   exactly two functions, `StoreData::enroll` and
   `StoreData::accept_baseline` (`model.rs`). Both are reached only from an
   explicit user action (`enroll`, `accept`, and their counterparts in the
   interactive interface). `StoreData::record_verification` updates
   counters, timestamps and last results, nothing else.
3. **A mismatch stays a mismatch** on every run until the old state is
   restored or the user accepts the new state.
4. **No guessing.** If the device of a target cannot be identified
   uniquely, that is an error. If a store cannot be opened, it is left
   exactly as it is.
5. **Everything read from the disk under test is hostile input**: file
   names, labels, partition tables, LUKS headers, sizes. Sizes are bounded
   before use, parsers reject inconsistencies, and strings are escaped
   before they are printed (`util::escape_bytes`, `util::sanitize`), so a
   file name cannot inject terminal control sequences or fake a verdict.

The crate forbids `unsafe` code (`#![forbid(unsafe_code)]`), and release
builds keep integer overflow checks enabled.

## 2. Targets and measurements

A *target* is one thing to watch: a name, a kind, a *locator* (how to find
the device again), a baseline measurement and bookkeeping.

| Kind          | Measurement | Region |
|---------------|-------------|--------|
| `files`       | manifest    | all entries of a mounted filesystem |
| `raw`         | raw region  | the whole partition or device |
| `disk-head`   | raw region  | byte 0 up to the start of the first partition |
| `backup-gpt`  | raw region  | backup GPT entries and header at the end of the disk |
| `luks-header` | raw region  | byte 0 up to the start of the encrypted payload |
| `efivars`     | manifest    | selected UEFI variables |

### 2.1 File manifests (`manifest.rs`)

A manifest is the list of every entry below the root of the mounted
filesystem. For each entry:

| Field         | Content |
|---------------|---------|
| `path`        | path relative to the root, raw bytes as returned by the kernel, components joined by `/`. Not converted to UTF-8. |
| `kind`        | 1 directory, 2 regular file, 3 symbolic link, 4 block device, 5 character device, 6 FIFO, 7 socket |
| `size`        | for regular files, the number of bytes hashed; for symbolic links, the length of the target; otherwise 0 |
| `digest`      | SHA-256 of the file content, or of the link target; zero otherwise |
| `link_target` | for symbolic links, the target bytes; empty otherwise |

The per-file digest is plain SHA-256, the same value `sha256sum` prints.

Entries are sorted by path bytes and paths are unique. The canonical
encoding of an entry is:

```
u32 LE length, path bytes
u8  kind
u64 LE size
32 bytes digest
u32 LE length, link target bytes
```

and of a manifest: `u64 LE entry count` followed by the entries in order.
Every field is fixed-width or length-prefixed, so two different manifests
cannot have the same encoding. The manifest digest shown to the user is

```
SHA-256( "BootWarden manifest v1\n" || canonical encoding )
```

The complete manifest is stored, not only its digest. That is what makes
it possible to explain a mismatch as added, removed and modified entries
(`diff.rs`).

Walking the tree:

- Symbolic links are recorded and never followed. Files are opened with
  `O_NOFOLLOW`; after opening, device and inode number are compared with
  what was listed, and the number of bytes read is compared with the size.
- Directories are recorded too, so an added empty directory is visible.
- Every entry must be on the same device as the root (except on btrfs,
  where subvolumes have their own device numbers).
- Any failure to list a directory, stat an entry or read a file aborts the
  whole measurement with an error. There is no partial manifest.
- At most 1,000,000 entries, with at most 128 MiB of path names in
  total, are accepted.

Not recorded: permissions, ownership, timestamps, extended attributes,
hard-link relationships, device numbers of device nodes.

### 2.2 Raw regions (`layout.rs`, `raw.rs`)

A raw measurement records the device size, the offset and length of the
region, the SHA-256 of the whole region and a SHA-256 for each of a list
of contiguous *segments* that tile the region. Segments carry labels such
as "MBR boot code", "MBR partition table", "primary GPT header", "gap
before first partition", "LUKS keyslot area". Large areas are split into
chunks (512 bytes or a larger power of two, so that a region has at most a
few thousand segments). On a mismatch the changed segments are listed with
their byte ranges.

The whole-region digest can be checked independently:

```sh
dd if=<device> bs=1M iflag=skip_bytes,count_bytes skip=<offset> count=<length> | sha256sum
```

`bootwarden show <target>` prints this command with the numbers filled in.

How the region is chosen at enrollment (and again when a new baseline is
accepted):

- **disk-head**: sector 0 must carry the `0x55AA` signature. For GPT, the
  primary header and the entry array are located and their CRC32 values
  checked; for MBR, the four primary entries are read. The region ends
  where the first partition starts. It is refused if there are no
  partitions or if it would exceed 1 GiB.
- **backup-gpt**: the primary GPT must say that its backup is in the last
  sector of the device. The region is the backup entry array plus the
  backup header.
- **raw**: the whole device.
- **luks-header**: for LUKS1 the payload offset field bounds the region;
  for LUKS2 the smallest segment offset in the JSON metadata does. A
  header whose payload offset cannot bound the region (detached header) is
  refused. The limit is 1 GiB.

The plan is stored with the baseline. **Verification does not re-derive
the region from the disk**; it re-reads exactly the stored offset and
length. An attacker therefore cannot shrink the measured region by editing
a partition table. If the device size changed, the target is a mismatch
(or, when the stored region no longer fits or the target is the backup
GPT, a "size changed" mismatch without segment detail).

Reading fewer bytes than planned is an error.

### 2.3 UEFI variables (`efivars.rs`)

The variables are read from efivarfs and recorded as a manifest whose
"paths" are the variable names. Tracked: `BootOrder`, `BootNext`,
`Boot####`, `DriverOrder`, `Driver####`, `SysPrepOrder`, `SysPrep####`,
`SecureBoot`, `SetupMode`, `AuditMode`, `DeployedMode`, `PK`, `KEK`, `db`,
`dbx`, `dbt`, `dbr`, and shim's `MokListRT` and `MokListXRT`. `BootCurrent`
is excluded because it always describes the live USB. The `####` of
numbered variables is accepted in upper- and lower-case hex: the
specification prints upper case, but firmware parsers accept both. The digest covers
the 4-byte attribute word followed by the variable data, as efivarfs
presents it.

This shows what the running firmware reports. It is not a measurement of
the firmware.

## 3. Finding devices again (`device.rs`)

Kernel device names (`/dev/sda1`) are not stable and are never used as
identity. At enrollment a *locator* is stored:

- for partitions: the partition UUID (GPT PARTUUID or the MBR
  signature-based one) and the filesystem or LUKS UUID, plus the WWN,
  serial number and model of the disk the partition is on;
- for whole-disk targets: the disk's WWN and serial number, and the
  partition table UUID.

Resolution rules:

- A partition is searched by PARTUUID (by filesystem UUID if it has no
  PARTUUID). Exactly one device in the whole system must match. Zero is
  "not found", more than one is "ambiguous"; both are errors.
- If the disk had a WWN or serial number at enrollment, the match must sit
  on a disk with the same one. Otherwise it is an error ("found, but on a
  different disk"). This is what prevents a cloned copy on another disk
  from standing in for the original.
- A whole disk is searched by WWN/serial; only if it had neither, by
  partition table UUID.
- If a filesystem (or LUKS) UUID was recorded, no other device may carry
  it, even when the PARTUUID is unique. The same holds for the UUID the
  device carries now, which differs from the recorded one after a
  reformat that was accepted. Boot loaders and initramfs scripts
  find filesystems by UUID (`search --fs-uuid`, `root=UUID=`), so a second
  copy could be loaded instead of the measured one. It is "ambiguous", an
  error.
- For file targets the filesystem type and UUID are part of the baseline,
  so a different filesystem behind the same PARTUUID is a mismatch.

Enrollment applies the same rules: the locator it is about to store is
resolved against the current device list, and a device it does not lead
back to (for example a partition whose filesystem UUID also appears on
another device) is refused, instead of being enrolled as a target that
could only ever end in an error.

When a disk reports neither WWN nor serial number, enrollment prints a
note that the target is recognised only by identifiers stored on the disk
itself.

Devices are listed with `lsblk --json --bytes`. Because `lsblk` takes
filesystem information from the udev database, which may be missing on a
minimal live system and is not authoritative, every device is also probed
directly with `blkid -p -o export`, and the direct result replaces the
content fields. If `blkid` reports conflicting signatures on a device,
file mode is refused for it. If the direct probe cannot be done (`blkid`
is missing, cannot read the device, or exits with an unexpected status),
lsblk's values are kept for finding the device, but file mode is refused
for it too: its filesystem type and UUID are unconfirmed.

Between listing and opening, a device name could be reassigned. Before
reading, the device number of the opened node is compared with the one
that was listed.

## 4. Mounting (`mount.rs`)

File mode has to mount a filesystem the attacker may have written. The
procedure:

1. Refuse if the filesystem is currently mounted read-write anywhere
   visible. (If it is mounted read-only elsewhere, continue with a note.)
   Refuse, too, if the device also carries a partition table: if the
   direct probe reported one for a partition, or if its first sector
   reads as an MBR a boot loader would accept (signature, valid boot
   flags, an entry in use). Linux ignores a partition table inside a
   partition; GRUB looks for them and could find a filesystem there that
   file mode never sees.
2. Start a short-lived thread for the measurement and move it into a
   private mount namespace (`unshare(CLONE_NEWNS)`, then make `/`
   recursively private), so the mount is invisible to other processes and
   disappears with the thread. The thread that started it stays in the
   system's namespace, so the mount table read for later checks
   (`/proc/self/mountinfo`, which describes the main thread) is never a
   private snapshot.
3. Create a directory with a random 128-bit name under `/run`, mode 0700,
   with `mkdir` (which fails if the name exists, so nothing can be
   pre-placed), check owner and mode, and create the mount point inside.
4. Set the block device read-only at the block layer
   (`blockdev --setro`) unless it already is. This matters because some
   filesystem drivers write during a read-only mount (ext4 orphan
   cleanup, for example) unless the device itself refuses writes. If
   `blockdev` is not available, a note is attached to the result and the
   mount options alone are relied on.
5. Call `mount(2)` directly (no `mount` helper, no `/etc/fstab`) with
   `MS_RDONLY | MS_NODEV | MS_NOSUID | MS_NOEXEC | MS_NOATIME` and:

   | Filesystem   | Data string |
   |--------------|-------------|
   | ext3, ext4   | `noload` |
   | xfs          | `norecovery` |
   | btrfs        | `rescue=nologreplay,subvolid=5`, then `nologreplay,subvolid=5` for old kernels |
   | ext2, vfat, exfat | none (no journal) |

   Other filesystem types are refused in file mode. The type is the one
   detected on the device and is passed explicitly, so the kernel does
   not try others. There is no retry with weaker options.

   btrfs is always mounted at its top-level tree (`subvolid=5`), never at
   the default subvolume: the default is a pointer on the disk, and an
   attacker who points it at a clean snapshot would otherwise have the
   snapshot measured while GRUB, which reads the top level, loads the
   modified files. Every subvolume is reachable from the top level and is
   walked.
6. Verify before reading anything: the thread's mount table
   (`/proc/thread-self/mountinfo`) must contain exactly one mount at the
   mount point, with the expected type and source, mounted `ro` with
   `nodev`, `nosuid` and `noexec`, with a read-only superblock; the mount
   point's device number must differ from its parent's and (except on
   btrfs) equal the block device's number.
7. Walk the tree (section 2.1).
8. Unmount (with retries, and a lazy detach as last resort), remove the
   directories, and restore the block device's read-write flag if step 4
   changed it. This runs on every path, including errors and
   interruption, through a guard object. `blockdev` runs in a process
   group of its own, so a Ctrl-C typed during cleanup does not reach it.
   If cleanup is incomplete, a note is attached to the result.

If the process is killed outright (`SIGKILL`, power loss) between steps 4
and 8, the kernel removes the mount with the namespace, but the device
stays read-only at the block layer until `blockdev --setrw` or a reboot,
and an empty directory remains under `/run`.

## 5. Verification (`verify.rs`, `measure.rs`)

For each selected target:

1. List devices and mounts. Resolve the locator (section 3). Failure is
   an `ERROR` for this target.
2. If any filesystem on the same physical disk is mounted, record an
   "environment not trustworthy" reason for the target: the system may be
   running from the disk it is checking.
3. Measure the same way the baseline was measured (sections 2 and 4).
   Failure is an `ERROR`.
4. Compare. Equal is `MATCH`; anything else is `MISMATCH` with the
   differences.

A raw target that differs while a files target on the same partition
matches is still a `MISMATCH`. The report says that the files match
(`TargetReport::files_match`): what changed is filesystem metadata, free
space or data only a boot loader reads. The matching files rule out an
added, removed or replaced file as Linux sees it, but not a crafted
filesystem (threat model, "Gaps in what is measured", item 1), so the
verdict and exit code stay those of a mismatch.

Overall result:

| Condition | Result | Exit code |
|-----------|--------|-----------|
| at least one mismatch | `MISMATCH` | 1 |
| no mismatch, at least one error, or no targets | `NOT VERIFIED` | 3 |
| the selected targets match, but not every enrolled target was selected | `PARTIAL MATCH` | 3 |
| all match, but an untrusted-environment reason exists, or an unwatched disk is attached | `MATCH, BUT NOT TRUSTWORTHY` | 3 (0 with `--allow-untrusted-env`) |
| all match | `MATCH` | 0 |

Two of these rules are strict on purpose, and were kept after looking at
them from the user's side:

- **Naming targets never gives exit code 0.** `verify boot` checks one
  target; the machine is not verified until every target was checked. If
  a partial run could exit 0, a script or a hurried user could take it
  for the boot decision. Checking one target on its own is what `diff` is
  for (exit 0 when it equals its baseline). The message names the
  number of targets not checked and says to run `verify` without names.
- **A disk that no target is on makes a match untrustworthy.** The
  firmware boots whatever its boot order names, and a second disk (an
  added internal drive, a USB stick left in a port) can carry its own boot
  loader that shows a convincing passphrase prompt. When every enrolled
  target matched, every whole disk that is not the disk of an enrolled
  target is listed (`verify::unwatched_disks`), except disks with a
  mounted filesystem (the live USB, the medium holding the store), empty
  devices, and loop, optical, RAM, zram and eMMC boot devices. Such a disk
  is either disconnected or enrolled.
  This rule belongs to `verify`, which decides about the whole machine.
  `diff` and `accept` judge the targets they are given, so a disk with no
  target on it does not change their result.
- **A mounted filesystem anywhere on the disk under test makes a match
  untrustworthy.** On the intended setup (booted from the live USB)
  nothing on the internal disk is mounted, so the rule costs nothing.
  When something is mounted, either the program runs from that disk
  (then a compromised system can falsify every read) or the live system
  mounted it, and BootWarden cannot tell which. The message lists the
  mount points and says to unmount them or boot the live USB.
  `--allow-untrusted-env` exists for trying things out from the installed
  system; it changes the exit code only, never the message.

After the run the store is updated with the verification counter, the
time and the per-target results (not with any baseline). The overall
result is stored as `MATCH`, `MISMATCH` or `NOT VERIFIED`; a partial
match and an untrustworthy match are both stored as `NOT VERIFIED`,
because neither verified the machine. The event log entry carries the
title that was shown, for example `#12 PARTIAL MATCH (counts as NOT
VERIFIED): 1 match, 0 mismatch, 0 error, 4 not checked`. If that write
fails, `verify` exits with 3 even on a match, because an unrecorded run
weakens rollback detection; `--no-record` turns recording off for
read-only media. If standard output cannot be written, exit code 0 is
replaced by 3.

Interrupting a run (Ctrl-C, SIGTERM, SIGHUP) stops the measurement at the
next check, cleans up mounts, reports the unfinished targets as errors and
exits with 130.

`accept` and `enroll` measure first and store exactly the measurement that
was shown to the user for confirmation; there is no second measurement
between review and storing. `accept` with several targets (or
`--changed`) measures all of them first; if any cannot be measured,
nothing is stored. One confirmation covers the targets listed.

Every result is shown with one sentence on what it means and a short
list of what to do (`Report::headline_for`, worded for the interface in
use). For a mismatch it also says what legitimately changes each kind of
target that differs (`TargetKind::legitimate_changes`), so that the user
can tell, for example, that a kernel update never changes the MBR boot
code.

## 6. The store (`store.rs`, `model.rs`, `codec.rs`)

### 6.1 File format, version 1

One file. All integers little-endian.

```
offset size  field
     0    8  magic "BOOTWRDN"
     8    2  format version (1)
    10    1  KDF id (1 = Argon2id, version 1.3)
    11    1  AEAD id (1 = XChaCha20-Poly1305)
    12    4  Argon2 memory cost in KiB
    16    4  Argon2 passes
    20    4  Argon2 lanes
    24   32  salt
    56   24  nonce
    80    8  ciphertext length, including the 16-byte tag
    88    n  ciphertext || tag
```

- Key: `Argon2id(password, salt)` with the parameters from the header,
  32 bytes output.
- Encryption: XChaCha20-Poly1305 with the 88 header bytes as associated
  data. Changing any header byte, including the KDF parameters, makes
  authentication fail.
- A new random 24-byte nonce is drawn from the operating system for every
  write. The salt is drawn when the store is created and again when the
  password is changed.
- Defaults: 256 MiB, 3 passes, 1 lane. `init` accepts other values down
  to 19 MiB and 2 passes. When reading, parameters above 1 GiB, 64 passes
  or 16 lanes are rejected before any memory is allocated, so a modified
  header cannot be used to exhaust memory. A header with weakened
  parameters cannot be forged: the parameters are authenticated, and
  without the password no valid ciphertext exists for them.
- A file with a different magic, a different version, unknown algorithm
  ids, a length that does not match, or trailing bytes is rejected with a
  message that says which. Files larger than 512 MiB are rejected.

A wrong password and a modified file both end in a failed tag check and
are reported with the same message.

The key and passwords are kept in buffers that are zeroed when dropped.
So is the Argon2 working memory (from which the key follows directly) and
its initial hash. The decrypted payload is zeroed after decoding. This is best effort: the
decoded data structures, the terminal, and memory that was swapped out
are not covered.

### 6.2 Payload

The plaintext is a canonical binary encoding (`codec.rs`): fixed-width
little-endian integers, `u32` length-prefixed byte strings, `u64` counts
that are checked against the remaining input before anything is
allocated. Decoding is strict: unknown tags, invalid values, unsorted
manifests and trailing bytes are errors.

```
u16  payload schema (1)
u64  created at (Unix seconds)
u64  generation (number of saves)
u64  verification counter
opt  last verification time
u8   last overall result
opt  last baseline change time
u32  next target id
list targets
list events
```

A target holds its id, name, kind, locator, a description of the device
at enrollment, the baseline measurement (section 2), when the baseline
was accepted, the baseline revision, and the last verification time,
result, last match time and count.

Events are the history: store created, target enrolled, baseline accepted
(with old and new digest), target removed, password changed, verification
run (with counter and result). The most recent 500 are kept.

### 6.3 Writing

1. Write the new content to a temporary file with a random name in the
   same directory (`O_EXCL`, mode 0600) and `fsync` it.
2. If a store exists, copy it to `<store>.bak` through its own temporary
   file, `fsync`, rename.
3. Rename the temporary file over the store and `fsync` the directory.

A failure at any step removes the temporary files and leaves the existing
store untouched. One backup is kept. BootWarden never reads the backup on
its own.

An exclusive advisory lock on `<store>.lock` is held while a store is
open, so two BootWarden processes cannot overwrite each other's changes.
The lock file is opened without following symbolic links and without
blocking; anything other than a regular file there is refused as a sign
that someone changed the files next to the store.

### 6.4 Missing, unreadable, legacy

- No file at the store path: `verify` and every other command except
  `init` fail with exit code 4 and say that a missing store is suspicious
  if one existed before. `init` creates a store after the new password
  passed the strength floor (10 characters, 5 distinct; when typed, it
  must be typed twice), and prints that the store is NEW. `init` refuses
  to overwrite.
- A file that cannot be opened is never deleted, renamed, reset or
  replaced.
- The files of the old `efisigner` versions (`uuid.aes`, `hashes.db`) are
  detected in the current directory and next to the store and reported.
  They are not read.

### 6.5 Rollback

The store is authenticated, but an older copy of it is authentic too.
The store keeps a generation counter, a verification counter and
timestamps, and BootWarden prints them every time the store is unlocked.
A user who remembers roughly where the counter stood can notice a
replaced store. `verify --min-verify-count N` lets a script enforce a
floor that is kept somewhere else. There is no stronger mechanism;
anything stronger needs a trusted monotonic counter outside the stick.

## 7. Interfaces

### 7.1 Command line (`cli.rs`)

Exit codes are listed in the README. Output written by commands goes to
standard output, diagnostics to standard error. All text derived from the
disk under test is escaped.

The password is read from the terminal without echo, or from the first
line of a file or of an inherited file descriptor. Password and
confirmation prompts switch the terminal's line discipline off and read
key by key, so Ctrl-C cancels at once (exit code 130) instead of being
swallowed by a blocked read.

What is recommended for enrollment (`ops::candidates`): on each whole
disk, the disk head and backup GPT, a BIOS boot partition (raw), an EFI
system partition or extended boot loader partition (files), a small
filesystem that is probably `/boot` (files) and each LUKS header.
Nothing is recommended on a disk that is removable or USB-attached (the
live USB), or that has any mounted filesystem (the system runs from it,
or it was mounted by mistake and a baseline taken now could not be
trusted). Such devices are still listed and can be enrolled by name.
`enroll --recommended DISK` on such a disk explains why it refuses.

The *strict* set adds a raw target (named after the files target, with
`-raw` appended) for each recommended boot filesystem
(`Candidate::strict`; `enroll --recommended --strict DISK`, `s` in the
interactive interface). It is not part of the default set because it is
quiet only when the installed system mounts those filesystems read-only;
on a read-write mounted ext4 `/boot` it would report a mismatch on every
boot. `devices` marks it with `+`.

Enrolling the recommended set again skips what is already enrolled
(`ops::enrolled_as`: a target of the same kind on the same device), so
`--strict` can be added to an existing store without duplicates.

### 7.2 Interactive interface (`tui/`)

`tui/app.rs` is a state machine with no terminal or thread dependencies:
key events and worker messages go in, jobs come out. `tui/mod.rs` owns the
terminal and runs jobs (unlocking, measuring, saving) on a worker thread.
`tui/ui.rs` draws.

- The terminal is restored on normal exit, on errors, on panics (panic
  hook) and on signals.
- Accepting a baseline and removing a target require typing a word
  (`ACCEPT`, `REMOVE`) after the differences were shown. The
  confirmation screen is full size: the differences scroll, the prompt
  stays visible.
- Below 60x20 the dashboard shows only the verdict, what to do and one
  line per target; below 30x8 only the verdict word.
- `NO_COLOR` drops all colours (highlights become reverse video). Meaning
  is never carried by colour alone.
- When the interface closes, the last verdict is printed on the terminal,
  or `NOT VERIFIED` if nothing was verified or a baseline changed after the
  last verification (`App::closing_lines`).
- After a verification the first target that is not `MATCH` is selected,
  and the compact dashboard lists such targets first, so a problem is on
  screen even at 80x24.
- Creating a store requires typing the new password twice, even when a
  password file was given.
- A terminal that hangs up ends the session. The event reader of the
  terminal library spins forever on a hung-up terminal, so it is only
  called after `poll(2)` has shown real input; a watchdog thread ends the
  process if the main loop still gets stuck in that state.

## 8. Testing seams

The real system is reached through one trait, `System` (`system.rs`):
list devices, read mounts, open a device, mount read-only, locate
efivarfs. `LinuxSystem` is the real implementation.

`FakeSystem` lets regular files stand in for block devices and
directories for mounted filesystems. It, and the environment variables
that select it (`BOOTWARDEN_TEST_LSBLK` and others), are compiled only
under `cfg(test)` or the cargo feature `test-seams`. The feature is
enabled for `cargo test` through a self dev-dependency and is not part of
default or release builds; a binary that has it prints a warning on every
run and refuses to run at all unless `BOOTWARDEN_TEST_LSBLK` is set, so it
never touches real devices. (`cargo test --release` writes such a binary
to `target/release/bootwarden`.) The release binary does not contain the
variable names.

## 9. Dependencies

| Crate | Used for |
|-------|----------|
| `argon2` | key derivation |
| `chacha20poly1305` | authenticated encryption |
| `sha2` | SHA-256 |
| `zeroize` | wiping secrets |
| `getrandom` | salt, nonce, random names |
| `nix` | `mount`, `unshare`, `flock`, terminal settings, `poll` |
| `serde_json` | `lsblk` output, LUKS2 metadata |
| `clap` | command line |
| `signal-hook` | signal flags |
| `ratatui` (optional, feature `tui`) | interactive interface |

`Cargo.lock` is committed; build with `--locked`.

## 10. Known weak points

- ext4, btrfs and xfs mounting were exercised against a real kernel on
  container loop devices; vfat mounting and real efivarfs in a QEMU VM
  (kernel 6.8, OVMF firmware) with an emulated NVMe/SATA/virtio disk; LUKS1
  and LUKS2 headers written by cryptsetup 2.7, and a LUKS2 header on the VM
  disk. exfat and ext2/3 mounting, and real physical disks and firmware,
  were not.
- Identification relies on identifiers the disk reports about itself.
  A disk whose firmware lies is outside what software can check.
- `blockdev --setro` is a separate step from `mount`; a kernel that
  ignores the flag for some filesystem would not be noticed.
- The parsers for GPT, MBR, LUKS and `lsblk`/`blkid` output have unit
  tests but were not fuzzed.
- Rollback detection depends on the user (section 6.5).
- File mode measures what the live system's kernel shows. Boot loaders
  and firmware parse the same filesystem with their own code; where they
  disagree, a `MATCH` says nothing about what they load. This was
  reproduced for ext4 directories (an index-unreferenced directory block
  that GRUB-style linear lookups read and Linux does not) and confirmed
  against GRUB's own driver via `grub-fstest`
  ([tests/vm/differential](../tests/vm/differential)). Detecting it inside
  file mode soundly would require a second, independent filesystem parser
  per type, run on hostile input — a redesign, not implemented; the threat
  model's "Gaps in what is measured" item 1 records why. Raw targets are
  the remedy (the strict set, section 7.1); across clean read-only mount
  cycles ext4 and vfat stayed byte-identical in the VM, so the remedy is
  stable when the installed system mounts the filesystem read-only.
