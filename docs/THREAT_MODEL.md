# Threat model

This document says what BootWarden is for, what it assumes, what it
detects and, most importantly, what it does not detect. A `MATCH` is only
worth as much as the assumptions below. The attacks that the recommended
targets do not catch are listed in
[Gaps in what is measured](#gaps-in-what-is-measured); read that section
first.

## The situation

- A computer with an encrypted internal disk. The disk also holds
  unencrypted boot material: partition table, boot code, EFI system
  partition, `/boot` (kernel, initramfs, boot loader configuration), LUKS
  headers.
- The owner leaves the computer unattended sometimes (hotel room, office,
  border control, repair shop).
- The owner carries a USB stick with a live system, the BootWarden binary
  and the BootWarden store, and keeps that stick under their control.

## The attacker

The attacker BootWarden is built for:

- has physical access to the powered-off (or locked) computer for a
  limited time, once or repeatedly;
- can boot it from their own media or remove the disk and write to it;
- wants the disk passphrase or code execution in the owner's session, and
  gets it by modifying what runs before or while the passphrase is typed;
- does **not** have the USB stick and does **not** know the store
  password.

## What BootWarden detects

Provided the assumptions in the next section hold, BootWarden reports any
change, since the baseline was accepted, to:

- files, directories and symbolic links of enrolled filesystems (content,
  size, type, name, link target; added and removed entries);
- the MBR boot code, the MBR partition table, the primary GPT and the gap
  between sector 0 and the first partition;
- the backup GPT;
- every byte of partitions enrolled in raw mode (for example the BIOS boot
  partition);
- LUKS headers and keyslot areas;
- optionally, selected UEFI variables as the running firmware presents
  them.

It also notices:

- a target that is missing, unreadable or ambiguous (reported as an error,
  never as a match);
- a store that was modified without the password (refused);
- an enrolled partition that now sits on a different disk, or two devices
  that claim the same identity (reported as an error);
- a disk that no enrolled target is on (a second internal disk, a USB
  stick left in a port): the firmware could boot it instead, so a match
  is then `MATCH, BUT NOT TRUSTWORTHY`. A disk the live system cannot see
  at all (no driver, hidden behind a controller) is not noticed.

## Gaps in what is measured

Read this before you rely on a `MATCH`. With the recommended targets, a
`MATCH` does **not** rule out the following. They were found in an
adversarial review of version 0.2; the first one was reproduced.

1. **A boot loader can read a filesystem differently from Linux (file
   mode).** File mode records the files as the live system's kernel shows
   them. GRUB and the UEFI firmware read `/boot` and the EFI system
   partition with their own drivers, and the filesystem metadata that
   decides which bytes a file name refers to is not measured. A crafted
   filesystem can show the two readers different files.

   Reproduced on ext4, and confirmed against GRUB's own ext2/4 driver:
   GRUB finds a file by scanning a directory's blocks in order, Linux by
   following the directory's hash (htree) index. The attacker moved one
   directory block, pointed the index at the moved copy, and put a block in
   the old place that the index no longer references, holding a second
   `grub.cfg` that names a hidden inode. On the crafted filesystem the Linux
   kernel (read-only mount, as BootWarden file mode) and `debugfs` disagree:
   the kernel follows the index and reads the clean `grub.cfg`, while
   `grub-fstest` — the same filesystem code GRUB boots with — reads the
   attacker's `grub.cfg`. So BootWarden reports `MATCH` on a `/boot` from
   which GRUB would load a different configuration. The experiment is in
   [tests/vm/differential](../tests/vm/differential). `e2fsck -fn` detects
   this particular filesystem ("directory block not referenced", "bad max
   hash"), but a read-only fsck is not a sound general defence (see below).

   The same kind of reader disagreement may exist on other filesystems. On
   vfat it was looked for and not found in the drivers available here: a
   name lookup returns the first matching directory entry in both the Linux
   vfat driver and `grub-fstest`, and both read the active FAT, so neither a
   duplicate directory entry nor a divergent second FAT copy split the two
   readers the way the ext4 htree does. That is not a guarantee. Still
   unexplored: the second FAT copy, the reserved sectors and boot sector of
   the ESP (if a firmware's FAT driver uses them), exFAT, and filesystem
   journals that a boot loader replays but the measurement does not. Two
   such gaps are closed: a btrfs default subvolume pointing at a clean
   snapshot (btrfs is measured from its top level), and a partition table
   planted in the unused boot sector of a measured filesystem, which GRUB
   can follow to a copy of `/boot` that Linux never shows (file mode
   refuses such a filesystem as an error).

   **What closes it:** raw targets on the boot filesystems, which measure
   every byte, so that nothing is left for two readers to disagree about:
   `bootwarden enroll --recommended --strict DISK` (or, in the interactive
   interface, `s` on the enrollment screen). The price is that any write
   to the filesystem is a mismatch, and every read-write mount writes to
   ext4. Measured in the QEMU VM across clean mount/unmount cycles with no
   file changes: mounted **read-only**, both an ext4 `/boot` and a vfat ESP
   stayed byte-identical (and BootWarden's own read-only file-mode mount
   left them identical too); mounted **read-write**, the ext4 `/boot`
   changed on every mount (mount count and time, journal) and the vfat ESP
   did not. So the strict configuration needs the installed system to
   mount `/boot` and the ESP read-only (`ro` in `/etc/fstab`, remounted
   read-write only for updates; README, "Harden the installed system").
   When a raw target differs while the files of the same filesystem match,
   `verify` says exactly that and still reports `MISMATCH` (exit 1): the
   matching files rule out a replaced, added or removed file as Linux sees
   it, not the attack described above. Check over a few boots that the raw
   targets stay `MATCH` before you rely on them.

   **Why BootWarden does not detect the crafted filesystem itself.** A sound
   check that file mode and a boot loader see the same files would have to
   compare the kernel's view against an independent reader. BootWarden's
   file view comes from the kernel (it mounts and walks the tree); to catch
   a reader disagreement it would need a *second*, independent reader of the
   same on-disk structures — in effect its own filesystem parser for ext4,
   vfat, xfs and btrfs, run on hostile input. That is a redesign with a
   large new attack surface (the very surface raw mode avoids), not a small
   self-contained check, so it is not implemented. Two narrower ideas were
   considered and rejected: refusing a filesystem unless a read-only `fsck`
   passes catches the reproduced ext4 case but is not sound (a filesystem
   can be fsck-clean yet still read differently to two drivers, for example
   through journals a boot loader replays or FAT structures a firmware reads
   differently), needs a checker for each filesystem type, is often absent
   on a minimal live system, and parses hostile input with the same risk as
   mounting; and cross-checking the kernel's directory listing against a
   linear scan requires the independent parser above. Raw mode remains the
   sound remedy. The one crafted-filesystem class BootWarden *does* detect
   cheaply and soundly is a partition table hidden in a measured
   filesystem's boot sector, which it refuses (see section 4 of the design).

2. **UEFI boot entries, unless you enroll `efivars`.** The firmware decides
   what to boot from variables stored on the mainboard (`BootOrder`,
   `Boot####`, `Driver####`), not on the disk. The recommended targets do
   not include them. An attacker can add an entry that boots from the
   network (PXE or HTTP boot) and shows a fake passphrase prompt, with
   nothing changed on the disk. The `efivars` target detects this, at the
   cost of noise (see the README). A firmware setup password and network
   boot switched off in the firmware make it harder. `PlatformRecovery####`
   and `OsRecovery####` entries are not tracked even by `efivars`.

3. **Disks the live system cannot see.** A match is not trustworthy while
   a disk that no enrolled target is on is attached, but only disks the
   live system lists are known. A device it has no driver for, or one
   hidden behind a storage controller mode, is not noticed.

4. **Logical partitions and partition boot sectors.** On MBR disks, the
   records that describe logical partitions lie inside the extended
   partition, outside the disk head; added, moved or resized logical
   partitions are not noticed by the disk head target. The boot sector of
   a filesystem measured in file mode is not measured; this matters if
   your machine chainloads it (BIOS).

5. **Free and unallocated space.** Space between partitions, after the
   last partition, and inside a filesystem in file mode (free blocks,
   deleted data, journal) is not measured. Code placed there is inert
   unless something that runs reads it, but item 1 shows that unmeasured
   metadata can make a boot loader read it.

6. **Unencrypted partitions that no target covers.** A data or swap
   partition that is not encrypted and not enrolled can be rewritten
   freely. A second filesystem with the UUID of `/boot` or the ESP is
   reported as ambiguous, but one with the same label, or one that merely
   contains the file a boot loader looks for, is not. If your boot loader
   or initramfs finds filesystems by label (`search --label`, `LABEL=`) or
   by file (`search --file`), such a partition can stand in for the real
   one. Use UUIDs in the boot configuration, or encrypt or enroll those
   partitions.

## Assumptions

BootWarden's answer can be trusted only if all of these are true.

1. **The live USB is trustworthy.** The firmware really booted the stick,
   and the stick's kernel, userland and BootWarden binary are what you put
   there.
2. **The firmware and hardware are trustworthy enough to boot the stick
   honestly** and to return the real disk contents when asked.
3. **The baseline was clean.** BootWarden compares against the state you
   enrolled or accepted. It has no idea what a "good" kernel looks like.
4. **The attacker does not know the store password** and did not get the
   unlocked store.
5. **You read the result** and act on it, including the freshness
   counters.

## What BootWarden does NOT protect against

### Firmware and hardware

- **Firmware implants**: modified UEFI/BIOS in SPI flash, Intel ME or AMD
  PSP tampering, modified embedded controller firmware. Compromised
  firmware can run before everything else, log keystrokes, patch the
  kernel in memory, and show BootWarden the original disk contents.
- **Option ROMs and device firmware**: network cards, storage
  controllers, Thunderbolt devices, and the disk's own firmware. A disk
  with malicious firmware can return clean data when read by the live
  system and different data when the machine boots.
- **Hardware keyloggers and implants**: a device between keyboard and
  mainboard, a replaced keyboard, a camera pointed at the keyboard, a
  DMA-capable device added inside the case.
- **A replaced machine**: a look-alike computer that forwards your
  passphrase.

BootWarden reads what the firmware and the disk return. It cannot see
below that.

### The live USB and BootWarden itself

- **Tampering with the live USB.** If the stick's kernel, userland or the
  BootWarden binary is modified, the output means nothing. BootWarden does
  not verify itself and cannot.
- **Booting something else.** If the firmware boots the internal disk or
  another device instead of your stick and shows you a convincing copy of
  the BootWarden screen, you are typing your store password into the
  attacker's program. Use the firmware's boot menu and know what your
  stick looks like when it boots.
- **Rollback of the store.** Someone with access to the stick but without
  the password cannot read or forge the store, but can replace it with an
  older copy of itself, or delete it. Old baselines are then valid again.
  BootWarden shows a verification counter and timestamps at unlock so you
  can notice; nothing forces you to.
- **An attacker who knows the store password** (or who obtained the
  password file you use for scripting) can accept a tampered state as the
  baseline. The history (`bootwarden log`) will show the acceptance, if
  they did not replace the whole store.

### Things outside "before boot"

- **Attacks on a running or suspended machine**: cold boot attacks, DMA,
  malicious USB devices, exploitation of the running system, a screen
  locker bypass. BootWarden only looks at a powered-off disk.
- **Compromise of the installed system.** Malware that runs with root in
  your installed system can change the boot material and wait for you to
  accept the change as "probably the last update". It can also just steal
  your data directly. BootWarden is not an intrusion detection system for
  a running OS.
- **Encrypted data.** BootWarden does not check the contents of encrypted
  volumes. Modifying ciphertext without the key gives the attacker little,
  and is out of scope.
- **Unallocated space.** Space between partitions and after the last
  partition is not measured (except what a `disk-head`, `backup-gpt` or
  `raw` target covers). See [Gaps in what is measured](#gaps-in-what-is-measured):
  in file mode, unmeasured filesystem metadata can make a boot loader read
  such places.
- **File metadata.** In file mode, permissions, ownership, timestamps and
  extended attributes are not recorded. They do not influence what the
  firmware and boot loader execute. Directory structure that decides which
  file a name refers to is not recorded either; see
  [Gaps in what is measured](#gaps-in-what-is-measured), item 1.
- **Unencrypted swap or hibernation images** are not handled.

### Risks BootWarden itself introduces

- **Mounting attacker-controlled filesystems.** File mode asks the live
  system's kernel to parse a filesystem the attacker may have crafted. A
  kernel filesystem bug could give the attacker code execution in the live
  system, which could then show a false `MATCH` or capture the store
  password. BootWarden mounts read-only, without journal replay, with
  `nodev,nosuid,noexec`, in a private mount namespace, and sets the block
  device read-only first, but it cannot remove this risk. Keep the live
  system's kernel current. Raw mode does not mount anything; it trades
  this risk for the noise described in the README.
- **Probing every device.** To learn filesystem types and UUIDs,
  BootWarden runs `blkid -p` on every block device, as root. libblkid
  then parses the beginning (and for some formats the end) of every
  device, including attacker-written ones. A bug there has the same
  consequences as a filesystem driver bug.
- **Parsing attacker-controlled data.** BootWarden itself parses
  partition tables, LUKS headers and the output of `lsblk` and `blkid`
  for the disk under test. The code is written in safe Rust with bounds
  checks and overflow checks, and limits every size it reads, but it has
  not been audited or fuzzed.
- **Helper programs.** `lsblk`, `blkid` and `blockdev` are run from the
  absolute directories of the live system's `PATH` (relative entries such
  as `.` are ignored). They are part of the trusted live system.

### Detection is not prevention

BootWarden tells you after the fact. It does not stop anyone from
modifying the disk, and it does not tell you who did it or how to clean
up. A mismatch that you wrongly explain away ("must have been the
update") defeats it.

## What a MATCH means, precisely

> Assuming the firmware, the hardware and the live USB are honest, the
> enrolled regions of the internal disk, and the files of its enrolled
> filesystems as the live system's kernel shows them, are bit-for-bit what
> they were when you last accepted their baselines, and no other disk the
> live system can see is attached.

It does not mean the machine is safe, and it does not mean that a boot
loader reading those filesystems sees the same files (see
[Gaps in what is measured](#gaps-in-what-is-measured)).

## Complementary measures

BootWarden covers one gap. These measures cover others, and are worth
combining with it:

- **UEFI Secure Boot with your own keys.** Remove the vendor keys you do
  not need, sign your own boot chain, and set a firmware password. This
  makes the firmware refuse modified boot loaders and kernels. It does not
  cover the initramfs unless you use a signed unified kernel image.
- **Measured boot with TPM-sealed secrets.** Heads firmware, or Anti Evil
  Maid on Qubes OS, seal a secret to the measured boot state, so the
  machine can prove to *you* that its firmware and boot chain are
  unchanged. This covers part of the firmware, which BootWarden cannot.
- **Tamper-evident seals.** Glitter nail polish or seals on case screws
  and ports, photographed and checked, raise the cost of opening the case
  to add a hardware implant or reflash the firmware.
- **Physical control.** Keep the machine with you, or powered off in a
  place where access is noticed. Keep the USB stick on your person, not
  in the laptop bag.
- **A firmware setup password and a fixed boot order** make it harder to
  boot foreign media quickly. They are easily bypassed by someone who
  opens the case.
- **Power off instead of suspending** when you leave the machine.

## Not tested

The behaviour described here was verified by automated tests, by manual
runs against loop devices in a container, and by booting the tool in a QEMU
virtual machine with UEFI firmware (OVMF): the whole first-boot flow, a
reboot, tampering with ESP files, MBR boot code, the partition table, the
LUKS header and UEFI boot entries, the extra-disk rules, low-memory key
derivation, raw-mode stability, and the real-GRUB filesystem differential
([tests/vm](../tests/vm)), and the interactive interface was driven on the
VM's serial console (`TERM=linux`, 80x24, 80x25 and smaller), including the
strict configuration. It was **not** verified against a real attacker,
real (non-OVMF) firmware, real physical hardware or a real Qubes OS
installation. See "What has been tested" in the README.
