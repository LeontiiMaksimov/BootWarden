# Threat model

This document says what BootWarden is for, what it assumes, what it
detects and, most importantly, what it does not detect. A `MATCH` is only
worth as much as the assumptions below.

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
  `raw` target covers). Code hidden there is inert unless something that
  *is* measured was changed to load it, or unless your existing boot code
  already reads from such a place.
- **File metadata.** In file mode, permissions, ownership, timestamps and
  extended attributes are not recorded. They do not influence what the
  firmware and boot loader execute.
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
- **Parsing attacker-controlled data.** BootWarden itself parses
  partition tables, LUKS headers and the output of `lsblk` and `blkid`
  for the disk under test. The code is written in safe Rust with bounds
  checks and overflow checks, and limits every size it reads, but it has
  not been audited or fuzzed.
- **Helper programs.** `lsblk`, `blkid` and `blockdev` are run from the
  live system's `PATH`. They are part of the trusted live system.

### Detection is not prevention

BootWarden tells you after the fact. It does not stop anyone from
modifying the disk, and it does not tell you who did it or how to clean
up. A mismatch that you wrongly explain away ("must have been the
update") defeats it.

## What a MATCH means, precisely

> Assuming the firmware, the hardware and the live USB are honest, the
> enrolled regions and files of the internal disk are bit-for-bit what
> they were when you last accepted their baselines.

It does not mean the machine is safe.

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

The behaviour described here was verified by automated tests and by manual
runs against a loop device in a container. It was not verified against a
real attacker, real firmware, or real hardware. See the limitations in the
README.
