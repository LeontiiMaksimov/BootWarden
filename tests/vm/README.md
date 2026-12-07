# VM test harness

An optional, manual harness that boots BootWarden in a QEMU virtual machine
with UEFI firmware and exercises the paths that the unit and CLI tests
cannot: a real vfat EFI system partition, real UEFI variables (efivarfs),
real disks as the kernel presents them (NVMe/SATA/virtio naming, WWN and
serial numbers, the removable flag), and the first-boot flow a new user
follows. It is **not** run by `cargo test`; it builds nothing into the
crate and downloads nothing. The scripts only orchestrate tools you install
yourself and disk images they build locally.

Everything here is shell and a little Python. No binaries, no images and no
downloaded artifacts are committed.

## What it needs

On a Linux host (tested on Ubuntu 24.04 in a container, as root, with 4
CPUs and 15 GB RAM; KVM is used if `/dev/kvm` exists, otherwise TCG, which
works but is slow):

- `qemu-system-x86` and `ovmf` (UEFI firmware for the guest)
- `busybox-static` (the guest's minimal userland)
- `util-linux` providing `lsblk`, `blkid`, `blockdev` (copied into the guest
  with their shared libraries)
- `dosfstools` and `mtools` (build and populate the vfat images without
  mounting them, so a host with no vfat driver still works)
- `gdisk`/`fdisk`, `e2fsprogs`, `cryptsetup-bin`
- optionally `efibootmgr` and `e2fsprogs`' `chattr` (scenarios that change
  UEFI variables), and the `udev` package unpacked into a directory (to run
  udevd in the guest)
- a distribution kernel: unpack `linux-image-unsigned-*`,
  `linux-modules-*` and `linux-modules-extra-*` `.deb` files into one
  directory (call it the *kernel tree*; it then has `boot/` and
  `lib/modules/`), without installing them
- the static BootWarden binary:
  `cargo build --release --locked --target x86_64-unknown-linux-musl`

## Running

```sh
WORK=/tmp/bwvm                      # scratch directory
KT=/path/to/kernel-tree
BW=target/x86_64-unknown-linux-musl/release/bootwarden
UDEV=/path/to/unpacked/udev        # optional

mkdir -p "$WORK"
cp "$KT"/boot/vmlinuz-* "$WORK/vmlinuz"
tests/vm/build-initramfs.sh "$KT" "$BW" "$WORK/initramfs.gz" "$UDEV"
tests/vm/run-scenarios.sh "$WORK"
```

`run-scenarios.sh` builds the virtual disks, boots the VM once per scenario,
and prints a `PASS`/`PASS` line per checked expectation. Per-boot serial
logs are left in `$WORK/logs` for inspection. Give scenario names to run
only a prefix of the list (`run-scenarios.sh "$WORK" first reboot`).

## The pieces

| File | What it does |
|------|--------------|
| `build-initramfs.sh` | Assembles the guest initramfs: BusyBox, util-linux tools with their libraries, the kernel modules for the emulated hardware, the static `bootwarden`, and `guest-init.sh` as `/init`. Optionally udevd. |
| `guest-init.sh` | The guest's `/init`: mounts the pseudo-filesystems and efivarfs, loads modules, reads the scenario from QEMU `fw_cfg`, runs it, prints results between `BWVM-*` markers, powers off. |
| `make-disks.sh` | Builds the virtual disks with real tools, no host mounts: an "internal" disk (GPT: vfat ESP, ext4 `/boot`, LUKS2 root), a "live USB" (FAT live partition + ext4 data partition labelled `BWSTORE` for the store), a second internal disk, and a second USB stick. |
| `run-vm.sh` | Boots one scenario under OVMF. Options select how the internal disk is attached (`INTERNAL=nvme\|sata\|virtio\|none`), whether extra disks are present, guest memory, and whether the firmware boots the live USB through GRUB (`BOOT=usb`) or QEMU loads the kernel directly (`BOOT=direct`, the default and faster). |
| `run-scenarios.sh` | The scenario list and the expected results. |
| `differential/` | The real-GRUB filesystem differential experiment (see its header). Separate from the VM; needs root and a loop device. |

## Notes

- Under TCG (no KVM) the whole suite takes roughly 10–15 minutes.
- The firmware variable store (`$WORK/vars.fd`) is created from the OVMF
  template on first use and kept between boots, like a machine's NVRAM.
- `BOOT=usb` boots the way a user does (firmware → GRUB on the stick →
  kernel), which is realistic but slow and sensitive to the firmware's boot
  order; the scenarios drive UEFI-variable changes with `efibootmgr` under
  the default direct boot instead, which is deterministic.
