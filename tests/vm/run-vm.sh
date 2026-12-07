#!/bin/sh
# Boot the test VM once with UEFI firmware (OVMF), run one scenario, and
# write the serial console output to stdout.
#
# Usage: run-vm.sh WORKDIR SCENARIO [OPTION=VALUE ...]
#   WORKDIR    holds vmlinuz, initramfs.gz, password, disks/ and the
#              firmware variable store vars.fd (created on first use and
#              kept, like a machine's NVRAM)
#   SCENARIO   shell script run by the guest's init (see guest-init.sh)
# Options (environment or arguments):
#   INTERNAL=nvme|sata|virtio|none   how the internal disk is attached (nvme)
#   SECOND=1     attach the second internal disk (SATA)
#   STICK=1      attach another USB stick
#   USB=0        leave the live USB out
#   MEM=MiB      guest memory (1024)
#   UDEV=1       start udevd in the guest (needs an initramfs built with udev)
#   TTY=1        serial console on this terminal instead of a log (for the TUI)
#   BOOT=usb     boot the way a user does: the firmware starts GRUB from the
#                live USB's FAT partition, GRUB loads kernel and initramfs
#                from there (they are copied onto it first). The USB has boot
#                priority (QEMU bootindex), which OVMF writes into BootOrder.
#   BOOT=direct  QEMU loads kernel and initramfs itself (faster; the firmware
#                then creates no boot entries for the disks). Default: usb
set -eu
W=$1 SCEN=$2
shift 2
for kv in "$@"; do export "$kv"; done
INTERNAL=${INTERNAL:-nvme} SECOND=${SECOND:-0} STICK=${STICK:-0} USB=${USB:-1}
MEM=${MEM:-1024} TTY=${TTY:-0} UDEV=${UDEV:-0} BOOT=${BOOT:-usb}
OVMF_CODE=${OVMF_CODE:-/usr/share/OVMF/OVMF_CODE_4M.fd}
OVMF_VARS=${OVMF_VARS:-/usr/share/OVMF/OVMF_VARS_4M.fd}
[ -e "$W/vars.fd" ] || cp "$OVMF_VARS" "$W/vars.fd"
ACCEL=tcg
[ -w /dev/kvm ] && ACCEL=kvm

CMDLINE="console=ttyS0 quiet loglevel=3 panic=-1 bwvm.udev=$UDEV"
USBIDX= INTIDX=
if [ "$BOOT" = usb ]; then
    # The live system on the stick's first (FAT) partition.
    export MTOOLS_SKIP_CHECK=1
    LIVE="$W/disks/usb.img@@1M"
    printf 'set timeout=0\nlinux /vmlinuz %s\ninitrd /initramfs.gz\nboot\n' "$CMDLINE" > "$W/live-grub.cfg"
    mmd -D s -i "$LIVE" ::/EFI ::/EFI/BOOT 2>/dev/null || true
    [ -e "$W/live-BOOTX64.EFI" ] || grub-mkimage -O x86_64-efi -p /EFI/BOOT -o "$W/live-BOOTX64.EFI" \
        part_msdos part_gpt fat linux normal configfile echo gzio
    mcopy -o -i "$LIVE" "$W/live-BOOTX64.EFI" ::/EFI/BOOT/BOOTX64.EFI
    mcopy -o -i "$LIVE" "$W/live-grub.cfg" ::/EFI/BOOT/grub.cfg
    mcopy -o -i "$LIVE" "$W/vmlinuz" ::/vmlinuz
    mcopy -o -i "$LIVE" "$W/initramfs.gz" ::/initramfs.gz
    set -- -machine q35,accel=$ACCEL
    USBIDX=,bootindex=0 INTIDX=,bootindex=1
else
    set -- -machine q35,accel=$ACCEL -kernel "$W/vmlinuz" -initrd "$W/initramfs.gz" -append "$CMDLINE"
fi
set -- "$@" -m "$MEM" -smp 2 -nodefaults -display none -no-reboot \
    -drive if=pflash,format=raw,readonly=on,file="$OVMF_CODE" \
    -drive if=pflash,format=raw,file="$W/vars.fd" \
    -fw_cfg name=opt/bwvm/scenario,file="$SCEN" \
    -fw_cfg name=opt/bwvm/password,file="$W/password" \
    -device qemu-xhci,id=xhci -device ahci,id=ahci
case $INTERNAL in
    nvme) set -- "$@" -drive id=int,file="$W/disks/internal.img",format=raw,if=none \
            -device nvme,id=nvme0,serial=BWVM0NVME0001 \
            -device nvme-ns,drive=int,bus=nvme0,nsid=1$INTIDX ;;
    sata) set -- "$@" -drive id=int,file="$W/disks/internal.img",format=raw,if=none \
            -device ide-hd,bus=ahci.0,drive=int,serial=BWVM0SATA0001,wwn=0x5000c500a1b2c3d4$INTIDX ;;
    virtio) set -- "$@" -drive id=int,file="$W/disks/internal.img",format=raw,if=none \
            -device virtio-blk-pci,drive=int,serial=BWVM0VIRTIO01$INTIDX ;;
    none) ;;
esac
[ "$USB" = 1 ] && set -- "$@" -drive id=usb,file="$W/disks/usb.img",format=raw,if=none \
    -device usb-storage,bus=xhci.0,drive=usb,serial=BWVMUSB00001,removable=on$USBIDX
[ "$SECOND" = 1 ] && set -- "$@" -drive id=second,file="$W/disks/second.img",format=raw,if=none \
    -device ide-hd,bus=ahci.1,drive=second,serial=BWVM0SATA0002,wwn=0x5000c500a1b2c3d5
[ "$STICK" = 1 ] && set -- "$@" -drive id=stick,file="$W/disks/stick.img",format=raw,if=none \
    -device usb-storage,bus=xhci.0,drive=stick,serial=BWVMSTICK0001,removable=on
if [ "$TTY" = 1 ]; then
    exec qemu-system-x86_64 "$@" -serial mon:stdio
else
    exec qemu-system-x86_64 "$@" -serial stdio </dev/null
fi
