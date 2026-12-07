#!/bin/sh
# Create the virtual disks of the test VM with real tools, without mounting
# anything on the host (the host may have no vfat driver).
#
# Usage: make-disks.sh DIR
#   DIR/internal.img  "internal" disk, 1 GiB, GPT: EFI system partition
#                     (FAT32, 64 MiB), /boot (ext4, 256 MiB), LUKS2
#                     (encrypted root, 638 MiB), 64 MiB left free
#   DIR/usb.img       "live USB", 256 MiB, MBR: live image stand-in (FAT),
#                     data partition (ext4, label BWSTORE) for the store
#   DIR/second.img    a second internal disk, 256 MiB, GPT, one ext4 partition
#   DIR/stick.img     another USB stick, 64 MiB, one FAT partition
set -eu
D=$1
mkdir -p "$D"
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
MIB=1048576

# put IMAGE PART START_MIB: copy a partition image into a disk image.
put() { dd if="$2" of="$1" bs=$MIB seek="$3" conv=notrunc,sparse status=none; }

# --- internal disk -------------------------------------------------------
rm -f "$D/internal.img"
truncate -s 1G "$D/internal.img"
sfdisk -q "$D/internal.img" <<SF
label: gpt
label-id: 0D6F1A7E-35B5-4C5B-9E2B-6A0C1B0E4F11
start=1MiB, size=64MiB, type=U, name="EFI System Partition", uuid=7B1D6A3C-2E44-4F0A-8C1B-1F7E0B2D3A01
size=256MiB, type=L, name="boot", uuid=7B1D6A3C-2E44-4F0A-8C1B-1F7E0B2D3A02
size=638MiB, type=L, name="root", uuid=7B1D6A3C-2E44-4F0A-8C1B-1F7E0B2D3A03
SF

# ESP: FAT32, with a GRUB EFI image as the fallback loader, a boot loader
# directory, and names that exercise short names, case and non-ASCII.
truncate -s 64M "$T/esp.img"
mkfs.vfat -F 32 -n ESP -i 1E5F2A3B "$T/esp.img" >/dev/null
export MTOOLS_SKIP_CHECK=1 LC_ALL=C.UTF-8
grub-mkimage -O x86_64-efi -p /EFI/qubes -o "$T/BOOTX64.EFI" fat part_gpt normal configfile echo
mmd -i "$T/esp.img" ::/EFI ::/EFI/BOOT ::/EFI/qubes ::/EFI/Names
mcopy -i "$T/esp.img" "$T/BOOTX64.EFI" ::/EFI/BOOT/BOOTX64.EFI
mcopy -i "$T/esp.img" "$T/BOOTX64.EFI" ::/EFI/qubes/grubx64.efi
printf 'set timeout=5\nmenuentry "Qubes" { echo qubes }\n' > "$T/grub.cfg"
mcopy -i "$T/esp.img" "$T/grub.cfg" ::/EFI/qubes/grub.cfg
head -c 1048576 /dev/urandom > "$T/xen.efi"
mcopy -i "$T/esp.img" "$T/xen.efi" ::/EFI/qubes/xen.efi
for n in UPPER.TXT lower.txt MiXeD.TxT "Long file name.conf" "café.txt" "łódź.txt" "日本.txt"; do
    printf '%s\n' "$n" > "$T/n"
    mcopy -i "$T/esp.img" "$T/n" "::/EFI/Names/$n"
done
put "$D/internal.img" "$T/esp.img" 1

# /boot: ext4 populated without mounting.
mkdir -p "$T/boot/grub" "$T/boot/efi"
head -c 300000 /dev/urandom > "$T/boot/vmlinuz-6.6.1"
head -c 200000 /dev/urandom > "$T/boot/initramfs-6.6.1.img"
printf 'set default=0\nmenuentry "Linux 6.6.1" { linux /vmlinuz-6.6.1 }\n' > "$T/boot/grub/grub.cfg"
grub-editenv "$T/boot/grub/grubenv" create
truncate -s 256M "$T/boot.img"
mkfs.ext4 -q -F -L boot -U 5A1C3E2B-7D4F-4E6A-9B8C-0D1E2F3A4B5C -d "$T/boot" "$T/boot.img"
put "$D/internal.img" "$T/boot.img" 65

# root: LUKS2 header (fast PBKDF, the test never unlocks it).
truncate -s 638M "$T/luks.img"
printf 'test-disk-passphrase' > "$T/key"
cryptsetup luksFormat -q --type luks2 --pbkdf pbkdf2 --pbkdf-force-iterations 1000 \
    --uuid 3C9A1B2D-4E5F-4061-8273-94A5B6C7D8E9 --key-file "$T/key" "$T/luks.img"
put "$D/internal.img" "$T/luks.img" 321

# --- live USB ------------------------------------------------------------
rm -f "$D/usb.img"
truncate -s 256M "$D/usb.img"
sfdisk -q "$D/usb.img" <<SF
label: dos
label-id: 0x5eb0a7d1
start=1MiB, size=64MiB, type=c, bootable
type=83
SF
truncate -s 64M "$T/live.img"
mkfs.vfat -n LIVE "$T/live.img" >/dev/null
put "$D/usb.img" "$T/live.img" 1
truncate -s 191M "$T/data.img"
mkfs.ext4 -q -F -L BWSTORE "$T/data.img"
put "$D/usb.img" "$T/data.img" 65

# --- second internal disk ------------------------------------------------
rm -f "$D/second.img"
truncate -s 256M "$D/second.img"
printf 'label: gpt\nstart=1MiB, type=L, name="data"\n' | sfdisk -q "$D/second.img"
truncate -s 254M "$T/data2.img"
mkfs.ext4 -q -F -L data "$T/data2.img"
put "$D/second.img" "$T/data2.img" 1

# --- another USB stick ---------------------------------------------------
rm -f "$D/stick.img"
truncate -s 64M "$D/stick.img"
printf 'label: dos\nstart=1MiB, type=c\n' | sfdisk -q "$D/stick.img"
truncate -s 63M "$T/stick.img"
mkfs.vfat -n STICK "$T/stick.img" >/dev/null
put "$D/stick.img" "$T/stick.img" 1

echo "disks in $D"
