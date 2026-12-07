#!/bin/sh
# Build the initramfs of the test VM: a minimal live system made of a static
# BusyBox, lsblk/blkid/blockdev from the host's util-linux (with the shared
# libraries they need), the kernel modules for the emulated hardware, and
# the bootwarden binary.
#
# Usage: build-initramfs.sh KERNEL_TREE BOOTWARDEN_BINARY OUTPUT [UDEV_TREE]
#   KERNEL_TREE  directory into which a distribution kernel package and its
#                module packages were unpacked (has boot/ and lib/modules/)
#   UDEV_TREE    optional: directory into which the systemd `udev` package
#                was unpacked. udevd is then started when the kernel command
#                line has bwvm.udev=1 (see run-vm.sh UDEV=1).
set -eu
KT=$1 BW=$2 OUT=$3 UT=${4:-}
HERE=$(cd "$(dirname "$0")" && pwd)
KVER=$(ls "$KT/lib/modules")
BUSYBOX=$(command -v busybox)
file -L "$BUSYBOX" | grep -q 'statically linked' || { echo "need a static busybox" >&2; exit 1; }

W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
mkdir -p "$W"/bin "$W"/usr/bin "$W"/usr/sbin "$W"/proc "$W"/sys "$W"/dev \
    "$W"/run "$W"/tmp "$W"/mnt "$W"/etc "$W"/root "$W/lib/modules/$KVER"
ln -s bin "$W/sbin"

# BusyBox with every applet, including its own blkid and blockdev, as on a
# small live system. util-linux comes first in PATH (see init).
cp "$BUSYBOX" "$W/bin/busybox"
for a in $("$BUSYBOX" --list); do
    [ -e "$W/bin/$a" ] || ln -s busybox "$W/bin/$a"
done

# util-linux tools and their libraries.
copy_with_libs() {
    cp "$1" "$W$2"
    ldd "$1" | awk '/=>/ { print $3 } /^\t\/lib/ { print $1 }' | while read -r lib; do
        [ -n "$lib" ] || continue
        mkdir -p "$W$(dirname "$lib")"
        cp -L "$lib" "$W$lib"
    done
}
copy_with_libs "$(command -v lsblk)" /usr/bin/lsblk
copy_with_libs "$(command -v blkid)" /usr/sbin/blkid
copy_with_libs "$(command -v blockdev)" /usr/sbin/blockdev
# Optional tools for scenarios that change UEFI variables, as an attacker
# with a boot medium of their own would.
for t in efibootmgr chattr; do
    p=$(command -v "$t") && copy_with_libs "$p" "/usr/sbin/$t"
done

if [ -n "$UT" ]; then
    copy_with_libs "$UT/usr/bin/udevadm" /usr/bin/udevadm
    mkdir -p "$W/usr/lib/systemd" "$W/usr/lib/udev" "$W/etc/udev"
    ln -s ../../bin/udevadm "$W/usr/lib/systemd/systemd-udevd"
    cp -a "$UT/usr/lib/udev/rules.d" "$UT/usr/lib/udev/ata_id" "$UT/usr/lib/udev/scsi_id" "$W/usr/lib/udev/"
fi

file "$BW" | grep -q 'static' || { echo "$BW is not a static binary" >&2; exit 1; }
cp "$BW" "$W/usr/bin/bootwarden"

# Kernel modules, decompressed so that BusyBox modprobe can load them, for
# the kernel's on-demand loading too (nls tables when vfat mounts).
MODS="nvme ahci xhci_pci usb_storage uas qemu_fw_cfg xfs btrfs exfat
      nls_iso8859-1 nls_utf8 nls_ascii nls_cp437 nls_cp850 vfat ext4"
for m in $MODS; do
    modprobe -d "$KT" -S "$KVER" --show-depends "$m" | awk '$1 == "insmod" { print $2 }'
done | sort -u | while read -r ko; do
    rel=${ko#"$KT"/lib/modules/"$KVER"/}
    dst="$W/lib/modules/$KVER/${rel%.zst}"
    mkdir -p "$(dirname "$dst")"
    case $ko in
        *.zst) zstd -q -d -o "$dst" "$ko" ;;
        *) cp "$ko" "$dst" ;;
    esac
done
cp "$KT/lib/modules/$KVER"/modules.builtin* "$KT/lib/modules/$KVER"/modules.order "$W/lib/modules/$KVER/"
depmod -b "$W" "$KVER"

cp "$HERE/guest-init.sh" "$W/init"
chmod 755 "$W/init"
(cd "$W" && find . | cpio -o -H newc --quiet) | gzip -1 > "$OUT"
echo "initramfs: $OUT ($(du -h "$OUT" | cut -f1)), kernel $KVER"
