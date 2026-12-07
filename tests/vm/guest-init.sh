#!/bin/sh
# /init of the test VM. Sets up a minimal live system, runs the scenario
# that the host passed through QEMU's fw_cfg (opt/bwvm/scenario), prints
# its output on the serial console between markers, and powers off.
export PATH=/usr/sbin:/usr/bin:/sbin:/bin HOME=/root TERM=linux
mount -t proc proc /proc
mount -t sysfs sysfs /sys
mount -t devtmpfs devtmpfs /dev
mount -t tmpfs -o mode=755 run /run
mount -t tmpfs tmpfs /tmp
[ -d /sys/firmware/efi/efivars ] && mount -t efivarfs efivarfs /sys/firmware/efi/efivars
echo /sbin/modprobe > /proc/sys/kernel/modprobe
for m in qemu_fw_cfg nvme ahci xhci_pci usb_storage uas; do modprobe "$m" 2>/dev/null; done

if grep -q 'bwvm.udev=1' /proc/cmdline && [ -x /usr/lib/systemd/systemd-udevd ]; then
    /usr/lib/systemd/systemd-udevd --daemon 2>/dev/null
    udevadm trigger --action=add 2>/dev/null
    UDEV=1
fi

cfg=/sys/firmware/qemu_fw_cfg/by_name/opt/bwvm
i=0
while [ ! -e "$cfg/scenario/raw" ] && [ $i -lt 50 ]; do sleep 0.2; i=$((i + 1)); done
cp "$cfg/scenario/raw" /run/scenario.sh 2>/dev/null
[ -e "$cfg/password/raw" ] && cp "$cfg/password/raw" /run/password

# Helpers for scenarios.
# wait_disks N: wait until N whole disks (nvme, sd, vd) are visible.
wait_disks() {
    i=0
    while [ "$(ls /sys/block | grep -c -E '^(nvme[0-9]+n[0-9]+|sd[a-z]+|vd[a-z]+)$')" -lt "$1" ]; do
        i=$((i + 1))
        [ $i -gt 300 ] && { echo "BWVM: timeout waiting for $1 disks"; ls /sys/block; return 1; }
        sleep 0.1
    done
    sleep 1 # partition nodes
    [ -n "${UDEV:-}" ] && udevadm settle --timeout=30
    return 0
}
# mount_store: mount the stick's data partition (label BWSTORE) at /mnt/bw.
mount_store() {
    dev=$(blkid -L BWSTORE) || { echo "BWVM: no BWSTORE partition"; return 1; }
    mkdir -p /mnt/bw && mount "$dev" /mnt/bw
    export BOOTWARDEN_STORE=/mnt/bw/bootwarden.store
}
# step NAME CMD...: run a command, print its output and exit code.
step() {
    name=$1
    shift
    echo "BWVM-STEP-BEGIN $name"
    "$@"
    rc=$?
    echo "BWVM-STEP-END $name rc=$rc"
    return 0
}

echo "BWVM-BEGIN kernel=$(uname -r) mem=$(awk '/MemTotal/ {print $2}' /proc/meminfo)kB"
if [ -s /run/scenario.sh ]; then
    . /run/scenario.sh
else
    echo "BWVM: no scenario given"
fi
echo "BWVM-END"
sync
[ -d /mnt/bw ] && umount /mnt/bw 2>/dev/null
poweroff -f
