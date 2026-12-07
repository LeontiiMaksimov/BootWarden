#!/bin/sh
# Run the end-to-end scenarios in the test VM and check their results.
#
# Usage: run-scenarios.sh WORKDIR [SCENARIO ...]
# WORKDIR must hold vmlinuz and initramfs.gz (see README.md). The disks,
# the firmware variables and the logs (WORKDIR/logs) are created afresh.
# Scenarios build on each other; give names to run a prefix of the list
# only up to and including the last one named.
set -u
W=$(cd "$1" && pwd)
shift
HERE=$(cd "$(dirname "$0")" && pwd)
D=$W/disks
L=$W/logs
FAILS=0
export MTOOLS_SKIP_CHECK=1
rm -rf "$L" "$W/vars.fd"
mkdir -p "$L"
printf 'correct horse battery staple\n' > "$W/password"
"$HERE/make-disks.sh" "$D" >/dev/null

# boot NAME [OPTION=VALUE ...] < guest-script: boot the VM once.
boot() {
    name=$1
    shift
    cat > "$W/scenario-$name.sh"
    case " $* " in *" BOOT="*) : ;; *) set -- "$@" BOOT=direct ;; esac
    timeout 1200 "$HERE/run-vm.sh" "$W" "$W/scenario-$name.sh" "$@" 2>&1 | tr -d '\r' > "$L/$name.log"
    grep -q '^BWVM-END' "$L/$name.log" || echo "  (boot $name did not finish: see $L/$name.log)"
}
# step_out NAME STEP: the output of one step of a boot.
step_out() {
    awk -v s="$2" '$0 == "BWVM-STEP-BEGIN " s { on = 1; next }
        on && index($0, "BWVM-STEP-END " s " ") == 1 { on = 0; print; next }
        on' "$L/$1.log"
}
# check NAME STEP RC PATTERN WHAT: the step exited with RC and printed a
# line matching the extended regular expression PATTERN.
check() {
    out=$(step_out "$1" "$2")
    rc=$(printf '%s\n' "$out" | sed -n "s/^BWVM-STEP-END $2 rc=//p")
    if { [ "$3" = any ] || [ "$rc" = "$3" ]; } && printf '%s\n' "$out" | grep -Eq -- "$4"; then
        echo "PASS  $1/$2: $5"
    else
        echo "FAIL  $1/$2: $5 (expected rc $3 and /$4/, got rc ${rc:-none}; see $L/$1.log)"
        FAILS=$((FAILS + 1))
    fi
}
# Host-side access to the internal disk, as an attacker with the disk in
# hand would have it. Partitions start at 1, 65 and 321 MiB.
ESP="$D/internal.img@@1M"
part_get() { dd if="$D/internal.img" of="$2" bs=1M skip="$1" count="$3" status=none; }
part_put() { dd if="$2" of="$D/internal.img" bs=1M seek="$1" conv=notrunc status=none; }
poke() { printf "$3" | dd of="$1" bs=1 seek="$2" conv=notrunc status=none; }
snapshot() { cp --sparse=always "$D/internal.img" "$W/internal.snap"; }
restore() { cp --sparse=always "$W/internal.snap" "$D/internal.img"; }
VERIFY='step verify bootwarden --password-file /run/password verify'
STD='wait_disks 2; mount_store'

ONLY=" $* "
LAST=${*##* }
want() { [ "$ONLY" = "  " ] || [ "$DONE" != 1 ]; }
DONE=0
ran() { [ "$ONLY" != "  " ] && [ "$1" = "$LAST" ] && DONE=1; return 0; }

echo "== installation: the installer adds a boot entry for the internal disk"
boot install <<EOS
wait_disks 2
step efibootmgr efibootmgr -c -d /dev/nvme0n1 -p 1 -L Qubes -l '\\EFI\\qubes\\grubx64.efi'
EOS
check install efibootmgr 0 'Qubes' 'boot entry created'

echo "== first-time setup as the README describes"
boot first <<EOS
$STD
step init bootwarden --password-file /run/password init
step devices bootwarden devices
step enroll bootwarden --password-file /run/password enroll --recommended /dev/nvme0n1
$VERIFY
EOS
check first init 0 'Created new store' 'init creates the store'
check first devices 0 '\* /dev/nvme0n1p1 +--kind files +EFI system partition' 'ESP recommended in file mode'
check first devices 0 '/dev/sda: it is a removable or USB disk' 'nothing recommended on the live USB'
check first enroll 0 "Enrolled 'esp' \(files\).*vfat" 'enroll --recommended takes the vfat ESP'
check first verify 0 '^RESULT: MATCH$' 'first verify matches'
ran first

want && {
echo "== reboot, verify again"
boot reboot <<EOS
$STD
$VERIFY
EOS
check reboot verify 0 '^RESULT: MATCH$' 'match after a reboot'
check reboot verify 0 'Verification counter: 1\. Last verification: .*\(MATCH\)' 'counter carried over'
ran reboot; }

want && {
echo "== same, with udevd running in the live system"
boot udev UDEV=1 <<EOS
$STD
step lsblk lsblk -rn -o NAME,WWN,SERIAL
$VERIFY
EOS
check udev lsblk 0 '^nvme0n1 nvme\.1b36' 'udev reports a WWN for the NVMe disk'
check udev verify 0 '^RESULT: MATCH$' 'a store enrolled without udev matches with udev'
ran udev; }

want && {
echo "== ESP: a file is modified"
snapshot
printf 'set timeout=0\nmenuentry "evil" { echo evil }\n' > "$W/evil.cfg"
mcopy -o -i "$ESP" "$W/evil.cfg" ::/EFI/qubes/grub.cfg
boot esp-modified <<EOS
$STD
$VERIFY
EOS
check esp-modified verify 1 'modified +EFI/qubes/grub\.cfg' 'modified file on the ESP reported'
restore
echo "== ESP: a file is added"
mcopy -i "$ESP" "$W/evil.cfg" ::/EFI/BOOT/grub.cfg
boot esp-added <<EOS
$STD
$VERIFY
EOS
check esp-added verify 1 'added +EFI/BOOT/grub\.cfg' 'added file on the ESP reported'
restore
echo "== ESP: one byte of the boot sector's boot code area"
poke "$D/internal.img" $((1048576 + 0x100)) '\001'
boot esp-bootsector <<EOS
$STD
$VERIFY
EOS
check esp-bootsector verify 0 '^RESULT: MATCH$' 'file mode does not see the ESP boot sector (documented gap)'
restore
echo "== MBR boot code"
poke "$D/internal.img" 64 '\353'
boot mbr <<EOS
$STD
$VERIFY
EOS
check mbr verify 1 'changed +MBR boot code' 'MBR boot code change reported'
restore
echo "== a partition is added in the free space"
sgdisk -n 4:0:0 -t 4:8300 "$D/internal.img" >/dev/null
boot newpart <<EOS
$STD
$VERIFY
EOS
check newpart verify 1 '\[MISMATCH\] disk-head' 'added partition changes the disk head'
check newpart verify 1 '\[MISMATCH\] backup-gpt' 'added partition changes the backup GPT'
restore
echo "== LUKS: a keyslot is added"
part_get 321 "$W/luks.part" 638
printf 'test-disk-passphrase' > "$W/key1"; printf 'attacker-passphrase' > "$W/key2"
cryptsetup luksAddKey -q --pbkdf pbkdf2 --pbkdf-force-iterations 1000 --key-file "$W/key1" "$W/luks.part" "$W/key2"
part_put 321 "$W/luks.part"
rm -f "$W/luks.part"
boot luks <<EOS
$STD
$VERIFY
EOS
check luks verify 1 '\[MISMATCH\] luks-header' 'added keyslot reported'
restore
ran tamper; }

want && {
echo "== a kernel update: diff, accept, verify"
part_get 65 "$W/boot.part" 256
head -c 310000 /dev/urandom > "$W/vmlinuz-new"
debugfs -w -R "write $W/vmlinuz-new vmlinuz-6.6.2" "$W/boot.part" >/dev/null 2>&1
debugfs -w -R "rm vmlinuz-6.6.1" "$W/boot.part" >/dev/null 2>&1
part_put 65 "$W/boot.part"
rm -f "$W/boot.part"
SUM=$(sha256sum "$W/vmlinuz-new" | cut -d' ' -f1)
boot update <<EOS
$STD
$VERIFY
step diff bootwarden --password-file /run/password diff boot
step accept bootwarden --password-file /run/password accept boot --yes
step verify2 bootwarden --password-file /run/password verify
EOS
check update verify 1 'added +vmlinuz-6\.6\.2' 'new kernel reported'
check update diff 1 "$SUM" 'diff shows the SHA-256 of the new kernel'
check update accept 0 "New baseline stored for 'boot'" 'accept stores it'
check update verify2 0 '^RESULT: MATCH$' 'match after accept'
ran update; }

want && {
echo "== other disks attached"
boot second SECOND=1 <<EOS
wait_disks 3; mount_store
$VERIFY
EOS
check second verify 3 'NOT TRUSTWORTHY: disk /dev/sd. .*no enrolled target' 'second internal disk spoils the match'
boot stick STICK=1 <<EOS
wait_disks 3; mount_store
$VERIFY
EOS
check stick verify 3 'MATCH, BUT NOT TRUSTWORTHY' 'extra USB stick spoils the match'
boot absent INTERNAL=none <<EOS
wait_disks 1; mount_store
$VERIFY
EOS
check absent verify 3 'RESULT: NOT VERIFIED' 'internal disk absent'
ran disks; }

want && {
echo "== the ESP is mounted in the live system"
boot mounted <<EOS
$STD
mkdir -p /mnt/esp
mount -o ro /dev/nvme0n1p1 /mnt/esp
step verify-ro bootwarden --password-file /run/password verify
umount /mnt/esp
mount /dev/nvme0n1p1 /mnt/esp
step verify-rw bootwarden --password-file /run/password verify
umount /mnt/esp
EOS
check mounted verify-ro 3 'MATCH, BUT NOT TRUSTWORTHY' 'read-only mount of the ESP spoils the match'
check mounted verify-rw 3 'RESULT: NOT VERIFIED' 'read-write mount of the ESP is an error'
ran mounted; }

want && {
echo "== raw-mode stability of the vfat ESP and the ext4 /boot across mount cycles"
# The documented remedy for the file-mode differential is to also enroll the
# partition in raw mode and have the installed system mount it read-only.
# This checks that raw stays MATCH across a read-only mount/unmount with no
# file changes, and reports what a read-write mount with no changes does.
BW="bootwarden --password-file /run/password"
boot rawstable <<EOS
$STD
step enroll-raw $BW enroll /dev/nvme0n1p1 --kind raw --name esp-raw
$BW enroll /dev/nvme0n1p2 --kind raw --name boot-raw >/dev/null 2>&1
step baseline $BW verify
mkdir -p /mnt/x
# Read-only mount cycle, as the installed system with ro in fstab.
mount -o ro,noload /dev/nvme0n1p2 /mnt/x; umount /mnt/x
mount -t vfat -o ro /dev/nvme0n1p1 /mnt/x; cat /mnt/x/EFI/qubes/grub.cfg >/dev/null; umount /mnt/x
step after-ro $BW verify
# Read-write mount cycle with no file changes.
mount /dev/nvme0n1p2 /mnt/x; umount /mnt/x
mount -t vfat /dev/nvme0n1p1 /mnt/x; umount /mnt/x
step after-rw $BW verify
$BW remove esp-raw --yes >/dev/null 2>&1
$BW remove boot-raw --yes >/dev/null 2>&1
EOS
check rawstable enroll-raw 0 "Enrolled 'esp-raw' \(raw\)" 'ESP enrolled in raw mode'
check rawstable baseline 0 '^RESULT: MATCH$' 'raw baseline matches'
check rawstable after-ro 0 '\[MATCH   \] esp-raw' 'vfat ESP raw target is byte-identical across a read-only mount'
check rawstable after-ro 0 '\[MATCH   \] boot-raw' 'ext4 /boot raw target is byte-identical across a read-only mount'
check rawstable after-rw any 'esp-raw' 'read-write mount cycle recorded (see the log for whether it changed the bytes)'
ran rawstable; }

want && {
echo "== GRUB probes for a partition table inside a partition (file mode refuses it)"
# An MBR planted in the unused boot sector of the ext4 /boot: Linux ignores
# it, GRUB follows it. File mode must refuse such a filesystem.
snapshot
# ext4's first 1024 bytes are unused; plant one primary entry + signature.
B=$((65 * 1024 * 1024))
poke "$D/internal.img" $((B + 446 + 4)) '\203'
poke "$D/internal.img" $((B + 446 + 8)) '\000\010\000\000'
poke "$D/internal.img" $((B + 446 + 12)) '\000\010\000\000'
poke "$D/internal.img" $((B + 510)) '\125\252'
boot hiddenpt <<EOS
$STD
step diff bootwarden --password-file /run/password diff boot
EOS
check hiddenpt diff any 'partition table' 'file mode refuses a filesystem that also holds a partition table'
restore
ran hiddenpt; }

want && {
echo "== UEFI variables (real efivarfs under OVMF)"
boot efivars-enroll <<EOS
$STD
step enroll bootwarden --password-file /run/password enroll --efivars
step diff bootwarden --password-file /run/password diff efivars
EOS
check efivars-enroll enroll 0 "Enrolled 'efivars'" 'efivars enrolled from the real efivarfs'
check efivars-enroll diff 0 'No differences' 'efivars match in the same boot'
boot efivars-reboot <<EOS
$STD
step diff bootwarden --password-file /run/password diff efivars
EOS
check efivars-reboot diff 0 'No differences' 'tracked efivars unchanged across a plain reboot (only the untracked MTC counter changes)'
boot efivars-newentry <<EOS
$STD
efibootmgr -q -c -d /dev/sda -p 1 -L Updater -l '\\EFI\\BOOT\\BOOTX64.EFI' >/dev/null 2>&1
step diff bootwarden --password-file /run/password diff efivars
EOS
check efivars-newentry diff 1 'added +Boot0' 'a new UEFI boot entry is detected'
check efivars-newentry diff 1 'modified +BootOrder' 'the changed BootOrder is detected'
boot efivars-bootnext <<EOS
$STD
efibootmgr -q -n 0000 >/dev/null 2>&1
step diff bootwarden --password-file /run/password diff efivars
EOS
check efivars-bootnext diff 1 'added +BootNext' 'a set BootNext is detected'
ran efivars; }

want && {
echo "== small memory"
for m in 512 256; do
boot "mem$m" MEM=$m <<EOS
$STD
step free free -m
$VERIFY
EOS
done
check mem512 verify any 'Verification counter' '512 MiB: the store opens'
check mem256 verify 4 'memory' '256 MiB: the key derivation fails with a message about memory'
ran mem; }

echo
[ "$FAILS" = 0 ] && echo "all checks passed" || echo "$FAILS checks FAILED"
[ "$FAILS" = 0 ]
