//! Operations shared by the command line and the interactive interface:
//! suggesting what to enroll, preparing an enrollment and preparing a new
//! baseline.
//!
//! "Preparing" measures but does not store anything. The caller shows the
//! result to the user, asks for confirmation where required, and then hands
//! the very same measurement to [`crate::model::StoreData`], so that what was
//! reviewed is what gets stored.

use crate::device::{
    self, BlockDevice, Locator, MountEntry, PARTTYPE_BIOS_BOOT, PARTTYPE_ESP, PARTTYPE_XBOOTLDR,
    SUPPORTED_FILESYSTEMS,
};
use crate::error::{Error, ErrorKind, Result};
use crate::measure::{MeasureCtx, measure_fresh, resolve_target};
use crate::model::{Measurement, StoreData, Target, TargetKind};
use crate::system::{Listing, System};
use crate::verify::{Diff, compare, disk_in_use_reasons};
use std::path::Path;
use std::sync::atomic::AtomicBool;

/// Shown when a filesystem is enrolled in file mode: what it does not cover.
pub const FILE_MODE_NOTE: &str = "file mode compares the files as the Linux kernel shows them. \
     A boot loader reads the filesystem with its own driver, and a crafted filesystem can show \
     it other files (docs/THREAT_MODEL.md, \"Gaps in what is measured\"). A raw target on the \
     same partition closes this gap if the installed system mounts it read-only (README: \
     \"Harden the installed system\")";

/// Shown when a filesystem is enrolled in raw mode.
pub const RAW_FS_NOTE: &str = "raw mode on a filesystem: any read-write mount (every normal \
     boot, for /boot on ext4) changes its bytes and shows as a mismatch, even when no file \
     changed. Mount it read-only in the installed system";

/// What `--strict` adds and what it requires, for the raw targets `names`.
/// Two lines, shown after a strict enrollment.
pub fn strict_summary(names: &[String]) -> [String; 2] {
    let quoted: Vec<String> = names.iter().map(|n| format!("'{n}'")).collect();
    [
        format!(
            "Strict: {} cover{} every byte of {}, including what file mode cannot see.",
            quoted.join(", "),
            if names.len() == 1 { "s" } else { "" },
            if names.len() == 1 {
                "that boot filesystem"
            } else {
                "these boot filesystems"
            }
        ),
        format!(
            "{} MATCH only if the installed system mounts /boot and the ESP read-only (ro in \
             /etc/fstab; remount read-write only to update). README: \"Harden the installed \
             system\".",
            if names.len() == 1 {
                "It stays"
            } else {
                "They stay"
            }
        ),
    ]
}

/// Filesystems up to this size are suggested as "probably /boot".
const SMALL_FS_BYTES: u64 = 4 * 1024 * 1024 * 1024;

/// Something that could be enrolled.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Candidate {
    /// Kernel name of the device, `None` for UEFI variables.
    pub kname: Option<String>,
    pub kind: TargetKind,
    /// True if enrolling this is suggested for a typical setup.
    pub recommended: bool,
    /// True if `enroll --recommended --strict` enrolls it in addition to the
    /// recommended set: a raw target on a recommended boot filesystem.
    pub strict: bool,
    /// Why it is listed.
    pub reason: String,
    /// Name proposed for the target.
    pub suggested_name: String,
}

impl Candidate {
    /// The candidate's device in `devices`, `None` for UEFI variables or if
    /// the device is no longer listed.
    pub fn device<'a>(&self, devices: &'a [BlockDevice]) -> Option<&'a BlockDevice> {
        let kname = self.kname.as_deref()?;
        devices.iter().find(|d| d.kname == kname)
    }
}

fn is_removable(devices: &[BlockDevice], dev: &BlockDevice) -> bool {
    device::top_level_of(devices, dev)
        .iter()
        .any(|t| t.removable || t.tran.as_deref() == Some("usb"))
}

fn name_from_label(dev: &BlockDevice, fallback: &str) -> String {
    dev.label
        .as_deref()
        .or(dev.partlabel.as_deref())
        .filter(|l| l.chars().any(|c| c.is_ascii_alphanumeric()))
        .map(|l| l.to_ascii_lowercase())
        .unwrap_or_else(|| fallback.to_owned())
}

/// The kind a device would be enrolled as when the user does not say.
pub fn default_kind(dev: &BlockDevice) -> Result<TargetKind> {
    if dev.parttype.as_deref() == Some(PARTTYPE_BIOS_BOOT) {
        return Ok(TargetKind::Raw);
    }
    match dev.fstype.as_deref() {
        Some("crypto_LUKS") => Ok(TargetKind::LuksHeader),
        Some(fs) if SUPPORTED_FILESYSTEMS.contains(&fs) => Ok(TargetKind::Files),
        _ if dev.is_top_level() => Err(Error::new(
            ErrorKind::Usage,
            format!(
                "{} is a whole disk: choose --kind disk-head or --kind backup-gpt, \
                 or use --recommended to enroll everything suggested on it",
                dev.path.display()
            ),
        )),
        Some(fs) => Err(Error::new(
            ErrorKind::Usage,
            format!(
                "{} holds '{}', which has no default kind; choose --kind raw to measure every byte",
                dev.path.display(),
                crate::util::sanitize(fs)
            ),
        )),
        None => Err(Error::new(
            ErrorKind::Usage,
            format!(
                "{} has no recognised content; choose --kind raw to measure every byte",
                dev.path.display()
            ),
        )),
    }
}

/// Why nothing on the whole disk `top` is recommended, if that is so: it
/// is removable (probably the live USB), or this system has filesystems of
/// it mounted (it is running from it, or the user mounted it by mistake).
pub fn not_recommended_because(
    devices: &[BlockDevice],
    mounts: &[MountEntry],
    top: &BlockDevice,
) -> Option<String> {
    if is_removable(devices, top) {
        return Some("it is a removable or USB disk, probably the live USB".to_owned());
    }
    let mounted = device::subtree_of(devices, top)
        .into_iter()
        .any(|d| !device::mounts_of(d, mounts).is_empty());
    mounted.then(|| {
        "it has mounted filesystems: either this system runs from it (the live USB?), or \
         something on it is mounted and must be unmounted first"
            .to_owned()
    })
}

/// List what could be enrolled on this machine, most relevant first within
/// each disk. Nothing on a removable disk or a disk with mounted filesystems
/// is recommended (see [`not_recommended_because`]): the live USB is never a
/// target, and a baseline taken while a disk is in use cannot be trusted.
pub fn candidates(
    devices: &[BlockDevice],
    mounts: &[MountEntry],
    efivars_available: bool,
) -> Vec<Candidate> {
    let mut out = Vec::new();
    for top in devices.iter().filter(|d| d.is_top_level()) {
        if !matches!(top.dev_type.as_str(), "disk" | "loop") || top.size == 0 {
            continue;
        }
        let excluded = not_recommended_because(devices, mounts, top).is_some();
        let rec = |wanted: bool| wanted && !excluded;
        if top.pttype.is_some() {
            out.push(Candidate {
                kname: Some(top.kname.clone()),
                kind: TargetKind::DiskHead,
                recommended: rec(true),
                strict: false,
                reason: "MBR boot code, partition table and the gap before the first partition"
                    .to_owned(),
                suggested_name: "disk-head".to_owned(),
            });
        }
        if top.pttype.as_deref() == Some("gpt") {
            out.push(Candidate {
                kname: Some(top.kname.clone()),
                kind: TargetKind::BackupGpt,
                recommended: rec(true),
                strict: false,
                reason: "backup partition table at the end of the disk".to_owned(),
                suggested_name: "backup-gpt".to_owned(),
            });
        }
        for dev in device::subtree_of(devices, top) {
            let is_part = dev.dev_type == "part";
            let whole_with_content = dev.kname == top.kname && dev.pttype.is_none();
            if !is_part && !whole_with_content {
                continue;
            }
            let fstype = dev.fstype.as_deref();
            let parttype = dev.parttype.as_deref();
            if parttype == Some(PARTTYPE_BIOS_BOOT) {
                out.push(Candidate {
                    kname: Some(dev.kname.clone()),
                    kind: TargetKind::Raw,
                    recommended: rec(true),
                    strict: false,
                    reason: "BIOS boot partition (bootloader core image)".to_owned(),
                    suggested_name: "bios-boot".to_owned(),
                });
                continue;
            }
            if fstype == Some("crypto_LUKS") {
                out.push(Candidate {
                    kname: Some(dev.kname.clone()),
                    kind: TargetKind::LuksHeader,
                    recommended: rec(true),
                    strict: false,
                    reason: "LUKS header and keyslots".to_owned(),
                    suggested_name: "luks-header".to_owned(),
                });
                continue;
            }
            // The name of a recommended boot filesystem on this device.
            let mut boot_fs: Option<String> = None;
            if let Some(fs) = fstype.filter(|fs| SUPPORTED_FILESYSTEMS.contains(fs))
                && dev.uuid.is_some()
            {
                let (recommended, reason, name) = if parttype == Some(PARTTYPE_ESP) {
                    (true, "EFI system partition".to_owned(), "esp".to_owned())
                } else if parttype == Some(PARTTYPE_XBOOTLDR) {
                    (
                        true,
                        "extended boot loader partition".to_owned(),
                        "boot".to_owned(),
                    )
                } else if dev.size <= SMALL_FS_BYTES && !excluded {
                    (
                        true,
                        format!(
                            "small {} filesystem, probably /boot",
                            crate::util::sanitize(fs)
                        ),
                        name_from_label(dev, "boot"),
                    )
                } else {
                    (
                        false,
                        format!("{} filesystem", crate::util::sanitize(fs)),
                        name_from_label(dev, &dev.kname),
                    )
                };
                if recommended {
                    boot_fs = Some(name.clone());
                }
                out.push(Candidate {
                    kname: Some(dev.kname.clone()),
                    kind: TargetKind::Files,
                    recommended: rec(recommended),
                    strict: false,
                    reason,
                    suggested_name: name,
                });
            }
            if let Some(name) = boot_fs.filter(|_| is_part) {
                // Closes what file mode cannot see (a crafted filesystem that
                // shows a boot loader other files than Linux), at the price
                // of needing the filesystem mounted read-only in between.
                out.push(Candidate {
                    kname: Some(dev.kname.clone()),
                    kind: TargetKind::Raw,
                    recommended: false,
                    strict: rec(true),
                    reason: "every byte of that filesystem (--strict; needs it mounted read-only)"
                        .to_owned(),
                    suggested_name: format!("{name}-raw"),
                });
            } else if is_part && dev.size <= SMALL_FS_BYTES && dev.size > 0 {
                out.push(Candidate {
                    kname: Some(dev.kname.clone()),
                    kind: TargetKind::Raw,
                    recommended: false,
                    strict: false,
                    reason: "every byte of the partition (changes on any read-write mount)"
                        .to_owned(),
                    suggested_name: format!("{}-raw", dev.kname),
                });
            }
        }
    }
    if efivars_available {
        out.push(Candidate {
            kname: None,
            kind: TargetKind::EfiVars,
            recommended: false,
            strict: false,
            reason: "UEFI boot entries and Secure Boot state (noisy; read the documentation first)"
                .to_owned(),
            suggested_name: "efivars".to_owned(),
        });
    }
    out
}

/// What on the whole disk `top` the recommended targets leave out, and
/// could hold boot material: unencrypted LVM physical volumes and software
/// RAID members (BootWarden cannot measure inside them), and filesystems
/// too large to be taken for `/boot`. One sentence each, safe to print.
pub fn uncovered_notes(devices: &[BlockDevice], top: &BlockDevice) -> Vec<String> {
    let encrypted = |d: &BlockDevice| {
        let mut stack = vec![d];
        let mut seen = 0usize;
        while let Some(x) = stack.pop() {
            seen += 1;
            if x.dev_type == "crypt" || seen > 4096 {
                return true;
            }
            stack.extend(
                x.parents
                    .iter()
                    .filter_map(|p| devices.iter().find(|y| &y.kname == p)),
            );
        }
        false
    };
    let mut out = Vec::new();
    for d in device::subtree_of(devices, top) {
        if d.kname == top.kname && top.pttype.is_some() {
            continue;
        }
        let fs = d.fstype.as_deref();
        if matches!(fs, Some("LVM2_member" | "linux_raid_member")) && !encrypted(d) {
            out.push(format!(
                "{} is an unencrypted {} member. BootWarden cannot measure what is inside it: \
                 if /boot or other boot material lives there, it is NOT covered",
                d.path.display(),
                if fs == Some("LVM2_member") {
                    "LVM"
                } else {
                    "software RAID"
                }
            ));
        } else if d.dev_type == "part"
            && d.size > SMALL_FS_BYTES
            && fs.is_some_and(|f| SUPPORTED_FILESYSTEMS.contains(&f))
            && d.parttype.as_deref() != Some(PARTTYPE_ESP)
            && d.parttype.as_deref() != Some(PARTTYPE_XBOOTLDR)
        {
            out.push(format!(
                "{} ({}) is too large to be taken for /boot and is not enrolled by --recommended. \
                 If it is /boot, enroll it by name: `bootwarden enroll {}`",
                d.path.display(),
                crate::util::human_size(d.size),
                d.path.display()
            ));
        }
    }
    out
}

/// The enrolled target of `kind` that measures `dev` (`None` for UEFI
/// variables) now, if there is one.
pub fn enrolled_as<'a>(
    targets: &'a [Target],
    devices: &[BlockDevice],
    dev: Option<&BlockDevice>,
    kind: TargetKind,
) -> Option<&'a Target> {
    targets.iter().find(|t| {
        t.kind == kind
            && dev.is_none_or(|d| t.locator.resolve(devices).is_ok_and(|x| x.kname == d.kname))
    })
}

/// A measured, not yet stored enrollment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Prepared {
    pub suggested_name: String,
    pub kind: TargetKind,
    pub locator: Locator,
    pub description: String,
    pub measurement: Measurement,
    /// Things the user should know before relying on this target.
    pub warnings: Vec<String>,
    /// Reasons the environment the baseline was taken in cannot be trusted.
    pub untrusted: Vec<String>,
}

/// The lines that tell the user about trust problems and other notes of a
/// measurement, in the order they should be shown.
pub fn note_lines(warnings: &[String], untrusted: &[String]) -> Vec<String> {
    untrusted
        .iter()
        .map(|u| format!("NOT TRUSTWORTHY: {u}"))
        .chain(warnings.iter().map(|w| format!("note: {w}")))
        .collect()
}

/// What an enrollment reports to the user.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Enrolled {
    /// The new target's name.
    pub name: String,
    /// What was enrolled and how it is recognised.
    pub lines: Vec<String>,
    /// Trust problems and other notes (see [`note_lines`]). The same note
    /// often applies to every target of a disk, so callers show each
    /// distinct note once.
    pub notes: Vec<String>,
}

/// Add `lines` to `all`, skipping lines already present.
pub fn push_distinct(all: &mut Vec<String>, lines: Vec<String>) {
    for l in lines {
        if !all.contains(&l) {
            all.push(l);
        }
    }
}

impl Prepared {
    /// Store the measurement as the baseline of a new target, named `name`
    /// or, without one, a free name derived from the suggestion. Returns
    /// what to report to the user.
    pub fn enroll_into(
        self,
        data: &mut StoreData,
        name: Option<&str>,
        now: u64,
    ) -> Result<Enrolled> {
        let name = name.map_or_else(|| data.free_name(&self.suggested_name), str::to_owned);
        let lines = vec![
            format!(
                "Enrolled '{name}' ({}): {}",
                self.kind.name(),
                crate::util::sanitize(&self.description)
            ),
            format!("    baseline:      {}", self.measurement.summary()),
            format!("    identified by: {}", self.locator.describe()),
        ];
        let notes = note_lines(&self.warnings, &self.untrusted);
        data.enroll(
            &name,
            self.kind,
            self.locator,
            &self.description,
            self.measurement,
            now,
        )?;
        Ok(Enrolled { name, lines, notes })
    }
}

fn suggested_name(devices: &[BlockDevice], dev: Option<&BlockDevice>, kind: TargetKind) -> String {
    let efivars_available = dev.is_none();
    candidates(devices, &[], efivars_available)
        .into_iter()
        .find(|c| c.kind == kind && c.kname.as_deref() == dev.map(|d| d.kname.as_str()))
        .map(|c| c.suggested_name)
        .unwrap_or_else(|| match dev {
            Some(d) => format!("{}-{}", d.kname, kind.name()),
            None => kind.name().to_owned(),
        })
}

/// Measure `dev` (`None` for UEFI variables), found in `listing`, for
/// enrollment as `kind`.
pub fn prepare_enroll(
    sys: &dyn System,
    listing: &Listing,
    dev: Option<&BlockDevice>,
    kind: TargetKind,
    progress: &(dyn Fn(u64, u64) + Sync),
    cancel: &AtomicBool,
) -> Result<Prepared> {
    let (devices, mounts) = (&listing.devices, &listing.mounts);
    let mut warnings = Vec::new();
    let mut untrusted = Vec::new();
    let (locator, description) = match (kind, dev) {
        (TargetKind::EfiVars, None) => (
            Locator::default(),
            "UEFI variables of this machine".to_owned(),
        ),
        (TargetKind::EfiVars, Some(_)) => {
            return Err(Error::new(
                ErrorKind::Usage,
                "an efivars target takes no device",
            ));
        }
        (_, None) => {
            return Err(Error::new(
                ErrorKind::Usage,
                format!("a {} target needs a device", kind.name()),
            ));
        }
        (_, Some(dev)) => {
            if kind.needs_whole_disk() && !dev.is_top_level() {
                return Err(Error::new(
                    ErrorKind::Usage,
                    format!(
                        "a {} target needs a whole disk, but {} is not one",
                        kind.name(),
                        dev.path.display()
                    ),
                ));
            }
            let mut locator = Locator::for_device(devices, dev)?;
            if kind.needs_whole_disk() {
                // Disk-level targets are found by the disk's identity alone.
                locator.fs_uuid = None;
            }
            // Enroll only what verification will find again, by the same
            // rules: a device whose identifiers are shared with another one
            // (a clone, a duplicate filesystem UUID) would be an error on
            // every later run, and its baseline would be of doubtful origin.
            match locator.resolve(devices) {
                Ok(found) if found.kname == dev.kname => {}
                Ok(found) => {
                    return Err(Error::new(
                        ErrorKind::Ambiguous,
                        format!(
                            "{} cannot be enrolled: its identifiers lead to {} instead",
                            dev.path.display(),
                            found.path.display()
                        ),
                    ));
                }
                Err(e) => {
                    return Err(Error::new(
                        e.kind(),
                        format!(
                            "{} cannot be enrolled, because it could not be told apart from \
                             other devices later: {e}",
                            dev.path.display()
                        ),
                    ));
                }
            }
            warnings.extend(locator.weakness_notes());
            untrusted = disk_in_use_reasons(devices, mounts, dev);
            if kind == TargetKind::Files {
                warnings.push(FILE_MODE_NOTE.to_owned());
            }
            if kind == TargetKind::Raw
                && dev
                    .fstype
                    .as_deref()
                    .is_some_and(|fs| SUPPORTED_FILESYSTEMS.contains(&fs))
            {
                warnings.push(RAW_FS_NOTE.to_owned());
            }
            (locator, dev.describe())
        }
    };
    let ctx = MeasureCtx {
        sys,
        listing,
        progress,
        cancel,
    };
    let measured = measure_fresh(&ctx, kind, dev)?;
    warnings.extend(measured.warnings);
    Ok(Prepared {
        suggested_name: suggested_name(devices, dev, kind),
        kind,
        locator,
        description,
        measurement: measured.measurement,
        warnings,
        untrusted,
    })
}

/// A warning if the store would live on a filesystem that does not survive
/// a reboot.
pub fn store_location_warning(sys: &dyn System, store_path: &Path) -> Option<String> {
    use std::os::unix::ffi::OsStrExt;
    let dir = store_path.parent().filter(|p| !p.as_os_str().is_empty())?;
    let mut probe = dir.to_path_buf();
    while !probe.exists() {
        probe = probe.parent()?.to_path_buf();
    }
    let canon = std::fs::canonicalize(&probe).ok()?;
    let mounts = sys.mounts().ok()?;
    let canon_bytes = canon.as_os_str().as_bytes();
    let best = mounts
        .iter()
        .filter(|m| {
            let mp = m.mount_point.as_slice();
            canon_bytes == mp
                || mp == b"/"
                || (canon_bytes.starts_with(mp) && canon_bytes.get(mp.len()) == Some(&b'/'))
        })
        .max_by_key(|m| m.mount_point.len())?;
    match best.fstype.as_str() {
        "tmpfs" | "ramfs" | "rootfs" | "devtmpfs" => Some(format!(
            "WARNING: {} is on an in-memory filesystem ({}). The store will be LOST at power-off. \
             Put it on the USB stick's persistent storage with --store.",
            dir.display(),
            best.fstype
        )),
        "overlay" | "overlayfs" | "aufs" | "squashfs" => Some(format!(
            "WARNING: {} is on a {} filesystem, typical for live systems without persistence. \
             Check that this location survives a reboot, or choose another with --store.",
            dir.display(),
            best.fstype
        )),
        _ => None,
    }
}

/// A measured, not yet stored replacement baseline.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AcceptCandidate {
    pub target: String,
    pub measurement: Measurement,
    /// Difference to the current baseline, `None` if nothing changed.
    pub diff: Option<Diff>,
    pub warnings: Vec<String>,
    pub untrusted: Vec<String>,
}

/// Measure a target afresh as a candidate for its new baseline. The region
/// of raw targets is re-derived from the device's current content, exactly
/// as at enrollment.
pub fn prepare_accept(
    sys: &dyn System,
    target: &Target,
    progress: &(dyn Fn(u64, u64) + Sync),
    cancel: &AtomicBool,
) -> Result<AcceptCandidate> {
    let listing = Listing::take(sys)?;
    let dev = resolve_target(&listing.devices, target)?;
    let untrusted = dev
        .map(|d| disk_in_use_reasons(&listing.devices, &listing.mounts, d))
        .unwrap_or_default();
    let ctx = MeasureCtx {
        sys,
        listing: &listing,
        progress,
        cancel,
    };
    let measured = measure_fresh(&ctx, target.kind, dev)?;
    Ok(AcceptCandidate {
        target: target.name.clone(),
        diff: compare(&target.baseline, &measured.measurement),
        measurement: measured.measurement,
        warnings: measured.warnings,
        untrusted,
    })
}

/// List the machine and measure the device named by `spec` (test helper).
#[cfg(test)]
pub(crate) fn prepare_enroll_spec(
    sys: &dyn System,
    spec: Option<&str>,
    kind: TargetKind,
) -> Result<Prepared> {
    let listing = Listing::take(sys)?;
    let dev = spec.map(|s| listing.find(s)).transpose()?;
    prepare_enroll(
        sys,
        &listing,
        dev,
        kind,
        &|_, _| {},
        &AtomicBool::new(false),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::device::parse_lsblk_json;
    use crate::layout::testimg;
    use crate::model::StoreData;
    use crate::system::FakeSystem;
    use crate::testutil::TempDir;
    use std::fs;

    const SAMPLE: &str = r#"{"blockdevices":[
      {"name":"sda","kname":"sda","path":"/dev/sda","type":"disk","size":256060514304,"rm":false,"pttype":"gpt","wwn":"0x5","tran":"sata","children":[
        {"name":"sda1","kname":"sda1","path":"/dev/sda1","type":"part","size":1048576,"partuuid":"p1","parttype":"21686148-6449-6e6f-744e-656564454649"},
        {"name":"sda2","kname":"sda2","path":"/dev/sda2","type":"part","size":536870912,"fstype":"vfat","uuid":"AAAA-BBBB","partuuid":"p2","parttype":"c12a7328-f81f-11d2-ba4b-00a0c93ec93b"},
        {"name":"sda3","kname":"sda3","path":"/dev/sda3","type":"part","size":1073741824,"fstype":"ext4","uuid":"u3","label":"Boot!","partuuid":"p3"},
        {"name":"sda4","kname":"sda4","path":"/dev/sda4","type":"part","size":200000000000,"fstype":"crypto_LUKS","uuid":"u4","partuuid":"p4","children":[
          {"name":"root","kname":"dm-0","path":"/dev/mapper/root","type":"crypt","size":199000000000,"fstype":"ext4","uuid":"u5"}]},
        {"name":"sda5","kname":"sda5","path":"/dev/sda5","type":"part","size":50000000000,"fstype":"ext4","uuid":"u6","partuuid":"p5"},
        {"name":"sda6","kname":"sda6","path":"/dev/sda6","type":"part","size":8000000000,"fstype":"swap","uuid":"u7","partuuid":"p6"}
      ]},
      {"name":"sdb","kname":"sdb","path":"/dev/sdb","type":"disk","size":16000000000,"rm":true,"pttype":"dos","tran":"usb","serial":"USB1","children":[
        {"name":"sdb1","kname":"sdb1","path":"/dev/sdb1","type":"part","size":2000000000,"fstype":"ext4","uuid":"u8","partuuid":"p7"}]},
      {"name":"sr0","kname":"sr0","path":"/dev/sr0","type":"rom","size":1073741312},
      {"name":"zram0","kname":"zram0","path":"/dev/zram0","type":"disk","size":0}
    ]}"#;

    fn find<'a>(c: &'a [Candidate], kname: &str, kind: TargetKind) -> Option<&'a Candidate> {
        c.iter()
            .find(|c| c.kname.as_deref() == Some(kname) && c.kind == kind)
    }

    #[test]
    fn candidates_for_a_typical_disk() {
        let devs = parse_lsblk_json(SAMPLE).unwrap();
        let c = candidates(&devs, &[], true);
        assert!(find(&c, "sda", TargetKind::DiskHead).unwrap().recommended);
        assert!(find(&c, "sda", TargetKind::BackupGpt).unwrap().recommended);
        let bios = find(&c, "sda1", TargetKind::Raw).unwrap();
        assert!(bios.recommended);
        assert_eq!(bios.suggested_name, "bios-boot");
        let esp = find(&c, "sda2", TargetKind::Files).unwrap();
        assert!(esp.recommended);
        assert_eq!(esp.suggested_name, "esp");
        // Raw companions of the boot filesystems: the strict set.
        let esp_raw = find(&c, "sda2", TargetKind::Raw).unwrap();
        assert!(!esp_raw.recommended && esp_raw.strict);
        assert_eq!(esp_raw.suggested_name, "esp-raw");
        let boot_raw = find(&c, "sda3", TargetKind::Raw).unwrap();
        assert!(boot_raw.strict);
        assert_eq!(boot_raw.suggested_name, "boot!-raw");
        // Nothing else is in the strict set.
        assert_eq!(c.iter().filter(|c| c.strict).count(), 2, "{c:?}");
        let boot = find(&c, "sda3", TargetKind::Files).unwrap();
        assert!(boot.recommended);
        assert_eq!(boot.suggested_name, "boot!");
        assert!(
            find(&c, "sda4", TargetKind::LuksHeader)
                .unwrap()
                .recommended
        );
        // The decrypted mapping is not offered.
        assert!(!c.iter().any(|c| c.kname.as_deref() == Some("dm-0")));
        // A large data filesystem is offered but not recommended.
        assert!(!find(&c, "sda5", TargetKind::Files).unwrap().recommended);
        assert!(find(&c, "sda5", TargetKind::Raw).is_none());
        // Swap has no file mode.
        assert!(find(&c, "sda6", TargetKind::Files).is_none());
        // The removable stick is listed, never recommended.
        assert!(!find(&c, "sdb", TargetKind::DiskHead).unwrap().recommended);
        assert!(find(&c, "sdb", TargetKind::BackupGpt).is_none());
        let stick = find(&c, "sdb1", TargetKind::Files).unwrap();
        assert!(!stick.recommended && !stick.strict);
        assert!(!stick.reason.contains("/boot"), "{}", stick.reason);
        // Optical drives and empty devices are skipped.
        assert!(
            !c.iter()
                .any(|c| matches!(c.kname.as_deref(), Some("sr0" | "zram0")))
        );
        // UEFI variables are offered last and not recommended.
        let last = c.last().unwrap();
        assert_eq!(last.kind, TargetKind::EfiVars);
        assert!(!last.recommended);
        assert!(
            !candidates(&devs, &[], false)
                .iter()
                .any(|c| c.kind == TargetKind::EfiVars)
        );
        // Every suggested name can be turned into a valid target name.
        let store = StoreData::new(0);
        for cand in &c {
            crate::model::validate_name(&store.free_name(&cand.suggested_name)).unwrap();
        }
    }

    #[test]
    fn nothing_is_recommended_on_a_disk_with_mounted_filesystems() {
        let devs = parse_lsblk_json(SAMPLE).unwrap();
        let mounts =
            crate::device::parse_mountinfo("36 1 0:40 / /mnt rw - ext4 /dev/sda5 rw\n").unwrap();
        let c = candidates(&devs, &mounts, false);
        assert!(!c.iter().any(|c| c.recommended || c.strict), "{c:?}");
        // Still listed, so that it can be enrolled on purpose.
        assert!(find(&c, "sda2", TargetKind::Files).is_some());
        let sda = devs.iter().find(|d| d.kname == "sda").unwrap();
        let why = not_recommended_because(&devs, &mounts, sda).unwrap();
        assert!(why.contains("mounted"), "{why}");
        let sdb = devs.iter().find(|d| d.kname == "sdb").unwrap();
        assert!(
            not_recommended_because(&devs, &[], sdb)
                .unwrap()
                .contains("live USB")
        );
        assert!(not_recommended_because(&devs, &[], sda).is_none());
    }

    #[test]
    fn uncovered_boot_material_is_named() {
        let mut devs = parse_lsblk_json(SAMPLE).unwrap();
        let sda = devs.iter().find(|d| d.kname == "sda").unwrap().clone();
        // The large data filesystem could be a big /boot.
        let notes = uncovered_notes(&devs, &sda);
        assert_eq!(notes.len(), 1, "{notes:?}");
        assert!(notes[0].contains("/dev/sda5") && notes[0].contains("enroll /dev/sda5"));
        // An unencrypted LVM physical volume: what is inside is not covered.
        devs.iter_mut().find(|d| d.kname == "sda6").unwrap().fstype = Some("LVM2_member".into());
        let notes = uncovered_notes(&devs, &sda);
        assert!(
            notes
                .iter()
                .any(|n| n.contains("/dev/sda6") && n.contains("NOT covered")),
            "{notes:?}"
        );
        // LVM inside LUKS (Qubes) is encrypted: nothing to say about it.
        devs.iter_mut().find(|d| d.kname == "dm-0").unwrap().fstype = Some("LVM2_member".into());
        assert!(
            !uncovered_notes(&devs, &sda)
                .iter()
                .any(|n| n.contains("dm-0"))
        );
        assert!(
            !uncovered_notes(&devs, &sda)
                .iter()
                .any(|n| n.contains("mapper/root"))
        );
        // A disk with nothing unusual.
        let sdb = devs.iter().find(|d| d.kname == "sdb").unwrap().clone();
        assert!(uncovered_notes(&devs, &sdb).is_empty());
    }

    #[test]
    fn default_kinds() {
        let devs = parse_lsblk_json(SAMPLE).unwrap();
        let by = |k: &str| devs.iter().find(|d| d.kname == k).unwrap();
        assert_eq!(default_kind(by("sda1")).unwrap(), TargetKind::Raw);
        assert_eq!(default_kind(by("sda2")).unwrap(), TargetKind::Files);
        assert_eq!(default_kind(by("sda4")).unwrap(), TargetKind::LuksHeader);
        assert!(
            default_kind(by("sda"))
                .unwrap_err()
                .to_string()
                .contains("--recommended")
        );
        assert!(
            default_kind(by("sda6"))
                .unwrap_err()
                .to_string()
                .contains("--kind raw")
        );
    }

    #[test]
    fn candidates_handle_empty_and_odd_inputs() {
        assert!(candidates(&[], &[], false).is_empty());
        assert_eq!(candidates(&[], &[], true).len(), 1);
        // A partition whose parent is missing from the list is not top-level
        // and is simply not offered.
        let orphan = BlockDevice {
            kname: "sdx1".into(),
            parents: vec!["sdx".into()],
            dev_type: "part".into(),
            size: 10,
            ..Default::default()
        };
        assert!(candidates(&[orphan], &[], false).is_empty());
    }

    fn fake_disk(tmp: &TempDir) -> (FakeSystem, std::path::PathBuf) {
        let disk = tmp.path().join("disk.img");
        fs::write(&disk, testimg::gpt_disk(8192, &[(2048, 8000)])).unwrap();
        let luks = tmp.path().join("luks.img");
        fs::write(&luks, testimg::luks2_device(4 << 20, 1 << 20)).unwrap();
        let sys = FakeSystem::new(vec![
            BlockDevice {
                kname: "sda".into(),
                path: disk.clone(),
                dev_type: "disk".into(),
                serial: Some("S".into()),
                pttype: Some("gpt".into()),
                ..Default::default()
            },
            BlockDevice {
                kname: "sda1".into(),
                path: luks,
                parents: vec!["sda".into()],
                dev_type: "part".into(),
                fstype: Some("crypto_LUKS".into()),
                uuid: Some("luks-uuid".into()),
                partuuid: Some("p1".into()),
                ..Default::default()
            },
        ]);
        (sys, disk)
    }

    #[test]
    fn enroll_checks_kind_against_device() {
        let tmp = TempDir::new("ops-kind");
        let (sys, _) = fake_disk(&tmp);
        // Disk-level kinds need a whole disk.
        let e = prepare_enroll_spec(&sys, Some("sda1"), TargetKind::DiskHead).unwrap_err();
        assert_eq!(e.kind(), ErrorKind::Usage);
        // File mode needs a supported filesystem.
        let e = prepare_enroll_spec(&sys, Some("sda1"), TargetKind::Files).unwrap_err();
        assert_eq!(e.kind(), ErrorKind::Unsupported);
        // LUKS header on something that is not LUKS.
        assert!(prepare_enroll_spec(&sys, Some("sda"), TargetKind::LuksHeader).is_err());
        // efivars takes no device and needs UEFI.
        assert!(prepare_enroll_spec(&sys, Some("sda"), TargetKind::EfiVars).is_err());
        assert!(prepare_enroll_spec(&sys, None, TargetKind::EfiVars).is_err());
        assert!(prepare_enroll_spec(&sys, None, TargetKind::Raw).is_err());
        assert!(prepare_enroll_spec(&sys, Some("nope"), TargetKind::Raw).is_err());
        // The valid ones work.
        let p = prepare_enroll_spec(&sys, Some("sda1"), TargetKind::LuksHeader).unwrap();
        let Measurement::Raw(r) = &p.measurement else {
            panic!()
        };
        assert_eq!(r.length, 1 << 20);
        assert_eq!(p.suggested_name, "luks-header");
        let p = prepare_enroll_spec(&sys, Some("sda"), TargetKind::DiskHead).unwrap();
        assert!(p.locator.whole_disk);
        assert!(p.warnings.is_empty());
    }

    #[test]
    fn enroll_refuses_what_verification_could_not_tell_apart() {
        let tmp = TempDir::new("ops-dup");
        let (sys, _) = fake_disk(&tmp);
        let mut twin = sys.devices.lock().unwrap()[1].clone();
        twin.kname = "sdb1".into();
        twin.partuuid = Some("p-other".into());
        twin.parents = vec![];
        sys.devices.lock().unwrap().push(twin);
        // The LUKS UUID is carried by a second device: verification would
        // report the target as ambiguous every time, so it is not enrolled.
        let e = prepare_enroll_spec(&sys, Some("sda1"), TargetKind::LuksHeader).unwrap_err();
        assert_eq!(e.kind(), ErrorKind::Ambiguous, "{e}");
        assert!(e.to_string().contains("cannot be enrolled"), "{e}");
        assert!(e.to_string().contains("also carried by"), "{e}");
        sys.devices.lock().unwrap().pop();
        prepare_enroll_spec(&sys, Some("sda1"), TargetKind::LuksHeader).unwrap();
    }

    #[test]
    fn enrolled_as_finds_the_target_measuring_a_device() {
        let tmp = TempDir::new("ops-enrolled-as");
        let (sys, _) = fake_disk(&tmp);
        let mut store = StoreData::new(0);
        prepare_enroll_spec(&sys, Some("sda1"), TargetKind::LuksHeader)
            .unwrap()
            .enroll_into(&mut store, Some("luks"), 1)
            .unwrap();
        let listing = Listing::take(&sys).unwrap();
        let sda1 = listing.find("sda1").unwrap();
        let sda = listing.find("sda").unwrap();
        let found = enrolled_as(
            &store.targets,
            &listing.devices,
            Some(sda1),
            TargetKind::LuksHeader,
        );
        assert_eq!(found.map(|t| t.name.as_str()), Some("luks"));
        assert!(
            enrolled_as(
                &store.targets,
                &listing.devices,
                Some(sda1),
                TargetKind::Raw
            )
            .is_none()
        );
        assert!(
            enrolled_as(
                &store.targets,
                &listing.devices,
                Some(sda),
                TargetKind::LuksHeader
            )
            .is_none()
        );
    }

    #[test]
    fn accept_candidate_follows_a_moved_first_partition() {
        let tmp = TempDir::new("ops-accept");
        let (sys, disk) = fake_disk(&tmp);
        let c = AtomicBool::new(false);
        let np = |_: u64, _: u64| {};
        let p = prepare_enroll_spec(&sys, Some("sda"), TargetKind::DiskHead).unwrap();
        let mut store = StoreData::new(0);
        p.enroll_into(&mut store, Some("head"), 1).unwrap();

        // Nothing changed: the candidate equals the baseline.
        let cand = prepare_accept(&sys, store.find("head").unwrap(), &np, &c).unwrap();
        assert!(cand.diff.is_none());

        // Repartitioned: first partition now starts at sector 1024.
        fs::write(&disk, testimg::gpt_disk(8192, &[(1024, 8000)])).unwrap();
        let cand = prepare_accept(&sys, store.find("head").unwrap(), &np, &c).unwrap();
        let Some(Diff::Raw(d)) = &cand.diff else {
            panic!("expected raw diff");
        };
        assert_eq!(d.region, Some(((0, 2048 * 512), (0, 1024 * 512))));
        assert!(!d.comparable);
        // Accepting stores exactly the reviewed measurement.
        store
            .accept_baseline("head", cand.measurement.clone(), 2)
            .unwrap();
        assert_eq!(store.find("head").unwrap().baseline, cand.measurement);
        let cand = prepare_accept(&sys, store.find("head").unwrap(), &np, &c).unwrap();
        assert!(cand.diff.is_none());
    }

    #[test]
    fn accept_fails_closed_when_the_target_cannot_be_measured() {
        let tmp = TempDir::new("ops-accept-err");
        let (sys, disk) = fake_disk(&tmp);
        let c = AtomicBool::new(false);
        let np = |_: u64, _: u64| {};
        let p = prepare_enroll_spec(&sys, Some("sda"), TargetKind::DiskHead).unwrap();
        let mut store = StoreData::new(0);
        p.enroll_into(&mut store, Some("head"), 1).unwrap();
        fs::remove_file(&disk).unwrap();
        assert!(prepare_accept(&sys, store.find("head").unwrap(), &np, &c).is_err());
        sys.devices.lock().unwrap().clear();
        let e = prepare_accept(&sys, store.find("head").unwrap(), &np, &c).unwrap_err();
        assert_eq!(e.kind(), ErrorKind::NotFound);
    }

    #[test]
    fn store_location_warning_detects_volatile_filesystems() {
        use crate::device::MountEntry;
        use crate::system::FakeSystem;
        let m = |point: &str, fstype: &str| MountEntry {
            maj_min: (0, 1),
            mount_point: point.as_bytes().to_vec(),
            options: vec!["rw".into()],
            fstype: fstype.into(),
            source: b"none".to_vec(),
            super_options: vec!["rw".into()],
        };
        let sys = FakeSystem::new(vec![]);
        let tmp = std::env::temp_dir();
        let tmp = std::fs::canonicalize(&tmp).unwrap();
        let store = tmp.join("bw-nonexistent-dir").join("x.store");
        *sys.mounts.lock().unwrap() = vec![m("/", "ext4"), m(tmp.to_str().unwrap(), "tmpfs")];
        assert!(
            store_location_warning(&sys, &store)
                .unwrap()
                .contains("LOST")
        );
        *sys.mounts.lock().unwrap() = vec![m("/", "overlay")];
        assert!(
            store_location_warning(&sys, &store)
                .unwrap()
                .contains("persistence")
        );
        *sys.mounts.lock().unwrap() = vec![m("/", "tmpfs"), m(tmp.to_str().unwrap(), "vfat")];
        assert!(store_location_warning(&sys, &store).is_none());
        *sys.mounts.lock().unwrap() = vec![];
        assert!(store_location_warning(&sys, &store).is_none());
    }
}
