//! Measuring a target through the [`System`] boundary.

use crate::device::{self, BlockDevice, MountEntry, SUPPORTED_FILESYSTEMS};
use crate::error::{Error, ErrorKind, Result};
use crate::layout::{self, RawPlan};
use crate::manifest::{WalkOptions, walk_tree};
use crate::model::{Measurement, Target, TargetKind};
use crate::raw::{self, RawMeasurement};
use crate::system::{Listing, System};
use std::sync::atomic::AtomicBool;

/// Everything a measurement needs.
pub struct MeasureCtx<'a> {
    pub sys: &'a dyn System,
    /// The devices and mounts the target was resolved in.
    pub listing: &'a Listing,
    /// Called with (bytes done, bytes total).
    pub progress: &'a (dyn Fn(u64, u64) + Sync),
    pub cancel: &'a AtomicBool,
}

/// A completed measurement plus things the user should be told.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Measured {
    pub measurement: Measurement,
    /// Notes about how the measurement was taken (not trust problems).
    pub warnings: Vec<String>,
}

/// Result of measuring for verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VerifyMeasurement {
    /// The target was measured completely.
    Measured(Measured),
    /// The device changed size so that the baseline's region can no longer
    /// be read at the same place. This is a definite difference.
    SizeChanged { old: u64, new: u64 },
}

fn mount_point_list(mounts: &[&MountEntry]) -> String {
    mounts
        .iter()
        .map(|m| crate::util::escape_bytes(&m.mount_point))
        .collect::<Vec<_>>()
        .join(", ")
}

fn measure_files(ctx: &MeasureCtx<'_>, dev: &BlockDevice) -> Result<Measured> {
    if let Some(reason) = &dev.probe_error {
        return Err(Error::new(
            ErrorKind::Unsupported,
            format!(
                "{}: {reason}. Refusing file mode; inspect the device, or use a raw target",
                dev.path.display()
            ),
        ));
    }
    // The direct probe found a partition table inside this partition (a
    // whole disk naturally has one). Linux ignores it; a boot loader may
    // follow it to a filesystem that file mode never sees.
    if !dev.is_top_level()
        && let Some(pt) = &dev.pttype
    {
        return Err(hidden_partition_table(dev, Some(pt)));
    }
    let fstype = dev.fstype.as_deref().ok_or_else(|| {
        Error::new(
            ErrorKind::Unsupported,
            format!("no filesystem detected on {}", dev.path.display()),
        )
    })?;
    if !SUPPORTED_FILESYSTEMS.contains(&fstype) {
        return Err(Error::new(
            ErrorKind::Unsupported,
            format!(
                "filesystem type '{}' on {} is not supported in file mode (supported: {}); \
                 use a raw target instead",
                crate::util::sanitize(fstype),
                dev.path.display(),
                SUPPORTED_FILESYSTEMS.join(", ")
            ),
        ));
    }
    let fs_uuid = dev.uuid.clone().ok_or_else(|| {
        Error::new(
            ErrorKind::Unsupported,
            format!("filesystem on {} has no UUID", dev.path.display()),
        )
    })?;

    let mut warnings = Vec::new();
    let existing = device::mounts_of(dev, &ctx.listing.mounts);
    let writable: Vec<&MountEntry> = existing
        .iter()
        .copied()
        .filter(|m| m.superblock_writable())
        .collect();
    if !writable.is_empty() {
        return Err(Error::new(
            ErrorKind::Mount,
            format!(
                "{} is mounted read-write at {}. It cannot be measured safely while something \
                 may be writing to it. Run BootWarden from the live USB, not from the system \
                 installed on this disk; on the live USB, unmount it first (umount {})",
                dev.path.display(),
                mount_point_list(&writable),
                dev.path.display()
            ),
        ));
    }
    if !existing.is_empty() {
        warnings.push(format!(
            "{} was already mounted read-only at {}; whoever mounted it may have replayed its journal",
            dev.path.display(),
            mount_point_list(&existing)
        ));
    }

    // Mount, walk and unmount on a short-lived thread. The private mount
    // namespace the mount is made in belongs to the thread that creates it,
    // so this keeps the calling thread (the main thread of the command line)
    // in the system's namespace: later reads of the mount table see the
    // system's current mounts rather than a private snapshot. It also ends
    // the namespace, and any mount whose cleanup failed, with the thread.
    let (walked, tree_warnings, closed) = std::thread::scope(|s| {
        s.spawn(|| -> Result<_> {
            let tree = ctx.sys.mount_readonly(dev, fstype)?;
            let walked = walk_tree(
                tree.root(),
                WalkOptions {
                    same_device: tree.same_device(),
                    ..WalkOptions::default()
                },
                ctx.progress,
                ctx.cancel,
            );
            let tree_warnings = tree.warnings();
            Ok((walked, tree_warnings, tree.close()))
        })
        .join()
        .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
    })?;
    warnings.extend(tree_warnings);
    let manifest = walked?;
    if let Err(e) = closed {
        warnings.push(format!("cleanup after measuring was incomplete: {e}"));
    }
    Ok(Measured {
        measurement: Measurement::Files {
            fstype: fstype.to_owned(),
            fs_uuid,
            manifest,
        },
        warnings,
    })
}

/// The refusal of file mode for a filesystem that also carries a partition
/// table (`pt`, if its type is known).
pub(crate) fn hidden_partition_table(dev: &BlockDevice, pt: Option<&str>) -> Error {
    Error::new(
        ErrorKind::Unsupported,
        format!(
            "{} holds a partition table{} besides its filesystem. Linux ignores it, but a boot \
             loader may follow it to a filesystem that file mode never sees. Normal installers \
             do not create this: treat it as tampering unless you know why it is there, and do \
             not enroll this filesystem again to get past it. A raw target on this partition \
             measures every byte",
            dev.path.display(),
            pt.map(|p| format!(" ({})", crate::util::sanitize(p)))
                .unwrap_or_default()
        ),
    )
}

/// Derive the region to measure from the device's current content.
fn fresh_plan(
    kind: TargetKind,
    f: &mut std::fs::File,
    size: u64,
    dev: &BlockDevice,
) -> Result<RawPlan> {
    match kind {
        TargetKind::Raw => layout::plan_whole(size),
        TargetKind::DiskHead => layout::plan_disk_head(f, size, dev.log_sec),
        TargetKind::BackupGpt => layout::plan_backup_gpt(f, size, dev.log_sec),
        TargetKind::LuksHeader => layout::plan_luks_header(f, size),
        TargetKind::Files | TargetKind::EfiVars => {
            Err(Error::new(ErrorKind::Usage, "not a raw target kind"))
        }
    }
}

fn measure_raw_fresh(
    ctx: &MeasureCtx<'_>,
    kind: TargetKind,
    dev: &BlockDevice,
) -> Result<Measured> {
    if kind.needs_whole_disk() && !dev.is_top_level() {
        return Err(Error::new(
            ErrorKind::Usage,
            format!(
                "a {} target needs a whole disk, but {} is a partition or mapped device",
                kind.name(),
                dev.path.display()
            ),
        ));
    }
    let mut f = ctx.sys.open_device(dev)?;
    let size = raw::device_size(&mut f)?;
    let plan = fresh_plan(kind, &mut f, size, dev)
        .map_err(|e| e.context(format!("{}", dev.path.display())))?;
    let m = raw::measure_raw(&mut f, &plan, ctx.progress, ctx.cancel)?;
    Ok(Measured {
        measurement: Measurement::Raw(m),
        warnings: Vec::new(),
    })
}

fn measure_raw_against(
    ctx: &MeasureCtx<'_>,
    kind: TargetKind,
    dev: &BlockDevice,
    baseline: &RawMeasurement,
) -> Result<VerifyMeasurement> {
    let mut f = ctx.sys.open_device(dev)?;
    let size = raw::device_size(&mut f)?;
    let plan = baseline.plan();
    if size != baseline.device_size {
        // The backup GPT is anchored to the end of the disk, so any size
        // change moves it. For the other kinds the region can still be read
        // if it fits; the size difference itself is then part of the diff.
        let fits = plan
            .offset
            .checked_add(plan.length)
            .is_some_and(|end| end <= size);
        if kind == TargetKind::BackupGpt || !fits {
            return Ok(VerifyMeasurement::SizeChanged {
                old: baseline.device_size,
                new: size,
            });
        }
    }
    let m = raw::measure_raw(&mut f, &plan, ctx.progress, ctx.cancel)?;
    Ok(VerifyMeasurement::Measured(Measured {
        measurement: Measurement::Raw(m),
        warnings: Vec::new(),
    }))
}

fn measure_efi(ctx: &MeasureCtx<'_>) -> Result<Measured> {
    let dir = ctx.sys.efivars_dir().ok_or_else(|| {
        Error::new(
            ErrorKind::Measure,
            "UEFI variables are not available: this system was not booted in UEFI mode, \
             or efivarfs is not mounted",
        )
    })?;
    Ok(Measured {
        measurement: Measurement::EfiVars {
            manifest: crate::efivars::measure_efivars(&dir)?,
        },
        warnings: Vec::new(),
    })
}

/// Take a new measurement of `dev` as a target of `kind`, deciding the
/// region to read from the device's current content. Used when enrolling
/// and when preparing a new baseline.
pub fn measure_fresh(
    ctx: &MeasureCtx<'_>,
    kind: TargetKind,
    dev: Option<&BlockDevice>,
) -> Result<Measured> {
    let need_dev = || {
        dev.ok_or_else(|| {
            Error::new(
                ErrorKind::Usage,
                format!("a {} target needs a device", kind.name()),
            )
        })
    };
    match kind {
        TargetKind::Files => measure_files(ctx, need_dev()?),
        TargetKind::EfiVars => measure_efi(ctx),
        _ => measure_raw_fresh(ctx, kind, need_dev()?),
    }
}

/// Find the device of a target. `None` for targets without a device.
pub fn resolve_target<'a>(
    devices: &'a [BlockDevice],
    target: &Target,
) -> Result<Option<&'a BlockDevice>> {
    if target.kind == TargetKind::EfiVars {
        return Ok(None);
    }
    target.locator.resolve(devices).map(Some)
}

/// Measure a target the same way its baseline was measured.
pub fn measure_for_verify(ctx: &MeasureCtx<'_>, target: &Target) -> Result<VerifyMeasurement> {
    let dev = resolve_target(&ctx.listing.devices, target)?;
    match (&target.baseline, dev) {
        (Measurement::Files { .. }, Some(dev)) => {
            measure_files(ctx, dev).map(VerifyMeasurement::Measured)
        }
        (Measurement::Raw(base), Some(dev)) => measure_raw_against(ctx, target.kind, dev, base),
        (Measurement::EfiVars { .. }, None) => measure_efi(ctx).map(VerifyMeasurement::Measured),
        _ => Err(Error::new(
            ErrorKind::Measure,
            "target and baseline are inconsistent",
        )),
    }
}
