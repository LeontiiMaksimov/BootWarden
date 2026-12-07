//! Verification: measure every target, compare with its baseline, and
//! produce a verdict.
//!
//! The rules, in one place:
//!
//! * A target is `MATCH` only if it was measured completely and the
//!   measurement equals the baseline exactly.
//! * Any difference is `MISMATCH`.
//! * Anything that prevents a complete measurement (missing device,
//!   ambiguous identity, mount failure, read error, interruption) is
//!   `ERROR`. An error is never reported as a match.
//! * The overall result is `MATCH` only if every enrolled target was
//!   checked and matched, and there is at least one. A run over a subset of
//!   the targets is at best a `PARTIAL MATCH`, which is not a match.
//! * Nothing in this module can modify a baseline. It only reads targets.

use crate::device::{self, BlockDevice, MountEntry};
use crate::diff::{Change, diff_manifests, summarize};
use crate::error::ErrorKind;
use crate::measure::{MeasureCtx, VerifyMeasurement, measure_for_verify, resolve_target};
use crate::model::{Measurement, Overall, ResultCode, Target, TargetKind, VerifyRecord};
use crate::raw::{RawDiff, diff_raw};
use crate::system::{Listing, System};
use std::sync::atomic::{AtomicBool, Ordering};

/// Exit code: every target matched.
pub const EXIT_MATCH: i32 = 0;
/// Exit code: at least one target differs from its baseline.
pub const EXIT_MISMATCH: i32 = 1;
/// Exit code: invalid command line.
pub const EXIT_USAGE: i32 = 2;
/// Exit code: not verified (error, incomplete, nothing to verify, untrusted
/// environment) or another operational failure.
pub const EXIT_ERROR: i32 = 3;
/// Exit code: the store could not be opened.
pub const EXIT_STORE: i32 = 4;
/// Exit code: interrupted by a signal.
pub const EXIT_INTERRUPTED: i32 = 130;

/// How a measurement differs from a baseline.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Diff {
    /// Filesystem measured in file mode.
    Files {
        fstype: Option<(String, String)>,
        fs_uuid: Option<(String, String)>,
        changes: Vec<Change>,
    },
    /// Raw region, measured.
    Raw(RawDiff),
    /// Raw region that could not be read at its old place because the device
    /// changed size.
    RawSizeChanged { old: u64, new: u64 },
    /// UEFI variables.
    EfiVars { changes: Vec<Change> },
    /// Baseline and measurement are of different shapes.
    Shape,
}

impl Diff {
    /// Short summary, for one-line listings.
    pub fn summary(&self) -> String {
        let count = |changes: &[Change], noun: &str| {
            let (a, r, m) = summarize(changes);
            let parts: Vec<String> = [(a, "added"), (r, "removed"), (m, "modified")]
                .into_iter()
                .filter(|(n, _)| *n > 0)
                .map(|(n, what)| format!("{n} {what}"))
                .collect();
            if parts.is_empty() {
                format!("no {noun} changed")
            } else {
                format!("{} ({noun})", parts.join(", "))
            }
        };
        match self {
            Self::Files {
                fstype,
                fs_uuid,
                changes,
            } => {
                let mut s = count(changes, "files and directories");
                if fstype.is_some() {
                    s.push_str(", filesystem type changed");
                }
                if fs_uuid.is_some() {
                    s.push_str(", filesystem UUID changed");
                }
                s
            }
            Self::Raw(d) => {
                if d.device_size.is_some() && d.sha256.is_none() {
                    "device size changed".to_owned()
                } else if d.comparable {
                    crate::util::count(
                        d.changed_ranges(),
                        "changed byte range",
                        "changed byte ranges",
                    )
                } else {
                    "region changed".to_owned()
                }
            }
            Self::RawSizeChanged { .. } => "device size changed".to_owned(),
            Self::EfiVars { changes } => count(changes, "variables"),
            Self::Shape => "measurement type changed".to_owned(),
        }
    }

    /// Every difference, one or more lines each. Safe to print. With
    /// `digests`, file digests and region SHA-256 values are included (for
    /// comparison with `sha256sum`); without, only what changed and sizes.
    pub fn lines(&self, digests: bool) -> Vec<String> {
        match self {
            Self::Files {
                fstype,
                fs_uuid,
                changes,
            } => {
                let mut out = Vec::new();
                if let Some((o, n)) = fstype {
                    out.push(format!(
                        "filesystem type changed: {} -> {}",
                        crate::util::sanitize(o),
                        crate::util::sanitize(n)
                    ));
                }
                if let Some((o, n)) = fs_uuid {
                    out.push(format!(
                        "filesystem UUID changed: {} -> {}",
                        crate::util::sanitize(o),
                        crate::util::sanitize(n)
                    ));
                }
                out.extend(changes.iter().flat_map(|c| c.lines(digests)));
                out
            }
            Self::Raw(d) => d.describe(digests),
            Self::RawSizeChanged { old, new } => vec![format!(
                "device size changed: {old} -> {new} bytes; the measured region is no longer \
                 at the same place"
            )],
            Self::EfiVars { changes } => changes.iter().flat_map(|c| c.lines(digests)).collect(),
            Self::Shape => vec!["the kind of measurement differs from the baseline".to_owned()],
        }
    }
}

/// Compare a measurement with a baseline. `None` exactly when they are
/// equal.
pub fn compare(baseline: &Measurement, current: &Measurement) -> Option<Diff> {
    if baseline == current {
        return None;
    }
    Some(match (baseline, current) {
        (
            Measurement::Files {
                fstype: of,
                fs_uuid: ou,
                manifest: om,
            },
            Measurement::Files {
                fstype: nf,
                fs_uuid: nu,
                manifest: nm,
            },
        ) => Diff::Files {
            fstype: (of != nf).then(|| (of.clone(), nf.clone())),
            fs_uuid: (ou != nu).then(|| (ou.clone(), nu.clone())),
            changes: diff_manifests(om, nm),
        },
        (Measurement::Raw(o), Measurement::Raw(n)) => match diff_raw(o, n) {
            Some(d) => Diff::Raw(d),
            None => Diff::Shape,
        },
        (Measurement::EfiVars { manifest: om }, Measurement::EfiVars { manifest: nm }) => {
            Diff::EfiVars {
                changes: diff_manifests(om, nm),
            }
        }
        _ => Diff::Shape,
    })
}

/// Verdict for one target.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Measured completely and equal to the baseline.
    Match,
    /// Measured (or definitely changed) and different from the baseline.
    Mismatch(Diff),
    /// Could not be measured completely.
    Error { kind: ErrorKind, message: String },
}

impl Verdict {
    /// The code recorded in the store.
    pub fn code(&self) -> ResultCode {
        match self {
            Self::Match => ResultCode::Match,
            Self::Mismatch(_) => ResultCode::Mismatch,
            Self::Error { .. } => ResultCode::Error,
        }
    }
}

/// Result of verifying one target.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TargetReport {
    pub target_id: u32,
    pub name: String,
    pub kind: TargetKind,
    /// The device that was measured, if one was found.
    pub device: Option<String>,
    pub verdict: Verdict,
    /// Notes about how the measurement was taken.
    pub warnings: Vec<String>,
    /// Reasons the environment cannot be trusted for this target.
    pub untrusted: Vec<String>,
    /// The measurement, when one was completed.
    pub measurement: Option<Measurement>,
    /// For a raw target that differs: the name of a files target on the
    /// same device that matched. Its files are unchanged as Linux sees
    /// them; what changed lies outside their content.
    pub files_match: Option<String>,
}

impl TargetReport {
    /// What a raw mismatch whose files matched means, one sentence. Safe to
    /// print.
    pub fn files_match_note(&self) -> Option<String> {
        self.files_match.as_ref().map(|f| {
            format!(
                "The files of this filesystem all match (target '{f}'): no file was changed, \
                 added or removed as Linux sees it. The change is in filesystem metadata, free \
                 space, or data only a boot loader's own driver reads; a read-write mount of \
                 ext4 changes it every time."
            )
        })
    }
}

/// Result of a verification run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    pub targets: Vec<TargetReport>,
    pub overall: Overall,
    /// Number of targets enrolled in the store (the run may cover fewer).
    pub enrolled: usize,
    /// True if the run was cut short by a signal or by the user.
    pub interrupted: bool,
    /// Disks attached to the machine that no enrolled target is on, other
    /// than the one the live system runs from (see [`unwatched_disks`]),
    /// as descriptions safe to print. Filled in only for a run that matched
    /// every enrolled target: it is what keeps such a run from being a
    /// plain `MATCH`.
    pub unwatched_disks: Vec<String>,
}

impl Report {
    /// True if any target was measured from an environment that cannot be
    /// trusted, or a disk that nothing checks is attached.
    pub fn untrusted(&self) -> bool {
        self.targets.iter().any(|t| !t.untrusted.is_empty()) || !self.unwatched_disks.is_empty()
    }

    /// True if a filesystem of a disk under test is mounted.
    fn disk_in_use(&self) -> bool {
        self.targets.iter().any(|t| !t.untrusted.is_empty())
    }

    /// What to write into the store.
    pub fn records(&self) -> Vec<VerifyRecord> {
        self.targets
            .iter()
            .map(|t| VerifyRecord {
                target_id: t.target_id,
                result: t.verdict.code(),
            })
            .collect()
    }

    /// Process exit code for this report.
    pub fn exit_code(&self, allow_untrusted: bool) -> i32 {
        if self.interrupted {
            return EXIT_INTERRUPTED;
        }
        match self.overall {
            Overall::Mismatch => EXIT_MISMATCH,
            Overall::Incomplete => EXIT_ERROR,
            Overall::Match => {
                if self.untrusted() && !allow_untrusted {
                    EXIT_ERROR
                } else {
                    EXIT_MATCH
                }
            }
        }
    }

    /// The overall result to record in the store. A match measured while
    /// the disk was in use is not a verified match, so it is recorded as
    /// not verified, whatever the exit code.
    pub fn recorded_overall(&self) -> Overall {
        if self.overall == Overall::Match && self.untrusted() {
            Overall::Incomplete
        } else {
            self.overall
        }
    }

    /// Record this run in the store data: counters, per-target results and
    /// an event that carries the title the user was shown.
    pub fn record_into(&self, data: &mut crate::model::StoreData, now: u64) {
        data.record_verification_as(
            &self.records(),
            self.recorded_overall(),
            self.headline().title,
            now,
        );
    }

    /// Distinct reasons, over all targets, why the run cannot be trusted.
    pub fn untrusted_reasons(&self) -> Vec<String> {
        let mut out: Vec<String> = Vec::new();
        for r in self.targets.iter().flat_map(|t| &t.untrusted) {
            if !out.contains(r) {
                out.push(r.clone());
            }
        }
        for d in &self.unwatched_disks {
            out.push(format!(
                "disk {d} is attached, but no enrolled target is on it. The firmware could boot \
                 it instead of the disk that was checked"
            ));
        }
        out
    }

    fn names_where(&self, f: fn(&Verdict) -> bool) -> Vec<&str> {
        self.targets
            .iter()
            .filter(|t| f(&t.verdict))
            .map(|t| t.name.as_str())
            .collect()
    }

    /// The headline shown on the command line.
    pub fn headline(&self) -> Headline {
        self.headline_for(Interface::Cli)
    }

    /// The headline shown to the user: the overall result, one sentence on
    /// what it means, what to do next (in the words of `ui`), and for a
    /// mismatch what legitimately changes each kind of target that differs.
    pub fn headline_for(&self, ui: Interface) -> Headline {
        use crate::util::count;
        let cli = ui == Interface::Cli;
        let pick = |c: &str, t: &str| if cli { c.to_owned() } else { t.to_owned() };
        let n = self.targets.len();
        let mismatched = self.names_where(|v| matches!(v, Verdict::Mismatch(_)));
        let failed = self.names_where(|v| matches!(v, Verdict::Error { .. }));
        let unchecked = self.enrolled.saturating_sub(n);
        const NO_PASSPHRASE: &str = "Do NOT type your disk passphrase on this machine.";
        let mut causes = Vec::new();
        let (level, title, text, advice) = match self.overall {
            Overall::Mismatch => {
                let mut text = format!(
                    "{} of {} {} from the baseline: {}.",
                    mismatched.len(),
                    count(n, "target", "targets"),
                    if mismatched.len() == 1 {
                        "differs"
                    } else {
                        "differ"
                    },
                    mismatched.join(", ")
                );
                if !failed.is_empty() {
                    text.push_str(&format!(
                        " {} could not be measured: {}.",
                        count(failed.len(), "target", "targets"),
                        failed.join(", ")
                    ));
                }
                let mut kinds: Vec<TargetKind> = Vec::new();
                for t in &self.targets {
                    if matches!(t.verdict, Verdict::Mismatch(_)) && !kinds.contains(&t.kind) {
                        kinds.push(t.kind);
                    }
                }
                causes = kinds
                    .into_iter()
                    .map(|k| {
                        format!(
                            "A {} target changes when {}.",
                            k.name(),
                            k.legitimate_changes()
                        )
                    })
                    .collect();
                let raw_only: Vec<&TargetReport> = self
                    .targets
                    .iter()
                    .filter(|t| t.files_match.is_some())
                    .collect();
                let advice = if failed.is_empty() && raw_only.len() == mismatched.len() {
                    // Only raw targets differ, and the files on the same
                    // filesystems match: say exactly that, and the one cause
                    // to look for, without making it sound harmless.
                    text.push_str(&format!(
                        " Only raw bytes differ: the files on the same {} match ({}). That rules \
                         out a replaced, added or removed file as Linux sees it, but not a \
                         crafted filesystem that shows the boot loader other files, which is \
                         what the raw {} there to catch.",
                        if raw_only.len() == 1 {
                            "filesystem"
                        } else {
                            "filesystems"
                        },
                        raw_only
                            .iter()
                            .filter_map(|t| t.files_match.as_deref())
                            .collect::<Vec<_>>()
                            .join(", "),
                        if raw_only.len() == 1 {
                            "target is"
                        } else {
                            "targets are"
                        }
                    ));
                    let names = mismatched.join(" ");
                    vec![
                        "Do NOT type your disk passphrase until you can explain this change."
                            .to_owned(),
                        format!(
                            "If the installed system mounts this filesystem read-write, that \
                             causes this on every boot and the raw target protects nothing: make \
                             the mount read-only (README: \"Harden the installed system\"), then \
                             {}; or remove the raw target and rely on file mode.",
                            if cli {
                                format!(
                                    "store the current state once (`bootwarden accept {names}`)"
                                )
                            } else {
                                "accept the current state once (select it, press a)".to_owned()
                            }
                        ),
                        "If it is mounted read-only and you did not update, nothing should have \
                         written to it: assume the machine was tampered with (README: \"What to \
                         do on a mismatch\")."
                            .to_owned(),
                    ]
                } else {
                    vec![
                        NO_PASSPHRASE.to_owned(),
                        pick(
                            "If you made every one of these changes yourself, review them with \
                             `bootwarden diff NAME` and store them with `bootwarden accept NAME`.",
                            "If you made every change yourself: select the target, press Enter \
                             to review it and a to accept it.",
                        ),
                        "If you cannot explain every change, assume the machine was tampered \
                         with (README: \"What to do on a mismatch\")."
                            .to_owned(),
                    ]
                };
                (Level::Bad, "MISMATCH", text, advice)
            }
            Overall::Incomplete
                if n > 0 && failed.is_empty() && !self.interrupted && unchecked > 0 =>
            {
                (
                    Level::Warn,
                    "PARTIAL MATCH",
                    format!(
                        "The {} you named equal their baselines, but {} enrolled {} NOT checked. \
                         This is not a verification of the machine.",
                        count(n, "target", "targets"),
                        unchecked,
                        if unchecked == 1 {
                            "target was"
                        } else {
                            "targets were"
                        }
                    ),
                    vec![
                        NO_PASSPHRASE.to_owned(),
                        pick(
                            "Run `bootwarden verify` without target names to check everything.",
                            "Press v to verify every target.",
                        ),
                    ],
                )
            }
            Overall::Incomplete => {
                let (text, next) = if n == 0 {
                    (
                        "No targets were verified. Nothing is known about this machine.".to_owned(),
                        pick(
                            "Enroll targets first: `bootwarden devices`, then `bootwarden enroll \
                             --recommended DISK`.",
                            "Press e to enroll targets first.",
                        ),
                    )
                } else if self.interrupted {
                    (
                        "Verification was interrupted. Nothing is known about the targets that \
                         were not finished."
                            .to_owned(),
                        pick(
                            "Run `bootwarden verify` again and let it finish.",
                            "Press v to verify again and let it finish.",
                        ),
                    )
                } else {
                    (
                        format!(
                            "{} of {} could not be measured: {}. Nothing is known about {}.",
                            failed.len(),
                            count(n, "target", "targets"),
                            failed.join(", "),
                            if failed.len() == 1 { "it" } else { "them" }
                        ),
                        pick(
                            "Read the ERROR lines for the cause (disk not connected, a \
                             filesystem on it mounted, device changed), fix it and run \
                             `bootwarden verify` again.",
                            "Select the target and press Enter for the cause (disk not \
                             connected, a filesystem on it mounted, device changed), fix it and \
                             press v.",
                        ),
                    )
                };
                let mut advice = vec![NO_PASSPHRASE.to_owned(), next];
                if !failed.is_empty() && !self.interrupted {
                    advice.push(
                        "Do not remove and re-enroll a target to get rid of an error: a new \
                         baseline trusts whatever is on the disk now, including tampering."
                            .to_owned(),
                    );
                }
                (Level::Bad, "NOT VERIFIED", text, advice)
            }
            Overall::Match if self.disk_in_use() => (
                Level::Warn,
                "MATCH, BUT NOT TRUSTWORTHY",
                "All measurements equal their baselines, but the disk under test has mounted \
                 filesystems, so this system may be running from it. A compromised system can \
                 fake this result."
                    .to_owned(),
                vec![
                    NO_PASSPHRASE.to_owned(),
                    pick(
                        "Unmount every filesystem of the disk under test (listed above) or boot \
                         the live USB, then run `bootwarden verify` again.",
                        "Unmount every filesystem of the disk under test (see the target's \
                         details) or boot the live USB, then press v.",
                    ),
                ],
            ),
            Overall::Match if self.untrusted() => (
                Level::Warn,
                "MATCH, BUT NOT TRUSTWORTHY",
                format!(
                    "All measurements equal their baselines, but {} that BootWarden does not \
                     check {} attached: {}. The firmware could boot {} instead of the disk that \
                     was checked.",
                    count(self.unwatched_disks.len(), "disk", "disks"),
                    if self.unwatched_disks.len() == 1 {
                        "is"
                    } else {
                        "are"
                    },
                    self.unwatched_disks.join("; "),
                    if self.unwatched_disks.len() == 1 {
                        "it"
                    } else {
                        "one of them"
                    },
                ),
                vec![
                    NO_PASSPHRASE.to_owned(),
                    "Disconnect every disk that is not part of this machine (a USB stick or \
                     disk you did not plug in yourself is a warning sign in itself)."
                        .to_owned(),
                    pick(
                        "If such a disk belongs to this machine, enroll it too (`bootwarden \
                         enroll --recommended DISK`, or `bootwarden enroll --kind disk-head \
                         DISK`), then run `bootwarden verify` again.",
                        "If such a disk belongs to this machine, enroll it too (press e), then \
                         press v.",
                    ),
                ],
            ),
            Overall::Match => (
                Level::Good,
                "MATCH",
                format!(
                    "All {} measured completely and equal to their baselines.",
                    if n == 1 {
                        "1 target was".to_owned()
                    } else {
                        format!("{n} targets were")
                    }
                ),
                vec!["You can power off, remove the stick and boot the internal disk.".to_owned()],
            ),
        };
        Headline {
            level,
            title,
            text,
            advice,
            causes,
            exit_code: self.exit_code(false),
        }
    }
}

/// Which interface a headline is worded for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Interface {
    Cli,
    Tui,
}

/// Severity of a headline.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Level {
    Good,
    Warn,
    Bad,
}

/// The overall message of a run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Headline {
    pub level: Level,
    pub title: &'static str,
    /// What the result means, in one or two sentences.
    pub text: String,
    /// What to do now, one instruction per line.
    pub advice: Vec<String>,
    /// For a mismatch: what legitimately changes each kind of target that
    /// differs, to help decide whether a change is yours.
    pub causes: Vec<String>,
    /// The run's exit code without `--allow-untrusted-env`.
    pub exit_code: i32,
}

/// Progress notifications from [`verify_targets`].
#[derive(Clone, Debug)]
pub enum VerifyEvent<'a> {
    /// Measurement of the target at this index started.
    Started(usize),
    /// Bytes done and total for the target at this index.
    Progress(usize, u64, u64),
    /// The target at this index is finished.
    Finished(usize, &'a TargetReport),
}

/// Reasons the environment cannot be trusted for a target on `dev`: any
/// filesystem on the same physical disk is currently mounted.
pub fn disk_in_use_reasons(
    devices: &[BlockDevice],
    mounts: &[MountEntry],
    dev: &BlockDevice,
) -> Vec<String> {
    let mut out = Vec::new();
    for top in device::top_level_of(devices, dev) {
        let mut points: Vec<String> = Vec::new();
        for d in device::subtree_of(devices, top) {
            for m in device::mounts_of(d, mounts) {
                let p = crate::util::escape_bytes(&m.mount_point);
                if !points.contains(&p) {
                    points.push(p);
                }
            }
        }
        if !points.is_empty() {
            out.push(format!(
                "disk {} has mounted filesystems ({}). This system may be running from the disk \
                 it is checking; a compromised system can falsify what it reads",
                top.path.display(),
                points.join(", ")
            ));
        }
    }
    out
}

fn overall_of(targets: &[TargetReport]) -> Overall {
    if targets.is_empty() {
        return Overall::Incomplete;
    }
    if targets
        .iter()
        .any(|t| matches!(t.verdict, Verdict::Mismatch(_)))
    {
        return Overall::Mismatch;
    }
    if targets
        .iter()
        .any(|t| matches!(t.verdict, Verdict::Error { .. }))
    {
        return Overall::Incomplete;
    }
    Overall::Match
}

/// Verify `targets`. `enrolled` is the total number of targets in the store.
///
/// Takes targets by shared reference: baselines cannot be changed from here.
pub fn verify_targets(
    sys: &dyn System,
    targets: &[&Target],
    enrolled: usize,
    on_event: &(dyn Fn(VerifyEvent<'_>) + Sync),
    cancel: &AtomicBool,
) -> Report {
    let listing = Listing::take(sys);
    let mut reports = Vec::with_capacity(targets.len());
    for (idx, target) in targets.iter().enumerate() {
        on_event(VerifyEvent::Started(idx));
        let progress = |done: u64, total: u64| on_event(VerifyEvent::Progress(idx, done, total));
        let report = verify_one(sys, &listing, target, &progress, cancel);
        on_event(VerifyEvent::Finished(idx, &report));
        reports.push(report);
    }
    link_files_matches(&mut reports);
    let interrupted = reports.iter().any(|r| {
        matches!(
            r.verdict,
            Verdict::Error {
                kind: ErrorKind::Interrupted,
                ..
            }
        )
    });
    let mut overall = overall_of(&reports);
    // A run that was interrupted, or that covered only some of the enrolled
    // targets, says nothing about the rest of the machine: never a match.
    if overall == Overall::Match && (interrupted || reports.len() < enrolled) {
        overall = Overall::Incomplete;
    }
    // A match of every enrolled target says nothing about a disk that no
    // target is on, and the firmware may boot that one instead.
    let unwatched = match &listing {
        Ok(l) if overall == Overall::Match => {
            let watched: Vec<&BlockDevice> = targets
                .iter()
                .filter_map(|t| resolve_target(&l.devices, t).ok().flatten())
                .collect();
            unwatched_disks(&l.devices, &l.mounts, &watched)
                .into_iter()
                .map(BlockDevice::describe)
                .collect()
        }
        _ => Vec::new(),
    };
    Report {
        targets: reports,
        overall,
        enrolled,
        interrupted,
        unwatched_disks: unwatched,
    }
}

/// Whole disks that the firmware could boot from but that nothing in
/// `watched` (the devices of the enrolled targets) sits on.
///
/// Left out: disks with a mounted filesystem (the live USB, or the medium
/// holding the store; a mounted internal disk is reported per target by
/// [`disk_in_use_reasons`]), empty devices such as card readers without a
/// card, and devices that are not disks the firmware boots from (loop,
/// optical, RAM and zram devices, eMMC boot areas).
pub fn unwatched_disks<'a>(
    devices: &'a [BlockDevice],
    mounts: &[MountEntry],
    watched: &[&BlockDevice],
) -> Vec<&'a BlockDevice> {
    let watched_tops: Vec<&str> = watched
        .iter()
        .flat_map(|d| device::top_level_of(devices, d))
        .map(|t| t.kname.as_str())
        .collect();
    let not_bootable = |k: &str| {
        k.starts_with("zram")
            || k.starts_with("ram")
            || (k.starts_with("mmcblk") && k.contains("boot"))
    };
    devices
        .iter()
        .filter(|d| d.is_top_level() && d.dev_type == "disk" && d.size > 0)
        .filter(|d| !not_bootable(&d.kname))
        .filter(|d| !watched_tops.contains(&d.kname.as_str()))
        .filter(|d| {
            device::subtree_of(devices, d)
                .iter()
                .all(|s| device::mounts_of(s, mounts).is_empty())
        })
        .collect()
}

/// Measure one target and compare it with its baseline.
fn verify_one(
    sys: &dyn System,
    listing: &crate::error::Result<Listing>,
    target: &Target,
    progress: &(dyn Fn(u64, u64) + Sync),
    cancel: &AtomicBool,
) -> TargetReport {
    let mut device = None;
    let mut untrusted = Vec::new();
    let mut warnings = Vec::new();
    let mut measurement = None;
    let verdict = match listing {
        _ if cancel.load(Ordering::Relaxed) => Verdict::Error {
            kind: ErrorKind::Interrupted,
            message: "interrupted before this target was measured".to_owned(),
        },
        Err(e) => Verdict::Error {
            kind: e.kind(),
            message: format!("cannot list devices: {e}"),
        },
        Ok(listing) => {
            if let Ok(Some(dev)) = resolve_target(&listing.devices, target) {
                device = Some(dev.path.display().to_string());
                untrusted = disk_in_use_reasons(&listing.devices, &listing.mounts, dev);
            }
            let ctx = MeasureCtx {
                sys,
                listing,
                progress,
                cancel,
            };
            match measure_for_verify(&ctx, target) {
                Err(e) => Verdict::Error {
                    kind: e.kind(),
                    message: e.to_string(),
                },
                Ok(VerifyMeasurement::SizeChanged { old, new }) => {
                    Verdict::Mismatch(Diff::RawSizeChanged { old, new })
                }
                Ok(VerifyMeasurement::Measured(m)) => {
                    warnings = m.warnings;
                    let verdict = match compare(&target.baseline, &m.measurement) {
                        None => Verdict::Match,
                        Some(diff) => Verdict::Mismatch(diff),
                    };
                    measurement = Some(m.measurement);
                    verdict
                }
            }
        }
    };
    TargetReport {
        target_id: target.id,
        name: target.name.clone(),
        kind: target.kind,
        device,
        verdict,
        warnings,
        untrusted,
        measurement,
        files_match: None,
    }
}

/// Link each raw target that differs to a files target on the same device
/// that matched (see [`TargetReport::files_match`]).
fn link_files_matches(reports: &mut [TargetReport]) {
    let matched: Vec<(String, String)> = reports
        .iter()
        .filter(|r| r.kind == TargetKind::Files && r.verdict == Verdict::Match)
        .filter_map(|r| Some((r.device.clone()?, r.name.clone())))
        .collect();
    for r in reports.iter_mut() {
        if r.kind == TargetKind::Raw
            && matches!(r.verdict, Verdict::Mismatch(Diff::Raw(_)))
            && let Some(dev) = &r.device
        {
            r.files_match = matched
                .iter()
                .find(|(d, _)| d == dev)
                .map(|(_, n)| n.clone());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::device::{DiskId, Locator};
    use crate::layout::testimg;
    use crate::model::StoreData;
    use crate::ops;
    use crate::system::FakeSystem;
    use crate::testutil::TempDir;
    use std::fs;
    use std::path::Path;

    fn no_events(_: VerifyEvent<'_>) {}

    /// The shared fake machine with four targets enrolled.
    struct Rig {
        _tmp: TempDir,
        sys: std::sync::Arc<FakeSystem>,
        store: StoreData,
        disk: std::path::PathBuf,
        boot: std::path::PathBuf,
        bios: std::path::PathBuf,
    }

    fn dev(kname: &str, path: &Path, parent: Option<&str>) -> BlockDevice {
        BlockDevice {
            kname: kname.into(),
            path: path.to_path_buf(),
            parents: parent.map(|p| vec![p.to_owned()]).unwrap_or_default(),
            dev_type: if parent.is_some() { "part" } else { "disk" }.into(),
            ..Default::default()
        }
    }

    fn rig() -> Rig {
        let m = crate::testutil::fake_machine("verify");
        let mut store = StoreData::new(100);
        for (spec, kind, name) in [
            ("sda", TargetKind::DiskHead, "disk-head"),
            ("sda", TargetKind::BackupGpt, "backup-gpt"),
            ("sda1", TargetKind::Raw, "bios-boot"),
            ("sda2", TargetKind::Files, "boot"),
        ] {
            let p = ops::prepare_enroll_spec(m.sys.as_ref(), Some(spec), kind).unwrap();
            p.enroll_into(&mut store, Some(name), 200).unwrap();
        }
        Rig {
            _tmp: m.tmp,
            sys: m.sys,
            store,
            disk: m.disk,
            boot: m.boot,
            bios: m.bios,
        }
    }

    fn run(r: &Rig) -> Report {
        let targets: Vec<&Target> = r.store.targets.iter().collect();
        verify_targets(
            r.sys.as_ref(),
            &targets,
            targets.len(),
            &no_events,
            &AtomicBool::new(false),
        )
    }

    fn verdict<'a>(rep: &'a Report, name: &str) -> &'a Verdict {
        &rep.targets.iter().find(|t| t.name == name).unwrap().verdict
    }

    #[test]
    fn untouched_machine_matches() {
        let r = rig();
        let rep = run(&r);
        assert_eq!(rep.overall, Overall::Match);
        assert!(rep.targets.iter().all(|t| t.verdict == Verdict::Match));
        assert_eq!(rep.exit_code(false), EXIT_MATCH);
        assert_eq!(rep.headline().level, Level::Good);
        assert!(!rep.untrusted());
        // Every mount was released.
        assert_eq!(r.sys.open_mounts.load(Ordering::SeqCst), 0);
    }

    #[test]
    fn tampered_file_is_a_mismatch_and_stays_one() {
        let mut r = rig();
        fs::write(r.boot.join("initramfs.img"), b"initramfs v1 + keylogger").unwrap();
        fs::write(r.boot.join("evil.efi"), b"x").unwrap();
        let baseline_before = r.store.find("boot").unwrap().baseline.clone();

        // The old code reported the mismatch once and then trusted the new
        // state. Verify repeatedly, recording each run, and require the
        // mismatch every time.
        for round in 0..3u64 {
            let rep = run(&r);
            assert_eq!(rep.overall, Overall::Mismatch, "round {round}");
            assert_eq!(rep.exit_code(true), EXIT_MISMATCH);
            let Verdict::Mismatch(Diff::Files { changes, .. }) = verdict(&rep, "boot") else {
                panic!("expected file mismatch");
            };
            let paths: Vec<&[u8]> = changes.iter().map(|c| c.path.as_slice()).collect();
            assert_eq!(paths, vec![b"evil.efi".as_slice(), b"initramfs.img"]);
            assert_eq!(verdict(&rep, "disk-head"), &Verdict::Match);
            let text = rep.headline().text;
            assert!(text.starts_with("1 of 4 targets differs from"), "{text}");
            r.store
                .record_verification(&rep.records(), rep.overall, 300 + round);
            assert_eq!(r.store.find("boot").unwrap().baseline, baseline_before);
        }
        assert_eq!(r.store.find("boot").unwrap().last_match_at, None);
        assert_eq!(r.store.verify_count, 3);

        // Restoring the original content brings back the match.
        fs::write(r.boot.join("initramfs.img"), b"initramfs v1").unwrap();
        fs::remove_file(r.boot.join("evil.efi")).unwrap();
        assert_eq!(run(&r).overall, Overall::Match);
    }

    #[test]
    fn tampered_mbr_and_gap_are_mismatches_with_location() {
        let r = rig();
        let mut img = fs::read(&r.disk).unwrap();
        img[5] ^= 0xff; // MBR boot code
        img[60 * 512] ^= 0x01; // gap sector 60
        fs::write(&r.disk, &img).unwrap();
        let rep = run(&r);
        assert_eq!(rep.overall, Overall::Mismatch);
        let Verdict::Mismatch(Diff::Raw(d)) = verdict(&rep, "disk-head") else {
            panic!("expected raw mismatch");
        };
        let labels: Vec<_> = d.segments.iter().map(|s| s.label).collect();
        assert_eq!(
            labels,
            vec![
                crate::layout::SegLabel::MbrBootCode,
                crate::layout::SegLabel::Gap
            ]
        );
        assert_eq!(verdict(&rep, "backup-gpt"), &Verdict::Match);
        assert_eq!(verdict(&rep, "boot"), &Verdict::Match);
    }

    #[test]
    fn added_partition_changes_head_and_backup_table() {
        let r = rig();
        fs::write(
            &r.disk,
            testimg::gpt_disk(8192, &[(2048, 4095), (4096, 6000), (6001, 8000)]),
        )
        .unwrap();
        let rep = run(&r);
        assert!(matches!(verdict(&rep, "disk-head"), Verdict::Mismatch(_)));
        assert!(matches!(verdict(&rep, "backup-gpt"), Verdict::Mismatch(_)));
    }

    #[test]
    fn tampered_bios_boot_partition_is_a_mismatch() {
        let r = rig();
        let mut img = fs::read(&r.bios).unwrap();
        img[70_000] ^= 0x20;
        fs::write(&r.bios, &img).unwrap();
        let rep = run(&r);
        assert!(matches!(
            verdict(&rep, "bios-boot"),
            Verdict::Mismatch(Diff::Raw(_))
        ));
        assert_eq!(rep.exit_code(false), EXIT_MISMATCH);
    }

    #[test]
    fn resized_devices_are_mismatches() {
        let r = rig();
        // Whole-partition raw target shrinks: region no longer fits.
        fs::write(&r.bios, vec![0xC0u8; (1 << 20) - 512]).unwrap();
        // Disk grows: backup GPT is no longer at the end.
        let mut img = fs::read(&r.disk).unwrap();
        img.extend_from_slice(&[0u8; 4096]);
        fs::write(&r.disk, &img).unwrap();
        let rep = run(&r);
        assert!(matches!(
            verdict(&rep, "bios-boot"),
            Verdict::Mismatch(Diff::RawSizeChanged { .. })
        ));
        assert!(matches!(
            verdict(&rep, "backup-gpt"),
            Verdict::Mismatch(Diff::RawSizeChanged { .. })
        ));
        // The head region still fits; the size change alone is a mismatch.
        let Verdict::Mismatch(Diff::Raw(d)) = verdict(&rep, "disk-head") else {
            panic!("expected raw mismatch");
        };
        assert!(d.device_size.is_some());
        assert!(d.segments.is_empty());
    }

    #[test]
    fn missing_device_is_an_error_never_a_match() {
        let r = rig();
        r.sys.devices.lock().unwrap().retain(|d| d.kname != "sda2");
        let rep = run(&r);
        assert_eq!(rep.overall, Overall::Incomplete);
        assert_eq!(rep.exit_code(true), EXIT_ERROR);
        assert!(matches!(
            verdict(&rep, "boot"),
            Verdict::Error {
                kind: ErrorKind::NotFound,
                ..
            }
        ));
        let h = rep.headline();
        assert_eq!(h.title, "NOT VERIFIED");
        // The tempting way out of an error is a new baseline; say not to.
        assert!(
            h.advice
                .iter()
                .any(|a| a.contains("Do not remove and re-enroll")),
            "{:?}",
            h.advice
        );
    }

    #[test]
    fn unreadable_filesystem_is_an_error_never_a_match() {
        let r = rig();
        // The "filesystem" disappears: mounting fails.
        fs::remove_dir_all(&r.boot).unwrap();
        let rep = run(&r);
        assert!(matches!(
            verdict(&rep, "boot"),
            Verdict::Error {
                kind: ErrorKind::Mount,
                ..
            }
        ));
        assert_eq!(rep.overall, Overall::Incomplete);
        // An empty directory in its place is a mismatch, not a match: the
        // old code hashed its own empty mount directory and called it stable.
        fs::create_dir(&r.boot).unwrap();
        let rep = run(&r);
        assert!(matches!(verdict(&rep, "boot"), Verdict::Mismatch(_)));
    }

    #[test]
    fn unreadable_raw_device_is_an_error() {
        let r = rig();
        fs::remove_file(&r.bios).unwrap();
        let rep = run(&r);
        assert!(matches!(verdict(&rep, "bios-boot"), Verdict::Error { .. }));
        assert_eq!(rep.overall, Overall::Incomplete);
    }

    #[test]
    fn mismatch_takes_precedence_over_error_in_the_overall_result() {
        let r = rig();
        fs::write(r.boot.join("vmlinuz"), b"kernel v2").unwrap();
        fs::remove_file(&r.bios).unwrap();
        let rep = run(&r);
        assert_eq!(rep.overall, Overall::Mismatch);
        assert_eq!(rep.exit_code(false), EXIT_MISMATCH);
        assert!(rep.headline().text.contains("could not be measured"));
    }

    #[test]
    fn duplicate_identifier_is_an_error() {
        let r = rig();
        {
            let mut devs = r.sys.devices.lock().unwrap();
            let mut clone = devs.iter().find(|d| d.kname == "sda2").unwrap().clone();
            clone.kname = "sdb1".into();
            clone.parents = vec![];
            devs.push(clone);
        }
        let rep = run(&r);
        assert!(matches!(
            verdict(&rep, "boot"),
            Verdict::Error {
                kind: ErrorKind::Ambiguous,
                ..
            }
        ));
    }

    #[test]
    fn target_on_a_different_disk_is_an_error() {
        let r = rig();
        r.sys.devices.lock().unwrap()[0].wwn = Some("0x9999".into());
        let rep = run(&r);
        // Whole-disk targets no longer find their disk; the partition is
        // found but on the wrong disk.
        assert!(matches!(
            verdict(&rep, "disk-head"),
            Verdict::Error {
                kind: ErrorKind::NotFound,
                ..
            }
        ));
        assert!(matches!(
            verdict(&rep, "boot"),
            Verdict::Error {
                kind: ErrorKind::Ambiguous,
                ..
            }
        ));
        assert_eq!(rep.overall, Overall::Incomplete);
    }

    #[test]
    fn changed_filesystem_type_or_uuid_is_a_mismatch() {
        let r = rig();
        // PARTUUID stays, filesystem identity changes underneath.
        {
            let mut devs = r.sys.devices.lock().unwrap();
            let d = devs.iter_mut().find(|d| d.kname == "sda2").unwrap();
            d.fstype = Some("xfs".into());
            d.uuid = Some("fs-other".into());
        }
        let rep = run(&r);
        let Verdict::Mismatch(Diff::Files {
            fstype,
            fs_uuid,
            changes,
        }) = verdict(&rep, "boot")
        else {
            panic!("expected mismatch");
        };
        assert!(fstype.is_some());
        assert!(fs_uuid.is_some());
        assert!(changes.is_empty());
    }

    #[test]
    fn conflicting_filesystem_signatures_are_an_error() {
        let r = rig();
        r.sys
            .devices
            .lock()
            .unwrap()
            .iter_mut()
            .find(|d| d.kname == "sda2")
            .unwrap()
            .apply_probe(&crate::device::Probe::Ambivalent);
        let rep = run(&r);
        let Verdict::Error { kind, message } = verdict(&rep, "boot") else {
            panic!("expected error");
        };
        assert_eq!(*kind, ErrorKind::Unsupported);
        assert!(message.contains("conflicting"));
        assert_eq!(r.sys.open_mounts.load(Ordering::SeqCst), 0);
    }

    #[test]
    fn partition_table_inside_a_measured_filesystem_is_an_error() {
        let r = rig();
        let probe = |pt: Option<&str>| {
            let mut pairs = vec![
                ("TYPE".to_owned(), "ext4".to_owned()),
                ("UUID".to_owned(), "fs-boot".to_owned()),
                ("PART_ENTRY_UUID".to_owned(), "part-2".to_owned()),
            ];
            if let Some(pt) = pt {
                pairs.push(("PTTYPE".to_owned(), pt.to_owned()));
            }
            crate::device::Probe::Found(pairs)
        };
        let set = |p: crate::device::Probe| {
            r.sys
                .devices
                .lock()
                .unwrap()
                .iter_mut()
                .find(|d| d.kname == "sda2")
                .unwrap()
                .apply_probe(&p);
        };
        set(probe(None));
        assert_eq!(run(&r).overall, Overall::Match);
        // An Apple map or an MBR planted in the boot block of /boot: GRUB
        // may find a filesystem through it that Linux never shows.
        for pt in ["dos", "mac"] {
            set(probe(Some(pt)));
            let rep = run(&r);
            let Verdict::Error { kind, message } = verdict(&rep, "boot") else {
                panic!("expected error");
            };
            assert_eq!(*kind, ErrorKind::Unsupported);
            assert!(message.contains("partition table"), "{message}");
            assert!(message.contains("tampering"), "{message}");
            assert_eq!(rep.overall, Overall::Incomplete);
        }
        assert_eq!(r.sys.open_mounts.load(Ordering::SeqCst), 0);
    }

    #[test]
    fn unsupported_filesystem_is_an_error() {
        let r = rig();
        r.sys
            .devices
            .lock()
            .unwrap()
            .iter_mut()
            .find(|d| d.kname == "sda2")
            .unwrap()
            .fstype = Some("ntfs".into());
        let rep = run(&r);
        assert!(matches!(
            verdict(&rep, "boot"),
            Verdict::Error {
                kind: ErrorKind::Unsupported,
                ..
            }
        ));
    }

    fn mount_entry(maj_min: (u32, u32), point: &str, rw: bool) -> MountEntry {
        let o = if rw { "rw" } else { "ro" };
        MountEntry {
            maj_min,
            mount_point: point.as_bytes().to_vec(),
            options: vec![o.into()],
            fstype: "ext4".into(),
            source: b"/dev/whatever".to_vec(),
            super_options: vec![o.into()],
        }
    }

    #[test]
    fn target_mounted_read_write_is_an_error() {
        let r = rig();
        *r.sys.mounts.lock().unwrap() = vec![mount_entry((8, 2), "/boot", true)];
        let rep = run(&r);
        let Verdict::Error { kind, message } = verdict(&rep, "boot") else {
            panic!("expected error");
        };
        assert_eq!(*kind, ErrorKind::Mount);
        assert!(message.contains("read-write"));
        assert!(message.contains("unmount it first (umount "), "{message}");
        // Nothing was mounted by us.
        assert_eq!(r.sys.open_mounts.load(Ordering::SeqCst), 0);
    }

    #[test]
    fn running_from_the_disk_under_test_is_flagged_untrusted() {
        let r = rig();
        // Root filesystem lives on a mapped device on top of the same disk.
        {
            let mut devs = r.sys.devices.lock().unwrap();
            let mut part3 = dev("sda3", Path::new("/dev/sda3"), Some("sda"));
            part3.maj_min = Some((8, 3));
            let mut dm = dev("dm-0", Path::new("/dev/mapper/root"), Some("sda3"));
            dm.maj_min = Some((253, 0));
            devs.push(part3);
            devs.push(dm);
        }
        *r.sys.mounts.lock().unwrap() = vec![mount_entry((253, 0), "/", true)];
        let rep = run(&r);
        // Measurements themselves match...
        assert_eq!(rep.overall, Overall::Match);
        // ...but the result is not presented as trustworthy.
        assert!(rep.untrusted());
        assert_eq!(rep.exit_code(false), EXIT_ERROR);
        assert_eq!(rep.exit_code(true), EXIT_MATCH);
        let h = rep.headline();
        assert_eq!(h.level, Level::Warn);
        assert!(h.title.contains("NOT TRUSTWORTHY"));
        assert!(rep.targets[0].untrusted[0].contains("mounted filesystems"));
    }

    #[test]
    fn mounts_on_other_disks_do_not_taint_the_result() {
        let r = rig();
        *r.sys.mounts.lock().unwrap() = vec![mount_entry((8, 17), "/", true)];
        let rep = run(&r);
        assert!(!rep.untrusted());
        assert_eq!(rep.exit_code(false), EXIT_MATCH);
    }

    #[test]
    fn an_unwatched_disk_makes_a_match_untrustworthy() {
        let r = rig();
        let extra = |kname: &str, dev_type: &str, size: u64| BlockDevice {
            kname: kname.into(),
            path: format!("/dev/{kname}").into(),
            dev_type: dev_type.into(),
            size,
            model: Some("Evil\u{1b}[2J Stick".into()),
            maj_min: Some((8, 16)),
            ..Default::default()
        };
        // Devices the firmware does not boot, or empty readers: ignored.
        r.sys.devices.lock().unwrap().extend([
            extra("loop0", "loop", 1 << 20),
            extra("sr0", "rom", 1 << 20),
            extra("zram0", "disk", 1 << 20),
            extra("mmcblk0boot0", "disk", 1 << 20),
            extra("sdc", "disk", 0),
        ]);
        let rep = run(&r);
        assert!(rep.unwatched_disks.is_empty(), "{:?}", rep.unwatched_disks);
        assert_eq!(rep.exit_code(false), EXIT_MATCH);

        // A second disk that nothing checks: the firmware could boot it.
        r.sys
            .devices
            .lock()
            .unwrap()
            .push(extra("sdb", "disk", 1 << 30));
        let rep = run(&r);
        assert_eq!(rep.overall, Overall::Match);
        assert_eq!(rep.unwatched_disks.len(), 1);
        assert!(rep.untrusted());
        assert_eq!(rep.exit_code(false), EXIT_ERROR);
        assert_eq!(rep.recorded_overall(), Overall::Incomplete);
        let h = rep.headline();
        assert_eq!(h.title, "MATCH, BUT NOT TRUSTWORTHY");
        assert_ne!(h.level, Level::Good);
        assert!(h.text.contains("/dev/sdb"), "{}", h.text);
        assert!(!h.text.contains('\u{1b}'), "unescaped label: {}", h.text);
        assert!(h.advice.iter().any(|a| a.contains("Disconnect")));
        let reasons = rep.untrusted_reasons();
        assert!(
            reasons.iter().any(|r| r.contains("/dev/sdb")),
            "{reasons:?}"
        );

        // The disk the live system runs from has mounted filesystems.
        *r.sys.mounts.lock().unwrap() = vec![mount_entry((8, 16), "/", false)];
        let rep = run(&r);
        assert!(rep.unwatched_disks.is_empty());
        assert_eq!(rep.exit_code(false), EXIT_MATCH);
        *r.sys.mounts.lock().unwrap() = Vec::new();

        // A mismatch or a partial run is reported as such, not drowned in
        // notes about other disks.
        fs::write(r.boot.join("x"), b"x").unwrap();
        let rep = run(&r);
        assert_eq!(rep.overall, Overall::Mismatch);
        assert!(rep.unwatched_disks.is_empty());
        fs::remove_file(r.boot.join("x")).unwrap();
        let subset = [r.store.find("boot").unwrap()];
        let rep = verify_targets(
            r.sys.as_ref(),
            &subset,
            4,
            &no_events,
            &AtomicBool::new(false),
        );
        assert_eq!(rep.headline().title, "PARTIAL MATCH");
    }

    #[test]
    fn raw_change_under_matching_files_is_a_mismatch_that_says_so() {
        let mut r = rig();
        // /boot also measured in raw mode (the --strict companion).
        let raw = std::path::PathBuf::from(format!("{}.raw", r.boot.display()));
        fs::write(&raw, vec![0x42u8; 8192]).unwrap();
        ops::prepare_enroll_spec(r.sys.as_ref(), Some("sda2"), TargetKind::Raw)
            .unwrap()
            .enroll_into(&mut r.store, Some("boot-raw"), 200)
            .unwrap();
        assert_eq!(run(&r).overall, Overall::Match);

        // Bytes change, files do not (an ext4 read-write mount).
        let mut img = fs::read(&raw).unwrap();
        img[1100] ^= 1;
        fs::write(&raw, &img).unwrap();
        let rep = run(&r);
        assert_eq!(rep.overall, Overall::Mismatch);
        assert_eq!(rep.exit_code(true), EXIT_MISMATCH);
        let t = rep.targets.iter().find(|t| t.name == "boot-raw").unwrap();
        assert_eq!(t.files_match.as_deref(), Some("boot"));
        assert!(t.files_match_note().unwrap().contains("'boot'"));
        for ui in [Interface::Cli, Interface::Tui] {
            let h = rep.headline_for(ui);
            assert_eq!(h.title, "MISMATCH");
            assert_eq!(h.level, Level::Bad);
            assert!(h.text.contains("Only raw bytes differ"), "{}", h.text);
            assert!(
                h.text.contains("but not a crafted filesystem"),
                "{}",
                h.text
            );
            assert!(h.advice[0].contains("Do NOT type"), "{:?}", h.advice);
            assert!(h.advice.iter().any(|a| a.contains("read-only")));
            assert!(h.advice.iter().any(|a| a.contains("tampered")));
        }
        assert!(rep.headline().advice[1].contains("`bootwarden accept boot-raw`"));

        // A file changes too: no reassurance, the plain mismatch advice.
        fs::write(r.boot.join("vmlinuz"), b"kernel v2").unwrap();
        let rep = run(&r);
        let t = rep.targets.iter().find(|t| t.name == "boot-raw").unwrap();
        assert!(t.files_match.is_none());
        let h = rep.headline();
        assert!(!h.text.contains("Only raw bytes"), "{}", h.text);
        assert!(h.advice[0].contains("on this machine"), "{:?}", h.advice);

        // Another target differs as well: also the plain wording.
        fs::write(r.boot.join("vmlinuz"), b"kernel v1").unwrap();
        let mut disk = fs::read(&r.disk).unwrap();
        disk[5] ^= 0xff;
        fs::write(&r.disk, &disk).unwrap();
        let h = run(&r).headline();
        assert!(!h.text.contains("Only raw bytes"), "{}", h.text);
    }

    #[test]
    fn no_targets_is_not_a_match() {
        let sys = FakeSystem::new(vec![]);
        let rep = verify_targets(&sys, &[], 0, &no_events, &AtomicBool::new(false));
        assert_eq!(rep.overall, Overall::Incomplete);
        assert_eq!(rep.exit_code(true), EXIT_ERROR);
        assert_eq!(rep.headline().level, Level::Bad);
    }

    #[test]
    fn subset_run_says_what_was_not_checked() {
        let r = rig();
        let subset = [r.store.find("boot").unwrap()];
        let rep = verify_targets(
            r.sys.as_ref(),
            &subset,
            4,
            &no_events,
            &AtomicBool::new(false),
        );
        // The selected target matches, but that is not a match for the
        // machine: three enrolled targets were never looked at.
        assert!(matches!(rep.targets[0].verdict, Verdict::Match));
        assert_eq!(rep.overall, Overall::Incomplete);
        assert_eq!(rep.exit_code(false), EXIT_ERROR);
        assert_eq!(rep.exit_code(true), EXIT_ERROR);
        let h = rep.headline();
        assert_eq!(h.title, "PARTIAL MATCH");
        assert_ne!(h.level, Level::Good);
        assert!(
            h.text.contains("3 enrolled targets were NOT checked"),
            "{}",
            h.text
        );
        assert!(h.advice.iter().any(|a| a.contains("without target names")));
    }

    #[test]
    fn interruption_is_never_a_match() {
        let r = rig();
        let targets: Vec<&Target> = r.store.targets.iter().collect();
        let rep = verify_targets(
            r.sys.as_ref(),
            &targets,
            4,
            &no_events,
            &AtomicBool::new(true),
        );
        assert!(rep.interrupted);
        assert_eq!(rep.overall, Overall::Incomplete);
        assert_eq!(rep.exit_code(true), EXIT_INTERRUPTED);
        assert!(
            rep.targets
                .iter()
                .all(|t| matches!(t.verdict, Verdict::Error { .. }))
        );
    }

    #[test]
    fn events_are_emitted_in_order() {
        use std::sync::Mutex;
        let r = rig();
        let log = Mutex::new(Vec::new());
        let targets: Vec<&Target> = r.store.targets.iter().collect();
        verify_targets(
            r.sys.as_ref(),
            &targets,
            4,
            &|e| {
                let tag = match e {
                    VerifyEvent::Started(i) => format!("S{i}"),
                    VerifyEvent::Finished(i, _) => format!("F{i}"),
                    VerifyEvent::Progress(..) => return,
                };
                log.lock().unwrap().push(tag);
            },
            &AtomicBool::new(false),
        );
        assert_eq!(
            log.into_inner().unwrap(),
            ["S0", "F0", "S1", "F1", "S2", "F2", "S3", "F3"]
        );
    }

    #[test]
    fn compare_is_none_iff_equal_and_handles_shape_changes() {
        let r = rig();
        let boot = &r.store.find("boot").unwrap().baseline;
        let head = &r.store.find("disk-head").unwrap().baseline;
        assert!(compare(boot, boot).is_none());
        assert!(compare(head, head).is_none());
        assert_eq!(compare(boot, head), Some(Diff::Shape));
        assert_eq!(compare(head, boot), Some(Diff::Shape));
    }

    #[test]
    fn efivars_target_verifies_and_reports_changes() {
        let tmp = TempDir::new("verify-efi");
        let name = format!("BootOrder-{}", crate::efivars::GUID_GLOBAL);
        fs::write(tmp.path().join(&name), b"\x07\0\0\0\x01\0").unwrap();
        let sys = FakeSystem::new(vec![]);
        *sys.efivars.lock().unwrap() = Some(tmp.path().to_path_buf());
        let cancel = AtomicBool::new(false);
        let p = ops::prepare_enroll_spec(&sys, None, TargetKind::EfiVars).unwrap();
        let mut store = StoreData::new(1);
        p.enroll_into(&mut store, Some("efivars"), 2).unwrap();
        let t = [store.find("efivars").unwrap()];
        let rep = verify_targets(&sys, &t, 1, &no_events, &cancel);
        assert_eq!(rep.overall, Overall::Match);

        fs::write(tmp.path().join(&name), b"\x07\0\0\0\x02\0").unwrap();
        let rep = verify_targets(&sys, &t, 1, &no_events, &cancel);
        let Verdict::Mismatch(Diff::EfiVars { changes }) = &rep.targets[0].verdict else {
            panic!("expected efivars mismatch");
        };
        assert_eq!(changes.len(), 1);

        // Booted in BIOS mode later: error, not match.
        *sys.efivars.lock().unwrap() = None;
        let rep = verify_targets(&sys, &t, 1, &no_events, &cancel);
        assert!(matches!(rep.targets[0].verdict, Verdict::Error { .. }));
    }

    #[test]
    fn whole_disk_locator_without_hardware_id_still_verifies() {
        // Covers the PTUUID fallback path end to end.
        let tmp = TempDir::new("verify-ptuuid");
        let disk = tmp.path().join("d.img");
        fs::write(&disk, testimg::mbr_disk(4096, &[(0x83, 2048, 2048)])).unwrap();
        let mut d = dev("vda", &disk, None);
        d.ptuuid = Some("12345678".into());
        d.pttype = Some("dos".into());
        let sys = FakeSystem::new(vec![d]);
        let cancel = AtomicBool::new(false);
        let p = ops::prepare_enroll_spec(&sys, Some("vda"), TargetKind::DiskHead).unwrap();
        assert!(
            !p.warnings.is_empty(),
            "weak identification must be pointed out"
        );
        assert_eq!(
            p.locator,
            Locator {
                whole_disk: true,
                partuuid: None,
                fs_uuid: None,
                disk: DiskId {
                    wwn: None,
                    serial: None,
                    model: None,
                    ptuuid: Some("12345678".into())
                }
            }
        );
        let mut store = StoreData::new(1);
        p.enroll_into(&mut store, Some("head"), 2).unwrap();
        let t = [store.find("head").unwrap()];
        assert_eq!(
            verify_targets(&sys, &t, 1, &no_events, &cancel).overall,
            Overall::Match
        );
    }
}
