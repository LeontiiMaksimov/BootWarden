//! The data kept in the store: targets, their baselines and the history.
//!
//! The only functions that change a baseline are [`StoreData::enroll`] and
//! [`StoreData::accept_baseline`]. [`StoreData::record_verification`] updates
//! bookkeeping (timestamps, counters, last result) and nothing else.

use crate::codec::{Reader, Writer};
use crate::device::Locator;
use crate::error::{Error, ErrorKind, Result};
use crate::manifest::{Digest, Manifest};
use crate::raw::RawMeasurement;

/// Version of the encrypted payload layout.
pub const PAYLOAD_SCHEMA: u16 = 1;

/// Number of history events kept.
pub const MAX_EVENTS: usize = 500;

/// What a target measures and how.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TargetKind {
    /// File-level manifest of a filesystem, mounted read-only.
    Files = 1,
    /// Every byte of a partition or device.
    Raw = 2,
    /// Byte 0 of a disk up to its first partition.
    DiskHead = 3,
    /// Backup GPT at the end of a disk.
    BackupGpt = 4,
    /// Header and keyslot area of a LUKS device.
    LuksHeader = 5,
    /// Selected UEFI variables of the machine.
    EfiVars = 6,
}

impl TargetKind {
    pub(crate) fn from_u8(v: u8) -> Result<Self> {
        Ok(match v {
            1 => Self::Files,
            2 => Self::Raw,
            3 => Self::DiskHead,
            4 => Self::BackupGpt,
            5 => Self::LuksHeader,
            6 => Self::EfiVars,
            other => {
                return Err(Error::new(
                    ErrorKind::StoreFormat,
                    format!("invalid target kind {other}"),
                ));
            }
        })
    }

    /// Name used on the command line and in listings.
    pub fn name(self) -> &'static str {
        match self {
            Self::Files => "files",
            Self::Raw => "raw",
            Self::DiskHead => "disk-head",
            Self::BackupGpt => "backup-gpt",
            Self::LuksHeader => "luks-header",
            Self::EfiVars => "efivars",
        }
    }

    /// True for kinds that read bytes straight from a block device.
    pub fn is_raw(self) -> bool {
        matches!(
            self,
            Self::Raw | Self::DiskHead | Self::BackupGpt | Self::LuksHeader
        )
    }

    /// True for kinds that apply to a whole disk rather than a partition.
    pub fn needs_whole_disk(self) -> bool {
        matches!(self, Self::DiskHead | Self::BackupGpt)
    }

    /// What legitimately changes a target of this kind, for the advice
    /// shown after a mismatch. Completes "A {kind} target changes when ...".
    pub fn legitimate_changes(self) -> &'static str {
        match self {
            Self::Files => "a kernel, initramfs or boot loader update writes new files",
            Self::Raw => {
                "the boot loader is reinstalled (for example grub-install) or, for a filesystem \
                 measured in raw mode, it is mounted read-write"
            }
            Self::DiskHead => {
                "the boot loader is reinstalled (for example grub-install) or the disk is \
                 repartitioned. A kernel update alone does not change it"
            }
            Self::BackupGpt => "the disk is repartitioned. Updates do not change it",
            Self::LuksHeader => {
                "a LUKS passphrase or keyslot is added, changed or removed, or the device is \
                 re-encrypted. Updates do not change it"
            }
            Self::EfiVars => {
                "boot entries are edited, the firmware is updated, or (on some firmware) a USB \
                 device is plugged in"
            }
        }
    }
}

/// The result of measuring a target. Two measurements of the same target are
/// compared for exact equality.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Measurement {
    /// Filesystem measured in file mode.
    Files {
        /// Filesystem type as detected at measurement time.
        fstype: String,
        /// Filesystem UUID as detected at measurement time.
        fs_uuid: String,
        manifest: Manifest,
    },
    /// A raw byte region.
    Raw(RawMeasurement),
    /// UEFI variables, one manifest entry per variable.
    EfiVars { manifest: Manifest },
}

impl Measurement {
    /// A single digest summarising the measurement, for display.
    pub fn digest(&self) -> Digest {
        match self {
            Self::Files { manifest, .. } | Self::EfiVars { manifest } => manifest.digest(),
            Self::Raw(r) => r.sha256,
        }
    }

    /// One-line summary for display.
    pub fn summary(&self) -> String {
        match self {
            Self::Files {
                fstype, manifest, ..
            } => format!(
                "{} entries, {} in files, {}",
                manifest.len(),
                crate::util::human_size(manifest.total_file_bytes()),
                crate::util::sanitize(fstype)
            ),
            Self::Raw(r) => format!(
                "{} at offset {} of a {} device",
                crate::util::human_size(r.length),
                r.offset,
                crate::util::human_size(r.device_size)
            ),
            Self::EfiVars { manifest } => format!("{} variables", manifest.len()),
        }
    }

    /// Does this measurement have the shape that `kind` produces?
    pub fn fits(&self, kind: TargetKind) -> bool {
        match self {
            Self::Files { .. } => kind == TargetKind::Files,
            Self::Raw(_) => kind.is_raw(),
            Self::EfiVars { .. } => kind == TargetKind::EfiVars,
        }
    }

    fn encode(&self, w: &mut Writer) {
        match self {
            Self::Files {
                fstype,
                fs_uuid,
                manifest,
            } => {
                w.u8(1);
                w.str(fstype);
                w.str(fs_uuid);
                manifest.encode(w);
            }
            Self::Raw(r) => {
                w.u8(2);
                r.encode(w);
            }
            Self::EfiVars { manifest } => {
                w.u8(3);
                manifest.encode(w);
            }
        }
    }

    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        Ok(match r.u8()? {
            1 => Self::Files {
                fstype: r.string()?,
                fs_uuid: r.string()?,
                manifest: Manifest::decode(r)?,
            },
            2 => Self::Raw(RawMeasurement::decode(r)?),
            3 => Self::EfiVars {
                manifest: Manifest::decode(r)?,
            },
            other => {
                return Err(Error::new(
                    ErrorKind::StoreFormat,
                    format!("invalid measurement tag {other}"),
                ));
            }
        })
    }
}

/// Outcome of the last verification of one target.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResultCode {
    Match = 1,
    Mismatch = 2,
    Error = 3,
}

impl ResultCode {
    fn from_u8(v: u8) -> Result<Self> {
        Ok(match v {
            1 => Self::Match,
            2 => Self::Mismatch,
            3 => Self::Error,
            other => {
                return Err(Error::new(
                    ErrorKind::StoreFormat,
                    format!("invalid result code {other}"),
                ));
            }
        })
    }

    /// Upper-case label.
    pub fn label(self) -> &'static str {
        match self {
            Self::Match => "MATCH",
            Self::Mismatch => "MISMATCH",
            Self::Error => "ERROR",
        }
    }
}

/// Number of single-character insertions, deletions and substitutions that
/// turn `a` into `b` (for "did you mean" hints).
fn edit_distance(a: &str, b: &str) -> usize {
    let b: Vec<char> = b.chars().collect();
    let mut prev: Vec<usize> = (0..=b.len()).collect();
    for (i, ca) in a.chars().enumerate() {
        let mut cur = vec![i + 1; b.len() + 1];
        for (j, cb) in b.iter().enumerate() {
            cur[j + 1] = (prev[j] + usize::from(ca != *cb))
                .min(prev[j + 1] + 1)
                .min(cur[j] + 1);
        }
        prev = cur;
    }
    prev[b.len()]
}

/// Outcome of a whole verification run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Overall {
    /// Every checked target was measured completely and equals its baseline.
    Match = 1,
    /// At least one target differs from its baseline.
    Mismatch = 2,
    /// No mismatch was seen, but at least one target could not be measured,
    /// or there was nothing to verify.
    Incomplete = 3,
}

impl Overall {
    fn from_u8(v: u8) -> Result<Self> {
        Ok(match v {
            1 => Self::Match,
            2 => Self::Mismatch,
            3 => Self::Incomplete,
            other => {
                return Err(Error::new(
                    ErrorKind::StoreFormat,
                    format!("invalid overall code {other}"),
                ));
            }
        })
    }

    /// Upper-case label.
    pub fn label(self) -> &'static str {
        match self {
            Self::Match => "MATCH",
            Self::Mismatch => "MISMATCH",
            Self::Incomplete => "NOT VERIFIED",
        }
    }
}

/// One enrolled target.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Target {
    /// Stable numeric handle, never reused within a store.
    pub id: u32,
    /// Unique user-visible name.
    pub name: String,
    pub kind: TargetKind,
    pub locator: Locator,
    /// Free-text description of the device captured at enrollment.
    pub description: String,
    pub enrolled_at: u64,
    /// The known-good measurement.
    pub baseline: Measurement,
    /// When the current baseline was accepted.
    pub baseline_accepted_at: u64,
    /// 1 at enrollment, plus one for every accepted re-baseline.
    pub baseline_revision: u32,
    pub last_verified_at: Option<u64>,
    pub last_result: Option<ResultCode>,
    pub last_match_at: Option<u64>,
    /// Number of times this target was verified.
    pub verify_count: u64,
}

impl Target {
    fn encode(&self, w: &mut Writer) {
        w.u32(self.id);
        w.str(&self.name);
        w.u8(self.kind as u8);
        self.locator.encode(w);
        w.str(&self.description);
        w.u64(self.enrolled_at);
        self.baseline.encode(w);
        w.u64(self.baseline_accepted_at);
        w.u32(self.baseline_revision);
        w.opt_u64(self.last_verified_at);
        w.u8(self.last_result.map_or(0, |r| r as u8));
        w.opt_u64(self.last_match_at);
        w.u64(self.verify_count);
    }

    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        let id = r.u32()?;
        let name = r.string()?;
        let kind = TargetKind::from_u8(r.u8()?)?;
        let locator = Locator::decode(r)?;
        let description = r.string()?;
        let enrolled_at = r.u64()?;
        let baseline = Measurement::decode(r)?;
        let baseline_accepted_at = r.u64()?;
        let baseline_revision = r.u32()?;
        let last_verified_at = r.opt_u64()?;
        let last_result = match r.u8()? {
            0 => None,
            v => Some(ResultCode::from_u8(v)?),
        };
        let last_match_at = r.opt_u64()?;
        let verify_count = r.u64()?;
        validate_name(&name).map_err(|e| Error::new(ErrorKind::StoreFormat, e.to_string()))?;
        if !baseline.fits(kind) {
            return Err(Error::new(
                ErrorKind::StoreFormat,
                "target baseline does not match its kind",
            ));
        }
        Ok(Self {
            id,
            name,
            kind,
            locator,
            description,
            enrolled_at,
            baseline,
            baseline_accepted_at,
            baseline_revision,
            last_verified_at,
            last_result,
            last_match_at,
            verify_count,
        })
    }
}

/// Kind of a history event.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EventKind {
    StoreCreated = 1,
    Enrolled = 2,
    Removed = 3,
    BaselineAccepted = 4,
    Verified = 5,
    PasswordChanged = 6,
}

impl EventKind {
    fn from_u8(v: u8) -> Result<Self> {
        Ok(match v {
            1 => Self::StoreCreated,
            2 => Self::Enrolled,
            3 => Self::Removed,
            4 => Self::BaselineAccepted,
            5 => Self::Verified,
            6 => Self::PasswordChanged,
            other => {
                return Err(Error::new(
                    ErrorKind::StoreFormat,
                    format!("invalid event kind {other}"),
                ));
            }
        })
    }

    /// Label for listings.
    pub fn label(self) -> &'static str {
        match self {
            Self::StoreCreated => "store created",
            Self::Enrolled => "target enrolled",
            Self::Removed => "target removed",
            Self::BaselineAccepted => "baseline accepted",
            Self::Verified => "verification",
            Self::PasswordChanged => "password changed",
        }
    }
}

/// One history entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Event {
    pub at: u64,
    pub kind: EventKind,
    /// Target name, empty for store-wide events.
    pub target: String,
    pub detail: String,
}

/// Result of verifying one target, as recorded in the store.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifyRecord {
    pub target_id: u32,
    pub result: ResultCode,
}

/// Everything inside the encrypted store.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoreData {
    pub created_at: u64,
    /// Incremented on every successful save.
    pub generation: u64,
    /// Number of verification runs recorded. Never decreases.
    pub verify_count: u64,
    pub last_verify_at: Option<u64>,
    pub last_overall: Option<Overall>,
    /// When a baseline was last added, replaced or removed.
    pub last_baseline_change_at: Option<u64>,
    pub next_target_id: u32,
    pub targets: Vec<Target>,
    pub events: Vec<Event>,
}

/// Check a target name: 1 to 48 characters from `a-z 0-9 . _ -`, starting
/// with a letter or digit.
pub fn validate_name(name: &str) -> Result<()> {
    let ok_char =
        |c: char| c.is_ascii_lowercase() || c.is_ascii_digit() || matches!(c, '.' | '_' | '-');
    let first_ok = name
        .chars()
        .next()
        .is_some_and(|c| c.is_ascii_lowercase() || c.is_ascii_digit());
    if name.is_empty() || name.len() > 48 || !first_ok || !name.chars().all(ok_char) {
        return Err(Error::new(
            ErrorKind::Usage,
            format!(
                "invalid target name '{}': use 1-48 characters from a-z, 0-9, '.', '_' and '-', \
                 starting with a letter or digit",
                crate::util::sanitize(name)
            ),
        ));
    }
    Ok(())
}

impl StoreData {
    /// A new, empty store.
    pub fn new(now: u64) -> Self {
        let mut s = Self {
            created_at: now,
            generation: 0,
            verify_count: 0,
            last_verify_at: None,
            last_overall: None,
            last_baseline_change_at: None,
            next_target_id: 1,
            targets: Vec::new(),
            events: Vec::new(),
        };
        s.log(now, EventKind::StoreCreated, "", "");
        s
    }

    fn log(&mut self, at: u64, kind: EventKind, target: &str, detail: &str) {
        self.events.push(Event {
            at,
            kind,
            target: target.to_owned(),
            detail: detail.to_owned(),
        });
        if self.events.len() > MAX_EVENTS {
            let drop = self.events.len() - MAX_EVENTS;
            self.events.drain(..drop);
        }
    }

    /// Record a password change in the history.
    pub fn note_password_change(&mut self, now: u64) {
        self.log(now, EventKind::PasswordChanged, "", "");
    }

    /// Find a target by name.
    pub fn find(&self, name: &str) -> Option<&Target> {
        self.targets.iter().find(|t| t.name == name)
    }

    /// Find a target by name, or fail with a usage error listing what exists.
    pub fn require(&self, name: &str) -> Result<&Target> {
        self.index_of(name).map(|i| &self.targets[i])
    }

    /// Position of a target in `targets`, or the error [`Self::require`]
    /// gives.
    fn index_of(&self, name: &str) -> Result<usize> {
        self.targets
            .iter()
            .position(|t| t.name == name)
            .ok_or_else(|| {
                let known: Vec<&str> = self.targets.iter().map(|t| t.name.as_str()).collect();
                let hint = known
                    .iter()
                    .filter(|k| edit_distance(k, name) <= 2)
                    .min_by_key(|k| edit_distance(k, name))
                    .map(|k| format!(" Did you mean '{k}'?"))
                    .unwrap_or_default();
                Error::new(
                    ErrorKind::Usage,
                    format!(
                        "no target named '{}'.{hint} Enrolled targets: {}",
                        crate::util::sanitize(name),
                        if known.is_empty() {
                            "none".to_owned()
                        } else {
                            known.join(", ")
                        }
                    ),
                )
            })
    }

    /// Pick a free name starting from `base`.
    pub fn free_name(&self, base: &str) -> String {
        let mut cleaned: String = base
            .to_ascii_lowercase()
            .chars()
            .map(|c| {
                if c.is_ascii_lowercase() || c.is_ascii_digit() || matches!(c, '.' | '_' | '-') {
                    c
                } else {
                    '-'
                }
            })
            .collect();
        cleaned = cleaned
            .trim_matches(|c| matches!(c, '-' | '.' | '_'))
            .to_owned();
        cleaned.truncate(40);
        if cleaned.is_empty() {
            cleaned = "target".to_owned();
        }
        if self.find(&cleaned).is_none() {
            return cleaned;
        }
        let mut n = 2u32;
        loop {
            let candidate = format!("{cleaned}-{n}");
            if self.find(&candidate).is_none() {
                return candidate;
            }
            n += 1;
        }
    }

    /// Add a new target with `measurement` as its baseline.
    pub fn enroll(
        &mut self,
        name: &str,
        kind: TargetKind,
        locator: Locator,
        description: &str,
        measurement: Measurement,
        now: u64,
    ) -> Result<u32> {
        validate_name(name)?;
        if self.find(name).is_some() {
            return Err(Error::new(
                ErrorKind::Usage,
                format!(
                    "a target named '{name}' already exists; choose another name with --name NAME"
                ),
            ));
        }
        if let Some(t) = self
            .targets
            .iter()
            .find(|t| t.kind == kind && t.locator == locator)
        {
            return Err(Error::new(
                ErrorKind::Usage,
                format!(
                    "this device is already enrolled as target '{}' ({}). To store its current \
                     state as the new baseline, run `bootwarden accept {}`",
                    t.name,
                    kind.name(),
                    t.name
                ),
            ));
        }
        if !measurement.fits(kind) {
            return Err(Error::new(
                ErrorKind::Usage,
                "measurement does not match the target kind",
            ));
        }
        let id = self.next_target_id;
        self.next_target_id = self
            .next_target_id
            .checked_add(1)
            .ok_or_else(|| Error::new(ErrorKind::Usage, "target id space exhausted"))?;
        let digest = crate::util::hex(&measurement.digest());
        self.targets.push(Target {
            id,
            name: name.to_owned(),
            kind,
            locator,
            description: description.to_owned(),
            enrolled_at: now,
            baseline: measurement,
            baseline_accepted_at: now,
            baseline_revision: 1,
            last_verified_at: None,
            last_result: None,
            last_match_at: None,
            verify_count: 0,
        });
        self.last_baseline_change_at = Some(now);
        self.log(
            now,
            EventKind::Enrolled,
            name,
            &format!("{} digest {digest}", kind.name()),
        );
        Ok(id)
    }

    /// Remove a target and its baseline.
    pub fn remove(&mut self, name: &str, now: u64) -> Result<()> {
        let t = self.targets.remove(self.index_of(name)?);
        self.last_baseline_change_at = Some(now);
        self.log(
            now,
            EventKind::Removed,
            &t.name,
            &format!(
                "{} digest {}",
                t.kind.name(),
                crate::util::hex(&t.baseline.digest())
            ),
        );
        Ok(())
    }

    /// Replace the baseline of an existing target. This is the only way a
    /// baseline changes after enrollment.
    pub fn accept_baseline(
        &mut self,
        name: &str,
        measurement: Measurement,
        now: u64,
    ) -> Result<()> {
        let idx = self.index_of(name)?;
        if !measurement.fits(self.targets[idx].kind) {
            return Err(Error::new(
                ErrorKind::Usage,
                "measurement does not match the target kind",
            ));
        }
        let old = crate::util::hex(&self.targets[idx].baseline.digest());
        let new = crate::util::hex(&measurement.digest());
        let t = &mut self.targets[idx];
        t.baseline = measurement;
        t.baseline_accepted_at = now;
        t.baseline_revision = t.baseline_revision.saturating_add(1);
        let rev = t.baseline_revision;
        self.last_baseline_change_at = Some(now);
        self.log(
            now,
            EventKind::BaselineAccepted,
            name,
            &format!("revision {rev}: {old} -> {new}"),
        );
        Ok(())
    }

    /// Record the outcome of a verification run. Updates timestamps, counters
    /// and last results. Never touches a baseline.
    pub fn record_verification(&mut self, records: &[VerifyRecord], overall: Overall, now: u64) {
        self.record_verification_as(records, overall, overall.label(), now);
    }

    /// [`Self::record_verification`], with the result title the user was
    /// shown (for example `PARTIAL MATCH`) in the event log. The log then
    /// reads like the screen did, and says how the run counts.
    pub fn record_verification_as(
        &mut self,
        records: &[VerifyRecord],
        overall: Overall,
        shown_title: &str,
        now: u64,
    ) {
        self.verify_count = self.verify_count.saturating_add(1);
        self.last_verify_at = Some(now);
        self.last_overall = Some(overall);
        let (mut ok, mut bad, mut err) = (0u32, 0u32, 0u32);
        for rec in records {
            match rec.result {
                ResultCode::Match => ok += 1,
                ResultCode::Mismatch => bad += 1,
                ResultCode::Error => err += 1,
            }
            if let Some(t) = self.targets.iter_mut().find(|t| t.id == rec.target_id) {
                t.verify_count = t.verify_count.saturating_add(1);
                t.last_verified_at = Some(now);
                t.last_result = Some(rec.result);
                if rec.result == ResultCode::Match {
                    t.last_match_at = Some(now);
                }
            }
        }
        let unchecked = self.targets.len().saturating_sub(records.len());
        let title = if shown_title == overall.label() {
            shown_title.to_owned()
        } else {
            format!("{shown_title} (counts as {})", overall.label())
        };
        let detail = format!(
            "#{} {title}: {ok} match, {bad} mismatch, {err} error{}",
            self.verify_count,
            if unchecked > 0 {
                format!(", {unchecked} not checked")
            } else {
                String::new()
            }
        );
        self.log(now, EventKind::Verified, "", &detail);
    }

    /// Serialise for encryption.
    pub fn encode(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.u16(PAYLOAD_SCHEMA);
        w.u64(self.created_at);
        w.u64(self.generation);
        w.u64(self.verify_count);
        w.opt_u64(self.last_verify_at);
        w.u8(self.last_overall.map_or(0, |o| o as u8));
        w.opt_u64(self.last_baseline_change_at);
        w.u32(self.next_target_id);
        w.count(self.targets.len());
        for t in &self.targets {
            t.encode(&mut w);
        }
        w.count(self.events.len());
        for e in &self.events {
            w.u64(e.at);
            w.u8(e.kind as u8);
            w.str(&e.target);
            w.str(&e.detail);
        }
        w.into_bytes()
    }

    /// Parse a decrypted payload. Strict: unknown schema, trailing bytes,
    /// duplicate names or ids are all errors.
    pub fn decode(bytes: &[u8]) -> Result<Self> {
        let mut r = Reader::new(bytes);
        let schema = r.u16()?;
        if schema != PAYLOAD_SCHEMA {
            return Err(Error::new(
                ErrorKind::StoreFormat,
                format!(
                    "unsupported store payload schema {schema} (this build understands {PAYLOAD_SCHEMA})"
                ),
            ));
        }
        let created_at = r.u64()?;
        let generation = r.u64()?;
        let verify_count = r.u64()?;
        let last_verify_at = r.opt_u64()?;
        let last_overall = match r.u8()? {
            0 => None,
            v => Some(Overall::from_u8(v)?),
        };
        let last_baseline_change_at = r.opt_u64()?;
        let next_target_id = r.u32()?;
        let n = r.count(32)?;
        let mut targets: Vec<Target> = Vec::with_capacity(n);
        for _ in 0..n {
            let t = Target::decode(&mut r)?;
            if targets.iter().any(|o| o.id == t.id || o.name == t.name) || t.id >= next_target_id {
                return Err(Error::new(
                    ErrorKind::StoreFormat,
                    "store contains duplicate or out-of-range target ids",
                ));
            }
            targets.push(t);
        }
        let n = r.count(8 + 1 + 4 + 4)?;
        let mut events = Vec::with_capacity(n);
        for _ in 0..n {
            events.push(Event {
                at: r.u64()?,
                kind: EventKind::from_u8(r.u8()?)?,
                target: r.string()?,
                detail: r.string()?,
            });
        }
        r.finish()?;
        Ok(Self {
            created_at,
            generation,
            verify_count,
            last_verify_at,
            last_overall,
            last_baseline_change_at,
            next_target_id,
            targets,
            events,
        })
    }

    /// The lines shown right after unlocking, so that a rolled-back store
    /// can be noticed.
    pub fn freshness_lines(&self) -> Vec<String> {
        vec![
            format!(
                "Store created {}, saved {}.",
                crate::util::fmt_time(self.created_at),
                crate::util::count(self.generation as usize, "time", "times")
            ),
            format!(
                "Verification counter: {}. Last verification: {}{}.",
                self.verify_count,
                crate::util::fmt_time_opt(self.last_verify_at),
                self.last_overall
                    .map(|o| format!(" ({})", o.label()))
                    .unwrap_or_default()
            ),
            format!(
                "Targets: {}. Last baseline change: {}.",
                self.targets.len(),
                crate::util::fmt_time_opt(self.last_baseline_change_at)
            ),
        ]
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::device::DiskId;
    use crate::manifest::{Entry, sha256};

    pub(crate) fn files_measurement(files: &[(&str, &[u8])]) -> Measurement {
        Measurement::Files {
            fstype: "ext4".into(),
            fs_uuid: "uuid-1".into(),
            manifest: Manifest::from_entries(
                files
                    .iter()
                    .map(|(p, c)| Entry::file(*p, c.len() as u64, sha256(c)))
                    .collect(),
            )
            .unwrap(),
        }
    }

    pub(crate) fn locator(n: u8) -> Locator {
        Locator {
            whole_disk: false,
            partuuid: Some(format!("part-{n}")),
            fs_uuid: Some(format!("fs-{n}")),
            disk: DiskId {
                wwn: Some("wwn".into()),
                serial: None,
                model: Some("Model".into()),
                ptuuid: None,
            },
        }
    }

    fn sample() -> StoreData {
        let mut s = StoreData::new(1000);
        s.enroll(
            "boot",
            TargetKind::Files,
            locator(1),
            "/dev/sda2",
            files_measurement(&[("vmlinuz", b"k"), ("initrd", b"i")]),
            1100,
        )
        .unwrap();
        let raw = crate::raw::measure_raw(
            &mut std::io::Cursor::new(vec![3u8; 4096]),
            &crate::layout::plan_whole(4096).unwrap(),
            &|_, _| {},
            &std::sync::atomic::AtomicBool::new(false),
        )
        .unwrap();
        s.enroll(
            "bios",
            TargetKind::Raw,
            locator(2),
            "",
            Measurement::Raw(raw),
            1200,
        )
        .unwrap();
        s
    }

    #[test]
    fn payload_round_trip() {
        let mut s = sample();
        s.record_verification(
            &[
                VerifyRecord {
                    target_id: 1,
                    result: ResultCode::Match,
                },
                VerifyRecord {
                    target_id: 2,
                    result: ResultCode::Error,
                },
            ],
            Overall::Incomplete,
            1300,
        );
        let bytes = s.encode();
        assert_eq!(StoreData::decode(&bytes).unwrap(), s);
    }

    #[test]
    fn payload_decode_is_strict() {
        let s = sample();
        let bytes = s.encode();
        for cut in 0..bytes.len() {
            assert!(StoreData::decode(&bytes[..cut]).is_err(), "cut {cut}");
        }
        let mut extra = bytes.clone();
        extra.push(0);
        assert!(StoreData::decode(&extra).is_err());
        let mut schema = bytes.clone();
        schema[0] = 2;
        let e = StoreData::decode(&schema).unwrap_err();
        assert_eq!(e.kind(), ErrorKind::StoreFormat);
        assert!(e.to_string().contains("schema"));
    }

    #[test]
    fn verification_never_changes_a_baseline() {
        let mut s = sample();
        let before: Vec<(Measurement, u64, u32)> = s
            .targets
            .iter()
            .map(|t| {
                (
                    t.baseline.clone(),
                    t.baseline_accepted_at,
                    t.baseline_revision,
                )
            })
            .collect();
        let change_at = s.last_baseline_change_at;
        for (i, result) in [ResultCode::Mismatch, ResultCode::Error, ResultCode::Match]
            .into_iter()
            .enumerate()
        {
            s.record_verification(
                &[
                    VerifyRecord {
                        target_id: 1,
                        result,
                    },
                    VerifyRecord {
                        target_id: 2,
                        result,
                    },
                ],
                Overall::Mismatch,
                2000 + i as u64,
            );
        }
        let after: Vec<(Measurement, u64, u32)> = s
            .targets
            .iter()
            .map(|t| {
                (
                    t.baseline.clone(),
                    t.baseline_accepted_at,
                    t.baseline_revision,
                )
            })
            .collect();
        assert_eq!(before, after);
        assert_eq!(s.last_baseline_change_at, change_at);
        assert_eq!(s.verify_count, 3);
        assert_eq!(s.targets[0].verify_count, 3);
        assert_eq!(s.targets[0].last_result, Some(ResultCode::Match));
        assert_eq!(s.targets[0].last_match_at, Some(2002));
        assert_eq!(s.targets[0].last_verified_at, Some(2002));
    }

    #[test]
    fn mismatch_does_not_update_last_match_time() {
        let mut s = sample();
        let rec = |result| VerifyRecord {
            target_id: 1,
            result,
        };
        s.record_verification(&[rec(ResultCode::Match)], Overall::Match, 10);
        s.record_verification(&[rec(ResultCode::Mismatch)], Overall::Mismatch, 20);
        s.record_verification(&[rec(ResultCode::Error)], Overall::Incomplete, 30);
        assert_eq!(s.targets[0].last_match_at, Some(10));
        assert_eq!(s.targets[0].last_verified_at, Some(30));
        assert_eq!(s.last_overall, Some(Overall::Incomplete));
    }

    #[test]
    fn accept_replaces_baseline_and_logs_both_digests() {
        let mut s = sample();
        let old = s.targets[0].baseline.digest();
        let new_m = files_measurement(&[("vmlinuz", b"k2")]);
        s.accept_baseline("boot", new_m.clone(), 5000).unwrap();
        assert_eq!(s.targets[0].baseline, new_m);
        assert_eq!(s.targets[0].baseline_revision, 2);
        assert_eq!(s.targets[0].baseline_accepted_at, 5000);
        assert_eq!(s.last_baseline_change_at, Some(5000));
        let ev = s.events.last().unwrap();
        assert_eq!(ev.kind, EventKind::BaselineAccepted);
        assert!(ev.detail.contains(&crate::util::hex(&old)));
        assert!(ev.detail.contains(&crate::util::hex(&new_m.digest())));
        // Wrong shape is refused.
        assert!(s.accept_baseline("bios", new_m, 5001).is_err());
        assert!(
            s.accept_baseline("nope", files_measurement(&[]), 5001)
                .is_err()
        );
    }

    #[test]
    fn enroll_rejects_duplicates_bad_names_and_wrong_shapes() {
        let mut s = sample();
        let m = || files_measurement(&[]);
        assert!(
            s.enroll("boot", TargetKind::Files, locator(9), "", m(), 1)
                .is_err()
        );
        assert!(
            s.enroll("other", TargetKind::Files, locator(1), "", m(), 1)
                .is_err()
        );
        assert!(
            s.enroll("x", TargetKind::Raw, locator(9), "", m(), 1)
                .is_err()
        );
        for bad in ["", "Bad", "-x", "has space", "a/b", &"x".repeat(49), "é"] {
            assert!(
                s.enroll(bad, TargetKind::Files, locator(9), "", m(), 1)
                    .is_err(),
                "{bad}"
            );
        }
        // Same device, different kind is fine.
        s.enroll("boot-raw", TargetKind::Files, locator(2), "", m(), 1)
            .unwrap();
        assert_eq!(s.targets.last().unwrap().id, 3);
    }

    #[test]
    fn remove_keeps_ids_unique() {
        let mut s = sample();
        s.remove("boot", 10).unwrap();
        assert!(s.find("boot").is_none());
        assert!(s.remove("boot", 11).is_err());
        let id = s
            .enroll(
                "boot",
                TargetKind::Files,
                locator(1),
                "",
                files_measurement(&[]),
                12,
            )
            .unwrap();
        assert_eq!(id, 3);
        assert_eq!(StoreData::decode(&s.encode()).unwrap(), s);
    }

    #[test]
    fn free_name_sanitises_and_avoids_collisions() {
        let s = sample();
        assert_eq!(s.free_name("EFI System"), "efi-system");
        assert_eq!(s.free_name("boot"), "boot-2");
        assert_eq!(s.free_name("///"), "target");
        assert_eq!(s.free_name(""), "target");
        validate_name(&s.free_name(&"Ä".repeat(100))).unwrap();
        validate_name(&s.free_name(&"a".repeat(100))).unwrap();
    }

    #[test]
    fn event_log_is_bounded() {
        let mut s = StoreData::new(0);
        for i in 0..(MAX_EVENTS as u64 + 50) {
            s.record_verification(&[], Overall::Incomplete, i);
        }
        assert_eq!(s.events.len(), MAX_EVENTS);
        assert_eq!(s.verify_count, MAX_EVENTS as u64 + 50);
        assert_eq!(s.events.last().unwrap().at, MAX_EVENTS as u64 + 49);
    }

    #[test]
    fn decode_rejects_duplicate_target_names() {
        let mut s = sample();
        s.targets[1].name = "boot".into();
        assert!(StoreData::decode(&s.encode()).is_err());
        let mut s = sample();
        s.targets[1].id = 1;
        assert!(StoreData::decode(&s.encode()).is_err());
        let mut s = sample();
        s.next_target_id = 1;
        assert!(StoreData::decode(&s.encode()).is_err());
    }

    #[test]
    fn unknown_target_name_suggests_the_closest_one() {
        assert_eq!(edit_distance("boot", "boot"), 0);
        assert_eq!(edit_distance("boto", "boot"), 2);
        assert_eq!(edit_distance("bot", "boot"), 1);
        assert_eq!(edit_distance("", "esp"), 3);
        let s = sample();
        let first = s.targets[0].name.clone();
        let typo = format!("{first}x");
        let e = s.require(&typo).unwrap_err();
        assert_eq!(e.kind(), ErrorKind::Usage);
        assert!(
            e.to_string().contains(&format!("Did you mean '{first}'?")),
            "{e}"
        );
        let e = s.require("completely-different").unwrap_err();
        assert!(!e.to_string().contains("Did you mean"), "{e}");
    }

    #[test]
    fn verification_log_carries_the_title_that_was_shown() {
        let mut s = sample();
        s.record_verification_as(&[], Overall::Incomplete, "PARTIAL MATCH", 5);
        let last = s.events.last().unwrap();
        assert!(
            last.detail
                .contains("PARTIAL MATCH (counts as NOT VERIFIED)"),
            "{}",
            last.detail
        );
        s.record_verification(&[], Overall::Mismatch, 6);
        assert!(s.events.last().unwrap().detail.contains("#2 MISMATCH:"));
    }

    #[test]
    fn freshness_lines_show_counter_and_last_result() {
        let mut s = sample();
        s.record_verification(&[], Overall::Match, 86_400);
        let text = s.freshness_lines().join("\n");
        assert!(text.contains("Verification counter: 1"));
        assert!(text.contains("1970-01-02 00:00:00 UTC (MATCH)"));
        assert!(text.contains("Targets: 2"));
    }
}
