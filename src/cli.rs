//! Command line interface.

use crate::device::{self, BlockDevice};
use crate::error::{Error, ErrorKind, Result};
use crate::model::{Target, TargetKind};
use crate::ops;
use crate::password::{self, PasswordSource};
use crate::store::{self, KdfParams, Session, StoreState};
use crate::system::System;
use crate::util::{err, fmt_time, fmt_time_opt, hex, human_size, out, sanitize};
use crate::verify::{
    self, EXIT_ERROR, EXIT_INTERRUPTED, EXIT_MATCH, EXIT_STORE, EXIT_USAGE, Report, TargetReport,
    Verdict, VerifyEvent,
};
use clap::{Args, Parser, Subcommand, ValueEnum};
use std::io::{IsTerminal, Write};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

/// Default store location when neither `--store` nor `BOOTWARDEN_STORE` is
/// given.
pub const DEFAULT_STORE_PATH: &str = "/var/lib/bootwarden/bootwarden.store";

const AFTER_HELP: &str = "\
EXIT CODES:
  0    every enrolled target equals its baseline (or the command succeeded)
  1    MISMATCH: at least one target differs from its baseline
  2    invalid command line
  3    NOT VERIFIED: a target could not be measured completely, not every
       enrolled target was checked, the environment is not trustworthy, or
       another error occurred
  4    the store could not be opened (missing, wrong password, modified,
       unsupported, in use) or the password was not accepted
  130  interrupted

STORE LOCATION:
  --store PATH, else $BOOTWARDEN_STORE, else /var/lib/bootwarden/bootwarden.store.
  Keep the store on the live USB, never on the disk being checked.

TYPICAL USE (from the live USB, as root):
  bootwarden init
  bootwarden devices
  bootwarden enroll --recommended /dev/nvme0n1
  bootwarden verify            # before every boot of the internal disk
  bootwarden diff boot         # after a mismatch: what changed?
  bootwarden accept boot       # only after a change you made yourself

Run without a command for the interactive interface.
Documentation: README.md, docs/THREAT_MODEL.md, docs/DESIGN.md";

/// Detect tampering with unencrypted boot material (evil maid attacks).
///
/// Run BootWarden from a trusted live USB before booting the internal disk.
/// It compares the EFI system partition, /boot, the partition table, boot
/// code and other unencrypted boot material against a baseline that you
/// recorded earlier, and tells you whether anything changed.
#[derive(Parser, Debug)]
#[command(name = "bootwarden", version, after_long_help = AFTER_HELP, max_term_width = 100)]
pub struct Cli {
    /// Path of the store file
    #[arg(
        long,
        global = true,
        env = "BOOTWARDEN_STORE",
        value_name = "PATH",
        help_heading = "Global options"
    )]
    pub store: Option<PathBuf>,

    /// Read the store password from the first line of FILE instead of prompting
    #[arg(
        long,
        global = true,
        value_name = "FILE",
        conflicts_with = "password_fd",
        help_heading = "Global options"
    )]
    pub password_file: Option<PathBuf>,

    /// Read the store password from the first line of this open file descriptor
    #[arg(
        long,
        global = true,
        value_name = "FD",
        help_heading = "Global options"
    )]
    pub password_fd: Option<u32>,

    #[command(subcommand)]
    pub command: Option<Command>,
}

/// Target kinds selectable on the command line.
#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum KindArg {
    /// Decide from the device: files for filesystems, raw for a BIOS boot
    /// partition, luks-header for LUKS
    Auto,
    /// File-by-file manifest of a filesystem (mounted read-only)
    Files,
    /// Every byte of the partition or device
    Raw,
    /// Start of a disk up to its first partition: MBR, partition table, gap
    DiskHead,
    /// Backup GPT at the end of a disk
    BackupGpt,
    /// Header and keyslot area of a LUKS device
    LuksHeader,
}

impl KindArg {
    fn resolve(self, dev: &BlockDevice) -> Result<TargetKind> {
        Ok(match self {
            Self::Auto => ops::default_kind(dev)?,
            Self::Files => TargetKind::Files,
            Self::Raw => TargetKind::Raw,
            Self::DiskHead => TargetKind::DiskHead,
            Self::BackupGpt => TargetKind::BackupGpt,
            Self::LuksHeader => TargetKind::LuksHeader,
        })
    }
}

#[derive(Args, Debug)]
pub struct InitArgs {
    /// Argon2id memory cost in MiB (19 to 1024)
    #[arg(long, value_name = "MIB", default_value_t = KdfParams::DEFAULT.m_cost_kib / 1024)]
    pub kdf_memory_mib: u32,
    /// Argon2id passes over memory (2 to 64)
    #[arg(long, value_name = "N", default_value_t = KdfParams::DEFAULT.t_cost)]
    pub kdf_passes: u32,
}

#[derive(Args, Debug)]
pub struct EnrollArgs {
    /// Device to enroll: a path such as /dev/sda1, UUID=..., or PARTUUID=...
    #[arg(value_name = "DEVICE", required_unless_present_any = ["recommended", "efivars"],
          conflicts_with_all = ["recommended", "efivars"])]
    pub device: Option<String>,
    /// How to measure the device
    #[arg(long, value_enum, default_value_t = KindArg::Auto)]
    pub kind: KindArg,
    /// Name for the new target (default: derived from the device)
    #[arg(long, value_name = "NAME")]
    pub name: Option<String>,
    /// Enroll everything suggested on this disk (see `bootwarden devices`)
    #[arg(long, value_name = "DISK", conflicts_with = "efivars")]
    pub recommended: Option<String>,
    /// Enroll the machine's UEFI variables (noisy; read the documentation)
    #[arg(long)]
    pub efivars: bool,
}

#[derive(Args, Debug)]
pub struct VerifyArgs {
    /// Targets to verify (default: all). Checking only some targets is at
    /// best a PARTIAL MATCH and never exits 0; use `diff` for one target
    #[arg(value_name = "TARGET")]
    pub targets: Vec<String>,
    /// Exit 0 on a match even when the disk under test is in use by the
    /// running system (the warning is still printed)
    #[arg(long)]
    pub allow_untrusted_env: bool,
    /// Do not write the result into the store (for read-only media). Without
    /// this flag, failing to record the run is an error
    #[arg(long)]
    pub no_record: bool,
    /// Print every difference instead of the first 20 per target
    #[arg(long)]
    pub full: bool,
    /// Print only the final result line
    #[arg(long, short)]
    pub quiet: bool,
    /// Fail (exit 4) if the store's verification counter is below N. Lets a
    /// script notice a store that was replaced by an older copy
    #[arg(long, value_name = "N")]
    pub min_verify_count: Option<u64>,
}

#[derive(Subcommand, Debug)]
pub enum Command {
    /// Interactive interface (the default when no command is given)
    Tui,
    /// Create a new, empty store
    Init(InitArgs),
    /// List disks and partitions and what could be enrolled
    Devices,
    /// Measure a device and record the result as its baseline
    Enroll(EnrollArgs),
    /// Remove a target and its baseline
    Remove {
        /// Name of the target
        target: String,
        /// Do not ask for confirmation
        #[arg(long)]
        yes: bool,
    },
    /// Measure targets and compare them with their baselines
    ///
    /// Never changes a baseline. Exit code 0 only if every enrolled target
    /// was measured completely and equals its baseline.
    Verify(VerifyArgs),
    /// Measure one target and list every difference from its baseline
    ///
    /// Read-only: neither the baseline nor the verification counter changes.
    /// Exit code 0 if there is no difference, 1 if there is.
    Diff {
        /// Name of the target
        target: String,
    },
    /// Measure one target and store the result as its new baseline
    ///
    /// Use this after a change you made yourself (kernel or bootloader
    /// update). The differences are shown first and must be confirmed.
    Accept {
        /// Name of the target
        target: String,
        /// Do not ask for confirmation (you are accepting without review)
        #[arg(long)]
        yes: bool,
    },
    /// Show the store's counters, targets and their last results
    Status,
    /// Show one target's baseline in full (every path and digest)
    Show {
        /// Name of the target
        target: String,
    },
    /// Show the history of enrollments, baseline changes and verifications
    Log {
        /// Number of most recent events to show
        #[arg(long, short = 'n', default_value_t = 30)]
        limit: usize,
    },
    /// Change the store password
    Passwd {
        /// Read the new password from the first line of FILE
        #[arg(long, value_name = "FILE")]
        new_password_file: Option<PathBuf>,
    },
}

/// Map an error to a process exit code.
pub fn exit_code_for(e: &Error) -> i32 {
    match e.kind() {
        ErrorKind::Usage => EXIT_USAGE,
        ErrorKind::StoreNotFound
        | ErrorKind::StoreAuth
        | ErrorKind::StoreFormat
        | ErrorKind::StoreBusy
        | ErrorKind::StoreExists
        | ErrorKind::Password => EXIT_STORE,
        ErrorKind::Interrupted => EXIT_INTERRUPTED,
        _ => EXIT_ERROR,
    }
}

/// Everything a command needs.
pub struct Context {
    pub sys: Arc<dyn System>,
    pub store_path: PathBuf,
    pub password: PasswordSource,
    pub cancel: Arc<AtomicBool>,
}

impl Context {
    fn require_root(&self) -> Result<()> {
        if self.sys.is_root() {
            Ok(())
        } else {
            Err(Error::new(
                ErrorKind::NotRoot,
                "this command reads block devices and mounts filesystems: run it as root",
            ))
        }
    }

    fn open(&self) -> Result<Session> {
        if let StoreState::Missing { backup_exists } = store::probe(&self.store_path)? {
            return Err(Error::new(
                ErrorKind::StoreNotFound,
                format!(
                    "{} To create a new store, run `bootwarden init`.",
                    store::missing_store_message(&self.store_path, backup_exists)
                ),
            ));
        }
        let pw = password::obtain(
            &self.password,
            &format!("Password for {}: ", self.store_path.display()),
        )?;
        let session = Session::open(&self.store_path, &pw)?;
        Ok(session)
    }
}

fn legacy_dirs(store_path: &Path) -> Vec<PathBuf> {
    let mut dirs = Vec::new();
    if let Ok(cwd) = std::env::current_dir() {
        dirs.push(cwd);
    }
    if let Some(p) = store_path.parent()
        && !p.as_os_str().is_empty()
    {
        dirs.push(p.to_path_buf());
    }
    dirs
}

/// The legacy-file notice for this store location, if any.
pub fn legacy_notice_for(store_path: &Path) -> Option<String> {
    let dirs = legacy_dirs(store_path);
    let refs: Vec<&Path> = dirs.iter().map(PathBuf::as_path).collect();
    crate::legacy::legacy_notice(&crate::legacy::find_legacy_files(&refs))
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

fn print_freshness(session: &Session) {
    out!("Store: {}", session.path().display());
    for line in session.data.freshness_lines() {
        out!("  {line}");
    }
    out!("  If these numbers are lower or older than you remember, the store may have been");
    out!("  replaced with an old copy.");
}

fn progress_printer(label: String) -> impl Fn(u64, u64) + Sync {
    let tty = std::io::stderr().is_terminal();
    let last = std::sync::Mutex::new(std::time::Instant::now());
    move |done, total| {
        if !tty {
            return;
        }
        let mut last = match last.lock() {
            Ok(l) => l,
            Err(_) => return,
        };
        if done < total && last.elapsed().as_millis() < 100 {
            return;
        }
        *last = std::time::Instant::now();
        let mut err = std::io::stderr().lock();
        let _ = write!(
            err,
            "\r\x1b[K  measuring {label}: {} / {}",
            human_size(done),
            human_size(total)
        );
        if done >= total {
            let _ = write!(err, "\r\x1b[K");
        }
        let _ = err.flush();
    }
}

fn print_notes(warnings: &[String], untrusted: &[String]) {
    for u in untrusted {
        out!("    NOT TRUSTWORTHY: {u}");
    }
    for w in warnings {
        out!("    note: {w}");
    }
}

fn cmd_init(ctx: &Context, args: &InitArgs) -> Result<i32> {
    let kdf = KdfParams {
        m_cost_kib: args.kdf_memory_mib.saturating_mul(1024),
        t_cost: args.kdf_passes,
        p_cost: 1,
    };
    kdf.check_for_creation()?;
    if store::probe(&ctx.store_path)? == StoreState::Present {
        return Err(Error::new(
            ErrorKind::StoreExists,
            format!(
                "{} already exists; refusing to overwrite it",
                ctx.store_path.display()
            ),
        ));
    }
    err!("Creating a NEW store at {}.", ctx.store_path.display());
    err!(
        "If you already had a store on this medium, stop now: it is missing, and that needs an \
         explanation before you trust anything."
    );
    if let Some(w) = store_location_warning(ctx.sys.as_ref(), &ctx.store_path) {
        err!("{w}");
    }
    if let Some(n) = legacy_notice_for(&ctx.store_path) {
        err!("{n}");
    }
    err!(
        "Choose a password of at least {} characters. There is no recovery if you forget it.",
        store::MIN_PASSWORD_CHARS
    );
    let pw = password::obtain_new(&ctx.password, "New store password")?;
    let session = Session::create(&ctx.store_path, &pw, kdf, ctx.sys.now())?;
    out!(
        "Created new store {} (Argon2id {} MiB, {} passes).",
        session.path().display(),
        kdf.m_cost_kib / 1024,
        kdf.t_cost
    );
    out!("Next: `bootwarden devices`, then `bootwarden enroll`.");
    Ok(EXIT_MATCH)
}

fn cmd_devices(ctx: &Context) -> Result<i32> {
    ctx.require_root()?;
    let devices = ctx.sys.list_devices()?;
    let mounts = ctx.sys.mounts()?;
    let cands = ops::candidates(&devices, ctx.sys.efivars_dir().is_some());
    out!("Block devices:");
    for d in &devices {
        let depth = if d.is_top_level() {
            0
        } else {
            1 + usize::from(d.dev_type != "part")
        };
        let mut ids = Vec::new();
        if let Some(u) = &d.uuid {
            ids.push(format!("UUID={}", sanitize(u)));
        }
        if let Some(p) = &d.partuuid {
            ids.push(format!("PARTUUID={}", sanitize(p)));
        }
        if d.is_top_level() {
            ids.push(device::DiskId::of(d).describe());
        }
        let mounted = device::mounts_of(d, &mounts);
        let mount_note = if mounted.is_empty() {
            String::new()
        } else {
            format!(
                "  [MOUNTED at {}]",
                mounted
                    .iter()
                    .map(|m| crate::util::escape_bytes(&m.mount_point))
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        };
        out!(
            "{}{}  {}{}",
            "  ".repeat(depth + 1),
            d.describe(),
            ids.join(" "),
            mount_note
        );
    }
    out!();
    out!("What can be enrolled (* = recommended):");
    if cands.is_empty() {
        out!("  nothing found");
    }
    for c in &cands {
        let dev = c
            .kname
            .as_ref()
            .and_then(|k| devices.iter().find(|d| &d.kname == k));
        let path = dev.map_or_else(
            || "(this machine)".to_owned(),
            |d| d.path.display().to_string(),
        );
        out!(
            "  {} {:<24} --kind {:<12} {}",
            if c.recommended { "*" } else { " " },
            sanitize(&path),
            c.kind.name(),
            c.reason
        );
    }
    let in_use: Vec<String> = devices
        .iter()
        .filter(|d| d.is_top_level())
        .flat_map(|d| verify::disk_in_use_reasons(&devices, &mounts, d))
        .collect();
    if !in_use.is_empty() {
        out!();
        for r in in_use {
            out!("Note: {r}.");
        }
        out!("Enroll and verify the internal disk from the live USB, with nothing on it mounted.");
    }
    Ok(EXIT_MATCH)
}

fn enroll_one(
    ctx: &Context,
    session: &mut Session,
    spec: Option<&str>,
    kind: TargetKind,
    name: Option<&str>,
) -> Result<()> {
    let label = spec.unwrap_or("UEFI variables").to_owned();
    let progress = progress_printer(label);
    let p = ops::prepare_enroll(ctx.sys.as_ref(), spec, kind, &progress, &ctx.cancel)?;
    let name = match name {
        Some(n) => n.to_owned(),
        None => session.data.free_name(&p.suggested_name),
    };
    let digest = hex(&p.measurement.digest());
    let summary = p.measurement.summary();
    session.data.enroll(
        &name,
        p.kind,
        p.locator.clone(),
        &p.description,
        p.measurement,
        ctx.sys.now(),
    )?;
    out!(
        "Enrolled '{name}' ({}): {}",
        p.kind.name(),
        sanitize(&p.description)
    );
    out!("    identified by: {}", p.locator.describe());
    out!("    baseline: {summary}");
    out!("    digest:   {digest}");
    print_notes(&p.warnings, &p.untrusted);
    Ok(())
}

fn cmd_enroll(ctx: &Context, args: &EnrollArgs) -> Result<i32> {
    ctx.require_root()?;
    let mut session = ctx.open()?;
    if args.efivars {
        enroll_one(
            ctx,
            &mut session,
            None,
            TargetKind::EfiVars,
            args.name.as_deref(),
        )?;
    } else if let Some(disk_spec) = &args.recommended {
        if args.name.is_some() || args.kind != KindArg::Auto {
            return Err(Error::new(
                ErrorKind::Usage,
                "--recommended cannot be combined with --name or --kind",
            ));
        }
        let devices = ctx.sys.list_devices()?;
        let disk = device::find_by_spec(&devices, disk_spec)?;
        if !disk.is_top_level() {
            return Err(Error::new(
                ErrorKind::Usage,
                format!("{} is not a whole disk", disk.path.display()),
            ));
        }
        let subtree: Vec<&str> = device::subtree_of(&devices, disk)
            .iter()
            .map(|d| d.kname.as_str())
            .collect();
        let picks: Vec<ops::Candidate> = ops::candidates(&devices, false)
            .into_iter()
            .filter(|c| c.recommended && c.kname.as_deref().is_some_and(|k| subtree.contains(&k)))
            .collect();
        if picks.is_empty() {
            return Err(Error::new(
                ErrorKind::Usage,
                format!(
                    "nothing is recommended on {} (removable disks are never recommended; \
                     enroll devices individually if you mean it)",
                    disk.path.display()
                ),
            ));
        }
        let mut failures = 0;
        for c in &picks {
            let path = c
                .kname
                .as_ref()
                .and_then(|k| devices.iter().find(|d| &d.kname == k))
                .map(|d| d.path.display().to_string());
            if let Err(e) = enroll_one(ctx, &mut session, path.as_deref(), c.kind, None) {
                if e.kind() == ErrorKind::Interrupted {
                    return Err(e);
                }
                failures += 1;
                out!(
                    "FAILED to enroll {} as {}: {e}",
                    path.as_deref().unwrap_or("?"),
                    c.kind.name()
                );
            }
        }
        session.save()?;
        if failures > 0 {
            out!("{failures} suggested target(s) could NOT be enrolled; they are not protected.");
            return Ok(EXIT_ERROR);
        }
        out!("Saved. Run `bootwarden verify` now to confirm everything matches.");
        return Ok(EXIT_MATCH);
    } else if let Some(spec) = &args.device {
        let devices = ctx.sys.list_devices()?;
        let dev = device::find_by_spec(&devices, spec)?;
        let kind = args.kind.resolve(dev)?;
        let path = dev.path.display().to_string();
        enroll_one(ctx, &mut session, Some(&path), kind, args.name.as_deref())?;
    }
    session.save()?;
    out!("Saved. Run `bootwarden verify` now to confirm it matches.");
    Ok(EXIT_MATCH)
}

fn confirm(yes: bool, word: &str, question: &str) -> Result<()> {
    if yes {
        return Ok(());
    }
    let answer = password::prompt_line(&format!("{question} Type {word} to confirm: "))?;
    if answer == word {
        Ok(())
    } else {
        Err(Error::new(
            ErrorKind::Usage,
            "not confirmed; nothing was changed",
        ))
    }
}

fn cmd_remove(ctx: &Context, target: &str, yes: bool) -> Result<i32> {
    let mut session = ctx.open()?;
    let t = session.data.require(target)?;
    out!(
        "Target '{}' ({}, {}), baseline accepted {}.",
        t.name,
        t.kind.name(),
        t.locator.describe(),
        fmt_time(t.baseline_accepted_at)
    );
    confirm(
        yes,
        "REMOVE",
        "Removing it means this device is no longer checked.",
    )?;
    session.data.remove(target, ctx.sys.now())?;
    session.save()?;
    out!("Removed '{target}'.");
    Ok(EXIT_MATCH)
}

fn target_line(t: &TargetReport) -> String {
    let tag = match &t.verdict {
        Verdict::Match => "MATCH   ",
        Verdict::Mismatch(_) => "MISMATCH",
        Verdict::Error { .. } => "ERROR   ",
    };
    let dev = t
        .device
        .as_deref()
        .map(|d| format!(", {}", sanitize(d)))
        .unwrap_or_default();
    let detail = match &t.verdict {
        Verdict::Match => t
            .measurement
            .as_ref()
            .map(|m| m.summary())
            .unwrap_or_default(),
        Verdict::Mismatch(d) => d.summary(),
        Verdict::Error { message, .. } => message.clone(),
    };
    format!("[{tag}] {} ({}{dev}): {detail}", t.name, t.kind.name())
}

fn print_report(report: &Report, full: bool) {
    for t in &report.targets {
        out!("{}", target_line(t));
        if let Verdict::Mismatch(d) = &t.verdict {
            let lines = d.lines();
            let limit = if full { lines.len() } else { 20 };
            for l in lines.iter().take(limit) {
                out!("    {l}");
            }
            if lines.len() > limit {
                out!(
                    "    ... {} more; run `bootwarden diff {}` or use --full",
                    lines.len() - limit,
                    t.name
                );
            }
        }
        print_notes(&t.warnings, &t.untrusted);
    }
}

fn cmd_verify(ctx: &Context, args: &VerifyArgs) -> Result<i32> {
    ctx.require_root()?;
    let mut session = ctx.open()?;
    if let Some(min) = args.min_verify_count
        && session.data.verify_count < min
    {
        return Err(Error::new(
            ErrorKind::StoreFormat,
            format!(
                "the store's verification counter is {}, below the expected minimum {min}: \
                     the store may have been replaced with an older copy",
                session.data.verify_count
            ),
        ));
    }
    if !args.quiet {
        print_freshness(&session);
        out!();
    }
    let selected: Vec<&Target> = if args.targets.is_empty() {
        session.data.targets.iter().collect()
    } else {
        let mut v = Vec::new();
        for name in &args.targets {
            let t = session.data.require(name)?;
            if !v.iter().any(|x: &&Target| x.id == t.id) {
                v.push(t);
            }
        }
        v
    };
    let names: Vec<String> = selected.iter().map(|t| t.name.clone()).collect();
    let printers: Vec<_> = names.iter().map(|n| progress_printer(n.clone())).collect();
    let on_event = |e: VerifyEvent<'_>| {
        if let VerifyEvent::Progress(i, done, total) = e
            && let Some(p) = printers.get(i)
        {
            p(done, total);
        }
    };
    let report = verify::verify_targets(
        ctx.sys.as_ref(),
        &selected,
        session.data.targets.len(),
        &on_event,
        &ctx.cancel,
    );
    if !args.quiet {
        print_report(&report, args.full);
        out!();
    }
    let headline = report.headline();
    out!("RESULT: {}", headline.title);
    if !args.quiet {
        out!("{}", headline.text);
        if session.data.targets.is_empty() {
            out!("No targets are enrolled. Run `bootwarden devices` and `bootwarden enroll`.");
        }
    }
    let mut code = report.exit_code(args.allow_untrusted_env);
    if report.interrupted {
        return Ok(code);
    }
    if !args.no_record {
        session
            .data
            .record_verification(&report.records(), report.overall, ctx.sys.now());
        if let Err(e) = session.save() {
            err!(
                "ERROR: the verification could not be recorded in the store: {e}\n\
                 The counter and timestamps were not updated, which weakens detection of a \
                 replaced store. Use --no-record if the store is on read-only media on purpose."
            );
            if code == EXIT_MATCH {
                code = EXIT_ERROR;
            }
        }
    }
    Ok(code)
}

fn cmd_diff(ctx: &Context, target: &str) -> Result<i32> {
    ctx.require_root()?;
    let session = ctx.open()?;
    let t = session.data.require(target)?;
    let report = verify::verify_targets(
        ctx.sys.as_ref(),
        &[t],
        session.data.targets.len(),
        &|e| {
            if let VerifyEvent::Progress(_, d, tot) = e {
                progress_printer(target.to_owned())(d, tot);
            }
        },
        &ctx.cancel,
    );
    out!(
        "Baseline of '{}' accepted {} (revision {}), digest {}",
        t.name,
        fmt_time(t.baseline_accepted_at),
        t.baseline_revision,
        hex(&t.baseline.digest())
    );
    print_report(&report, true);
    Ok(match &report.targets[0].verdict {
        Verdict::Match => {
            out!("No differences.");
            if report.untrusted() {
                EXIT_ERROR
            } else {
                EXIT_MATCH
            }
        }
        Verdict::Mismatch(_) => verify::EXIT_MISMATCH,
        Verdict::Error { kind, .. } if *kind == ErrorKind::Interrupted => EXIT_INTERRUPTED,
        Verdict::Error { .. } => EXIT_ERROR,
    })
}

fn cmd_accept(ctx: &Context, target: &str, yes: bool) -> Result<i32> {
    ctx.require_root()?;
    let mut session = ctx.open()?;
    let t = session.data.require(target)?;
    let progress = progress_printer(target.to_owned());
    let cand = ops::prepare_accept(ctx.sys.as_ref(), t, &progress, &ctx.cancel)?;
    out!(
        "Current baseline of '{}': accepted {} (revision {}), digest {}",
        t.name,
        fmt_time(t.baseline_accepted_at),
        t.baseline_revision,
        hex(&t.baseline.digest())
    );
    print_notes(&cand.warnings, &cand.untrusted);
    let Some(diff) = &cand.diff else {
        out!("The target equals its baseline. Nothing to accept.");
        return Ok(EXIT_MATCH);
    };
    out!("Differences ({}):", diff.summary());
    for l in diff.lines() {
        out!("    {l}");
    }
    out!("New digest: {}", hex(&cand.measurement.digest()));
    confirm(
        yes,
        "ACCEPT",
        "Storing this as the new baseline means these changes will be trusted from now on. \
         Only do this for changes you made yourself.",
    )?;
    session
        .data
        .accept_baseline(target, cand.measurement, ctx.sys.now())?;
    session.save()?;
    out!("New baseline stored for '{target}'.");
    Ok(EXIT_MATCH)
}

fn cmd_status(ctx: &Context) -> Result<i32> {
    let session = ctx.open()?;
    print_freshness(&session);
    let kdf = session.kdf();
    out!(
        "  Key derivation: Argon2id, {} MiB, {} passes.",
        kdf.m_cost_kib / 1024,
        kdf.t_cost
    );
    out!();
    if session.data.targets.is_empty() {
        out!("No targets enrolled.");
    }
    for t in &session.data.targets {
        out!("{} ({})", t.name, t.kind.name());
        out!("    device at enrollment: {}", sanitize(&t.description));
        out!("    identified by:        {}", t.locator.describe());
        out!("    baseline:             {}", t.baseline.summary());
        out!("    baseline digest:      {}", hex(&t.baseline.digest()));
        out!(
            "    baseline accepted:    {} (revision {})",
            fmt_time(t.baseline_accepted_at),
            t.baseline_revision
        );
        out!(
            "    last verified:        {}{}  ({} times)",
            fmt_time_opt(t.last_verified_at),
            t.last_result
                .map(|r| format!(" {}", r.label()))
                .unwrap_or_default(),
            t.verify_count
        );
        out!(
            "    last match:           {}",
            fmt_time_opt(t.last_match_at)
        );
    }
    if let Some(n) = legacy_notice_for(&ctx.store_path) {
        out!();
        out!("{n}");
    }
    Ok(EXIT_MATCH)
}

fn cmd_show(ctx: &Context, target: &str) -> Result<i32> {
    use crate::manifest::EntryKind;
    use crate::model::Measurement;
    let session = ctx.open()?;
    let t = session.data.require(target)?;
    out!(
        "{} ({}), baseline accepted {}",
        t.name,
        t.kind.name(),
        fmt_time(t.baseline_accepted_at)
    );
    out!("digest {}", hex(&t.baseline.digest()));
    match &t.baseline {
        Measurement::Files {
            fstype,
            fs_uuid,
            manifest,
        } => {
            out!("filesystem {} UUID {}", sanitize(fstype), sanitize(fs_uuid));
            out!("Cross-check a file with: sha256sum <mountpoint>/<path>");
            for e in manifest.entries() {
                let path = crate::util::escape_bytes(&e.path);
                match e.kind {
                    EntryKind::File => out!("{}  {:>12}  {path}", hex(&e.digest), e.size),
                    EntryKind::Symlink => out!(
                        "{:<64}  {:>12}  {path} -> {}",
                        "(symlink)",
                        "",
                        crate::util::escape_bytes(&e.link_target)
                    ),
                    other => out!("{:<64}  {:>12}  {path}/", format!("({})", other.name()), ""),
                }
            }
        }
        Measurement::EfiVars { manifest } => {
            for e in manifest.entries() {
                out!(
                    "{}  {:>8}  {}",
                    hex(&e.digest),
                    e.size,
                    crate::util::escape_bytes(&e.path)
                );
            }
        }
        Measurement::Raw(r) => {
            out!(
                "region: offset {} length {} of a {} byte device",
                r.offset,
                r.length,
                r.device_size
            );
            out!(
                "Cross-check with: dd if=<device> bs=1M iflag=skip_bytes,count_bytes skip={} count={} | sha256sum",
                r.offset,
                r.length
            );
            out!("sha256 {}", hex(&r.sha256));
            let mut i = 0;
            while i < r.segments.len() {
                let first = &r.segments[i];
                let mut j = i + 1;
                while j < r.segments.len() && r.segments[j].label == first.label {
                    j += 1;
                }
                let end = r.segments[j - 1].offset + r.segments[j - 1].len;
                out!(
                    "    {:#012x}..{:#012x}  {} ({} segment(s))",
                    r.offset + first.offset,
                    r.offset + end,
                    first.label.describe(),
                    j - i
                );
                i = j;
            }
        }
    }
    Ok(EXIT_MATCH)
}

fn cmd_log(ctx: &Context, limit: usize) -> Result<i32> {
    let session = ctx.open()?;
    let events = &session.data.events;
    let start = events.len().saturating_sub(limit);
    for e in &events[start..] {
        let target = if e.target.is_empty() {
            String::new()
        } else {
            format!(" [{}]", sanitize(&e.target))
        };
        out!(
            "{}  {}{}  {}",
            fmt_time(e.at),
            e.kind.label(),
            target,
            sanitize(&e.detail)
        );
    }
    Ok(EXIT_MATCH)
}

fn cmd_passwd(ctx: &Context, new_file: Option<&Path>) -> Result<i32> {
    let mut session = ctx.open()?;
    let source = match new_file {
        Some(p) => PasswordSource::File(p.to_path_buf()),
        None => PasswordSource::Prompt,
    };
    let new = password::obtain_new(&source, "New store password")?;
    let kdf = session.kdf();
    let kdf = if kdf.check_for_creation().is_ok() {
        kdf
    } else {
        KdfParams::DEFAULT
    };
    session.change_password(&new, kdf, ctx.sys.now())?;
    out!(
        "Password changed. The previous copy at {} still opens with the OLD password; \
         it is replaced at the next save.",
        store::backup_path(session.path()).display()
    );
    Ok(EXIT_MATCH)
}

fn make_system() -> Result<Arc<dyn System>> {
    #[cfg(feature = "test-seams")]
    {
        // `cargo test --release` builds this variant into
        // target/release/bootwarden, where it is easily mistaken for the
        // real binary. It therefore never touches real devices.
        let Some(fake) = crate::system::FakeSystem::from_env()? else {
            return Err(Error::new(
                ErrorKind::Unsupported,
                "this binary was built for the test suite (cargo feature test-seams) and does not \
                 work on real devices. Build the real one with `cargo build --release --locked`",
            ));
        };
        err!(
            "bootwarden: TEST SEAMS ACTIVE (BOOTWARDEN_TEST_LSBLK is set): devices are simulated. \
             Results say nothing about this machine."
        );
        Ok(Arc::new(fake))
    }
    #[cfg(not(feature = "test-seams"))]
    Ok(Arc::new(crate::system::LinuxSystem))
}

fn install_signal_flags(cancel: &Arc<AtomicBool>) {
    for sig in [
        signal_hook::consts::SIGINT,
        signal_hook::consts::SIGTERM,
        signal_hook::consts::SIGHUP,
    ] {
        // Failure to register leaves the default disposition, which ends the
        // process; the kernel then tears down the private mount namespace.
        let _ = signal_hook::flag::register(sig, Arc::clone(cancel));
    }
}

fn dispatch(cli: Cli) -> Result<i32> {
    let cancel = Arc::new(AtomicBool::new(false));
    install_signal_flags(&cancel);
    let ctx = Context {
        sys: make_system()?,
        store_path: cli
            .store
            .unwrap_or_else(|| PathBuf::from(DEFAULT_STORE_PATH)),
        password: match (cli.password_file, cli.password_fd) {
            (Some(f), _) => PasswordSource::File(f),
            (None, Some(fd)) => PasswordSource::Fd(fd),
            (None, None) => PasswordSource::Prompt,
        },
        cancel,
    };
    let code = match cli.command.unwrap_or(Command::Tui) {
        Command::Tui => run_tui(&ctx),
        Command::Init(a) => cmd_init(&ctx, &a),
        Command::Devices => cmd_devices(&ctx),
        Command::Enroll(a) => cmd_enroll(&ctx, &a),
        Command::Remove { target, yes } => cmd_remove(&ctx, &target, yes),
        Command::Verify(a) => cmd_verify(&ctx, &a),
        Command::Diff { target } => cmd_diff(&ctx, &target),
        Command::Accept { target, yes } => cmd_accept(&ctx, &target, yes),
        Command::Status => cmd_status(&ctx),
        Command::Show { target } => cmd_show(&ctx, &target),
        Command::Log { limit } => cmd_log(&ctx, limit),
        Command::Passwd { new_password_file } => cmd_passwd(&ctx, new_password_file.as_deref()),
    }?;
    Ok(code)
}

#[cfg(feature = "tui")]
fn run_tui(ctx: &Context) -> Result<i32> {
    ctx.require_root()?;
    crate::tui::run(ctx)
}

#[cfg(not(feature = "tui"))]
fn run_tui(_ctx: &Context) -> Result<i32> {
    Err(Error::new(
        ErrorKind::Usage,
        "this build has no interactive interface; run `bootwarden --help` for the commands",
    ))
}

/// Program entry point. Returns the process exit code.
pub fn main() -> i32 {
    let cli = Cli::parse();
    if cfg!(feature = "test-seams") {
        err!(
            "bootwarden: this binary was built with the test-seams feature. \
             Do not rely on it; build with `cargo build --release`."
        );
    }
    let code = match dispatch(cli) {
        Ok(code) => code,
        Err(e) => {
            err!("bootwarden: {e}");
            exit_code_for(&e)
        }
    };
    if code == EXIT_MATCH && crate::util::stdout_failed() {
        // The result could not be shown, so do not claim success.
        err!("bootwarden: could not write to standard output; treating the run as failed");
        return EXIT_ERROR;
    }
    code
}

#[cfg(test)]
mod tests {
    use super::*;
    use clap::CommandFactory;

    #[test]
    fn cli_definition_is_consistent() {
        Cli::command().debug_assert();
    }

    #[test]
    fn help_mentions_exit_codes_and_store_location() {
        let help = Cli::command().render_long_help().to_string();
        for needle in [
            "EXIT CODES",
            "MISMATCH",
            "BOOTWARDEN_STORE",
            DEFAULT_STORE_PATH,
            "verify",
            "accept",
        ] {
            assert!(help.contains(needle), "help lacks {needle}");
        }
    }

    #[test]
    fn error_kinds_map_to_documented_exit_codes() {
        let code = |k| exit_code_for(&Error::new(k, "x"));
        assert_eq!(code(ErrorKind::Usage), 2);
        for k in [
            ErrorKind::StoreNotFound,
            ErrorKind::StoreAuth,
            ErrorKind::StoreFormat,
            ErrorKind::StoreBusy,
            ErrorKind::StoreExists,
            ErrorKind::Password,
        ] {
            assert_eq!(code(k), 4);
        }
        for k in [
            ErrorKind::Io,
            ErrorKind::Device,
            ErrorKind::NotFound,
            ErrorKind::Ambiguous,
            ErrorKind::Unsupported,
            ErrorKind::Mount,
            ErrorKind::Measure,
            ErrorKind::NotRoot,
        ] {
            assert_eq!(code(k), 3);
        }
        assert_eq!(code(ErrorKind::Interrupted), 130);
    }

    #[test]
    fn argument_parsing() {
        let ok = |args: &[&str]| Cli::try_parse_from(args).is_ok();
        assert!(ok(&["bootwarden"]));
        assert!(ok(&["bootwarden", "verify"]));
        assert!(ok(&["bootwarden", "verify", "boot", "esp", "--full"]));
        assert!(ok(&["bootwarden", "--store", "/x", "verify", "--quiet"]));
        assert!(ok(&[
            "bootwarden",
            "verify",
            "--store",
            "/x",
            "--password-fd",
            "3"
        ]));
        assert!(ok(&[
            "bootwarden",
            "enroll",
            "/dev/sda1",
            "--kind",
            "raw",
            "--name",
            "x"
        ]));
        assert!(ok(&["bootwarden", "enroll", "--recommended", "/dev/sda"]));
        assert!(ok(&["bootwarden", "enroll", "--efivars"]));
        assert!(ok(&["bootwarden", "accept", "boot", "--yes"]));
        // Enroll needs something to enroll, and only one mode at a time.
        assert!(!ok(&["bootwarden", "enroll"]));
        assert!(!ok(&["bootwarden", "enroll", "/dev/sda1", "--efivars"]));
        assert!(!ok(&[
            "bootwarden",
            "enroll",
            "/dev/sda1",
            "--recommended",
            "/dev/sda"
        ]));
        assert!(!ok(&[
            "bootwarden",
            "enroll",
            "--kind",
            "bogus",
            "/dev/sda1"
        ]));
        // Only one password source.
        assert!(!ok(&[
            "bootwarden",
            "--password-file",
            "f",
            "--password-fd",
            "3",
            "status"
        ]));
        assert!(!ok(&["bootwarden", "frobnicate"]));
        assert!(!ok(&["bootwarden", "accept"]));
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
