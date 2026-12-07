//! Command line interface.

use crate::device::{self, BlockDevice};
use crate::error::{Error, ErrorKind, Result};
use crate::model::{Target, TargetKind};
use crate::ops;
use crate::password::{self, PasswordSource};
use crate::store::{self, KdfParams, Session, StoreState};
use crate::system::{Listing, System};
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

/// The long help's closing text, ending with `$tail`.
macro_rules! after_help {
    ($tail:literal) => {
        concat!(
            "\
EXIT CODES:
  0    MATCH: every enrolled target equals its baseline (or the command succeeded)
  1    MISMATCH: at least one target differs from its baseline
  2    invalid command line, or a confirmation was not given
  3    NOT VERIFIED, PARTIAL MATCH or MATCH, BUT NOT TRUSTWORTHY: a target could
       not be measured, not every enrolled target was checked, or the disk under
       test is in use; also any other error
  4    the store could not be opened (missing, wrong password, modified,
       unsupported, in use) or the password was not accepted
  130  interrupted
Only exit code 0 means go ahead.

STORE LOCATION:
  --store PATH, else $BOOTWARDEN_STORE, else /var/lib/bootwarden/bootwarden.store.
  Keep the store on the live USB, never on the disk being checked.

FIRST TIME (from the live USB, as root, nothing on the internal disk mounted):
  bootwarden init                                choose the store password
  bootwarden devices                             find the internal disk
  bootwarden enroll --recommended /dev/nvme0n1   record its baseline
  bootwarden verify                              must print RESULT: MATCH

BEFORE EVERY BOOT:
  bootwarden verify

AFTER A KERNEL OR BOOT LOADER UPDATE YOU MADE:
  bootwarden verify            reports a MISMATCH: read what changed
  bootwarden diff boot         every change of target 'boot', with SHA-256 digests
  bootwarden accept boot       store the new baseline (or: accept --changed)

STRONGER, ONCE THE INSTALLED SYSTEM MOUNTS /boot AND THE ESP READ-ONLY:
  bootwarden enroll --recommended --strict /dev/nvme0n1
                               adds raw targets that cover every byte of them
                               (README: \"Harden the installed system\")

",
            $tail,
            "Documentation: README.md, docs/THREAT_MODEL.md, docs/DESIGN.md"
        )
    };
}

#[cfg(feature = "tui")]
const AFTER_HELP: &str =
    after_help!("Run without a command for the interactive interface (it does the same).\n");
#[cfg(not(feature = "tui"))]
const AFTER_HELP: &str = after_help!("This build has no interactive interface.\n");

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
    ///
    /// Without this option: $BOOTWARDEN_STORE if set and not empty, else
    /// /var/lib/bootwarden/bootwarden.store.
    #[arg(
        long,
        global = true,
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
    /// Argon2id memory cost in MiB (19 to 1024). Every unlock needs this much
    /// free memory; on a live system with little RAM choose less, e.g. 64
    #[arg(long, value_name = "MIB", default_value_t = KdfParams::DEFAULT.m_cost_kib / 1024)]
    pub kdf_memory_mib: u32,
    /// Argon2id passes over memory (2 to 64)
    #[arg(long, value_name = "N", default_value_t = KdfParams::DEFAULT.t_cost)]
    pub kdf_passes: u32,
}

#[derive(Args, Debug)]
pub struct EnrollArgs {
    /// Device to enroll: a path such as /dev/sda1, UUID=..., or PARTUUID=...
    /// With --recommended: the whole disk, such as /dev/nvme0n1
    #[arg(
        value_name = "DEVICE",
        required_unless_present = "efivars",
        conflicts_with = "efivars"
    )]
    pub device: Option<String>,
    /// How to measure the device
    #[arg(long, value_enum, default_value_t = KindArg::Auto, conflicts_with = "recommended")]
    pub kind: KindArg,
    /// Name for the new target (default: derived from the device)
    #[arg(long, value_name = "NAME", conflicts_with = "recommended")]
    pub name: Option<String>,
    /// Enroll everything suggested on the disk DEVICE (see `bootwarden
    /// devices`); targets already enrolled are left as they are
    #[arg(long, conflicts_with = "efivars")]
    pub recommended: bool,
    /// With --recommended: also measure every byte of the boot filesystems
    /// (raw targets), which closes what file mode cannot see. Needs the
    /// installed system to mount /boot and the ESP read-only
    #[arg(long, requires = "recommended")]
    pub strict: bool,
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
    /// Print every difference, with SHA-256 digests (default: what changed,
    /// at most 20 lines per target)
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
    ///
    /// You choose the store password here (at least 10 characters, different
    /// from your disk passphrase). Refuses to overwrite an existing store.
    #[command(after_help = "EXAMPLES:
  bootwarden --store /mnt/usb/bootwarden.store init
  bootwarden init --kdf-memory-mib 64      on a live system with little RAM")]
    Init(InitArgs),
    /// List disks and partitions and what could be enrolled
    ///
    /// Marks with * what is recommended, explains why a disk has no
    /// recommendation (removable, or something on it is mounted), and ends
    /// with the command to enroll the internal disk. Needs no store.
    Devices,
    /// Measure a device and record the result as its baseline
    ///
    /// Do this at a moment when you trust the machine, from the live USB,
    /// with nothing on the internal disk mounted.
    #[command(after_help = "EXAMPLES:
  bootwarden enroll --recommended /dev/nvme0n1      everything marked * on that disk
  bootwarden enroll --recommended --strict /dev/nvme0n1
                                                    the same, plus raw targets for /boot
                                                    and the ESP (they must be mounted
                                                    read-only in the installed system)
  bootwarden enroll /dev/nvme0n1p2                  one device, kind chosen automatically
  bootwarden enroll /dev/nvme0n1p2 --kind raw --name boot-raw
  bootwarden enroll PARTUUID=0a1b2c3d-...           by identifier
  bootwarden enroll --efivars                       UEFI variables (optional, noisy)")]
    Enroll(EnrollArgs),
    /// Remove a target and its baseline
    ///
    /// The target is no longer checked. Asks you to type REMOVE.
    Remove {
        /// Name of the target (see `bootwarden status`)
        target: String,
        /// Do not ask for confirmation
        #[arg(long)]
        yes: bool,
    },
    /// Measure targets and compare them with their baselines
    ///
    /// Never changes a baseline. Run it before every boot of the internal
    /// disk. Only RESULT: MATCH (exit code 0) means go ahead.
    #[command(after_help = "RESULTS AND EXIT CODES:
  0  MATCH                       every enrolled target equals its baseline
  1  MISMATCH                    at least one target differs
  3  NOT VERIFIED                a target could not be measured, or nothing is enrolled
  3  PARTIAL MATCH               you named targets; the others were not checked
  3  MATCH, BUT NOT TRUSTWORTHY  the disk under test has mounted filesystems, or
                                 a disk that no target is on is attached
  4  the store could not be opened; 130 interrupted

EXAMPLES:
  bootwarden verify
  bootwarden verify --quiet || echo \"DO NOT ENTER YOUR PASSPHRASE\"")]
    Verify(VerifyArgs),
    /// Measure one target and list every difference from its baseline
    ///
    /// Shows SHA-256 digests to compare with `sha256sum`. Read-only: neither
    /// the baseline nor the verification counter changes. Exit code 0 if
    /// there is no difference, 1 if there is, 3 if it cannot be measured or
    /// its disk is in use.
    Diff {
        /// Name of the target (see `bootwarden status`)
        target: String,
    },
    /// Measure targets and store the results as their new baselines
    ///
    /// Use this after a change you made yourself, such as a kernel or boot
    /// loader update. Every difference is shown first, with SHA-256 digests,
    /// and nothing is stored until you type ACCEPT. If any named target
    /// cannot be measured, nothing is stored.
    #[command(after_help = "EXAMPLES:
  bootwarden accept boot             one target
  bootwarden accept boot esp         several targets, one confirmation
  bootwarden accept --changed        every target that differs from its baseline")]
    Accept {
        /// Names of the targets (see `bootwarden status`)
        #[arg(
            value_name = "TARGET",
            required_unless_present = "changed",
            conflicts_with = "changed"
        )]
        targets: Vec<String>,
        /// Every enrolled target that currently differs from its baseline
        #[arg(long)]
        changed: bool,
        /// Do not ask for confirmation (you are accepting without review)
        #[arg(long)]
        yes: bool,
    },
    /// Show the store's counters, targets and their last results
    Status,
    /// Show one target's baseline in full (every path and digest)
    Show {
        /// Name of the target (see `bootwarden status`)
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
                "this command reads block devices and mounts filesystems, so it must run as \
                 root: log in as root on the live system, or prefix the command with sudo",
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
    let throttle = crate::util::Throttle::new();
    move |done, total| {
        if !tty || !throttle.ready(done, total) {
            return;
        }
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
    for line in ops::note_lines(warnings, untrusted) {
        out!("    {line}");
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
                "{} already exists; refusing to overwrite it. To use it, run `bootwarden status`. \
                 To start over, move it away yourself first",
                ctx.store_path.display()
            ),
        ));
    }
    err!("Creating a NEW store at {}.", ctx.store_path.display());
    err!(
        "This is right for a first setup. If you already had a store, stop (Ctrl-C): it is not \
         at this path, and you need to find out why before you trust anything."
    );
    if let Some(w) = ops::store_location_warning(ctx.sys.as_ref(), &ctx.store_path) {
        err!("{w}");
    }
    if let Some(n) = crate::legacy::notice_for_store(&ctx.store_path) {
        err!("{n}");
    }
    err!(
        "Choose a password of at least {} characters, different from your disk passphrase. \
         There is no recovery if you forget it.",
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
    out!("Next: `bootwarden devices` to find the internal disk, then");
    out!("      `bootwarden enroll --recommended DISK` to record its baseline.");
    Ok(EXIT_MATCH)
}

fn cmd_devices(ctx: &Context) -> Result<i32> {
    ctx.require_root()?;
    let listing = Listing::take(ctx.sys.as_ref())?;
    let (devices, mounts) = (&listing.devices, &listing.mounts);
    let cands = ops::candidates(devices, mounts, ctx.sys.efivars_dir().is_some());
    out!("Disks and partitions:");
    for d in devices {
        let depth = if d.is_top_level() {
            0
        } else {
            1 + usize::from(d.dev_type != "part")
        };
        let mut desc = d.describe();
        if d.is_top_level() {
            let mut tags = Vec::new();
            if d.tran.as_deref() == Some("usb") {
                tags.push("USB");
            }
            if d.removable {
                tags.push("removable");
            }
            if !tags.is_empty() {
                desc.push_str(&format!(" [{}]", tags.join(", ")));
            }
        }
        let mut ids = Vec::new();
        if let Some(u) = &d.uuid {
            ids.push(format!("UUID={}", sanitize(u)));
        }
        if let Some(p) = &d.partuuid {
            ids.push(format!("PARTUUID={}", sanitize(p)));
        }
        if d.is_top_level() {
            let id = device::DiskId::of(d);
            if !id.is_empty() {
                ids.push(id.describe());
            }
        }
        let mounted = device::mounts_of(d, mounts);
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
        let mut line = format!("{}{desc}", "  ".repeat(depth + 1));
        if !ids.is_empty() {
            line.push_str("  ");
            line.push_str(&ids.join(" "));
        }
        out!("{line}{mount_note}");
    }
    out!();
    out!("What can be enrolled (* = recommended, + = added by --strict):");
    if cands.is_empty() {
        out!("  nothing found");
    }
    for c in &cands {
        let path = c.device(devices).map_or_else(
            || "(this machine)".to_owned(),
            |d| d.path.display().to_string(),
        );
        out!(
            "  {} {:<20} --kind {:<12} {}",
            if c.recommended {
                "*"
            } else if c.strict {
                "+"
            } else {
                " "
            },
            sanitize(&path),
            c.kind.name(),
            c.reason
        );
    }
    // Why disks that have something to enroll get no recommendation.
    let mut recommended_disks: Vec<&BlockDevice> = Vec::new();
    let mut excluded = Vec::new();
    let mut uncovered = Vec::new();
    for top in devices.iter().filter(|d| d.is_top_level()) {
        uncovered.extend(ops::uncovered_notes(devices, top));
        let subtree = device::subtree_of(devices, top);
        let on_disk: Vec<&ops::Candidate> = cands
            .iter()
            .filter(|c| {
                c.device(devices)
                    .is_some_and(|d| subtree.iter().any(|s| s.kname == d.kname))
            })
            .collect();
        if on_disk.iter().any(|c| c.recommended) {
            recommended_disks.push(top);
        } else if !on_disk.is_empty()
            && let Some(why) = ops::not_recommended_because(devices, mounts, top)
        {
            excluded.push(format!("{}: {why}", top.path.display()));
        }
    }
    if !excluded.is_empty() {
        out!();
        out!("Nothing is recommended on these disks:");
        for why in excluded {
            out!("  {why}.");
        }
    }
    if !uncovered.is_empty() {
        out!();
        out!("Not covered by the recommended targets:");
        for n in uncovered {
            out!("  {n}.");
        }
    }
    out!();
    if recommended_disks.is_empty() {
        out!(
            "No disk has recommended targets. The internal disk must be connected, and nothing \
             on it may be mounted. You can still enroll a device by name: `bootwarden enroll \
             DEVICE`."
        );
    } else {
        out!(
            "Next step: record the baseline of the internal disk (check that it is the right one):"
        );
        for d in &recommended_disks {
            out!(
                "  bootwarden enroll --recommended {}",
                sanitize(&d.path.to_string_lossy())
            );
        }
        if cands.iter().any(|c| c.strict) {
            out!();
            out!(
                "--strict also measures every byte of /boot and the ESP, which closes what file \
                 mode cannot see."
            );
            out!(
                "It needs the installed system to mount them read-only (README: \"Harden the \
                 installed system\"); otherwise every boot shows a mismatch."
            );
        }
    }
    Ok(EXIT_MATCH)
}

/// One thing to enroll.
struct Enrollment<'a> {
    dev: Option<&'a BlockDevice>,
    kind: TargetKind,
    name: Option<&'a str>,
    /// What it covers, for a recommended target.
    covers: Option<&'a str>,
}

fn enroll_one(
    ctx: &Context,
    session: &mut Session,
    listing: &Listing,
    what: &Enrollment<'_>,
    notes: &mut Vec<String>,
) -> Result<String> {
    let label = what.dev.map_or_else(
        || "UEFI variables".to_owned(),
        |d| d.path.display().to_string(),
    );
    let progress = progress_printer(label);
    let prepared = ops::prepare_enroll(
        ctx.sys.as_ref(),
        listing,
        what.dev,
        what.kind,
        &progress,
        &ctx.cancel,
    )?;
    let enrolled = prepared.enroll_into(&mut session.data, what.name, ctx.sys.now())?;
    for (i, line) in enrolled.lines.iter().enumerate() {
        out!("{line}");
        if i == 0
            && let Some(c) = what.covers
        {
            out!("    covers:        {c}");
        }
    }
    ops::push_distinct(notes, enrolled.notes);
    Ok(enrolled.name)
}

fn cmd_enroll(ctx: &Context, args: &EnrollArgs) -> Result<i32> {
    ctx.require_root()?;
    let recommended = args.recommended;
    // Find the devices before asking for the password, so that a typo in
    // a device name is reported at once.
    let listing = Listing::take(ctx.sys.as_ref())?;
    let name = args.name.as_deref();
    // What to enroll: (device, kind, name, what it covers, added by
    // --strict).
    type Pick<'a> = (
        Option<&'a BlockDevice>,
        TargetKind,
        Option<&'a str>,
        Option<String>,
        bool,
    );
    let mut strict_offered = false;
    let picks: Vec<Pick> = if args.efivars {
        vec![(None, TargetKind::EfiVars, name, None, false)]
    } else if let Some(disk_spec) = args.device.as_ref().filter(|_| recommended) {
        let disk = listing.find(disk_spec)?;
        if !disk.is_top_level() {
            return Err(Error::new(
                ErrorKind::Usage,
                format!(
                    "{} is a partition, not a whole disk. Give the disk it is on (see \
                     `bootwarden devices`), or enroll just this partition with \
                     `bootwarden enroll {}`",
                    disk.path.display(),
                    disk.path.display()
                ),
            ));
        }
        let subtree = device::subtree_of(&listing.devices, disk);
        let on_disk: Vec<ops::Candidate> =
            ops::candidates(&listing.devices, &listing.mounts, false)
                .into_iter()
                .filter(|c| {
                    c.device(&listing.devices)
                        .is_some_and(|dev| subtree.iter().any(|d| d.kname == dev.kname))
                })
                .collect();
        strict_offered = on_disk.iter().any(|c| c.strict);
        let picks: Vec<_> = on_disk
            .into_iter()
            .filter(|c| c.recommended || (args.strict && c.strict))
            .filter_map(|c| {
                let dev = c.device(&listing.devices)?;
                Some((Some(dev), c.kind, None, Some(c.reason), c.strict))
            })
            .collect();
        if picks.is_empty() {
            let why = ops::not_recommended_because(&listing.devices, &listing.mounts, disk)
                .unwrap_or_else(|| {
                    "it has no partition table or boot partitions that BootWarden knows".to_owned()
                });
            return Err(Error::new(
                ErrorKind::Usage,
                format!(
                    "nothing is recommended on {}: {why}. Check with `bootwarden devices` that \
                     this is the internal disk; to enroll something there anyway, name the \
                     device: `bootwarden enroll DEVICE`",
                    disk.path.display()
                ),
            ));
        }
        for n in ops::uncovered_notes(&listing.devices, disk) {
            out!("note: {n}.");
        }
        picks
    } else if let Some(spec) = &args.device {
        let dev = listing.find(spec)?;
        vec![(Some(dev), args.kind.resolve(dev)?, name, None, false)]
    } else {
        Vec::new()
    };
    let mut session = ctx.open()?;
    let mut failures = 0;
    let mut enrolled = 0;
    let mut strict_names = Vec::new();
    let mut notes = Vec::new();
    for (dev, kind, name, covers, strict) in picks {
        // Measuring again what is already enrolled would only end in a
        // refusal; with --recommended, enrolling again just adds what is new
        // (for example the raw targets of --strict).
        if let Some(t) = ops::enrolled_as(&session.data.targets, &listing.devices, dev, kind) {
            let msg = format!(
                "{} is already enrolled as target '{}' ({}). To store its current state as the \
                 new baseline, run `bootwarden accept {}`",
                dev.map_or_else(
                    || "UEFI variables".to_owned(),
                    |d| d.path.display().to_string()
                ),
                t.name,
                kind.name(),
                t.name
            );
            if !recommended {
                return Err(Error::new(ErrorKind::Usage, msg));
            }
            out!(
                "Already enrolled: '{}' ({}): {}",
                t.name,
                kind.name(),
                dev.map_or_else(String::new, |d| sanitize(&d.path.to_string_lossy()))
            );
            if strict {
                strict_names.push(t.name.clone());
            }
            continue;
        }
        let what = Enrollment {
            dev,
            kind,
            name,
            covers: covers.as_deref(),
        };
        match enroll_one(ctx, &mut session, &listing, &what, &mut notes) {
            Ok(target) => {
                enrolled += 1;
                if strict {
                    strict_names.push(target);
                }
            }
            // A single target's failure is the command's failure. Of the
            // recommended set, the others are still enrolled.
            Err(e) if !recommended || e.kind() == ErrorKind::Interrupted => return Err(e),
            Err(e) => {
                failures += 1;
                out!(
                    "FAILED to enroll {} as {}: {e}",
                    dev.map_or_else(|| "?".to_owned(), |d| d.path.display().to_string()),
                    kind.name()
                );
            }
        }
    }
    if enrolled > 0 {
        session.save()?;
    }
    if args.strict {
        // The strict summary says what these notes say, in two lines.
        let covered = [
            format!("note: {}", ops::FILE_MODE_NOTE),
            format!("note: {}", ops::RAW_FS_NOTE),
        ];
        notes.retain(|n| !covered.contains(n));
    }
    if !notes.is_empty() {
        out!();
        for n in &notes {
            out!("{n}");
        }
    }
    if !strict_names.is_empty() {
        out!();
        for line in ops::strict_summary(&strict_names) {
            out!("{line}");
        }
    }
    out!();
    if failures > 0 {
        out!(
            "{} could NOT be enrolled; {} not protected.",
            crate::util::count(failures, "suggested target", "suggested targets"),
            if failures == 1 { "it is" } else { "they are" }
        );
        return Ok(EXIT_ERROR);
    }
    if enrolled == 0 {
        out!("Nothing new to enroll: everything selected is already enrolled.");
        return Ok(EXIT_MATCH);
    }
    out!(
        "Saved. Run `bootwarden verify` now to confirm {} matches.",
        if recommended { "everything" } else { "it" }
    );
    if strict_offered
        && !args.strict
        && let Some(disk) = &args.device
    {
        out!(
            "Stronger, once the installed system mounts /boot and the ESP read-only: \
             `bootwarden enroll --recommended --strict {}` (README: \"Harden the installed \
             system\").",
            sanitize(disk)
        );
    }
    Ok(EXIT_MATCH)
}

fn confirm(yes: bool, word: &str, question: &str) -> Result<()> {
    if yes {
        return Ok(());
    }
    let answer = password::prompt_line(&format!(
        "{question}\nType {word} (in capitals) to confirm, anything else to cancel: "
    ))?;
    if answer == word {
        Ok(())
    } else {
        Err(Error::new(
            ErrorKind::Usage,
            format!("not confirmed (you did not type {word}); nothing was changed"),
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

/// How much of each difference to print.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Detail {
    /// What changed and sizes, at most 20 lines per target (`verify`).
    Brief,
    /// Everything, with digests (`verify --full`, `diff`, `accept`).
    Full,
}

fn print_diff(name: &str, diff: &verify::Diff, detail: Detail) {
    let lines = diff.lines(detail == Detail::Full);
    let limit = if detail == Detail::Full {
        lines.len()
    } else {
        20
    };
    for l in lines.iter().take(limit) {
        out!("    {l}");
    }
    if lines.len() > limit {
        out!(
            "    ... {} more lines: run `bootwarden diff {name}` to see them all",
            lines.len() - limit
        );
    } else if detail == Detail::Brief {
        out!("    (SHA-256 digests of these changes: `bootwarden diff {name}`)");
    }
}

/// Print each target's result. Notes about an untrusted environment are
/// the same for every target of a disk; they are printed once, by
/// [`print_untrusted`].
fn print_report(report: &Report, detail: Detail) {
    for t in &report.targets {
        out!("{}", target_line(t));
        if let Verdict::Mismatch(d) = &t.verdict {
            print_diff(&t.name, d, detail);
        }
        if let Some(n) = t.files_match_note() {
            out!("    {n}");
        }
        print_notes(&t.warnings, &[]);
    }
}

fn print_untrusted(reasons: &[String]) {
    for r in reasons {
        out!("NOT TRUSTWORTHY: {r}.");
    }
}

/// The overall result: one unmistakable line, what it means, what to do.
pub(crate) fn headline_lines(h: &verify::Headline) -> Vec<String> {
    let mut out = vec![format!("RESULT: {}", h.title), h.text.clone()];
    if h.level == verify::Level::Good {
        out.extend(h.advice.iter().cloned());
    } else {
        out.push("What to do now:".to_owned());
        out.extend(h.advice.iter().map(|a| format!("  - {a}")));
        if !h.causes.is_empty() {
            out.push("What legitimately causes such changes:".to_owned());
            out.extend(h.causes.iter().map(|c| format!("  - {c}")));
        }
    }
    out
}

fn print_headline(h: &verify::Headline) {
    for line in headline_lines(h) {
        out!("{line}");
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
    let headline = report.headline();
    if args.quiet {
        out!("RESULT: {}", headline.title);
    } else {
        print_report(
            &report,
            if args.full {
                Detail::Full
            } else {
                Detail::Brief
            },
        );
        out!();
        let untrusted = report.untrusted_reasons();
        if !untrusted.is_empty() {
            print_untrusted(&untrusted);
            out!();
        }
        print_headline(&headline);
    }
    let mut code = report.exit_code(args.allow_untrusted_env);
    if report.interrupted {
        return Ok(code);
    }
    if !args.no_record {
        report.record_into(&mut session.data, ctx.sys.now());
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

fn print_baseline_line(t: &Target) {
    out!(
        "Baseline of '{}' ({}): accepted {} (revision {}).",
        t.name,
        t.kind.name(),
        fmt_time(t.baseline_accepted_at),
        t.baseline_revision,
    );
}

fn cmd_diff(ctx: &Context, target: &str) -> Result<i32> {
    ctx.require_root()?;
    let session = ctx.open()?;
    let t = session.data.require(target)?;
    let progress = progress_printer(target.to_owned());
    let report = verify::verify_targets(
        ctx.sys.as_ref(),
        &[t],
        session.data.targets.len(),
        &|e| {
            if let VerifyEvent::Progress(_, done, total) = e {
                progress(done, total);
            }
        },
        &ctx.cancel,
    );
    print_baseline_line(t);
    if t.kind == TargetKind::Files {
        out!("File digests are SHA-256, the same values `sha256sum` prints.");
    }
    print_report(&report, Detail::Full);
    // Only what concerns this target: whether other disks are attached
    // matters for the verdict on the machine (`verify`), not for a diff.
    let untrusted = &report.targets[0].untrusted;
    print_untrusted(untrusted);
    Ok(match &report.targets[0].verdict {
        Verdict::Match => {
            out!("No differences.");
            if !untrusted.is_empty() {
                EXIT_ERROR
            } else {
                EXIT_MATCH
            }
        }
        Verdict::Mismatch(_) => {
            out!();
            out!(
                "A {} target changes when {}.",
                t.kind.name(),
                t.kind.legitimate_changes()
            );
            out!(
                "If you made every change listed above yourself, store them with \
                 `bootwarden accept {}`. Nothing has been changed.",
                t.name
            );
            verify::EXIT_MISMATCH
        }
        Verdict::Error { kind, .. } if *kind == ErrorKind::Interrupted => EXIT_INTERRUPTED,
        Verdict::Error { .. } => EXIT_ERROR,
    })
}

fn cmd_accept(ctx: &Context, names: &[String], changed: bool, yes: bool) -> Result<i32> {
    ctx.require_root()?;
    let mut session = ctx.open()?;
    let targets: Vec<Target> = if changed {
        session.data.targets.clone()
    } else {
        let mut v: Vec<Target> = Vec::new();
        for name in names {
            let t = session.data.require(name)?;
            if !v.iter().any(|x| x.id == t.id) {
                v.push(t.clone());
            }
        }
        v
    };
    if targets.is_empty() {
        out!("No targets are enrolled. Nothing to accept.");
        return Ok(EXIT_MATCH);
    }
    // Measure everything first: what is shown is what will be stored, and
    // nothing is stored unless every target could be measured.
    let mut candidates = Vec::new();
    let mut failed = Vec::new();
    for t in &targets {
        let progress = progress_printer(t.name.clone());
        match ops::prepare_accept(ctx.sys.as_ref(), t, &progress, &ctx.cancel) {
            Ok(c) => candidates.push((t, c)),
            Err(e) if targets.len() == 1 || e.kind() == ErrorKind::Interrupted => return Err(e),
            Err(e) => {
                out!("[ERROR   ] {} ({}): {e}", t.name, t.kind.name());
                failed.push(t.name.as_str());
            }
        }
    }
    if !failed.is_empty() {
        out!();
        out!(
            "Nothing was stored: {} could not be measured ({}). Fix that and run accept again.",
            crate::util::count(failed.len(), "target", "targets"),
            failed.join(", ")
        );
        return Ok(EXIT_ERROR);
    }
    if candidates.iter().any(|(t, _)| t.kind == TargetKind::Files) {
        out!("File digests are SHA-256, the same values `sha256sum` prints.");
    }
    let mut untrusted = Vec::new();
    let mut to_store = Vec::new();
    for (t, cand) in candidates {
        ops::push_distinct(&mut untrusted, cand.untrusted.clone());
        let Some(diff) = &cand.diff else {
            if !changed {
                out!("'{}' equals its baseline. Nothing to accept.", t.name);
            }
            continue;
        };
        print_baseline_line(t);
        out!("Differences now: {}", diff.summary());
        print_diff(&t.name, diff, Detail::Full);
        print_notes(&cand.warnings, &[]);
        out!();
        to_store.push(cand);
    }
    if to_store.is_empty() {
        if changed {
            out!("Every target equals its baseline. Nothing to accept.");
        }
        return Ok(EXIT_MATCH);
    }
    for u in &untrusted {
        out!("NOT TRUSTWORTHY: {u}.");
    }
    let listed: Vec<String> = to_store.iter().map(|c| c.target.clone()).collect();
    confirm(
        yes,
        "ACCEPT",
        &format!(
            "Store the current state of {} as the new baseline? Every change listed above will \
             be trusted from now on. Only do this for changes you made yourself.",
            listed
                .iter()
                .map(|n| format!("'{n}'"))
                .collect::<Vec<_>>()
                .join(", ")
        ),
    )?;
    let now = ctx.sys.now();
    for cand in to_store {
        session
            .data
            .accept_baseline(&cand.target, cand.measurement, now)?;
    }
    session.save()?;
    for n in &listed {
        out!("New baseline stored for '{n}'.");
    }
    out!("Run `bootwarden verify` now: it must print RESULT: MATCH.");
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
    if let Some(n) = crate::legacy::notice_for_store(&ctx.store_path) {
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
            // Segments tile the region; show one line per run of a label.
            for run in r.segments.chunk_by(|a, b| a.label == b.label) {
                let (first, last) = (&run[0], &run[run.len() - 1]);
                out!(
                    "    {:#012x}..{:#012x}  {} ({} segment(s))",
                    r.offset + first.offset,
                    r.offset + last.offset + last.len,
                    first.label.describe(),
                    run.len()
                );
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

/// The store path: `--store`, else `BOOTWARDEN_STORE` if set and not empty,
/// else the default.
fn store_path(option: Option<PathBuf>) -> PathBuf {
    option
        .or_else(|| {
            std::env::var_os("BOOTWARDEN_STORE")
                .filter(|v| !v.is_empty())
                .map(PathBuf::from)
        })
        .unwrap_or_else(|| PathBuf::from(DEFAULT_STORE_PATH))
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
        store_path: store_path(cli.store),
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
        Command::Accept {
            targets,
            changed,
            yes,
        } => cmd_accept(&ctx, &targets, changed, yes),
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
    #[cfg(feature = "test-seams")]
    err!(
        "bootwarden: this binary was built with the test-seams feature. \
         Do not rely on it; build with `cargo build --release`."
    );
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
        assert!(ok(&[
            "bootwarden",
            "enroll",
            "--recommended",
            "--strict",
            "/dev/sda"
        ]));
        assert!(ok(&[
            "bootwarden",
            "enroll",
            "/dev/sda",
            "--recommended",
            "--strict"
        ]));
        assert!(!ok(&["bootwarden", "enroll", "--strict", "/dev/sda"]));
        assert!(!ok(&["bootwarden", "enroll", "--recommended"]));
        assert!(!ok(&["bootwarden", "enroll", "--recommended", "--efivars"]));
        assert!(!ok(&[
            "bootwarden",
            "enroll",
            "--recommended",
            "/dev/sda",
            "--name",
            "x"
        ]));
        assert!(!ok(&[
            "bootwarden",
            "enroll",
            "--recommended",
            "/dev/sda",
            "--kind",
            "raw"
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
}
