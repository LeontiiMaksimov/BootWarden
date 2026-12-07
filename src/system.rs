//! The boundary between BootWarden and the machine it runs on.
//!
//! Everything that touches real devices goes through the [`System`] trait:
//! listing block devices, reading the mount table, opening a device for raw
//! reads and mounting a filesystem read-only. [`LinuxSystem`] is the real
//! implementation. `FakeSystem` exists only in test builds and lets regular
//! files and directories stand in for devices.

use crate::device::{self, BlockDevice, MountEntry};
use crate::error::{Error, ErrorKind, Result};
use std::fs::File;
use std::os::unix::fs::{FileTypeExt, MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// A filesystem made available for reading.
pub trait MountedTree {
    /// Directory under which the filesystem's content is visible.
    fn root(&self) -> &Path;
    /// Whether every entry must be on the same device number as the root.
    fn same_device(&self) -> bool;
    /// Notes about how the mount was made that the user should see.
    fn warnings(&self) -> Vec<String>;
    /// Unmount and clean up, reporting failure. Dropping without calling
    /// this also cleans up, but silently.
    fn close(self: Box<Self>) -> Result<()>;
}

/// Access to the machine.
pub trait System: Send + Sync {
    /// All block devices.
    fn list_devices(&self) -> Result<Vec<BlockDevice>>;
    /// The current mount table.
    fn mounts(&self) -> Result<Vec<MountEntry>>;
    /// Open a device for reading raw bytes.
    fn open_device(&self, dev: &BlockDevice) -> Result<File>;
    /// Mount `dev` read-only in a private place.
    fn mount_readonly(&self, dev: &BlockDevice, fstype: &str) -> Result<Box<dyn MountedTree>>;
    /// Directory holding UEFI variables, if the machine booted via UEFI.
    fn efivars_dir(&self) -> Option<PathBuf>;
    /// Whether the process has the privileges device access needs.
    fn is_root(&self) -> bool;
    /// Current time, seconds since the Unix epoch.
    fn now(&self) -> u64;
}

/// The machine's block devices and mount table, read once per operation.
///
/// Every device is probed when it is listed (one `blkid` per device), so an
/// operation that covers several targets lists once and looks its devices
/// up here. Identity is re-checked where it matters, right before reading:
/// the device number of every opened node and of every mount is compared
/// with the listing.
pub struct Listing {
    pub devices: Vec<BlockDevice>,
    pub mounts: Vec<MountEntry>,
}

impl Listing {
    /// List devices and mounts now.
    pub fn take(sys: &dyn System) -> Result<Self> {
        Ok(Self {
            devices: sys.list_devices()?,
            mounts: sys.mounts()?,
        })
    }

    /// Find a device from a user-supplied specification
    /// (see [`device::find_by_spec`]).
    pub fn find(&self, spec: &str) -> Result<&BlockDevice> {
        device::find_by_spec(&self.devices, spec)
    }
}

/// The real machine.
#[derive(Default)]
pub struct LinuxSystem;

/// Where efivarfs is mounted.
pub const EFIVARS_DIR: &str = "/sys/firmware/efi/efivars";

/// Where external tools are looked up when the environment has no `PATH`.
const DEFAULT_PATH: &str = "/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin";

/// The search path for external tools: the absolute directories of `raw`
/// (the caller's `PATH`), or [`DEFAULT_PATH`] if there are none. Relative
/// entries (`.`, an empty entry, `bin`) would make a root process run a
/// program found in whatever directory it was started from.
fn search_path(raw: Option<std::ffi::OsString>) -> std::ffi::OsString {
    let absolute: Vec<PathBuf> = raw
        .iter()
        .flat_map(std::env::split_paths)
        .filter(|p| p.is_absolute())
        .collect();
    if absolute.is_empty() {
        return DEFAULT_PATH.into();
    }
    std::env::join_paths(absolute).unwrap_or_else(|_| DEFAULT_PATH.into())
}

/// A command for an external tool (`lsblk`, `blkid`, `blockdev`) with a
/// minimal environment: the absolute directories of the caller's `PATH`
/// (or a standard one), the C locale for parseable output, and no
/// standard input.
pub(crate) fn tool(program: &str) -> Command {
    let path = search_path(std::env::var_os("PATH"));
    let mut cmd = Command::new(program);
    cmd.env_clear()
        .env("PATH", path)
        .env("LC_ALL", "C")
        .stdin(Stdio::null());
    cmd
}

/// Why an external tool could not be started, with the package to
/// install when it is missing.
pub(crate) fn cannot_run(program: &str, e: &std::io::Error) -> String {
    if e.kind() == std::io::ErrorKind::NotFound {
        format!(
            "the program `{program}` was not found. BootWarden needs lsblk, blkid and blockdev \
             from util-linux (the BusyBox versions lack options it uses). Install util-linux \
             on the live system, for example `xbps-install util-linux` on Void Linux"
        )
    } else {
        format!("cannot run {program}: {}", crate::error::io_text(e))
    }
}

fn run_tool(program: &str, args: &[&str]) -> Result<Vec<u8>> {
    let out = tool(program)
        .args(args)
        .output()
        .map_err(|e| Error::new(ErrorKind::Device, cannot_run(program, &e)))?;
    if !out.status.success() {
        return Err(Error::new(
            ErrorKind::Device,
            format!(
                "{program} failed ({}): {}",
                out.status,
                crate::util::sanitize(String::from_utf8_lossy(&out.stderr).trim())
            ),
        ));
    }
    Ok(out.stdout)
}

impl System for LinuxSystem {
    fn list_devices(&self) -> Result<Vec<BlockDevice>> {
        let out = run_tool(
            "lsblk",
            &["--json", "--bytes", "--output", device::LSBLK_COLUMNS],
        )?;
        let text = String::from_utf8(out)
            .map_err(|_| Error::new(ErrorKind::Device, "lsblk output is not valid UTF-8"))?;
        let mut devices = device::parse_lsblk_json(&text)?;
        probe_devices(&mut devices);
        Ok(devices)
    }

    fn mounts(&self) -> Result<Vec<MountEntry>> {
        let text = std::fs::read_to_string("/proc/self/mountinfo").map_err(|e| {
            Error::new(
                ErrorKind::Device,
                format!("cannot read /proc/self/mountinfo: {e}"),
            )
        })?;
        device::parse_mountinfo(&text)
    }

    fn open_device(&self, dev: &BlockDevice) -> Result<File> {
        let f = std::fs::OpenOptions::new()
            .read(true)
            .custom_flags(nix::fcntl::OFlag::O_NOCTTY.bits())
            .open(&dev.path)
            .map_err(|e| {
                Error::new(
                    ErrorKind::Measure,
                    format!("cannot open {}: {e}", dev.path.display()),
                )
            })?;
        let meta = f.metadata().map_err(|e| {
            Error::new(
                ErrorKind::Measure,
                format!("cannot stat {}: {e}", dev.path.display()),
            )
        })?;
        if !meta.file_type().is_block_device() {
            return Err(Error::new(
                ErrorKind::Measure,
                format!("{} is not a block device", dev.path.display()),
            ));
        }
        check_dev_number(dev, meta.rdev())?;
        Ok(f)
    }

    fn mount_readonly(&self, dev: &BlockDevice, fstype: &str) -> Result<Box<dyn MountedTree>> {
        let guard = crate::mount::MountGuard::mount(dev, fstype)?;
        Ok(Box::new(guard))
    }

    fn efivars_dir(&self) -> Option<PathBuf> {
        let p = PathBuf::from(EFIVARS_DIR);
        p.is_dir().then_some(p)
    }

    fn is_root(&self) -> bool {
        nix::unistd::geteuid().is_root()
    }

    fn now(&self) -> u64 {
        crate::util::now_unix()
    }
}

/// Probe each device's content directly with `blkid -p` and let the result
/// replace what lsblk reported. lsblk takes filesystem types and UUIDs from
/// the udev database, which does not exist on systems without udev; the
/// direct probe always reads the device.
///
/// If the probe cannot be done for a device (blkid missing, I/O error,
/// unexpected exit status), lsblk's values are kept but marked as
/// unconfirmed, and file mode refuses that device.
fn probe_devices(devices: &mut [BlockDevice]) {
    for dev in devices.iter_mut() {
        if dev.size == 0 {
            continue;
        }
        let out = tool("blkid")
            .args(["-p", "-o", "export"])
            .arg(&dev.path)
            .output();
        dev.apply_probe(&probe_outcome(out));
    }
}

/// Interpret the result of running `blkid -p -o export` on one device.
fn probe_outcome(out: std::io::Result<std::process::Output>) -> device::Probe {
    let out = match out {
        Ok(o) => o,
        Err(e) => return device::Probe::Failed(cannot_run("blkid", &e)),
    };
    match out.status.code() {
        Some(0) => device::Probe::Found(device::parse_blkid_export(&String::from_utf8_lossy(
            &out.stdout,
        ))),
        // Exit code 2 means "nothing found" when blkid printed no error;
        // with an error message the probe itself failed.
        Some(2) if out.stderr.is_empty() => device::Probe::Nothing,
        Some(8) => device::Probe::Ambivalent,
        _ => device::Probe::Failed(format!(
            "blkid failed ({}): {}",
            out.status,
            crate::util::sanitize(String::from_utf8_lossy(&out.stderr).trim())
        )),
    }
}

/// Fail unless the opened node's device number is the one lsblk reported.
/// Guards against device names being reassigned between listing and opening.
pub(crate) fn check_dev_number(dev: &BlockDevice, rdev: u64) -> Result<()> {
    let actual = (
        nix::sys::stat::major(rdev) as u32,
        nix::sys::stat::minor(rdev) as u32,
    );
    match dev.maj_min {
        Some(expected) if expected == actual => Ok(()),
        Some(expected) => Err(Error::new(
            ErrorKind::Measure,
            format!(
                "{} has device number {}:{} but {}:{} was expected; devices changed during the run",
                dev.path.display(),
                actual.0,
                actual.1,
                expected.0,
                expected.1
            ),
        )),
        None => Err(Error::new(
            ErrorKind::Measure,
            format!("no device number known for {}", dev.path.display()),
        )),
    }
}

#[cfg(any(test, feature = "test-seams"))]
pub use fake::FakeSystem;

#[cfg(any(test, feature = "test-seams"))]
mod fake {
    use super::*;
    use std::sync::Mutex;

    /// A stand-in machine for tests. Device "paths" point at regular files
    /// (raw reads) or directories (stand-ins for mounted filesystems; raw
    /// reads of such a device go to `<directory>.raw` if that file exists).
    ///
    /// Compiled only for tests and with the `test-seams` feature; release
    /// builds do not contain it.
    pub struct FakeSystem {
        pub devices: Mutex<Vec<BlockDevice>>,
        pub mounts: Mutex<Vec<MountEntry>>,
        pub efivars: Mutex<Option<PathBuf>>,
        pub now: Mutex<u64>,
        /// Number of trees currently "mounted".
        pub open_mounts: std::sync::Arc<std::sync::atomic::AtomicUsize>,
    }

    impl FakeSystem {
        /// A fake machine with the given devices and nothing mounted.
        pub fn new(devices: Vec<BlockDevice>) -> Self {
            Self {
                devices: Mutex::new(devices),
                mounts: Mutex::new(Vec::new()),
                efivars: Mutex::new(None),
                now: Mutex::new(1_800_000_000),
                open_mounts: Default::default(),
            }
        }

        /// Build from the environment: `BOOTWARDEN_TEST_LSBLK` names a file
        /// with lsblk JSON, `BOOTWARDEN_TEST_MOUNTINFO` optionally a
        /// mountinfo file, `BOOTWARDEN_TEST_EFIVARS` optionally a directory.
        pub fn from_env() -> Result<Option<Self>> {
            let Some(lsblk) = std::env::var_os("BOOTWARDEN_TEST_LSBLK") else {
                return Ok(None);
            };
            let text = std::fs::read_to_string(&lsblk)
                .map_err(|e| Error::io("cannot read BOOTWARDEN_TEST_LSBLK file", e))?;
            let sys = Self::new(device::parse_lsblk_json(&text)?);
            if let Some(mi) = std::env::var_os("BOOTWARDEN_TEST_MOUNTINFO") {
                let text = std::fs::read_to_string(&mi)
                    .map_err(|e| Error::io("cannot read BOOTWARDEN_TEST_MOUNTINFO file", e))?;
                *sys.mounts.lock().expect("lock") = device::parse_mountinfo(&text)?;
            }
            if let Some(dir) = std::env::var_os("BOOTWARDEN_TEST_EFIVARS") {
                *sys.efivars.lock().expect("lock") = Some(PathBuf::from(dir));
            }
            if let Some(now) = std::env::var("BOOTWARDEN_TEST_NOW")
                .ok()
                .and_then(|s| s.parse().ok())
            {
                *sys.now.lock().expect("lock") = now;
            }
            Ok(Some(sys))
        }
    }

    struct FakeTree {
        root: PathBuf,
        counter: std::sync::Arc<std::sync::atomic::AtomicUsize>,
    }

    impl MountedTree for FakeTree {
        fn root(&self) -> &Path {
            &self.root
        }
        fn same_device(&self) -> bool {
            true
        }
        fn warnings(&self) -> Vec<String> {
            Vec::new()
        }
        fn close(self: Box<Self>) -> Result<()> {
            Ok(())
        }
    }

    impl Drop for FakeTree {
        fn drop(&mut self) {
            self.counter
                .fetch_sub(1, std::sync::atomic::Ordering::SeqCst);
        }
    }

    impl System for FakeSystem {
        fn list_devices(&self) -> Result<Vec<BlockDevice>> {
            // Re-stat sizes so that tests can grow or shrink stand-in files.
            let mut devs = self.devices.lock().expect("lock").clone();
            for d in &mut devs {
                if let Ok(m) = std::fs::metadata(&d.path)
                    && m.is_file()
                {
                    d.size = m.len();
                }
            }
            Ok(devs)
        }

        fn mounts(&self) -> Result<Vec<MountEntry>> {
            Ok(self.mounts.lock().expect("lock").clone())
        }

        fn open_device(&self, dev: &BlockDevice) -> Result<File> {
            // A filesystem stand-in (a directory) may have its "raw bytes"
            // next to it, in a file named like it with `.raw` appended.
            let raw = PathBuf::from(format!("{}.raw", dev.path.display()));
            let path = if dev.path.is_dir() && raw.is_file() {
                raw
            } else {
                dev.path.clone()
            };
            let f = File::open(&path).map_err(|e| {
                Error::new(
                    ErrorKind::Measure,
                    format!("cannot open {}: {e}", dev.path.display()),
                )
            })?;
            let meta = f.metadata().map_err(|e| Error::io("stat", e))?;
            if !meta.is_file() {
                return Err(Error::new(
                    ErrorKind::Measure,
                    format!("{} is not a regular file (fake device)", dev.path.display()),
                ));
            }
            Ok(f)
        }

        fn mount_readonly(&self, dev: &BlockDevice, _fstype: &str) -> Result<Box<dyn MountedTree>> {
            if !dev.path.is_dir() {
                return Err(Error::new(
                    ErrorKind::Mount,
                    format!(
                        "cannot mount {}: not a directory (fake filesystem)",
                        dev.path.display()
                    ),
                ));
            }
            self.open_mounts
                .fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            Ok(Box::new(FakeTree {
                root: dev.path.clone(),
                counter: self.open_mounts.clone(),
            }))
        }

        fn efivars_dir(&self) -> Option<PathBuf> {
            self.efivars.lock().expect("lock").clone()
        }

        fn is_root(&self) -> bool {
            true
        }

        fn now(&self) -> u64 {
            *self.now.lock().expect("lock")
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tools_are_searched_only_in_absolute_directories() {
        let sp = |s: Option<&str>| search_path(s.map(Into::into));
        assert_eq!(sp(None), DEFAULT_PATH);
        assert_eq!(sp(Some("")), DEFAULT_PATH);
        assert_eq!(sp(Some(".")), DEFAULT_PATH);
        assert_eq!(sp(Some("::bin:.")), DEFAULT_PATH);
        assert_eq!(sp(Some(":/usr/bin:.:/sbin:")), "/usr/bin:/sbin");
        assert_eq!(sp(Some("/opt/x/bin")), "/opt/x/bin");
    }

    #[test]
    fn device_number_check() {
        let dev = BlockDevice {
            path: "/dev/x".into(),
            maj_min: Some((8, 1)),
            ..Default::default()
        };
        let rdev = nix::sys::stat::makedev(8, 1);
        assert!(check_dev_number(&dev, rdev).is_ok());
        let other = nix::sys::stat::makedev(8, 2);
        assert_eq!(
            check_dev_number(&dev, other).unwrap_err().kind(),
            ErrorKind::Measure
        );
        let unknown = BlockDevice::default();
        assert!(check_dev_number(&unknown, rdev).is_err());
    }

    #[test]
    fn linux_system_refuses_non_block_devices() {
        let dev = BlockDevice {
            path: "/dev/null".into(),
            maj_min: Some((1, 3)),
            ..Default::default()
        };
        let e = LinuxSystem.open_device(&dev).unwrap_err();
        assert_eq!(e.kind(), ErrorKind::Measure);
        let missing = BlockDevice {
            path: "/dev/bootwarden-does-not-exist".into(),
            maj_min: Some((1, 3)),
            ..Default::default()
        };
        assert!(LinuxSystem.open_device(&missing).is_err());
    }

    #[test]
    fn blkid_outcomes_and_failures_are_never_silently_ignored() {
        use crate::device::Probe;
        use std::os::unix::process::ExitStatusExt;
        let out = |code: i32, stdout: &str, stderr: &str| {
            Ok(std::process::Output {
                status: std::process::ExitStatus::from_raw(code << 8),
                stdout: stdout.as_bytes().to_vec(),
                stderr: stderr.as_bytes().to_vec(),
            })
        };
        assert_eq!(
            probe_outcome(out(0, "TYPE=ext4\nUUID=u\n", "")),
            Probe::Found(vec![
                ("TYPE".into(), "ext4".into()),
                ("UUID".into(), "u".into())
            ])
        );
        assert_eq!(probe_outcome(out(2, "", "")), Probe::Nothing);
        assert_eq!(probe_outcome(out(8, "", "")), Probe::Ambivalent);
        // Failures: an error message with exit code 2, other exit codes, a
        // signal, and a missing program.
        let failures = [
            probe_outcome(out(2, "", "error: /dev/sdz: No medium found")),
            probe_outcome(out(4, "", "")),
            probe_outcome(Ok(std::process::Output {
                status: std::process::ExitStatus::from_raw(9),
                stdout: Vec::new(),
                stderr: Vec::new(),
            })),
            probe_outcome(Err(std::io::Error::from(std::io::ErrorKind::NotFound))),
        ];
        for f in failures {
            let Probe::Failed(reason) = &f else {
                panic!("expected a failed probe, got {f:?}");
            };
            // A device whose probe failed keeps lsblk's view but is refused
            // in file mode.
            let mut dev = BlockDevice {
                fstype: Some("ext4".into()),
                uuid: Some("u".into()),
                partuuid: Some("p".into()),
                ..Default::default()
            };
            dev.apply_probe(&f);
            assert_eq!(dev.fstype.as_deref(), Some("ext4"));
            assert_eq!(dev.partuuid.as_deref(), Some("p"));
            assert!(dev.probe_error.as_ref().unwrap().contains(reason.as_str()));
        }
    }

    #[test]
    fn external_tool_failure_is_a_device_error() {
        let e = run_tool("bootwarden-no-such-tool", &[]).unwrap_err();
        assert_eq!(e.kind(), ErrorKind::Device);
        assert!(e.to_string().contains("install"), "{e}");
        assert!(e.to_string().contains("util-linux"), "{e}");
        let e = run_tool("false", &[]).unwrap_err();
        assert_eq!(e.kind(), ErrorKind::Device);
    }
}
