//! Read-only mounting of a filesystem under test.
//!
//! The filesystem on the internal disk is attacker-controlled input to the
//! kernel's filesystem driver. Mounting it is the only practical way to get a
//! file-level view, so the mount is made as inert as possible:
//!
//! * a private mount namespace for the measuring thread, so the mount is
//!   invisible to the rest of the system and disappears with that thread
//!   even if cleanup never runs;
//! * the block device is switched to read-only at the block layer first
//!   (`blockdev --setro`), then mounted `ro,nodev,nosuid,noexec,noatime`
//!   with journal replay disabled for the filesystem type;
//! * the mount point is a fresh directory with a random name and mode 0700;
//! * after mounting, the measuring thread's own mount table
//!   (`/proc/thread-self/mountinfo`) and the device number are checked
//!   to prove that the directory really is the filesystem that was asked for
//!   before a single file is read.

use crate::device::BlockDevice;
use crate::error::{Error, ErrorKind, Result};
use crate::system::MountedTree;
use nix::mount::{MntFlags, MsFlags};
use std::cell::Cell;
use std::fs;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{DirBuilderExt, MetadataExt};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

fn mount_err(msg: impl Into<String>) -> Error {
    Error::new(ErrorKind::Mount, msg)
}

/// Filesystem-specific mount data strings to try, in order. Every candidate
/// disables journal/log replay where the filesystem has one.
pub fn mount_data_candidates(fstype: &str) -> Result<Vec<Option<&'static str>>> {
    Ok(match fstype {
        "ext3" | "ext4" => vec![Some("noload")],
        "ext2" | "vfat" | "exfat" => vec![None],
        "xfs" => vec![Some("norecovery")],
        // Always the top-level tree (subvolume id 5), never the default
        // subvolume: the default is a pointer stored on the disk, so an
        // attacker could point it at a clean snapshot while a boot loader
        // that reads the top level (GRUB does) loads modified files. Every
        // other subvolume is reachable from the top level and is walked.
        "btrfs" => vec![
            Some("rescue=nologreplay,subvolid=5"),
            Some("nologreplay,subvolid=5"),
        ],
        other => {
            return Err(Error::new(
                ErrorKind::Unsupported,
                format!(
                    "filesystem type '{}' is not supported in file mode (supported: {}); \
                     use a raw target instead",
                    crate::util::sanitize(other),
                    crate::device::SUPPORTED_FILESYSTEMS.join(", ")
                ),
            ));
        }
    })
}

thread_local! {
    static NAMESPACE_PRIVATE: Cell<Option<bool>> = const { Cell::new(None) };
}

/// Move the calling thread into its own mount namespace with propagation
/// switched off. Done once per thread. Returns whether it worked.
fn enter_private_namespace() -> bool {
    if let Some(done) = NAMESPACE_PRIVATE.with(Cell::get) {
        return done;
    }
    let ok = nix::sched::unshare(nix::sched::CloneFlags::CLONE_NEWNS).is_ok()
        && nix::mount::mount(
            None::<&str>,
            "/",
            None::<&str>,
            MsFlags::MS_REC | MsFlags::MS_PRIVATE,
            None::<&str>,
        )
        .is_ok();
    NAMESPACE_PRIVATE.with(|c| c.set(Some(ok)));
    ok
}

/// The command for `blockdev <args> <dev>`.
///
/// It runs in a process group of its own, so that a Ctrl-C typed while it
/// runs is not delivered to it: an interrupted `--setrw` during cleanup
/// would leave the device read-only until reboot.
fn blockdev_command(args: &[&str], dev: &Path) -> Command {
    let mut cmd = crate::system::tool("blockdev");
    cmd.args(args)
        .arg(dev)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .process_group(0);
    cmd
}

fn blockdev(args: &[&str], dev: &Path) -> bool {
    blockdev_command(args, dev)
        .status()
        .is_ok_and(|s| s.success())
}

/// Create a fresh private directory. Fails if the name already exists, so a
/// pre-created directory or symlink can never be adopted.
fn make_private_dir() -> Result<PathBuf> {
    let base = if Path::new("/run").is_dir() {
        PathBuf::from("/run")
    } else {
        std::env::temp_dir()
    };
    // Resolve symlinks in the base so the path matches what the kernel
    // reports in mountinfo.
    let base = fs::canonicalize(&base)
        .map_err(|e| mount_err(format!("cannot resolve {}: {e}", base.display())))?;
    let rnd: [u8; 16] = crate::util::random_bytes()?;
    let dir = base.join(format!("bootwarden-{}", crate::util::hex(&rnd)));
    fs::DirBuilder::new()
        .mode(0o700)
        .create(&dir)
        .map_err(|e| {
            mount_err(format!(
                "cannot create private directory {}: {e}",
                dir.display()
            ))
        })?;
    let meta = fs::symlink_metadata(&dir)
        .map_err(|e| mount_err(format!("cannot stat {}: {e}", dir.display())))?;
    if !meta.is_dir()
        || meta.mode() & 0o7777 != 0o700
        || meta.uid() != nix::unistd::geteuid().as_raw()
    {
        let _ = fs::remove_dir(&dir);
        return Err(mount_err(format!(
            "private directory {} does not have the expected owner and mode",
            dir.display()
        )));
    }
    Ok(dir)
}

/// Refuse a filesystem whose first sector also reads as a partition table
/// (see [`crate::layout::has_partition_table`]): a boot loader may follow
/// it to a filesystem that file mode never sees.
fn refuse_hidden_partition_table(dev: &BlockDevice) -> Result<()> {
    use std::io::Read;
    use std::os::unix::fs::{FileTypeExt, OpenOptionsExt};
    let mut f = fs::OpenOptions::new()
        .read(true)
        .custom_flags(nix::fcntl::OFlag::O_NOCTTY.bits())
        .open(&dev.path)
        .map_err(|e| mount_err(format!("cannot open {}: {e}", dev.path.display())))?;
    let meta = f
        .metadata()
        .map_err(|e| mount_err(format!("cannot stat {}: {e}", dev.path.display())))?;
    if !meta.file_type().is_block_device() {
        return Err(mount_err(format!(
            "{} is not a block device",
            dev.path.display()
        )));
    }
    crate::system::check_dev_number(dev, meta.rdev())?;
    let mut sector = [0u8; 512];
    f.read_exact(&mut sector)
        .map_err(|e| mount_err(format!("cannot read {}: {e}", dev.path.display())))?;
    if crate::layout::has_partition_table(&sector) {
        return Err(Error::new(
            ErrorKind::Unsupported,
            format!(
                "the first sector of {} holds a partition table besides the filesystem. Linux \
                 ignores it, but a boot loader may follow it to a filesystem that file mode \
                 never sees. Normal installers do not create this: treat it as tampering unless \
                 you know why it is there, and do not enroll this filesystem again to get past \
                 it. A raw target on this partition measures every byte",
                dev.path.display()
            ),
        ));
    }
    Ok(())
}

/// A mounted filesystem. Unmounts and removes its directories on drop.
pub struct MountGuard {
    base: PathBuf,
    mnt: PathBuf,
    dev_path: PathBuf,
    mounted: bool,
    restore_rw: bool,
    same_device: bool,
    warnings: Vec<String>,
}

impl MountGuard {
    /// Mount `dev` read-only and verify the result.
    pub fn mount(dev: &BlockDevice, fstype: &str) -> Result<Self> {
        let candidates = mount_data_candidates(fstype)?;
        refuse_hidden_partition_table(dev)?;
        let mut warnings = Vec::new();
        if !enter_private_namespace() {
            warnings.push(
                "could not create a private mount namespace; the temporary mount is visible to \
                 other processes until it is unmounted"
                    .to_owned(),
            );
        }

        let base = make_private_dir()?;
        let mnt = base.join("mnt");
        let mut guard = Self {
            base,
            mnt: mnt.clone(),
            dev_path: dev.path.clone(),
            mounted: false,
            restore_rw: false,
            same_device: fstype != "btrfs",
            warnings,
        };
        fs::DirBuilder::new()
            .mode(0o700)
            .create(&mnt)
            .map_err(|e| mount_err(format!("cannot create mount point: {e}")))?;
        let parent_dev = fs::symlink_metadata(&guard.base)
            .map_err(|e| mount_err(format!("cannot stat mount base: {e}")))?
            .dev();

        // Block-layer write protection. Filesystem drivers consult this flag
        // and skip recovery work they would otherwise do even on a read-only
        // mount (ext4 orphan cleanup, for example).
        if !dev.read_only {
            if blockdev(&["--setro"], &dev.path) {
                guard.restore_rw = true;
            } else {
                guard.warnings.push(format!(
                    "could not switch {} to read-only at the block layer (is `blockdev` installed?); \
                     relying on mount options alone",
                    dev.path.display()
                ));
            }
        }

        let flags = MsFlags::MS_RDONLY
            | MsFlags::MS_NODEV
            | MsFlags::MS_NOSUID
            | MsFlags::MS_NOEXEC
            | MsFlags::MS_NOATIME;
        let mut last_err = None;
        for data in candidates {
            match nix::mount::mount(
                Some(dev.path.as_path()),
                mnt.as_path(),
                Some(fstype),
                flags,
                data,
            ) {
                Ok(()) => {
                    guard.mounted = true;
                    last_err = None;
                    break;
                }
                Err(e) => last_err = Some((e, data)),
            }
        }
        if let Some((e, data)) = last_err {
            let hint = match e {
                nix::errno::Errno::EBUSY => {
                    " (the filesystem is probably mounted read-write elsewhere; unmount it first)"
                }
                nix::errno::Errno::ENODEV => " (the kernel has no driver for this filesystem type)",
                nix::errno::Errno::EPERM | nix::errno::Errno::EACCES => " (are you root?)",
                _ => "",
            };
            return Err(mount_err(format!(
                "mounting {} as {} read-only (options: {}) failed: {e}{hint}",
                dev.path.display(),
                fstype,
                data.unwrap_or("none"),
            )));
        }

        guard.verify(dev, fstype, parent_dev)?;
        Ok(guard)
    }

    /// Prove that `self.mnt` is the read-only mount of `dev` just made.
    fn verify(&self, dev: &BlockDevice, fstype: &str, parent_dev: u64) -> Result<()> {
        // The namespace is per thread, so the table must be the calling
        // thread's: `/proc/self` would describe the main thread instead.
        let text = fs::read_to_string("/proc/thread-self/mountinfo")
            .map_err(|e| mount_err(format!("cannot read mountinfo to verify the mount: {e}")))?;
        let table = crate::device::parse_mountinfo(&text)
            .map_err(|e| mount_err(format!("cannot verify the mount: {e}")))?;
        let mine: Vec<_> = table
            .iter()
            .filter(|m| m.mount_point == self.mnt.as_os_str().as_bytes())
            .collect();
        if mine.len() != 1 {
            return Err(mount_err(format!(
                "expected exactly one mount at {}, found {}",
                self.mnt.display(),
                mine.len()
            )));
        }
        let m = mine[0];
        if m.fstype != fstype {
            return Err(mount_err(format!(
                "mount at {} has type {} instead of {fstype}",
                self.mnt.display(),
                crate::util::sanitize(&m.fstype)
            )));
        }
        if !m.options.iter().any(|o| o == "ro") {
            return Err(mount_err("the new mount is not read-only"));
        }
        for needed in ["nodev", "nosuid", "noexec"] {
            if !m.options.iter().any(|o| o == needed) {
                return Err(mount_err(format!(
                    "the new mount lacks the {needed} option"
                )));
            }
        }
        if m.source != dev.path.as_os_str().as_bytes() {
            return Err(mount_err(format!(
                "mount at {} comes from {} instead of {}",
                self.mnt.display(),
                crate::util::escape_bytes(&m.source),
                dev.path.display()
            )));
        }
        let st = fs::symlink_metadata(&self.mnt)
            .map_err(|e| mount_err(format!("cannot stat the new mount: {e}")))?;
        if st.dev() == parent_dev {
            return Err(mount_err(
                "the mount point is still on the parent filesystem",
            ));
        }
        if self.same_device {
            let actual = (
                nix::sys::stat::major(st.dev()) as u32,
                nix::sys::stat::minor(st.dev()) as u32,
            );
            if dev.maj_min != Some(actual) || m.maj_min != actual {
                return Err(mount_err(format!(
                    "the mounted filesystem has device number {}:{}, not that of {}",
                    actual.0,
                    actual.1,
                    dev.path.display()
                )));
            }
        }
        if m.superblock_writable() {
            return Err(mount_err(
                "the filesystem's superblock is writable (it is mounted read-write elsewhere)",
            ));
        }
        Ok(())
    }

    fn cleanup(&mut self) -> Result<()> {
        let mut problems = Vec::new();
        if self.mounted {
            let mut done = false;
            for attempt in 0..5 {
                match nix::mount::umount2(self.mnt.as_path(), MntFlags::empty()) {
                    Ok(()) => {
                        done = true;
                        break;
                    }
                    Err(nix::errno::Errno::EBUSY) if attempt < 4 => {
                        std::thread::sleep(std::time::Duration::from_millis(100));
                    }
                    Err(_) => break,
                }
            }
            if !done {
                match nix::mount::umount2(self.mnt.as_path(), MntFlags::MNT_DETACH) {
                    Ok(()) => problems.push(format!(
                        "{} was busy and had to be detached lazily",
                        self.mnt.display()
                    )),
                    Err(e) => problems.push(format!("cannot unmount {}: {e}", self.mnt.display())),
                }
            }
            self.mounted = false;
        }
        if self.restore_rw {
            if !blockdev(&["--setrw"], &self.dev_path) {
                problems.push(format!(
                    "could not switch {} back to read-write; it stays read-only until reboot",
                    self.dev_path.display()
                ));
            }
            self.restore_rw = false;
        }
        // remove_dir only removes empty directories: if the unmount failed,
        // nothing on the target filesystem can be deleted by this.
        if self.mnt.exists()
            && let Err(e) = fs::remove_dir(&self.mnt)
        {
            problems.push(format!("cannot remove {}: {e}", self.mnt.display()));
        }
        if self.base.exists()
            && let Err(e) = fs::remove_dir(&self.base)
        {
            problems.push(format!("cannot remove {}: {e}", self.base.display()));
        }
        if problems.is_empty() {
            Ok(())
        } else {
            Err(mount_err(problems.join("; ")))
        }
    }
}

impl MountedTree for MountGuard {
    fn root(&self) -> &Path {
        &self.mnt
    }

    fn same_device(&self) -> bool {
        self.same_device
    }

    fn warnings(&self) -> Vec<String> {
        self.warnings.clone()
    }

    fn close(mut self: Box<Self>) -> Result<()> {
        self.cleanup()
    }
}

impl Drop for MountGuard {
    fn drop(&mut self) {
        let _ = self.cleanup();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_supported_filesystem_has_mount_data_and_journals_are_not_replayed() {
        for fs in crate::device::SUPPORTED_FILESYSTEMS {
            assert!(mount_data_candidates(fs).is_ok(), "{fs}");
        }
        assert_eq!(mount_data_candidates("ext4").unwrap(), vec![Some("noload")]);
        assert_eq!(mount_data_candidates("ext3").unwrap(), vec![Some("noload")]);
        assert_eq!(
            mount_data_candidates("xfs").unwrap(),
            vec![Some("norecovery")]
        );
        // btrfs: no log replay, and always the top-level tree rather than
        // the default subvolume the disk names.
        assert!(mount_data_candidates("btrfs").unwrap().iter().all(|d| {
            d.is_some_and(|s| s.contains("nologreplay") && s.split(',').any(|o| o == "subvolid=5"))
        }));
    }

    #[test]
    fn blockdev_runs_in_its_own_process_group() {
        let cmd = blockdev_command(&["--setrw"], Path::new("/dev/x"));
        let args: Vec<_> = cmd.get_args().collect();
        assert_eq!(cmd.get_program(), "blockdev");
        assert_eq!(args, ["--setrw", "/dev/x"]);
        // The same setup around a shell that reports its own process group
        // (field 5 of /proc/self/stat) and process id.
        let mut sh = crate::system::tool("sh");
        sh.args([
            "-c",
            "read -r pid _ _ _ pgrp _ < /proc/self/stat; echo $pid $pgrp",
        ])
        .process_group(0);
        let out = sh.output().unwrap();
        let text = String::from_utf8(out.stdout).unwrap();
        let ids: Vec<&str> = text.split_whitespace().collect();
        assert_eq!(ids.len(), 2, "{text}");
        assert_eq!(ids[0], ids[1], "the child leads its own process group");
    }

    #[test]
    fn unsupported_filesystems_are_refused() {
        for fs in [
            "ntfs",
            "crypto_LUKS",
            "swap",
            "",
            "LVM2_member",
            "zfs_member",
            "ext4\n",
        ] {
            assert_eq!(
                mount_data_candidates(fs).unwrap_err().kind(),
                ErrorKind::Unsupported,
                "{fs:?}"
            );
        }
    }

    /// Needs root and a free loop device: `cargo test -- --ignored`.
    #[test]
    #[ignore = "needs root, mkfs.ext4 and loop devices"]
    fn real_loop_mount_is_read_only_verified_and_cleaned_up() {
        use crate::system::{LinuxSystem, System};
        use crate::testutil::TempDir;
        use std::process::Command;
        if !nix::unistd::geteuid().is_root() {
            eprintln!("skipping: not root");
            return;
        }
        let t = TempDir::new("loop");
        let img = t.path().join("fs.img");
        let f = fs::File::create(&img).unwrap();
        f.set_len(32 << 20).unwrap();
        drop(f);
        assert!(
            Command::new("mkfs.ext4")
                .args(["-q", "-F"])
                .arg(&img)
                .status()
                .unwrap()
                .success()
        );
        let out = Command::new("losetup")
            .args(["-f", "--show"])
            .arg(&img)
            .output()
            .unwrap();
        assert!(out.status.success(), "losetup failed");
        let loopdev = String::from_utf8(out.stdout).unwrap().trim().to_owned();
        let result = std::panic::catch_unwind(|| {
            let listing = crate::system::Listing::take(&LinuxSystem).unwrap();
            let dev = listing
                .devices
                .iter()
                .find(|d| d.path == Path::new(&loopdev))
                .unwrap()
                .clone();
            assert_eq!(dev.fstype.as_deref(), Some("ext4"));
            // A file measurement mounts in a namespace of its own thread: the
            // calling thread stays in its namespace, and the block device is
            // writable again afterwards.
            let ns = || fs::read_link("/proc/thread-self/ns/mnt").unwrap();
            let before = ns();
            let ctx = crate::measure::MeasureCtx {
                sys: &LinuxSystem,
                listing: &listing,
                progress: &|_, _| {},
                cancel: &std::sync::atomic::AtomicBool::new(false),
            };
            let m =
                crate::measure::measure_fresh(&ctx, crate::model::TargetKind::Files, Some(&dev))
                    .unwrap();
            assert!(m.measurement.summary().contains("ext4"));
            assert_eq!(ns(), before, "the calling thread changed namespace");
            let ro = Command::new("blockdev")
                .args(["--getro", &loopdev])
                .output()
                .unwrap();
            assert_eq!(String::from_utf8_lossy(&ro.stdout).trim(), "0");
            let tree = LinuxSystem.mount_readonly(&dev, "ext4").unwrap();
            let root = tree.root().to_path_buf();
            assert!(root.join("lost+found").is_dir());
            // Writing must fail.
            assert!(fs::write(root.join("x"), b"x").is_err());
            let base = root.parent().unwrap().to_path_buf();
            tree.close().unwrap();
            assert!(!base.exists(), "private directory left behind");
            // Dropping without close also cleans up.
            let tree = LinuxSystem.mount_readonly(&dev, "ext4").unwrap();
            let base = tree.root().parent().unwrap().to_path_buf();
            drop(tree);
            assert!(!base.exists());
            // Wrong filesystem type fails and cleans up.
            assert!(LinuxSystem.mount_readonly(&dev, "xfs").is_err());
        });
        let _ = Command::new("losetup").arg("-d").arg(&loopdev).status();
        result.unwrap();
    }

    /// xfs mounts read-only with `norecovery` and is walked. Needs root,
    /// mkfs.xfs and a free loop device: `cargo test -- --ignored`.
    #[test]
    #[ignore = "needs root, mkfs.xfs and loop devices"]
    fn real_loop_mount_xfs_is_read_only() {
        use crate::system::{LinuxSystem, System};
        use crate::testutil::TempDir;
        use std::process::Command;
        let have = |p: &str| {
            Command::new(p)
                .arg("--version")
                .output()
                .is_ok_and(|o| o.status.success())
        };
        if !nix::unistd::geteuid().is_root() || !have("mkfs.xfs") {
            eprintln!("skipping: needs root and mkfs.xfs");
            return;
        }
        let t = TempDir::new("xfs");
        let img = t.path().join("fs.img");
        fs::File::create(&img).unwrap().set_len(300 << 20).unwrap();
        assert!(
            Command::new("mkfs.xfs")
                .args(["-q", "-f"])
                .arg(&img)
                .status()
                .unwrap()
                .success()
        );
        let out = Command::new("losetup")
            .args(["-f", "--show"])
            .arg(&img)
            .output()
            .unwrap();
        assert!(out.status.success(), "losetup failed");
        let loopdev = String::from_utf8(out.stdout).unwrap().trim().to_owned();
        let result = std::panic::catch_unwind(|| {
            let listing = crate::system::Listing::take(&LinuxSystem).unwrap();
            let dev = listing
                .devices
                .iter()
                .find(|d| d.path == Path::new(&loopdev))
                .unwrap()
                .clone();
            assert_eq!(dev.fstype.as_deref(), Some("xfs"));
            let tree = LinuxSystem.mount_readonly(&dev, "xfs").unwrap();
            let root = tree.root().to_path_buf();
            assert!(fs::write(root.join("x"), b"x").is_err(), "xfs mount not ro");
            let base = root.parent().unwrap().to_path_buf();
            tree.close().unwrap();
            assert!(!base.exists(), "private directory left behind");
        });
        let _ = Command::new("losetup").arg("-d").arg(&loopdev).status();
        result.unwrap();
    }

    /// A partition table planted in the unused boot sector of a filesystem
    /// makes file mode refuse the filesystem before mounting it.
    /// Needs root, mkfs.ext4 and a free loop device.
    #[test]
    #[ignore = "needs root, mkfs.ext4 and loop devices"]
    fn filesystem_with_a_hidden_partition_table_is_refused() {
        use crate::system::{LinuxSystem, System};
        use crate::testutil::TempDir;
        use std::io::{Seek, SeekFrom, Write};
        use std::process::Command;
        if !nix::unistd::geteuid().is_root() {
            eprintln!("skipping: not root");
            return;
        }
        let t = TempDir::new("nested-pt");
        let img = t.path().join("fs.img");
        fs::File::create(&img).unwrap().set_len(32 << 20).unwrap();
        assert!(
            Command::new("mkfs.ext4")
                .args(["-q", "-F"])
                .arg(&img)
                .status()
                .unwrap()
                .success()
        );
        // ext4 leaves its first 1024 bytes unused: put one MBR entry there.
        let mut f = fs::OpenOptions::new().write(true).open(&img).unwrap();
        f.seek(SeekFrom::Start(446)).unwrap();
        let mut entry = [0u8; 16];
        entry[4] = 0x83;
        entry[8..12].copy_from_slice(&2048u32.to_le_bytes());
        entry[12..16].copy_from_slice(&4096u32.to_le_bytes());
        f.write_all(&entry).unwrap();
        f.seek(SeekFrom::Start(510)).unwrap();
        f.write_all(&[0x55, 0xAA]).unwrap();
        drop(f);
        let out = Command::new("losetup")
            .args(["-f", "--show"])
            .arg(&img)
            .output()
            .unwrap();
        assert!(out.status.success(), "losetup failed");
        let loopdev = String::from_utf8(out.stdout).unwrap().trim().to_owned();
        let result = std::panic::catch_unwind(|| {
            let listing = crate::system::Listing::take(&LinuxSystem).unwrap();
            let dev = listing
                .devices
                .iter()
                .find(|d| d.path == Path::new(&loopdev))
                .unwrap()
                .clone();
            assert_eq!(dev.fstype.as_deref(), Some("ext4"));
            let e = LinuxSystem.mount_readonly(&dev, "ext4").err().unwrap();
            assert_eq!(e.kind(), ErrorKind::Unsupported);
            assert!(e.to_string().contains("partition table"), "{e}");
        });
        let _ = Command::new("losetup").arg("-d").arg(&loopdev).status();
        result.unwrap();
    }

    /// A btrfs filesystem whose default subvolume is not the top level is
    /// still measured from the top level, so that what a boot loader reading
    /// the top level sees is what is measured.
    /// Needs root, btrfs-progs and a free loop device.
    #[test]
    #[ignore = "needs root, btrfs-progs and loop devices"]
    fn btrfs_is_measured_from_the_top_level_not_the_default_subvolume() {
        use crate::system::{LinuxSystem, System};
        use crate::testutil::TempDir;
        use std::process::Command;
        let have = |p: &str| {
            Command::new(p)
                .arg("--version")
                .output()
                .is_ok_and(|o| o.status.success())
        };
        if !nix::unistd::geteuid().is_root() || !have("mkfs.btrfs") || !have("btrfs") {
            eprintln!("skipping: needs root, mkfs.btrfs and btrfs");
            return;
        }
        let t = TempDir::new("btrfs");
        let img = t.path().join("fs.img");
        fs::File::create(&img).unwrap().set_len(160 << 20).unwrap();
        let ok = |c: &mut Command| c.status().unwrap().success();
        assert!(ok(Command::new("mkfs.btrfs").arg("-q").arg(&img)));
        let out = Command::new("losetup")
            .args(["-f", "--show"])
            .arg(&img)
            .output()
            .unwrap();
        assert!(out.status.success(), "losetup failed");
        let loopdev = String::from_utf8(out.stdout).unwrap().trim().to_owned();
        let mnt = t.path().join("mnt");
        fs::create_dir(&mnt).unwrap();
        let result = std::panic::catch_unwind(|| {
            // Prepare: a file at the top level, and a subvolume that is made
            // the default. A plain mount would show only the subvolume.
            assert!(ok(Command::new("mount").arg(&loopdev).arg(&mnt)));
            fs::write(mnt.join("top-level-file"), b"x").unwrap();
            let sub = mnt.join("sub");
            assert!(ok(Command::new("btrfs")
                .args(["-q", "subvolume", "create"])
                .arg(&sub)));
            fs::write(sub.join("inside"), b"y").unwrap();
            assert!(ok(Command::new("btrfs")
                .args(["subvolume", "set-default"])
                .arg(&sub)));
            assert!(ok(Command::new("umount").arg(&mnt)));

            let listing = crate::system::Listing::take(&LinuxSystem).unwrap();
            let dev = listing
                .devices
                .iter()
                .find(|d| d.path == Path::new(&loopdev))
                .unwrap()
                .clone();
            assert_eq!(dev.fstype.as_deref(), Some("btrfs"));
            let tree = LinuxSystem.mount_readonly(&dev, "btrfs").unwrap();
            let root = tree.root().to_path_buf();
            assert!(root.join("top-level-file").is_file(), "not the top level");
            assert!(root.join("sub/inside").is_file(), "subvolume not reachable");
            tree.close().unwrap();
        });
        let _ = Command::new("umount").arg(&mnt).status();
        let _ = Command::new("losetup").arg("-d").arg(&loopdev).status();
        result.unwrap();
    }
}
