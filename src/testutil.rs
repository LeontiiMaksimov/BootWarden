//! Helpers for unit tests.

use std::fs;
use std::path::{Path, PathBuf};

/// A temporary directory removed on drop.
pub struct TempDir {
    path: PathBuf,
}

impl TempDir {
    /// Create a fresh directory with a random name under the system temp dir.
    pub fn new(tag: &str) -> Self {
        let rnd: [u8; 8] = crate::util::random_bytes().expect("random bytes");
        let path = std::env::temp_dir().join(format!("bw-test-{tag}-{}", crate::util::hex(&rnd)));
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }

    /// Path of the directory.
    pub fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

/// A simulated machine: one GPT disk (a regular file) carrying a BIOS boot
/// partition (a regular file) and a `/boot` filesystem (a directory).
pub struct FakeMachine {
    pub tmp: TempDir,
    pub sys: std::sync::Arc<crate::system::FakeSystem>,
    pub disk: PathBuf,
    pub boot: PathBuf,
    pub bios: PathBuf,
}

/// Build a [`FakeMachine`] with devices `sda` (disk), `sda1` (BIOS boot)
/// and `sda2` (ext4 "boot").
pub fn fake_machine(tag: &str) -> FakeMachine {
    use crate::device::BlockDevice;
    let tmp = TempDir::new(tag);
    let disk = tmp.path().join("disk.img");
    fs::write(
        &disk,
        crate::layout::testimg::gpt_disk(8192, &[(2048, 4095), (4096, 8000)]),
    )
    .expect("write disk image");
    let boot = tmp.path().join("boot");
    fs::create_dir_all(boot.join("grub")).expect("mkdir");
    fs::write(boot.join("vmlinuz"), b"kernel v1").expect("write");
    fs::write(boot.join("initramfs.img"), b"initramfs v1").expect("write");
    fs::write(boot.join("grub/grub.cfg"), b"menuentry").expect("write");
    let bios = tmp.path().join("bios.img");
    fs::write(&bios, vec![0xC0u8; 1 << 20]).expect("write");

    let dev = |kname: &str, path: &Path, parent: Option<&str>| BlockDevice {
        kname: kname.into(),
        path: path.to_path_buf(),
        parents: parent.map(|p| vec![p.to_owned()]).unwrap_or_default(),
        dev_type: if parent.is_some() { "part" } else { "disk" }.into(),
        size: fs::metadata(path).map(|m| m.len()).unwrap_or(0).max(1),
        ..Default::default()
    };
    let mut d_disk = dev("sda", &disk, None);
    d_disk.wwn = Some("0x5000".into());
    d_disk.serial = Some("SER1".into());
    d_disk.pttype = Some("gpt".into());
    d_disk.ptuuid = Some("pt-1".into());
    d_disk.maj_min = Some((8, 0));
    let mut d_bios = dev("sda1", &bios, Some("sda"));
    d_bios.partuuid = Some("part-1".into());
    d_bios.parttype = Some(crate::device::PARTTYPE_BIOS_BOOT.into());
    d_bios.maj_min = Some((8, 1));
    let mut d_boot = dev("sda2", &boot, Some("sda"));
    d_boot.partuuid = Some("part-2".into());
    d_boot.uuid = Some("fs-boot".into());
    d_boot.fstype = Some("ext4".into());
    d_boot.label = Some("boot".into());
    d_boot.maj_min = Some((8, 2));

    let sys = std::sync::Arc::new(crate::system::FakeSystem::new(vec![d_disk, d_bios, d_boot]));
    FakeMachine {
        tmp,
        sys,
        disk,
        boot,
        bios,
    }
}
