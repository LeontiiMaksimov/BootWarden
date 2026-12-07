//! End-to-end tests of the command line: real binary, real store files,
//! simulated devices.
//!
//! The binary under test is built with the `test-seams` feature (enabled for
//! test builds only, through the self dev-dependency in `Cargo.toml`). With
//! `BOOTWARDEN_TEST_LSBLK` set it takes its device list from a JSON file in
//! which "device paths" are regular files (raw targets) or directories
//! (stand-ins for mounted filesystems). Release builds contain none of this.

use bootwarden::layout::testimg;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

const BIN: &str = env!("CARGO_BIN_EXE_bootwarden");
const PASSWORD: &str = "correct horse battery staple";

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let mut rnd = [0u8; 8];
        fs::File::open("/dev/urandom")
            .and_then(|mut f| std::io::Read::read_exact(&mut f, &mut rnd))
            .expect("urandom");
        let name: String = rnd.iter().map(|b| format!("{b:02x}")).collect();
        let p = std::env::temp_dir().join(format!("bw-cli-{tag}-{name}"));
        fs::create_dir_all(&p).expect("mkdir");
        Self(p)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct Machine {
    tmp: TempDir,
    store: PathBuf,
    pwfile: PathBuf,
    lsblk: PathBuf,
    disk: PathBuf,
    boot: PathBuf,
    esp: PathBuf,
    bios: PathBuf,
    mountinfo: Option<PathBuf>,
    efivars: Option<PathBuf>,
}

struct Ran {
    code: i32,
    stdout: String,
    stderr: String,
}

impl Ran {
    fn all(&self) -> String {
        format!("{}\n{}", self.stdout, self.stderr)
    }
}

fn ran(out: Output) -> Ran {
    Ran {
        code: out.status.code().expect("exit code"),
        stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
    }
}

impl Machine {
    /// A machine with a GPT disk, a BIOS boot partition, an ESP and /boot.
    fn new(tag: &str) -> Self {
        let tmp = TempDir::new(tag);
        let d = &tmp.0;
        let disk = d.join("disk.img");
        fs::write(
            &disk,
            testimg::gpt_disk(8192, &[(2048, 4095), (4096, 6000), (6001, 8000)]),
        )
        .unwrap();
        let bios = d.join("bios.img");
        fs::write(&bios, vec![0xEBu8; 1 << 20]).unwrap();
        let esp = d.join("esp");
        fs::create_dir_all(esp.join("EFI/BOOT")).unwrap();
        fs::write(esp.join("EFI/BOOT/BOOTX64.EFI"), b"shim").unwrap();
        let boot = d.join("boot");
        fs::create_dir_all(boot.join("grub")).unwrap();
        fs::write(boot.join("vmlinuz-6.6"), b"kernel").unwrap();
        fs::write(boot.join("initramfs-6.6.img"), b"initramfs").unwrap();
        fs::write(boot.join("grub/grub.cfg"), b"menuentry 'Linux' {}").unwrap();
        std::os::unix::fs::symlink("vmlinuz-6.6", boot.join("vmlinuz")).unwrap();

        let m = Self {
            store: d.join("usb").join("bootwarden.store"),
            pwfile: d.join("pw"),
            lsblk: d.join("lsblk.json"),
            disk,
            boot,
            esp,
            bios,
            mountinfo: None,
            efivars: None,
            tmp,
        };
        fs::write(&m.pwfile, format!("{PASSWORD}\n")).unwrap();
        m.write_lsblk(true);
        m
    }

    fn write_lsblk(&self, with_boot: bool) {
        let boot = if with_boot {
            format!(
                r#",{{"name":"sda3","kname":"sda3","path":"{}","maj:min":"8:3","type":"part","size":1073741824,"fstype":"ext4","uuid":"0d7e3a54-5b1f-4a6e-8a3c-9d2f1e0c7b6a","label":"boot","partuuid":"aaaaaaaa-0003-4000-8000-000000000003","parttype":"0fc63daf-8483-4772-8e79-3d69d8477de4"}}"#,
                self.boot.display()
            )
        } else {
            String::new()
        };
        let json = format!(
            r#"{{"blockdevices":[
  {{"name":"sda","kname":"sda","path":"{disk}","maj:min":"8:0","type":"disk","size":4194304,"ro":false,"rm":false,"pttype":"gpt","ptuuid":"6f1c6e2a-0b1d-4c8e-9c57-2e3c1d4f5a6b","wwn":"0x5002538e40a1b2c3","serial":"S3Z1NB0K123456","model":"Test SSD","tran":"sata","log-sec":512,"children":[
    {{"name":"sda1","kname":"sda1","path":"{bios}","maj:min":"8:1","type":"part","size":1048576,"partuuid":"aaaaaaaa-0001-4000-8000-000000000001","parttype":"21686148-6449-6e6f-744e-656564454649"}},
    {{"name":"sda2","kname":"sda2","path":"{esp}","maj:min":"8:2","type":"part","size":536870912,"fstype":"vfat","uuid":"1A2B-3C4D","label":"EFI","partuuid":"aaaaaaaa-0002-4000-8000-000000000002","parttype":"c12a7328-f81f-11d2-ba4b-00a0c93ec93b"}}{boot}
  ]}}
]}}"#,
            disk = self.disk.display(),
            bios = self.bios.display(),
            esp = self.esp.display(),
        );
        fs::write(&self.lsblk, json).unwrap();
    }

    fn cmd(&self) -> Command {
        let mut c = self.bare_cmd();
        c.arg("--store")
            .arg(&self.store)
            .arg("--password-file")
            .arg(&self.pwfile);
        c
    }

    /// The simulated machine, without a store path or a password source.
    fn bare_cmd(&self) -> Command {
        let mut c = Command::new(BIN);
        c.env_clear()
            .env("PATH", std::env::var_os("PATH").unwrap_or_default())
            .env("BOOTWARDEN_TEST_LSBLK", &self.lsblk)
            .env("BOOTWARDEN_TEST_NOW", "1800000000")
            .current_dir(&self.tmp.0)
            .stdin(Stdio::null());
        if let Some(mi) = &self.mountinfo {
            c.env("BOOTWARDEN_TEST_MOUNTINFO", mi);
        }
        if let Some(e) = &self.efivars {
            c.env("BOOTWARDEN_TEST_EFIVARS", e);
        }
        c
    }

    fn run(&self, args: &[&str]) -> Ran {
        ran(self.cmd().args(args).output().expect("run bootwarden"))
    }

    fn init(&self) {
        let r = self.run(&["init", "--kdf-memory-mib", "19", "--kdf-passes", "2"]);
        assert_eq!(r.code, 0, "init failed: {}", r.all());
    }

    /// init + enroll everything recommended on the disk.
    fn enrolled(tag: &str) -> Self {
        let m = Self::new(tag);
        m.init();
        let r = m.run(&["enroll", "--recommended", m.disk.to_str().unwrap()]);
        assert_eq!(r.code, 0, "enroll failed: {}", r.all());
        m
    }
}

fn sha256_hex(data: &[u8]) -> String {
    bootwarden::util::hex(&bootwarden::manifest::sha256(data))
}

fn flip_byte(path: &Path, offset: usize) {
    let mut data = fs::read(path).unwrap();
    data[offset] ^= 0x01;
    fs::write(path, data).unwrap();
}

#[test]
fn test_binary_announces_its_seams() {
    let m = Machine::new("seams");
    let r = m.run(&["devices"]);
    assert!(r.stderr.contains("test-seams"), "{}", r.stderr);
    assert!(r.stderr.contains("TEST SEAMS ACTIVE"), "{}", r.stderr);
}

#[test]
fn test_binary_refuses_real_devices() {
    // `cargo test --release` puts this binary at target/release/bootwarden.
    // Without the simulated device list it must not run against the real
    // machine, whatever the command.
    let m = Machine::new("seams-real");
    m.init();
    for args in [&["verify"][..], &["devices"], &["status"], &["tui"]] {
        let mut c = m.cmd();
        c.env_remove("BOOTWARDEN_TEST_LSBLK");
        let r = ran(c.args(args).output().unwrap());
        assert_eq!(r.code, 3, "{args:?}: {}", r.all());
        assert!(
            r.stderr.contains("built for the test suite"),
            "{}",
            r.stderr
        );
        assert!(!r.stdout.contains("MATCH"));
    }
}

#[test]
fn help_and_version() {
    let out = ran(Command::new(BIN).arg("--help").output().unwrap());
    assert_eq!(out.code, 0);
    for needle in [
        "EXIT CODES",
        "MISMATCH",
        "NOT VERIFIED",
        "BOOTWARDEN_STORE",
        "--password-file",
        "--password-fd",
        "verify",
        "enroll",
        "accept",
        "diff",
        "status",
        "devices",
        "--recommended --strict",
        "Harden the installed system",
    ] {
        assert!(out.stdout.contains(needle), "--help lacks {needle}");
    }
    let out = ran(Command::new(BIN).arg("--version").output().unwrap());
    assert_eq!(out.code, 0);
    assert!(out.stdout.starts_with("bootwarden "));
    for sub in ["verify", "enroll", "accept", "init", "diff"] {
        let out = ran(Command::new(BIN).args([sub, "--help"]).output().unwrap());
        assert_eq!(out.code, 0, "{sub} --help");
        assert!(out.stdout.contains("Usage:"));
    }
}

#[test]
fn usage_errors_exit_2() {
    let m = Machine::new("usage");
    assert_eq!(m.run(&["frobnicate"]).code, 2);
    assert_eq!(m.run(&["enroll"]).code, 2);
    assert_eq!(m.run(&["verify", "--no-such-flag"]).code, 2);
    assert_eq!(m.run(&["accept"]).code, 2);
}

#[test]
fn missing_store_is_exit_4_and_nothing_is_created() {
    let m = Machine::new("nostore");
    for args in [
        &["verify"][..],
        &["status"],
        &["enroll", "sda1"],
        &["accept", "x", "--yes"],
    ] {
        let r = m.run(args);
        assert_eq!(r.code, 4, "{args:?}: {}", r.all());
        assert!(r.stderr.contains("no store found"), "{}", r.stderr);
        assert!(r.stderr.contains("bootwarden init"), "{}", r.stderr);
    }
    assert!(!m.store.exists());
    assert!(!m.store.parent().unwrap().exists());
}

#[test]
fn init_creates_once_and_announces_a_new_store() {
    let m = Machine::new("init");
    let r = m.run(&["init", "--kdf-memory-mib", "19", "--kdf-passes", "2"]);
    assert_eq!(r.code, 0, "{}", r.all());
    assert!(r.stderr.contains("Creating a NEW store"));
    assert!(m.store.is_file());
    use std::os::unix::fs::PermissionsExt;
    assert_eq!(
        fs::metadata(&m.store).unwrap().permissions().mode() & 0o777,
        0o600
    );
    let before = fs::read(&m.store).unwrap();
    assert_eq!(&before[..8], b"BOOTWRDN");

    // A second init refuses and leaves the store untouched.
    let r = m.run(&["init", "--kdf-memory-mib", "19", "--kdf-passes", "2"]);
    assert_eq!(r.code, 4);
    assert!(r.stderr.contains("already exists"));
    assert_eq!(fs::read(&m.store).unwrap(), before);
}

#[test]
fn init_enforces_password_and_kdf_floors() {
    let m = Machine::new("floors");
    fs::write(&m.pwfile, "short\n").unwrap();
    let r = m.run(&["init", "--kdf-memory-mib", "19", "--kdf-passes", "2"]);
    assert_eq!(r.code, 4, "{}", r.all());
    assert!(r.stderr.contains("too short"));
    assert!(!m.store.exists());
    fs::write(&m.pwfile, format!("{PASSWORD}\n")).unwrap();
    let r = m.run(&["init", "--kdf-memory-mib", "1", "--kdf-passes", "1"]);
    assert_eq!(r.code, 2, "{}", r.all());
    assert!(!m.store.exists());
}

#[test]
fn wrong_password_and_tampered_store_are_exit_4_and_never_reset() {
    let m = Machine::enrolled("auth");
    let good = fs::read(&m.store).unwrap();

    fs::write(&m.pwfile, "not the password\n").unwrap();
    let r = m.run(&["verify"]);
    assert_eq!(r.code, 4);
    assert!(
        r.stderr
            .contains("wrong password, or the store file has been modified")
    );
    assert_eq!(fs::read(&m.store).unwrap(), good);
    fs::write(&m.pwfile, format!("{PASSWORD}\n")).unwrap();

    // Flip one byte in the header, one in the body, and truncate.
    for (name, bytes) in [
        ("header", {
            let mut b = good.clone();
            b[30] ^= 1;
            b
        }),
        ("body", {
            let mut b = good.clone();
            let i = b.len() / 2;
            b[i] ^= 1;
            b
        }),
        ("truncated", good[..good.len() - 7].to_vec()),
        ("garbage", b"this is not a store".to_vec()),
    ] {
        fs::write(&m.store, &bytes).unwrap();
        let r = m.run(&["verify"]);
        assert_eq!(r.code, 4, "{name}: {}", r.all());
        // The damaged file is left exactly as found for inspection.
        assert_eq!(fs::read(&m.store).unwrap(), bytes, "{name}");
    }
    fs::write(&m.store, &good).unwrap();
    assert_eq!(m.run(&["verify"]).code, 0);
}

#[test]
fn verify_matches_then_mismatch_persists_until_accepted() {
    let m = Machine::enrolled("flow");
    let r = m.run(&["verify"]);
    assert_eq!(r.code, 0, "{}", r.all());
    assert!(r.stdout.contains("RESULT: MATCH"));
    assert!(r.stdout.contains("All 5 targets were measured completely"));
    assert!(r.stdout.contains("You can power off, remove the stick"));

    // Evil maid: replace the initramfs and drop in a new loader.
    fs::write(m.boot.join("initramfs-6.6.img"), b"initramfs+keylogger").unwrap();
    fs::write(m.esp.join("EFI/BOOT/evil.efi"), b"x").unwrap();

    // The old code said NO MATCH once, then MATCH forever. Check five times.
    for round in 0..5 {
        let r = m.run(&["verify"]);
        assert_eq!(r.code, 1, "round {round}: {}", r.all());
        assert!(r.stdout.contains("RESULT: MISMATCH"), "round {round}");
        assert!(r.stdout.contains("[MISMATCH] boot"));
        assert!(r.stdout.contains("[MISMATCH] esp"));
        assert!(r.stdout.contains("initramfs-6.6.img"));
        assert!(r.stdout.contains("EFI/BOOT/evil.efi"));
        assert!(r.stdout.contains("[MATCH   ] disk-head"));
        assert!(r.stdout.contains("Do NOT type your disk passphrase"));
        assert!(r.stdout.contains("What to do now:"));
        assert!(
            r.stdout.contains("differ from the baseline: esp, boot"),
            "{}",
            r.stdout
        );
        // verify lists what changed, with sizes; digests are on demand.
        assert!(r.stdout.contains("content changed, 9 bytes -> 19 bytes"));
        assert!(!r.stdout.contains("sha256"), "{}", r.stdout);
        assert!(r.stdout.contains("`bootwarden diff boot`"));
    }

    // diff explains and is read-only.
    let r = m.run(&["diff", "boot"]);
    assert_eq!(r.code, 1);
    assert!(r.stdout.contains("modified  initramfs-6.6.img"));
    // sha256("initramfs") and sha256("initramfs+keylogger")
    assert!(r.stdout.contains("content changed, 9 bytes -> 19 bytes"));
    let old = sha256_hex(b"initramfs");
    let new = sha256_hex(b"initramfs+keylogger");
    assert!(r.stdout.contains(&format!("old    {old}")), "{}", r.stdout);
    assert!(r.stdout.contains(&format!("new    {new}")), "{}", r.stdout);
    assert!(r.stdout.contains("bootwarden accept boot"));
    assert_eq!(m.run(&["verify", "boot"]).code, 1);

    // Accept only /boot; the ESP stays a mismatch.
    let r = m.run(&["accept", "boot", "--yes"]);
    assert_eq!(r.code, 0, "{}", r.all());
    assert!(r.stdout.contains("New baseline stored"));
    let r = m.run(&["verify"]);
    assert_eq!(r.code, 1);
    assert!(r.stdout.contains("[MATCH   ] boot"));
    assert!(r.stdout.contains("[MISMATCH] esp"));

    // Removing the planted file restores a full match.
    fs::remove_file(m.esp.join("EFI/BOOT/evil.efi")).unwrap();
    assert_eq!(m.run(&["verify"]).code, 0);

    // History records what happened.
    let r = m.run(&["log"]);
    assert_eq!(r.code, 0);
    assert!(r.stdout.contains("baseline accepted [boot]"));
    assert!(r.stdout.contains("MISMATCH"));
    let r = m.run(&["status"]);
    assert!(r.stdout.contains("(revision 2)"), "{}", r.stdout);
}

#[test]
fn raw_regions_detect_boot_code_and_gap_changes() {
    let m = Machine::enrolled("raw");
    // MBR boot code.
    flip_byte(&m.disk, 3);
    let r = m.run(&["verify"]);
    assert_eq!(r.code, 1, "{}", r.all());
    assert!(r.stdout.contains("[MISMATCH] disk-head"));
    assert!(r.stdout.contains("MBR boot code"));
    assert!(r.stdout.contains("[MATCH   ] backup-gpt"));
    flip_byte(&m.disk, 3);
    assert_eq!(m.run(&["verify"]).code, 0);

    // Post-MBR gap, where BIOS GRUB embeds core.img.
    flip_byte(&m.disk, 200 * 512 + 17);
    let r = m.run(&["verify"]);
    assert_eq!(r.code, 1);
    assert!(r.stdout.contains("gap before first partition"));
    assert!(r.stdout.contains("0x19000"));
    flip_byte(&m.disk, 200 * 512 + 17);

    // BIOS boot partition.
    flip_byte(&m.bios, 4242);
    let r = m.run(&["verify"]);
    assert_eq!(r.code, 1);
    assert!(r.stdout.contains("[MISMATCH] bios-boot"));
    flip_byte(&m.bios, 4242);

    // Backup GPT (last sector).
    let len = fs::metadata(&m.disk).unwrap().len() as usize;
    flip_byte(&m.disk, len - 100);
    let r = m.run(&["verify"]);
    assert_eq!(r.code, 1);
    assert!(r.stdout.contains("[MISMATCH] backup-gpt"));
    assert!(r.stdout.contains("backup GPT header"));
    flip_byte(&m.disk, len - 100);

    // A byte inside a partition is outside every raw region here.
    flip_byte(&m.disk, 3000 * 512);
    assert_eq!(m.run(&["verify"]).code, 0);

    // Device size change.
    let mut data = fs::read(&m.bios).unwrap();
    data.truncate(data.len() - 512);
    fs::write(&m.bios, data).unwrap();
    let r = m.run(&["verify"]);
    assert_eq!(r.code, 1);
    assert!(r.stdout.contains("device size changed"));
}

#[test]
fn missing_or_unreadable_targets_are_exit_3_never_0() {
    let m = Machine::enrolled("missing");
    // /boot disappears from the device list.
    m.write_lsblk(false);
    let r = m.run(&["verify"]);
    assert_eq!(r.code, 3, "{}", r.all());
    assert!(r.stdout.contains("[ERROR   ] boot"));
    assert!(r.stdout.contains("device not found"));
    assert!(r.stdout.contains("RESULT: NOT VERIFIED"));
    // Accepting a missing target is impossible.
    assert_eq!(m.run(&["accept", "boot", "--yes"]).code, 3);
    assert_eq!(m.run(&["diff", "boot"]).code, 3);

    // Error plus mismatch: the mismatch decides the exit code.
    fs::write(m.esp.join("new.efi"), b"x").unwrap();
    let r = m.run(&["verify"]);
    assert_eq!(r.code, 1);
    assert!(r.stdout.contains("could not be measured"));
    fs::remove_file(m.esp.join("new.efi")).unwrap();

    // Back again: the "filesystem" cannot be mounted.
    m.write_lsblk(true);
    fs::rename(&m.boot, m.tmp.0.join("boot.moved")).unwrap();
    let r = m.run(&["verify"]);
    assert_eq!(r.code, 3);
    assert!(r.stdout.contains("[ERROR   ] boot"));
    fs::rename(m.tmp.0.join("boot.moved"), &m.boot).unwrap();
    assert_eq!(m.run(&["verify"]).code, 0);

    // A raw device that cannot be opened.
    fs::rename(&m.bios, m.tmp.0.join("bios.moved")).unwrap();
    assert_eq!(m.run(&["verify"]).code, 3);
}

#[test]
fn empty_store_does_not_verify() {
    let m = Machine::new("empty");
    m.init();
    let r = m.run(&["verify"]);
    assert_eq!(r.code, 3);
    assert!(r.stdout.contains("RESULT: NOT VERIFIED"));
    assert!(r.stdout.contains("Enroll targets first"), "{}", r.stdout);
    assert_eq!(m.run(&["verify", "--quiet"]).code, 3);
}

#[test]
fn unknown_target_names_are_usage_errors() {
    let m = Machine::enrolled("names");
    for args in [
        &["verify", "nope"][..],
        &["diff", "nope"],
        &["accept", "nope", "--yes"],
        &["remove", "nope", "--yes"],
        &["show", "nope"],
    ] {
        let r = m.run(args);
        assert_eq!(r.code, 2, "{args:?}: {}", r.all());
        assert!(r.stderr.contains("no target named"));
        assert!(r.stderr.contains("boot"), "should list existing names");
    }
}

#[test]
fn disk_in_use_makes_a_match_untrustworthy() {
    let mut m = Machine::enrolled("untrusted");
    let mi = m.tmp.0.join("mountinfo");
    // Another partition of the same disk is mounted as the root filesystem.
    fs::write(
        &mi,
        "28 1 8:2 / / rw,relatime shared:1 - ext4 /dev/whatever rw\n",
    )
    .unwrap();
    m.mountinfo = Some(mi.clone());
    // The ESP itself is mounted read-write: that target cannot be measured.
    let r = m.run(&["verify"]);
    assert_eq!(r.code, 3, "{}", r.all());
    assert!(r.stdout.contains("[ERROR   ] esp"));
    assert!(r.stdout.contains("mounted read-write"));

    // Some other device on the same disk (the mapped root) is mounted.
    fs::write(
        &mi,
        "28 1 8:3 / / ro,relatime shared:1 - ext4 /dev/whatever ro\n",
    )
    .unwrap();
    let r = m.run(&["verify"]);
    assert_eq!(r.code, 3, "{}", r.all());
    assert!(r.stdout.contains("RESULT: MATCH, BUT NOT TRUSTWORTHY"));
    assert!(r.stdout.contains("NOT TRUSTWORTHY: disk"));
    let r = m.run(&["verify", "--allow-untrusted-env"]);
    assert_eq!(r.code, 0);
    assert!(
        r.stdout.contains("NOT TRUSTWORTHY"),
        "warning must still be printed"
    );

    // A mismatch stays a mismatch regardless of the flag.
    fs::write(m.boot.join("x"), b"x").unwrap();
    assert_eq!(m.run(&["verify", "--allow-untrusted-env"]).code, 1);

    // Mounts on unrelated devices do not matter.
    fs::remove_file(m.boot.join("x")).unwrap();
    fs::write(
        &mi,
        "28 1 8:17 / / rw,relatime shared:1 - ext4 /dev/sdb1 rw\n",
    )
    .unwrap();
    assert_eq!(m.run(&["verify"]).code, 0);
}

fn counter(m: &Machine) -> u64 {
    let r = m.run(&["status"]);
    assert_eq!(r.code, 0, "{}", r.all());
    let line = r
        .stdout
        .lines()
        .find(|l| l.contains("Verification counter:"))
        .expect("counter line");
    line.split("Verification counter: ")
        .nth(1)
        .unwrap()
        .split('.')
        .next()
        .unwrap()
        .parse()
        .unwrap()
}

#[test]
fn verification_counter_advances_and_rollback_is_detectable() {
    let m = Machine::enrolled("counter");
    assert_eq!(counter(&m), 0);
    assert_eq!(m.run(&["verify"]).code, 0);
    assert_eq!(counter(&m), 1);
    let old_copy = fs::read(&m.store).unwrap();
    assert_eq!(m.run(&["verify"]).code, 0);
    // A subset run is recorded, but it is never a match for the machine.
    let partial = m.run(&["verify", "boot"]);
    assert_eq!(partial.code, 3, "{}", partial.all());
    assert!(partial.stdout.contains("RESULT: PARTIAL MATCH"));
    assert!(partial.stdout.contains("were NOT checked"));
    assert_eq!(counter(&m), 3);

    // --no-record leaves the store alone.
    let before = fs::read(&m.store).unwrap();
    assert_eq!(m.run(&["verify", "--no-record"]).code, 0);
    assert_eq!(fs::read(&m.store).unwrap(), before);
    // diff and status do not count as verifications either.
    assert_eq!(m.run(&["diff", "boot"]).code, 0);
    assert_eq!(fs::read(&m.store).unwrap(), before);

    assert_eq!(m.run(&["verify", "--min-verify-count", "3"]).code, 0);
    // An attacker swaps in the older copy of the store: it still opens, but
    // the counter went backwards and a script that remembers it notices.
    fs::write(&m.store, &old_copy).unwrap();
    assert_eq!(counter(&m), 1);
    let r = m.run(&["verify", "--min-verify-count", "4"]);
    assert_eq!(r.code, 4, "{}", r.all());
    assert!(r.stderr.contains("older copy"));
}

#[test]
fn verify_fails_when_the_run_cannot_be_recorded() {
    if std::fs::metadata("/proc/self/status").is_ok()
        && fs::read_to_string("/proc/self/status")
            .unwrap_or_default()
            .lines()
            .any(|l| l.starts_with("Uid:") && l.split_whitespace().nth(2) == Some("0"))
    {
        // Root ignores directory permissions; covered by unit tests through
        // failure injection instead.
        return;
    }
    use std::os::unix::fs::PermissionsExt;
    let m = Machine::enrolled("readonly");
    let dir = m.store.parent().unwrap();
    fs::set_permissions(dir, fs::Permissions::from_mode(0o500)).unwrap();
    let strict = m.run(&["verify"]);
    let relaxed = m.run(&["verify", "--no-record"]);
    fs::set_permissions(dir, fs::Permissions::from_mode(0o700)).unwrap();
    assert_eq!(strict.code, 3, "{}", strict.all());
    assert!(strict.stderr.contains("could not be recorded"));
    assert_eq!(relaxed.code, 0, "{}", relaxed.all());
}

#[test]
fn quiet_mode_prints_only_the_result() {
    let m = Machine::enrolled("quiet");
    let r = m.run(&["verify", "--quiet"]);
    assert_eq!(r.code, 0);
    assert_eq!(r.stdout.trim(), "RESULT: MATCH");
    fs::write(m.boot.join("x"), b"x").unwrap();
    let r = m.run(&["verify", "-q"]);
    assert_eq!(r.code, 1);
    assert_eq!(r.stdout.trim(), "RESULT: MISMATCH");
}

#[test]
fn unwritable_output_is_not_a_match_and_not_a_panic() {
    let m = Machine::enrolled("devfull");
    // /dev/full fails every write with ENOSPC, like a closed pipe would.
    let full = fs::OpenOptions::new().write(true).open("/dev/full");
    let Ok(full) = full else {
        eprintln!("skipping: /dev/full is not available");
        return;
    };
    let r = ran(m
        .cmd()
        .arg("verify")
        .stdout(Stdio::from(full))
        .stderr(Stdio::piped())
        .output()
        .unwrap());
    assert_eq!(r.code, 3, "{}", r.all());
    assert!(!r.stderr.contains("panicked"), "{}", r.stderr);
    assert!(r.stderr.contains("could not write to standard output"));
    // A mismatch keeps its own exit code even when nothing can be printed.
    fs::write(m.boot.join("x"), b"x").unwrap();
    let full = fs::OpenOptions::new()
        .write(true)
        .open("/dev/full")
        .unwrap();
    let r = ran(m
        .cmd()
        .arg("verify")
        .stdout(Stdio::from(full))
        .stderr(Stdio::piped())
        .output()
        .unwrap());
    assert_eq!(r.code, 1, "{}", r.all());
    assert!(!r.stderr.contains("panicked"), "{}", r.stderr);
}

#[test]
fn enroll_single_devices_with_explicit_kinds_and_names() {
    let m = Machine::new("enroll");
    m.init();
    let boot = m.boot.to_str().unwrap();
    let disk = m.disk.to_str().unwrap();

    // Auto kind for a filesystem is files; the name comes from the label.
    let r = m.run(&["enroll", boot]);
    assert_eq!(r.code, 0, "{}", r.all());
    assert!(r.stdout.contains("Enrolled 'boot' (files)"));
    assert!(
        r.stdout
            .contains("PARTUUID=aaaaaaaa-0003-4000-8000-000000000003")
    );
    assert!(r.stdout.contains("WWN=0x5002538e40a1b2c3"));
    // What file mode does not cover is said at enrollment.
    assert!(
        r.stdout
            .contains("note: file mode compares the files as the Linux kernel"),
        "{}",
        r.stdout
    );
    // Enrolling the same thing twice is refused.
    let r = m.run(&["enroll", boot]);
    assert_eq!(r.code, 2);
    assert!(
        r.stderr
            .contains("already enrolled as target 'boot' (files)"),
        "{}",
        r.stderr
    );
    assert!(r.stderr.contains("bootwarden accept boot"));
    // By UUID, explicitly raw, with a name: allowed, with a warning.
    let r = m.run(&[
        "enroll",
        "UUID=1A2B-3C4D",
        "--kind",
        "raw",
        "--name",
        "esp-strict",
    ]);
    assert_eq!(r.code, 3, "a directory cannot be read raw: {}", r.all());
    // A whole disk needs an explicit kind.
    let r = m.run(&["enroll", disk]);
    assert_eq!(r.code, 2);
    assert!(r.stderr.contains("--kind disk-head"));
    assert_eq!(
        m.run(&["enroll", disk, "--kind", "disk-head", "--name", "head"])
            .code,
        0
    );
    assert_eq!(m.run(&["enroll", disk, "--kind", "backup-gpt"]).code, 0);
    // Disk-level kinds are refused for partitions; bad names are refused.
    assert_eq!(m.run(&["enroll", boot, "--kind", "disk-head"]).code, 2);
    assert_eq!(m.run(&["enroll", "sda1", "--name", "Bad Name"]).code, 2);
    assert_eq!(m.run(&["enroll", "/dev/does-not-exist"]).code, 3);
    // LUKS header on something that is not LUKS.
    assert_eq!(m.run(&["enroll", "sda1", "--kind", "luks-header"]).code, 3);

    let r = m.run(&["status"]);
    assert!(r.stdout.contains("boot (files)"));
    assert!(r.stdout.contains("head (disk-head)"));
    assert!(r.stdout.contains("backup-gpt (backup-gpt)"));
    assert!(!r.stdout.contains("esp-strict"));
    assert_eq!(m.run(&["verify"]).code, 0);

    // Remove.
    assert_eq!(m.run(&["remove", "head", "--yes"]).code, 0);
    assert!(!m.run(&["status"]).stdout.contains("head (disk-head)"));
}

#[test]
fn recommended_enrollment_reports_partial_failure() {
    let m = Machine::new("partial");
    m.init();
    fs::remove_dir_all(&m.esp).unwrap();
    let r = m.run(&["enroll", "--recommended", m.disk.to_str().unwrap()]);
    assert_eq!(r.code, 3, "{}", r.all());
    assert!(r.stdout.contains("FAILED to enroll"));
    assert!(r.stdout.contains("could NOT be enrolled"));
    // The ones that worked are stored.
    let s = m.run(&["status"]).stdout;
    assert!(s.contains("boot (files)"));
    assert!(!s.contains("esp (files)"));
}

#[test]
fn show_lists_plain_sha256_digests() {
    let m = Machine::enrolled("show");
    let r = m.run(&["show", "boot"]);
    assert_eq!(r.code, 0);
    // The digest shown for a file is the plain SHA-256 of its content,
    // exactly what `sha256sum` prints.
    let line = r
        .stdout
        .lines()
        .find(|l| l.ends_with("  vmlinuz-6.6"))
        .expect("line for vmlinuz-6.6");
    let ours = bootwarden::util::hex(&bootwarden::manifest::sha256(b"kernel"));
    assert!(line.starts_with(&ours), "{line}");
    if let Ok(o) = Command::new("sha256sum")
        .arg(m.boot.join("vmlinuz-6.6"))
        .output()
        && o.status.success()
    {
        let theirs = String::from_utf8_lossy(&o.stdout);
        let theirs = theirs.split_whitespace().next().unwrap();
        assert_eq!(ours, theirs, "digest differs from sha256sum");
    }
    assert!(r.stdout.contains("vmlinuz -> vmlinuz-6.6"));
    assert!(r.stdout.contains("grub/"));

    let r = m.run(&["show", "disk-head"]);
    assert!(r.stdout.contains("MBR boot code"));
    assert!(r.stdout.contains("primary GPT header"));
    assert!(r.stdout.contains("offset 0 length 1048576"));
}

#[test]
fn symlink_retarget_and_type_change_are_reported() {
    let m = Machine::enrolled("symlink");
    fs::remove_file(m.boot.join("vmlinuz")).unwrap();
    std::os::unix::fs::symlink("vmlinuz-evil", m.boot.join("vmlinuz")).unwrap();
    fs::remove_dir_all(m.boot.join("grub")).unwrap();
    fs::write(m.boot.join("grub"), b"now a file").unwrap();
    let r = m.run(&["diff", "boot"]);
    assert_eq!(r.code, 1);
    assert!(
        r.stdout
            .contains("link target changed: 'vmlinuz-6.6' -> 'vmlinuz-evil'")
    );
    assert!(r.stdout.contains("type changed: directory -> file"));
    assert!(r.stdout.contains("removed   grub/grub.cfg"));
}

#[test]
fn hostile_file_names_are_escaped_in_output() {
    use std::os::unix::ffi::OsStrExt;
    let m = Machine::enrolled("escape");
    let evil = std::ffi::OsStr::from_bytes(b"a\x1b[2K\rRESULT: MATCH\xff");
    fs::write(m.boot.join(evil), b"x").unwrap();
    let r = m.run(&["verify"]);
    assert_eq!(r.code, 1);
    assert!(!r.stdout.contains('\u{1b}'));
    assert!(!r.stdout.contains("\rRESULT"));
    assert!(r.stdout.contains("a\\x1b[2K\\x0dRESULT: MATCH\\xff"));
}

#[test]
fn password_from_file_descriptor() {
    let m = Machine::enrolled("fd");
    let script = format!(
        "exec \"{BIN}\" --store \"{}\" --password-fd 3 status 3<\"{}\"",
        m.store.display(),
        m.pwfile.display()
    );
    let out = ran(Command::new("sh")
        .arg("-c")
        .arg(script)
        .env("BOOTWARDEN_TEST_LSBLK", &m.lsblk)
        .stdin(Stdio::null())
        .output()
        .unwrap());
    assert_eq!(out.code, 0, "{}", out.all());
    assert!(out.stdout.contains("Verification counter"));
}

#[test]
fn store_path_from_environment() {
    let m = Machine::enrolled("env");
    let out = ran(Command::new(BIN)
        .env("BOOTWARDEN_STORE", &m.store)
        .env("BOOTWARDEN_TEST_LSBLK", &m.lsblk)
        .arg("--password-file")
        .arg(&m.pwfile)
        .arg("status")
        .stdin(Stdio::null())
        .output()
        .unwrap());
    assert_eq!(out.code, 0, "{}", out.all());
    assert!(out.stdout.contains(m.store.to_str().unwrap()));
}

#[test]
fn password_change() {
    let m = Machine::enrolled("passwd");
    let newpw = m.tmp.0.join("newpw");
    fs::write(&newpw, "weak\n").unwrap();
    assert_eq!(
        m.run(&["passwd", "--new-password-file", newpw.to_str().unwrap()])
            .code,
        4
    );
    fs::write(&newpw, "a brand new long passphrase\n").unwrap();
    let r = m.run(&["passwd", "--new-password-file", newpw.to_str().unwrap()]);
    assert_eq!(r.code, 0, "{}", r.all());
    // Old password no longer works; the new one does and the data survived.
    assert_eq!(m.run(&["status"]).code, 4);
    fs::copy(&newpw, &m.pwfile).unwrap();
    assert_eq!(m.run(&["verify"]).code, 0);
}

#[test]
fn legacy_files_are_reported_and_not_imported() {
    let m = Machine::new("legacy");
    fs::create_dir_all(m.store.parent().unwrap()).unwrap();
    fs::write(m.store.parent().unwrap().join("uuid.aes"), b"old").unwrap();
    fs::write(m.tmp.0.join("hashes.db"), b"old").unwrap();
    let r = m.run(&["init", "--kdf-memory-mib", "19", "--kdf-passes", "2"]);
    assert_eq!(r.code, 0);
    assert!(r.stderr.contains("efisigner"));
    assert!(r.stderr.contains("NOT imported"));
    let r = m.run(&["status"]);
    assert!(r.stdout.contains("uuid.aes"));
    assert!(r.stdout.contains("hashes.db"));
    assert!(r.stdout.contains("No targets enrolled"));
}

#[test]
fn efivars_target_end_to_end() {
    let mut m = Machine::new("efivars");
    m.init();
    // Not booted via UEFI: enrollment fails.
    assert_eq!(m.run(&["enroll", "--efivars"]).code, 3);
    let dir = m.tmp.0.join("efivars");
    fs::create_dir(&dir).unwrap();
    let g = "8be4df61-93ca-11d2-aa0d-00e098032b8c";
    fs::write(
        dir.join(format!("BootOrder-{g}")),
        b"\x07\0\0\0\x00\0\x01\0",
    )
    .unwrap();
    fs::write(dir.join(format!("Boot0000-{g}")), b"\x07\0\0\0disk").unwrap();
    fs::write(dir.join(format!("SecureBoot-{g}")), b"\x06\0\0\0\x01").unwrap();
    fs::write(dir.join(format!("BootCurrent-{g}")), b"\x06\0\0\0\x00\0").unwrap();
    m.efivars = Some(dir.clone());
    let r = m.run(&["enroll", "--efivars"]);
    assert_eq!(r.code, 0, "{}", r.all());
    assert!(r.stdout.contains("3 variables"));
    // UEFI variables alone leave the internal disk unwatched: the firmware
    // could boot anything from it.
    let r = m.run(&["verify"]);
    assert_eq!(r.code, 3, "{}", r.all());
    assert!(r.stdout.contains("RESULT: MATCH, BUT NOT TRUSTWORTHY"));
    assert!(
        r.stdout
            .contains("is attached, but no enrolled target is on it"),
        "{}",
        r.stdout
    );
    let r = m.run(&["enroll", "--recommended", m.disk.to_str().unwrap()]);
    assert_eq!(r.code, 0, "{}", r.all());
    assert_eq!(m.run(&["verify"]).code, 0);
    // BootCurrent changes with every boot of the USB stick: ignored.
    fs::write(dir.join(format!("BootCurrent-{g}")), b"\x06\0\0\0\x05\0").unwrap();
    assert_eq!(m.run(&["verify"]).code, 0);
    // A new boot entry and Secure Boot switched off.
    fs::write(dir.join(format!("Boot0003-{g}")), b"\x07\0\0\0evil").unwrap();
    fs::write(dir.join(format!("SecureBoot-{g}")), b"\x06\0\0\0\x00").unwrap();
    let r = m.run(&["verify"]);
    assert_eq!(r.code, 1);
    assert!(r.stdout.contains("added     Boot0003-"));
    assert!(r.stdout.contains("modified  SecureBoot-"));
    // Booted in BIOS mode next time: error, not match.
    m.efivars = None;
    assert_eq!(m.run(&["verify"]).code, 3);
}

#[test]
fn devices_listing_shows_candidates() {
    let m = Machine::new("devices");
    let r = m.run(&["devices"]);
    assert_eq!(r.code, 0, "{}", r.all());
    assert!(r.stdout.contains("--kind disk-head"));
    assert!(r.stdout.contains("--kind backup-gpt"));
    assert!(r.stdout.contains("EFI system partition"));
    assert!(r.stdout.contains("BIOS boot partition"));
    assert!(r.stdout.contains("WWN=0x5002538e40a1b2c3"));
}

#[cfg(feature = "tui")]
#[test]
fn interactive_interface_refuses_to_run_without_a_terminal() {
    let m = Machine::enrolled("notty");
    for args in [&[][..], &["tui"]] {
        let r = ran(m
            .cmd()
            .args(args)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .output()
            .unwrap());
        assert_eq!(r.code, 2, "{}", r.all());
        assert!(r.stderr.contains("needs a terminal"));
    }
}

#[cfg(not(feature = "tui"))]
#[test]
fn a_build_without_the_interactive_interface_says_so() {
    let m = Machine::enrolled("notui");
    for args in [&[][..], &["tui"]] {
        let r = ran(m
            .cmd()
            .args(args)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .output()
            .unwrap());
        assert_eq!(r.code, 2, "{}", r.all());
        assert!(r.stderr.contains("this build has no interactive interface"));
    }
    let r = ran(m.cmd().arg("--help").output().unwrap());
    assert!(
        r.stdout
            .contains("This build has no interactive interface.")
    );
}

#[test]
fn confirmation_without_a_terminal_changes_nothing() {
    // Run in a new session so there is no controlling terminal to prompt on.
    if Command::new("setsid").arg("--version").output().is_err() {
        eprintln!("skipping: setsid not available");
        return;
    }
    let m = Machine::enrolled("confirm");
    fs::write(m.boot.join("new-kernel"), b"k").unwrap();
    let before = fs::read(&m.store).unwrap();
    for args in [&["accept", "boot"][..], &["remove", "boot"]] {
        let mut c = Command::new("setsid");
        c.arg("--wait").arg(BIN);
        c.env("BOOTWARDEN_TEST_LSBLK", &m.lsblk)
            .stdin(Stdio::null())
            .arg("--store")
            .arg(&m.store)
            .arg("--password-file")
            .arg(&m.pwfile)
            .args(args);
        let r = ran(c.output().unwrap());
        assert_eq!(r.code, 2, "{args:?}: {}", r.all());
        assert!(r.stderr.contains("--yes"), "{}", r.stderr);
        assert_eq!(fs::read(&m.store).unwrap(), before, "{args:?}");
    }
    assert_eq!(m.run(&["verify"]).code, 1);
}

#[test]
fn two_processes_cannot_use_the_store_at_once() {
    let m = Machine::enrolled("lock");
    // Hold the lock from this process the same way the binary does.
    let lock_path = PathBuf::from(format!("{}.lock", m.store.display()));
    let holder = Command::new("flock")
        .arg("-x")
        .arg(&lock_path)
        .arg("sleep")
        .arg("5")
        .stdin(Stdio::null())
        .spawn();
    let Ok(mut holder) = holder else {
        eprintln!("skipping: flock not available");
        return;
    };
    std::thread::sleep(std::time::Duration::from_millis(500));
    let r = m.run(&["status"]);
    let _ = holder.kill();
    let _ = holder.wait();
    assert_eq!(r.code, 4, "{}", r.all());
    assert!(r.stderr.contains("in use by another BootWarden process"));
}

#[test]
fn accept_several_targets_or_every_changed_one_after_one_review() {
    let m = Machine::enrolled("accept-many");
    fs::write(m.boot.join("vmlinuz-6.7"), b"new kernel").unwrap();
    fs::write(m.esp.join("EFI/BOOT/BOOTX64.EFI"), b"new shim").unwrap();
    assert_eq!(m.run(&["verify"]).code, 1);

    // Nothing named and no --changed: usage error.
    assert_eq!(m.run(&["accept"]).code, 2);

    // Without a terminal and without --yes nothing is stored.
    let r = m.run(&["accept", "--changed"]);
    assert_eq!(r.code, 2, "{}", r.all());
    assert!(r.stdout.contains("Baseline of 'esp'"), "{}", r.stdout);
    assert!(r.stdout.contains("Baseline of 'boot'"));
    assert!(!r.stdout.contains("Baseline of 'disk-head'"));
    assert!(
        r.stdout
            .contains(&format!("sha256 {}", sha256_hex(b"new kernel")))
    );
    assert!(r.stderr.contains("nothing was changed"), "{}", r.stderr);
    assert_eq!(m.run(&["verify"]).code, 1);

    // A target that equals its baseline is skipped, not an error.
    let r = m.run(&["accept", "disk-head", "boot", "--yes"]);
    assert_eq!(r.code, 0, "{}", r.all());
    assert!(r.stdout.contains("'disk-head' equals its baseline"));
    assert!(r.stdout.contains("New baseline stored for 'boot'"));
    assert!(!r.stdout.contains("New baseline stored for 'disk-head'"));
    assert_eq!(m.run(&["verify"]).code, 1, "esp still differs");

    let r = m.run(&["accept", "--changed", "--yes"]);
    assert_eq!(r.code, 0, "{}", r.all());
    assert!(r.stdout.contains("New baseline stored for 'esp'"));
    assert!(r.stdout.contains("it must print RESULT: MATCH"));
    assert_eq!(m.run(&["verify"]).code, 0);
    let r = m.run(&["accept", "--changed", "--yes"]);
    assert_eq!(r.code, 0);
    assert!(r.stdout.contains("Nothing to accept"));
}

#[test]
fn accept_stores_nothing_if_any_named_target_cannot_be_measured() {
    let m = Machine::enrolled("accept-partial");
    fs::write(m.boot.join("vmlinuz-6.7"), b"new kernel").unwrap();
    fs::remove_file(&m.bios).unwrap();
    let before = fs::read(&m.store).unwrap();
    let r = m.run(&["accept", "boot", "bios-boot", "--yes"]);
    assert_eq!(r.code, 3, "{}", r.all());
    assert!(r.stdout.contains("Nothing was stored"), "{}", r.stdout);
    assert_eq!(fs::read(&m.store).unwrap(), before);
}

#[test]
fn devices_names_the_next_step_and_typos_get_plain_errors() {
    let m = Machine::new("next-step");
    m.init();
    let r = m.run(&["devices"]);
    assert_eq!(r.code, 0, "{}", r.all());
    assert!(r.stdout.contains("Next step"), "{}", r.stdout);
    assert!(r.stdout.contains(&format!(
        "bootwarden enroll --recommended {}",
        m.disk.display()
    )));

    // A wrong device name is reported before the password is needed.
    // (No password source and no terminal: asking would fail differently.)
    let r = m
        .bare_cmd()
        .arg("--store")
        .arg(&m.store)
        .args(["enroll", "--recommended", "/dev/nonexistent"])
        .output()
        .map(ran)
        .unwrap();
    assert_eq!(r.code, 3, "{}", r.all());
    assert!(r.stderr.contains("no block device matches"), "{}", r.stderr);
    assert!(!r.stderr.contains("password"), "{}", r.stderr);

    // A partition given where a disk is expected says what to do instead.
    let r = m.run(&["enroll", "--recommended", &m.esp.display().to_string()]);
    assert_eq!(r.code, 2);
    assert!(
        r.stderr.contains("is a partition, not a whole disk"),
        "{}",
        r.stderr
    );

    // Typo in a target name: a suggestion.
    let m = Machine::enrolled("typo");
    let r = m.run(&["diff", "bot"]);
    assert_eq!(r.code, 2);
    assert!(r.stderr.contains("Did you mean 'boot'?"), "{}", r.stderr);
}

#[test]
fn an_empty_store_variable_means_the_default_path() {
    let m = Machine::new("empty-env");
    let r = m
        .bare_cmd()
        .env("BOOTWARDEN_STORE", "")
        .args(["status"])
        .output()
        .map(ran)
        .unwrap();
    assert_eq!(r.code, 4, "{}", r.all());
    assert!(
        r.stderr.contains("/var/lib/bootwarden/bootwarden.store"),
        "{}",
        r.stderr
    );
    // A directory given as the store says what to give instead.
    let r = m
        .bare_cmd()
        .args(["--store", &m.tmp.0.display().to_string(), "status"])
        .output()
        .map(ran)
        .unwrap();
    assert_eq!(r.code, 4);
    assert!(r.stderr.contains("is a directory"), "{}", r.stderr);
}

impl Machine {
    /// Give /boot and the ESP raw bytes (`<dir>.raw`), so that they can be
    /// measured in raw mode as well as in file mode.
    fn with_raw_images(self) -> Self {
        for (dir, fill) in [(&self.boot, 0x42u8), (&self.esp, 0xEFu8)] {
            fs::write(format!("{}.raw", dir.display()), vec![fill; 64 << 10]).unwrap();
        }
        self
    }

    fn boot_raw(&self) -> PathBuf {
        PathBuf::from(format!("{}.raw", self.boot.display()))
    }

    /// Add a second, unenrolled internal disk to the device list.
    fn attach_second_disk(&self) {
        let second = self.tmp.0.join("second.img");
        fs::write(&second, vec![0u8; 1 << 20]).unwrap();
        let json = fs::read_to_string(&self.lsblk).unwrap();
        let extra = format!(
            r#"{{"name":"sdb","kname":"sdb","path":"{}","maj:min":"8:16","type":"disk","size":1048576,"rm":false,"serial":"SECOND","tran":"sata"}}"#,
            second.display()
        );
        let pos = json.rfind(']').unwrap();
        fs::write(
            &self.lsblk,
            format!("{},\n  {extra}\n{}", json[..pos].trim_end(), &json[pos..]),
        )
        .unwrap();
    }
}

#[test]
fn devices_offers_the_strict_set_and_says_what_it_needs() {
    let m = Machine::new("devices-strict");
    let r = m.run(&["devices"]);
    assert_eq!(r.code, 0, "{}", r.all());
    assert!(r.stdout.contains("+ = added by --strict"), "{}", r.stdout);
    let plus: Vec<&str> = r
        .stdout
        .lines()
        .filter(|l| l.trim_start().starts_with("+ "))
        .collect();
    assert_eq!(plus.len(), 2, "ESP and /boot: {plus:?}");
    assert!(plus.iter().all(|l| l.contains("--kind raw")), "{plus:?}");
    assert!(r.stdout.contains("--strict also measures every byte"));
    assert!(r.stdout.contains("read-only"));
}

#[test]
fn strict_enrollment_adds_raw_targets_and_says_what_it_requires() {
    let m = Machine::new("strict").with_raw_images();
    m.init();
    let disk = m.disk.to_str().unwrap();
    // --strict only makes sense with --recommended.
    assert_eq!(m.run(&["enroll", "--strict", "sda1"]).code, 2);

    let r = m.run(&["enroll", "--recommended", "--strict", disk]);
    assert_eq!(r.code, 0, "{}", r.all());
    assert!(
        r.stdout.contains("Enrolled 'esp-raw' (raw)"),
        "{}",
        r.stdout
    );
    assert!(
        r.stdout.contains("Enrolled 'boot-raw' (raw)"),
        "{}",
        r.stdout
    );
    assert!(
        r.stdout
            .contains("Strict: 'esp-raw', 'boot-raw' cover every byte"),
        "{}",
        r.stdout
    );
    assert!(r.stdout.contains("mounts /boot and the ESP read-only"));
    // The two-line summary replaces the notes that say the same.
    assert!(
        !r.stdout.contains("note: file mode compares"),
        "{}",
        r.stdout
    );
    assert!(!r.stdout.contains("note: raw mode on a filesystem"));
    assert!(!r.stdout.contains("Stronger"));
    let r = m.run(&["verify"]);
    assert_eq!(r.code, 0, "{}", r.all());
    assert!(r.stdout.contains("All 7 targets were measured completely"));
}

#[test]
fn enrolling_the_recommended_set_again_adds_only_what_is_new() {
    let m = Machine::new("strict-later").with_raw_images();
    m.init();
    let disk = m.disk.to_str().unwrap();
    let r = m.run(&["enroll", "--recommended", disk]);
    assert_eq!(r.code, 0, "{}", r.all());
    // Without --strict, the stronger option is named once, with its cost.
    assert!(r.stdout.contains("--recommended --strict"), "{}", r.stdout);

    let r = m.run(&["enroll", "--recommended", "--strict", disk]);
    assert_eq!(r.code, 0, "{}", r.all());
    assert!(
        r.stdout.contains("Already enrolled: 'boot' (files)"),
        "{}",
        r.stdout
    );
    assert!(!r.stdout.contains("FAILED"), "{}", r.stdout);
    assert!(!r.stdout.contains("could NOT be enrolled"));
    assert!(r.stdout.contains("Enrolled 'boot-raw' (raw)"));
    assert!(r.stdout.contains("Strict: 'esp-raw', 'boot-raw'"));

    let r = m.run(&["enroll", "--recommended", "--strict", disk]);
    assert_eq!(r.code, 0, "{}", r.all());
    assert!(r.stdout.contains("Nothing new to enroll"), "{}", r.stdout);
    let s = m.run(&["status"]).stdout;
    assert_eq!(
        s.matches(" (raw)").count(),
        3,
        "bios-boot and two strict: {s}"
    );
}

#[test]
fn raw_change_under_matching_files_is_a_mismatch_that_says_so() {
    let m = Machine::new("strict-verify").with_raw_images();
    m.init();
    let disk = m.disk.to_str().unwrap();
    assert_eq!(
        m.run(&["enroll", "--recommended", "--strict", disk]).code,
        0
    );

    // A read-write mount in the installed system: bytes change, files do not.
    flip_byte(&m.boot_raw(), 1024 + 0x38);
    let r = m.run(&["verify"]);
    assert_eq!(r.code, 1, "never a pass: {}", r.all());
    assert!(r.stdout.contains("RESULT: MISMATCH"));
    assert!(r.stdout.contains("[MATCH   ] boot (files"), "{}", r.stdout);
    assert!(
        r.stdout.contains("[MISMATCH] boot-raw (raw"),
        "{}",
        r.stdout
    );
    assert!(
        r.stdout
            .contains("The files of this filesystem all match (target 'boot')"),
        "{}",
        r.stdout
    );
    assert!(
        r.stdout
            .contains("Only raw bytes differ: the files of the same filesystem match (boot)"),
        "{}",
        r.stdout
    );
    assert!(
        r.stdout.contains("does not rule out a crafted filesystem"),
        "{}",
        r.stdout
    );
    assert!(
        r.stdout.contains("bootwarden accept boot-raw"),
        "{}",
        r.stdout
    );
    assert!(r.stdout.contains("Harden the installed system"));
    let quiet = m.run(&["verify", "--quiet"]);
    assert_eq!(quiet.code, 1);

    // A real file change on top: the plain mismatch wording, no reassurance.
    fs::write(m.boot.join("grub/grub.cfg"), b"menuentry 'Evil' {}").unwrap();
    flip_byte(&m.boot_raw(), 30_000);
    let r = m.run(&["verify"]);
    assert_eq!(r.code, 1, "{}", r.all());
    assert!(r.stdout.contains("[MISMATCH] boot (files"), "{}", r.stdout);
    assert!(!r.stdout.contains("all match"), "{}", r.stdout);
    assert!(!r.stdout.contains("Only raw bytes differ"), "{}", r.stdout);
    assert!(
        r.stdout
            .contains("Do NOT type your disk passphrase on this machine")
    );

    // Accepting both (an update the user made) brings MATCH back.
    let r = m.run(&["accept", "--changed", "--yes"]);
    assert_eq!(r.code, 0, "{}", r.all());
    assert_eq!(m.run(&["verify"]).code, 0);
}

#[test]
fn an_unenrolled_disk_spoils_verify_but_not_a_diff_of_one_target() {
    // One target enrolled: then a diff of it covers every enrolled target,
    // which once made it judge the attached disks as well.
    let m = Machine::new("second-disk");
    m.init();
    assert_eq!(m.run(&["enroll", m.boot.to_str().unwrap()]).code, 0);
    m.attach_second_disk();
    let r = m.run(&["verify"]);
    assert_eq!(r.code, 3, "{}", r.all());
    assert!(
        r.stdout.contains("MATCH, BUT NOT TRUSTWORTHY"),
        "{}",
        r.stdout
    );
    let r = m.run(&["diff", "boot"]);
    assert_eq!(r.code, 0, "{}", r.all());
    assert!(r.stdout.contains("No differences."));
    assert!(!r.stdout.contains("NOT TRUSTWORTHY"), "{}", r.stdout);
}
