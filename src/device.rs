//! Block device discovery: parsing `lsblk --json` and `/proc/self/mountinfo`,
//! and finding the device that belongs to an enrolled target.
//!
//! All strings that come out of these parsers describe attacker-controlled
//! media (labels, model names, UUIDs). They are compared, never interpreted,
//! and must be passed through [`crate::util::sanitize`] before display.

use crate::codec::{Reader, Writer};
use crate::error::{Error, ErrorKind, Result};
use serde_json::Value;
use std::path::PathBuf;

/// GPT partition type of an EFI system partition.
pub const PARTTYPE_ESP: &str = "c12a7328-f81f-11d2-ba4b-00a0c93ec93b";
/// GPT partition type of a BIOS boot partition (GRUB core image).
pub const PARTTYPE_BIOS_BOOT: &str = "21686148-6449-6e6f-744e-656564454649";
/// GPT partition type of an extended boot loader partition (`/boot`, XBOOTLDR).
pub const PARTTYPE_XBOOTLDR: &str = "bc13c2ff-59e6-4262-a352-b275fd6f7172";

/// Filesystem types that can be measured in file mode.
pub const SUPPORTED_FILESYSTEMS: [&str; 7] =
    ["vfat", "exfat", "ext2", "ext3", "ext4", "xfs", "btrfs"];

/// The columns requested from lsblk. All exist in util-linux 2.33 and later.
pub const LSBLK_COLUMNS: &str = "NAME,KNAME,PATH,MAJ:MIN,TYPE,SIZE,RO,RM,FSTYPE,UUID,LABEL,\
PARTUUID,PARTTYPE,PARTLABEL,PTTYPE,PTUUID,WWN,SERIAL,MODEL,TRAN,LOG-SEC";

/// One block device as reported by lsblk.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BlockDevice {
    /// Kernel name, for example `sda1`.
    pub kname: String,
    /// Device node path, for example `/dev/sda1`.
    pub path: PathBuf,
    /// Kernel names of the devices this one sits on (empty for whole disks).
    pub parents: Vec<String>,
    pub maj_min: Option<(u32, u32)>,
    /// lsblk TYPE: `disk`, `part`, `loop`, `crypt`, `lvm`, `rom` ...
    pub dev_type: String,
    pub size: u64,
    pub read_only: bool,
    pub removable: bool,
    pub fstype: Option<String>,
    pub uuid: Option<String>,
    pub label: Option<String>,
    pub partuuid: Option<String>,
    pub parttype: Option<String>,
    pub partlabel: Option<String>,
    pub pttype: Option<String>,
    pub ptuuid: Option<String>,
    pub wwn: Option<String>,
    pub serial: Option<String>,
    pub model: Option<String>,
    pub tran: Option<String>,
    /// Logical sector size in bytes.
    pub log_sec: Option<u64>,
    /// Set when probing the device's content gave a result that must not be
    /// trusted (several conflicting signatures). File mode refuses such a
    /// device.
    pub probe_error: Option<String>,
}

impl BlockDevice {
    /// True for a device that has no parent (a whole disk, or a loop device).
    pub fn is_top_level(&self) -> bool {
        self.parents.is_empty()
    }

    /// One-line description safe for display.
    pub fn describe(&self) -> String {
        let mut s = format!(
            "{} ({}, {}",
            crate::util::sanitize(&self.path.to_string_lossy()),
            crate::util::sanitize(&self.dev_type),
            crate::util::human_size(self.size)
        );
        if let Some(fs) = &self.fstype {
            s.push_str(&format!(", {}", crate::util::sanitize(fs)));
        }
        if let Some(l) = self.label.as_ref().or(self.partlabel.as_ref()) {
            s.push_str(&format!(", \"{}\"", crate::util::sanitize(l)));
        }
        if let Some(m) = &self.model {
            s.push_str(&format!(", {}", crate::util::sanitize(m.trim())));
        }
        s.push(')');
        s
    }
}

fn dev_err(msg: impl Into<String>) -> Error {
    Error::new(ErrorKind::Device, msg)
}

/// Normalise a JSON key so that `MAJ:MIN`, `maj:min` and `maj_min` compare
/// equal (lsblk has changed its key spelling between releases).
fn norm_key(k: &str) -> String {
    k.chars()
        .filter(|c| c.is_ascii_alphanumeric())
        .map(|c| c.to_ascii_lowercase())
        .collect()
}

fn field<'a>(obj: &'a serde_json::Map<String, Value>, name: &str) -> Option<&'a Value> {
    let want = norm_key(name);
    obj.iter()
        .find(|(k, _)| norm_key(k) == want)
        .map(|(_, v)| v)
}

/// A non-empty string field. Numbers are accepted and rendered as text.
fn str_field(obj: &serde_json::Map<String, Value>, name: &str) -> Option<String> {
    match field(obj, name)? {
        Value::String(s) if !s.is_empty() => Some(s.clone()),
        Value::Number(n) => Some(n.to_string()),
        _ => None,
    }
}

/// A hardware identifier (WWN, serial number, model) with surrounding
/// white space removed. Without udev, lsblk reads the serial number and
/// model from sysfs, where NVMe and ATA pad them with spaces; udev trims
/// them. Trimmed, the same disk reads the same with and without udev.
fn id_field(obj: &serde_json::Map<String, Value>, name: &str) -> Option<String> {
    str_field(obj, name)
        .map(|s| s.trim().to_owned())
        .filter(|s| !s.is_empty())
}

/// An unsigned integer field. Older lsblk prints numbers as strings.
fn u64_field(obj: &serde_json::Map<String, Value>, name: &str) -> Result<Option<u64>> {
    match field(obj, name) {
        None | Some(Value::Null) => Ok(None),
        Some(Value::Number(n)) => n
            .as_u64()
            .map(Some)
            .ok_or_else(|| dev_err(format!("lsblk field {name} is not an unsigned integer"))),
        Some(Value::String(s)) if s.is_empty() => Ok(None),
        Some(Value::String(s)) => s
            .trim()
            .parse::<u64>()
            .map(Some)
            .map_err(|_| dev_err(format!("lsblk field {name} is not an unsigned integer"))),
        Some(_) => Err(dev_err(format!(
            "lsblk field {name} has an unexpected type"
        ))),
    }
}

/// A boolean field. Older lsblk prints `"0"` / `"1"`.
fn bool_field(obj: &serde_json::Map<String, Value>, name: &str) -> Result<bool> {
    match field(obj, name) {
        None | Some(Value::Null) => Ok(false),
        Some(Value::Bool(b)) => Ok(*b),
        Some(Value::Number(n)) => Ok(n.as_u64().unwrap_or(1) != 0),
        Some(Value::String(s)) => match s.trim() {
            "0" | "" | "false" => Ok(false),
            "1" | "true" => Ok(true),
            _ => Err(dev_err(format!("lsblk field {name} is not a boolean"))),
        },
        Some(_) => Err(dev_err(format!(
            "lsblk field {name} has an unexpected type"
        ))),
    }
}

fn parse_maj_min(s: &str) -> Option<(u32, u32)> {
    let (a, b) = s.trim().split_once(':')?;
    Some((a.trim().parse().ok()?, b.trim().parse().ok()?))
}

/// Parse the output of `lsblk --json --bytes --output <LSBLK_COLUMNS>`.
///
/// The device tree is flattened. A device that appears under several parents
/// (RAID, multipath) is returned once with all parents listed.
pub fn parse_lsblk_json(text: &str) -> Result<Vec<BlockDevice>> {
    let root: Value = serde_json::from_str(text)
        .map_err(|e| dev_err(format!("lsblk output is not JSON: {e}")))?;
    let list = root
        .get("blockdevices")
        .and_then(Value::as_array)
        .ok_or_else(|| dev_err("lsblk output has no \"blockdevices\" array"))?;
    let mut out: Vec<BlockDevice> = Vec::new();
    for node in list {
        parse_node(node, None, &mut out, 0)?;
    }
    Ok(out)
}

fn parse_node(
    node: &Value,
    parent: Option<&str>,
    out: &mut Vec<BlockDevice>,
    depth: usize,
) -> Result<()> {
    if depth > 16 {
        return Err(dev_err("lsblk device tree is nested too deeply"));
    }
    let obj = node
        .as_object()
        .ok_or_else(|| dev_err("lsblk device entry is not an object"))?;
    let name = str_field(obj, "name");
    let kname = str_field(obj, "kname")
        .or_else(|| name.clone())
        .ok_or_else(|| dev_err("lsblk device entry has no name"))?;
    let path = str_field(obj, "path").unwrap_or_else(|| format!("/dev/{kname}"));
    if !path.starts_with('/') {
        return Err(dev_err("lsblk device path is not absolute"));
    }
    let dev = BlockDevice {
        kname: kname.clone(),
        path: PathBuf::from(path),
        parents: parent.map(|p| vec![p.to_owned()]).unwrap_or_default(),
        maj_min: str_field(obj, "maj:min").and_then(|s| parse_maj_min(&s)),
        dev_type: str_field(obj, "type").unwrap_or_default(),
        size: u64_field(obj, "size")?.unwrap_or(0),
        read_only: bool_field(obj, "ro")?,
        removable: bool_field(obj, "rm")?,
        fstype: str_field(obj, "fstype"),
        uuid: str_field(obj, "uuid"),
        label: str_field(obj, "label"),
        partuuid: str_field(obj, "partuuid").map(|s| s.to_ascii_lowercase()),
        parttype: str_field(obj, "parttype").map(|s| s.to_ascii_lowercase()),
        partlabel: str_field(obj, "partlabel"),
        pttype: str_field(obj, "pttype"),
        ptuuid: str_field(obj, "ptuuid").map(|s| s.to_ascii_lowercase()),
        wwn: id_field(obj, "wwn"),
        serial: id_field(obj, "serial"),
        model: id_field(obj, "model"),
        tran: str_field(obj, "tran"),
        log_sec: u64_field(obj, "log-sec")?,
        probe_error: None,
    };
    match out.iter_mut().find(|d| d.kname == kname) {
        Some(existing) => {
            for p in &dev.parents {
                if !existing.parents.contains(p) {
                    existing.parents.push(p.clone());
                }
            }
        }
        None => out.push(dev),
    }
    if let Some(children) = field(obj, "children") {
        let arr = children
            .as_array()
            .ok_or_else(|| dev_err("lsblk children field is not an array"))?;
        for c in arr {
            parse_node(c, Some(&kname), out, depth + 1)?;
        }
    }
    Ok(())
}

/// Parse the output of `blkid -p -o export <device>` into key/value pairs.
///
/// blkid escapes unsafe characters in values with a backslash or as `\xNN`;
/// both are decoded. Lines without `=` are ignored.
pub fn parse_blkid_export(text: &str) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for line in text.lines() {
        let Some((key, raw)) = line.split_once('=') else {
            continue;
        };
        let b = raw.as_bytes();
        let mut value = Vec::with_capacity(b.len());
        let mut i = 0;
        while i < b.len() {
            if b[i] == b'\\' && i + 1 < b.len() {
                if b[i + 1] == b'x' && i + 3 < b.len() {
                    let hex = std::str::from_utf8(&b[i + 2..i + 4]).ok();
                    if let Some(v) = hex.and_then(|h| u8::from_str_radix(h, 16).ok()) {
                        value.push(v);
                        i += 4;
                        continue;
                    }
                }
                value.push(b[i + 1]);
                i += 2;
            } else {
                value.push(b[i]);
                i += 1;
            }
        }
        out.push((
            key.trim().to_owned(),
            String::from_utf8_lossy(&value).into_owned(),
        ));
    }
    out
}

/// What a direct probe of a device's content found.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Probe {
    /// Key/value pairs from `blkid -p -o export`.
    Found(Vec<(String, String)>),
    /// Nothing recognisable on the device.
    Nothing,
    /// Several conflicting signatures (blkid exit code 8).
    Ambivalent,
    /// The probe could not be done (blkid missing, I/O error, unexpected
    /// exit). The reason is kept for display.
    Failed(String),
}

impl BlockDevice {
    /// Replace what is known about the device's content with the result of
    /// a direct probe. The probe reads the device itself, so it takes
    /// precedence over whatever lsblk learned from the udev database (which
    /// is empty on systems without udev and can be stale elsewhere).
    ///
    /// A failed probe keeps lsblk's values for display and for finding the
    /// device, but marks the content as unconfirmed so that file mode
    /// refuses it.
    pub fn apply_probe(&mut self, probe: &Probe) {
        if let Probe::Failed(reason) = probe {
            self.probe_error = Some(format!(
                "its content could not be probed directly ({reason}), so the filesystem type \
                 and UUID reported by lsblk are unconfirmed"
            ));
            return;
        }
        self.fstype = None;
        self.uuid = None;
        self.label = None;
        self.pttype = None;
        self.ptuuid = None;
        self.probe_error = None;
        match probe {
            Probe::Nothing | Probe::Failed(_) => {}
            Probe::Ambivalent => {
                self.probe_error = Some(
                    "the device carries several conflicting filesystem signatures; \
                     different software may see different content on it"
                        .to_owned(),
                );
            }
            Probe::Found(pairs) => {
                let get = |k: &str| {
                    pairs
                        .iter()
                        .find(|(key, _)| key == k)
                        .map(|(_, v)| v.clone())
                        .filter(|v| !v.is_empty())
                };
                self.fstype = get("TYPE");
                self.uuid = get("UUID");
                self.label = get("LABEL");
                self.pttype = get("PTTYPE");
                self.ptuuid = get("PTUUID").map(|s| s.to_ascii_lowercase());
                // Partition table entry data: keep lsblk's values when the
                // probe has none (it reports them only for partitions).
                if let Some(v) = get("PART_ENTRY_UUID") {
                    self.partuuid = Some(v.to_ascii_lowercase());
                }
                if let Some(v) = get("PART_ENTRY_TYPE") {
                    self.parttype = Some(v.to_ascii_lowercase());
                }
                if let Some(v) = get("PART_ENTRY_NAME") {
                    self.partlabel = Some(v);
                }
            }
        }
    }
}

/// One line of `/proc/self/mountinfo`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MountEntry {
    pub maj_min: (u32, u32),
    /// Mount point, with octal escapes decoded.
    pub mount_point: Vec<u8>,
    /// Per-mount options (`ro`, `nosuid` ...).
    pub options: Vec<String>,
    pub fstype: String,
    /// Mount source, with octal escapes decoded.
    pub source: Vec<u8>,
    /// Per-superblock options.
    pub super_options: Vec<String>,
}

impl MountEntry {
    /// True if this mount's superblock itself is writable (other mounts of
    /// the same filesystem can then write to it even if this one is `ro`).
    pub fn superblock_writable(&self) -> bool {
        self.super_options.iter().any(|o| o == "rw")
    }
}

fn unescape_octal(s: &str) -> Vec<u8> {
    let b = s.as_bytes();
    let mut out = Vec::with_capacity(b.len());
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'\\'
            && i + 3 < b.len()
            && b[i + 1..i + 4].iter().all(|c| (b'0'..=b'7').contains(c))
        {
            let v = (u32::from(b[i + 1] - b'0') << 6)
                | (u32::from(b[i + 2] - b'0') << 3)
                | u32::from(b[i + 3] - b'0');
            if v <= 0xff {
                out.push(v as u8);
                i += 4;
                continue;
            }
        }
        out.push(b[i]);
        i += 1;
    }
    out
}

/// Parse `/proc/self/mountinfo`. Any malformed line is an error: a mount
/// table that cannot be read completely must not be treated as "nothing is
/// mounted".
pub fn parse_mountinfo(text: &str) -> Result<Vec<MountEntry>> {
    let mut out = Vec::new();
    for (ln, line) in text.lines().enumerate() {
        if line.trim().is_empty() {
            continue;
        }
        let bad = || dev_err(format!("cannot parse mountinfo line {}", ln + 1));
        let fields: Vec<&str> = line.split(' ').collect();
        let sep = fields.iter().position(|f| *f == "-").ok_or_else(bad)?;
        if sep < 6 || fields.len() < sep + 4 {
            return Err(bad());
        }
        out.push(MountEntry {
            maj_min: parse_maj_min(fields[2]).ok_or_else(bad)?,
            mount_point: unescape_octal(fields[4]),
            options: fields[5].split(',').map(str::to_owned).collect(),
            fstype: fields[sep + 1].to_owned(),
            source: unescape_octal(fields[sep + 2]),
            super_options: fields[sep + 3].split(',').map(str::to_owned).collect(),
        });
    }
    Ok(out)
}

/// Mount entries that belong to `dev`: same device number, or the device
/// path as mount source (needed for filesystems such as btrfs that report an
/// anonymous device number).
pub fn mounts_of<'a>(dev: &BlockDevice, mounts: &'a [MountEntry]) -> Vec<&'a MountEntry> {
    use std::os::unix::ffi::OsStrExt;
    let path = dev.path.as_os_str().as_bytes();
    mounts
        .iter()
        .filter(|m| (dev.maj_min.is_some() && Some(m.maj_min) == dev.maj_min) || m.source == path)
        .collect()
}

/// All whole-disk ancestors of a device (itself if it has no parent).
pub fn top_level_of<'a>(devices: &'a [BlockDevice], dev: &'a BlockDevice) -> Vec<&'a BlockDevice> {
    let mut out: Vec<&BlockDevice> = Vec::new();
    let mut stack = vec![dev];
    let mut guard = 0usize;
    while let Some(d) = stack.pop() {
        guard += 1;
        if guard > 4096 {
            break;
        }
        if d.parents.is_empty() {
            if !out.iter().any(|o| o.kname == d.kname) {
                out.push(d);
            }
            continue;
        }
        for p in &d.parents {
            if let Some(pd) = devices.iter().find(|x| &x.kname == p) {
                stack.push(pd);
            }
        }
    }
    out
}

/// A device and everything stacked on top of it (partitions, dm devices).
pub fn subtree_of<'a>(devices: &'a [BlockDevice], root: &'a BlockDevice) -> Vec<&'a BlockDevice> {
    let mut out: Vec<&BlockDevice> = vec![root];
    let mut i = 0;
    while i < out.len() && out.len() <= devices.len() {
        let k = out[i].kname.clone();
        for d in devices {
            if d.parents.contains(&k) && !out.iter().any(|o| o.kname == d.kname) {
                out.push(d);
            }
        }
        i += 1;
    }
    out
}

/// Hardware identity of a whole disk, recorded at enrollment.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DiskId {
    pub wwn: Option<String>,
    pub serial: Option<String>,
    pub model: Option<String>,
    pub ptuuid: Option<String>,
}

impl DiskId {
    /// Capture the identity of a whole-disk device.
    pub fn of(dev: &BlockDevice) -> Self {
        Self {
            wwn: dev.wwn.clone(),
            serial: dev.serial.clone(),
            model: dev.model.clone(),
            ptuuid: dev.ptuuid.clone(),
        }
    }

    /// The recorded WWN, trimmed (stores written before lsblk output was
    /// trimmed may hold padded values).
    fn wwn(&self) -> Option<&str> {
        trimmed(&self.wwn)
    }

    /// The recorded serial number, trimmed.
    fn serial(&self) -> Option<&str> {
        trimmed(&self.serial)
    }

    /// True if a WWN or serial number was recorded. Without one, a disk can
    /// only be recognised by data stored on the disk itself.
    pub fn has_hardware_id(&self) -> bool {
        self.wwn().is_some() || self.serial().is_some()
    }

    /// True if nothing at all was recorded.
    pub fn is_empty(&self) -> bool {
        self.wwn().is_none() && self.serial().is_none() && self.ptuuid.is_none()
    }

    /// Does `dev` carry every hardware identifier that was recorded?
    pub fn hardware_matches(&self, dev: &BlockDevice) -> bool {
        (self.wwn().is_none() || self.wwn() == trimmed(&dev.wwn))
            && (self.serial().is_none() || self.serial() == trimmed(&dev.serial))
    }

    /// Whether `dev` could be the recorded disk with some of its hardware
    /// identifiers not reported: every identifier it does report agrees, but
    /// a recorded one is missing. lsblk takes the WWN (and for SATA and USB
    /// disks the serial number) from the udev database, so a live system
    /// without udev, or one where udev has not finished, reports less than
    /// the one the target was enrolled with.
    fn lacks_recorded_ids(&self, dev: &BlockDevice) -> bool {
        let (wwn, serial) = (trimmed(&dev.wwn), trimmed(&dev.serial));
        let missing = (self.wwn().is_some() && wwn.is_none())
            || (self.serial().is_some() && serial.is_none());
        let agree = (self.wwn().is_none() || wwn.is_none() || self.wwn() == wwn)
            && (self.serial().is_none() || serial.is_none() || self.serial() == serial)
            && (self.ptuuid.is_none() || dev.ptuuid.is_none() || self.ptuuid == dev.ptuuid);
        missing && agree
    }

    /// An explanation to add to "not found" or "different disk" when a disk
    /// in `devices` may be the recorded one with identifiers missing.
    pub fn missing_ids_hint<'a>(
        &self,
        devices: impl IntoIterator<Item = &'a BlockDevice>,
    ) -> Option<String> {
        let d = devices
            .into_iter()
            .find(|d| d.is_top_level() && self.lacks_recorded_ids(d))?;
        Some(format!(
            ". {} may be that disk, but it reports no {} now. lsblk takes these from the udev \
             database: if this live system does not run udev, or udev has not finished, they are \
             missing. Verify with the live system you enrolled with, or wait for udev \
             (`udevadm settle`) and verify again",
            d.path.display(),
            match (
                self.wwn().is_some() && trimmed(&d.wwn).is_none(),
                self.serial().is_some() && trimmed(&d.serial).is_none(),
            ) {
                (true, true) => "WWN and serial number",
                (true, false) => "WWN",
                _ => "serial number",
            }
        ))
    }

    /// Does `dev` match as the recorded whole disk? Hardware identifiers
    /// decide if present; otherwise the partition table UUID.
    pub fn matches_disk(&self, dev: &BlockDevice) -> bool {
        if self.has_hardware_id() {
            self.hardware_matches(dev)
        } else {
            self.ptuuid.is_some() && self.ptuuid == dev.ptuuid
        }
    }

    /// Short description for display.
    pub fn describe(&self) -> String {
        let mut parts = Vec::new();
        if let Some(w) = self.wwn() {
            parts.push(format!("WWN={}", crate::util::sanitize(w)));
        }
        if let Some(s) = self.serial() {
            parts.push(format!("serial={}", crate::util::sanitize(s)));
        }
        if !self.has_hardware_id()
            && let Some(p) = &self.ptuuid
        {
            parts.push(format!("PTUUID={}", crate::util::sanitize(p)));
        }
        if let Some(m) = &self.model {
            parts.push(format!("model={}", crate::util::sanitize(m.trim())));
        }
        if parts.is_empty() {
            "no identifier".to_owned()
        } else {
            parts.join(" ")
        }
    }

    fn encode(&self, w: &mut Writer) {
        w.opt_str(self.wwn.as_deref());
        w.opt_str(self.serial.as_deref());
        w.opt_str(self.model.as_deref());
        w.opt_str(self.ptuuid.as_deref());
    }

    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        Ok(Self {
            wwn: r.opt_string()?,
            serial: r.opt_string()?,
            model: r.opt_string()?,
            ptuuid: r.opt_string()?,
        })
    }
}

/// `value` without surrounding white space, or `None` if nothing is left.
fn trimmed(value: &Option<String>) -> Option<&str> {
    value.as_deref().map(str::trim).filter(|s| !s.is_empty())
}

/// How to find a target's device again. Recorded at enrollment.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Locator {
    /// True if the target is a whole disk (disk head, backup GPT, or a
    /// device without a parent).
    pub whole_disk: bool,
    /// GPT partition GUID or MBR `signature-NN`. Primary key for partitions.
    pub partuuid: Option<String>,
    /// Filesystem (or LUKS) UUID. Primary key when there is no PARTUUID.
    pub fs_uuid: Option<String>,
    /// The disk the device lives on.
    pub disk: DiskId,
}

impl Locator {
    /// Build the locator for `dev` at enrollment time.
    ///
    /// Fails if the device has no identifier that would let it be found
    /// again.
    pub fn for_device(devices: &[BlockDevice], dev: &BlockDevice) -> Result<Self> {
        if dev.is_top_level() {
            let disk = DiskId::of(dev);
            if disk.is_empty() && dev.uuid.is_none() {
                return Err(Error::new(
                    ErrorKind::Unsupported,
                    format!(
                        "{} has no WWN, serial number, partition table UUID or filesystem UUID; \
                         it could not be recognised again",
                        dev.path.display()
                    ),
                ));
            }
            return Ok(Self {
                whole_disk: true,
                partuuid: None,
                fs_uuid: dev.uuid.clone(),
                disk,
            });
        }
        if dev.partuuid.is_none() && dev.uuid.is_none() {
            return Err(Error::new(
                ErrorKind::Unsupported,
                format!(
                    "{} has neither a PARTUUID nor a filesystem UUID; it could not be recognised again",
                    dev.path.display()
                ),
            ));
        }
        let tops = top_level_of(devices, dev);
        let disk = if tops.len() == 1 {
            DiskId::of(tops[0])
        } else {
            DiskId::default()
        };
        Ok(Self {
            whole_disk: false,
            partuuid: dev.partuuid.clone(),
            fs_uuid: dev.uuid.clone(),
            disk,
        })
    }

    /// Short description for display.
    pub fn describe(&self) -> String {
        let mut parts = Vec::new();
        if let Some(p) = &self.partuuid {
            parts.push(format!("PARTUUID={}", crate::util::sanitize(p)));
        }
        if let Some(u) = &self.fs_uuid {
            parts.push(format!("UUID={}", crate::util::sanitize(u)));
        }
        if self.whole_disk || parts.is_empty() {
            parts.push(format!("disk {}", self.disk.describe()));
        } else if self.disk.has_hardware_id() {
            parts.push(format!("on disk {}", self.disk.describe()));
        }
        parts.join(" ")
    }

    /// Notes about weak identification, shown at enrollment.
    pub fn weakness_notes(&self) -> Vec<String> {
        let mut out = Vec::new();
        if !self.disk.has_hardware_id() {
            out.push(
                "the disk reports no WWN or serial number, so this target is recognised only by \
                 identifiers stored on the disk itself; a cloned copy on another disk could not \
                 be told apart from the original"
                    .to_owned(),
            );
        }
        out
    }

    /// Find the one device this locator describes.
    ///
    /// Fails with [`ErrorKind::NotFound`] if nothing matches and with
    /// [`ErrorKind::Ambiguous`] if more than one device matches or the match
    /// sits on a different disk than the one recorded. There is no "best
    /// guess".
    pub fn resolve<'a>(&self, devices: &'a [BlockDevice]) -> Result<&'a BlockDevice> {
        let matches: Vec<&BlockDevice> = if self.whole_disk {
            if self.disk.is_empty() {
                devices
                    .iter()
                    .filter(|d| {
                        d.is_top_level() && self.fs_uuid.is_some() && d.uuid == self.fs_uuid
                    })
                    .collect()
            } else {
                devices
                    .iter()
                    .filter(|d| d.is_top_level() && self.disk.matches_disk(d))
                    .collect()
            }
        } else if let Some(p) = &self.partuuid {
            devices
                .iter()
                .filter(|d| d.partuuid.as_ref() == Some(p))
                .collect()
        } else if let Some(u) = &self.fs_uuid {
            devices
                .iter()
                .filter(|d| d.uuid.as_ref() == Some(u))
                .collect()
        } else {
            Vec::new()
        };

        match matches.len() {
            0 => Err(Error::new(
                ErrorKind::NotFound,
                format!(
                    "device not found ({}){}",
                    self.describe(),
                    if self.whole_disk {
                        self.disk.missing_ids_hint(devices).unwrap_or_default()
                    } else {
                        String::new()
                    }
                ),
            )),
            1 => {
                let dev = matches[0];
                if !self.whole_disk && self.disk.has_hardware_id() {
                    let tops = top_level_of(devices, dev);
                    if tops.len() != 1 || !self.disk.hardware_matches(tops[0]) {
                        let found = tops
                            .iter()
                            .map(|t| DiskId::of(t).describe())
                            .collect::<Vec<_>>()
                            .join("; ");
                        let advice = match self.disk.missing_ids_hint(tops.iter().copied()) {
                            Some(hint) => hint,
                            None => ". If you replaced or cloned the disk, remove and re-enroll \
                                     this target"
                                .to_owned(),
                        };
                        return Err(Error::new(
                            ErrorKind::Ambiguous,
                            format!(
                                "{} was found, but on a different disk than at enrollment \
                                 (expected {}, found {}){advice}",
                                dev.path.display(),
                                self.disk.describe(),
                                if found.is_empty() {
                                    "none".to_owned()
                                } else {
                                    found
                                }
                            ),
                        ));
                    }
                }
                // The filesystem UUID is how boot loaders and initramfs
                // scripts find a filesystem (`search --fs-uuid`, `root=UUID=`).
                // A second device carrying the recorded UUID could be loaded
                // instead of the measured one, so it makes the target
                // ambiguous even when the PARTUUID is unique. The UUID the
                // device carries now is checked too: after a reformat and
                // `accept` the baseline holds the new UUID, not the one
                // recorded at enrollment.
                let mut uuids: Vec<&String> = self.fs_uuid.iter().collect();
                if let Some(now) = &dev.uuid
                    && !uuids.contains(&now)
                {
                    uuids.push(now);
                }
                for u in uuids {
                    let others: Vec<String> = devices
                        .iter()
                        .filter(|d| d.kname != dev.kname && d.uuid.as_ref() == Some(u))
                        .map(|d| d.path.display().to_string())
                        .collect();
                    if !others.is_empty() {
                        return Err(Error::new(
                            ErrorKind::Ambiguous,
                            format!(
                                "{} was found, but its filesystem UUID {} is also carried by {}. \
                                 Software that looks filesystems up by UUID could use the other \
                                 copy. Refusing to pick one",
                                dev.path.display(),
                                crate::util::sanitize(u),
                                others.join(", ")
                            ),
                        ));
                    }
                }
                Ok(dev)
            }
            n => Err(Error::new(
                ErrorKind::Ambiguous,
                format!(
                    "{n} devices match ({}): {}. Refusing to pick one. Is a copy of the disk \
                     (a clone or a backup) attached? Disconnect every disk except the one under \
                     test and verify again",
                    self.describe(),
                    matches
                        .iter()
                        .map(|d| d.path.display().to_string())
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            )),
        }
    }

    pub(crate) fn encode(&self, w: &mut Writer) {
        w.bool(self.whole_disk);
        w.opt_str(self.partuuid.as_deref());
        w.opt_str(self.fs_uuid.as_deref());
        self.disk.encode(w);
    }

    pub(crate) fn decode(r: &mut Reader<'_>) -> Result<Self> {
        Ok(Self {
            whole_disk: r.bool()?,
            partuuid: r.opt_string()?,
            fs_uuid: r.opt_string()?,
            disk: DiskId::decode(r)?,
        })
    }
}

/// Find a device from a user-supplied specification: a device node path
/// (symlinks such as `/dev/disk/by-uuid/...` are followed), `UUID=...` or
/// `PARTUUID=...`.
pub fn find_by_spec<'a>(devices: &'a [BlockDevice], spec: &str) -> Result<&'a BlockDevice> {
    let pick = |matches: Vec<&'a BlockDevice>| match matches.len() {
        0 => Err(Error::new(
            ErrorKind::NotFound,
            format!(
                "no block device matches '{}'. Run `bootwarden devices` to see the names of the \
                 disks and partitions on this machine",
                crate::util::sanitize(spec)
            ),
        )),
        1 => Ok(matches[0]),
        n => Err(Error::new(
            ErrorKind::Ambiguous,
            format!(
                "{n} block devices match '{}', so BootWarden will not pick one. Name the device \
                 by its path instead (see `bootwarden devices`)",
                crate::util::sanitize(spec)
            ),
        )),
    };
    if let Some(u) = spec.strip_prefix("UUID=") {
        return pick(
            devices
                .iter()
                .filter(|d| d.uuid.as_deref() == Some(u))
                .collect(),
        );
    }
    if let Some(p) = spec.strip_prefix("PARTUUID=") {
        let p = p.to_ascii_lowercase();
        return pick(
            devices
                .iter()
                .filter(|d| d.partuuid.as_deref() == Some(p.as_str()))
                .collect(),
        );
    }
    let direct: Vec<&BlockDevice> = devices
        .iter()
        .filter(|d| d.path.as_os_str() == spec || d.kname == spec)
        .collect();
    if !direct.is_empty() {
        return pick(direct);
    }
    let canon = std::fs::canonicalize(spec).unwrap_or_else(|_| PathBuf::from(spec));
    pick(devices.iter().filter(|d| d.path == canon).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Captured from util-linux 2.39 (numbers and booleans are native JSON).
    pub(crate) const LSBLK_239: &str = r#"{
   "blockdevices": [
      {"name":"sda","kname":"sda","path":"/dev/sda","maj:min":"8:0","type":"disk","size":256060514304,"ro":false,"rm":false,"fstype":null,"uuid":null,"label":null,"partuuid":null,"parttype":null,"partlabel":null,"pttype":"gpt","ptuuid":"6F1C6E2A-0B1D-4C8E-9C57-2E3C1D4F5A6B","wwn":"0x5002538e40a1b2c3","serial":"S3Z1NB0K123456","model":"Samsung SSD 860 ","tran":"sata","log-sec":512,
         "children": [
            {"name":"sda1","kname":"sda1","path":"/dev/sda1","maj:min":"8:1","type":"part","size":536870912,"ro":false,"rm":false,"fstype":"vfat","uuid":"1A2B-3C4D","label":"EFI","partuuid":"AAAAAAAA-0001-4000-8000-000000000001","parttype":"c12a7328-f81f-11d2-ba4b-00a0c93ec93b","partlabel":"EFI System Partition","pttype":"gpt","ptuuid":"6f1c6e2a-0b1d-4c8e-9c57-2e3c1d4f5a6b","wwn":"0x5002538e40a1b2c3","serial":null,"model":null,"tran":null,"log-sec":512},
            {"name":"sda2","kname":"sda2","path":"/dev/sda2","maj:min":"8:2","type":"part","size":1073741824,"ro":false,"rm":false,"fstype":"ext4","uuid":"0d7e3a54-5b1f-4a6e-8a3c-9d2f1e0c7b6a","label":"boot","partuuid":"aaaaaaaa-0002-4000-8000-000000000002","parttype":"0fc63daf-8483-4772-8e79-3d69d8477de4","partlabel":null,"pttype":"gpt","ptuuid":"6f1c6e2a-0b1d-4c8e-9c57-2e3c1d4f5a6b","wwn":"0x5002538e40a1b2c3","serial":null,"model":null,"tran":null,"log-sec":512},
            {"name":"sda3","kname":"sda3","path":"/dev/sda3","maj:min":"8:3","type":"part","size":254448041984,"ro":false,"rm":false,"fstype":"crypto_LUKS","uuid":"7c9e6679-7425-40de-944b-e07fc1f90ae7","label":null,"partuuid":"aaaaaaaa-0003-4000-8000-000000000003","parttype":"0fc63daf-8483-4772-8e79-3d69d8477de4","partlabel":null,"pttype":"gpt","ptuuid":"6f1c6e2a-0b1d-4c8e-9c57-2e3c1d4f5a6b","wwn":"0x5002538e40a1b2c3","serial":null,"model":null,"tran":null,"log-sec":512,
               "children": [
                  {"name":"luks-7c9e","kname":"dm-0","path":"/dev/mapper/luks-7c9e","maj:min":"253:0","type":"crypt","size":254431264768,"ro":false,"rm":false,"fstype":"ext4","uuid":"f47ac10b-58cc-4372-a567-0e02b2c3d479","label":null,"partuuid":null,"parttype":null,"partlabel":null,"pttype":null,"ptuuid":null,"wwn":null,"serial":null,"model":null,"tran":null,"log-sec":512}
               ]
            }
         ]
      },
      {"name":"sdb","kname":"sdb","path":"/dev/sdb","maj:min":"8:16","type":"disk","size":15376318464,"ro":false,"rm":true,"fstype":null,"uuid":null,"label":null,"partuuid":null,"parttype":null,"partlabel":null,"pttype":"dos","ptuuid":"1234abcd","wwn":null,"serial":"4C530001230506117494","model":"Ultra Fit","tran":"usb","log-sec":512,
         "children": [
            {"name":"sdb1","kname":"sdb1","path":"/dev/sdb1","maj:min":"8:17","type":"part","size":15375269888,"ro":false,"rm":true,"fstype":"ext4","uuid":"9b2d5c1e-0000-4000-8000-aaaaaaaaaaaa","label":"voidlive","partuuid":"1234abcd-01","parttype":"0x83","partlabel":null,"pttype":"dos","ptuuid":"1234abcd","wwn":null,"serial":null,"model":null,"tran":null,"log-sec":512}
         ]
      }
   ]
}"#;

    /// Style of util-linux 2.33-2.36: every value is a string.
    const LSBLK_OLD: &str = r#"{
   "blockdevices": [
      {"name":"nvme0n1","kname":"nvme0n1","path":"/dev/nvme0n1","maj:min":"259:0","type":"disk","size":"512110190592","ro":"0","rm":"0","fstype":null,"uuid":null,"label":null,"partuuid":null,"parttype":null,"partlabel":null,"pttype":"gpt","ptuuid":"00000000-1111-2222-3333-444444444444","wwn":"eui.0025385b71b0a1c2","serial":"S4EWNX0M123456","model":"Samsung SSD 970 EVO Plus 500GB","tran":"nvme","log-sec":"512",
         "children": [
            {"name":"nvme0n1p1","kname":"nvme0n1p1","path":"/dev/nvme0n1p1","maj:min":"259:1","type":"part","size":"1048576","ro":"0","rm":"0","fstype":null,"uuid":null,"label":null,"partuuid":"bbbbbbbb-0001-4000-8000-000000000001","parttype":"21686148-6449-6e6f-744e-656564454649","partlabel":"BIOS boot","pttype":"gpt","ptuuid":"00000000-1111-2222-3333-444444444444","wwn":"eui.0025385b71b0a1c2","serial":null,"model":null,"tran":"nvme","log-sec":"512"}
         ]
      }
   ]
}"#;

    #[test]
    fn parses_blkid_export_and_applies_it() {
        // Captured from blkid 2.39 on an ext4 partition of a GPT disk.
        let text = "DEVNAME=/dev/loop0p2\nLABEL=my\\ boot\nUUID=32fffb6e-3b44-477f-ab47-449d2a3fa013\n\
VERSION=1.0\nFSBLOCKSIZE=4096\nTYPE=ext4\nUSAGE=filesystem\nPART_ENTRY_SCHEME=gpt\n\
PART_ENTRY_NAME=BIOS\\ boot\\x21\nPART_ENTRY_UUID=AAAA0000-0000-0000-0000-000000000002\n\
PART_ENTRY_TYPE=0FC63DAF-8483-4772-8E79-3D69D8477DE4\nPART_ENTRY_NUMBER=2\nnot a pair\n";
        let pairs = parse_blkid_export(text);
        let get = |k: &str| {
            pairs
                .iter()
                .find(|(key, _)| key == k)
                .map(|(_, v)| v.as_str())
        };
        assert_eq!(get("TYPE"), Some("ext4"));
        assert_eq!(get("LABEL"), Some("my boot"));
        assert_eq!(get("PART_ENTRY_NAME"), Some("BIOS boot!"));
        assert_eq!(pairs.len(), 12);

        // Device as lsblk sees it without a udev database: no content info,
        // plus a stale value that the probe must replace.
        let mut dev = BlockDevice {
            kname: "loop0p2".into(),
            fstype: Some("stale".into()),
            partuuid: Some("from-lsblk".into()),
            ..Default::default()
        };
        dev.apply_probe(&Probe::Found(pairs));
        assert_eq!(dev.fstype.as_deref(), Some("ext4"));
        assert_eq!(
            dev.uuid.as_deref(),
            Some("32fffb6e-3b44-477f-ab47-449d2a3fa013")
        );
        assert_eq!(
            dev.partuuid.as_deref(),
            Some("aaaa0000-0000-0000-0000-000000000002")
        );
        assert_eq!(
            dev.parttype.as_deref(),
            Some("0fc63daf-8483-4772-8e79-3d69d8477de4")
        );
        assert_eq!(dev.partlabel.as_deref(), Some("BIOS boot!"));
        assert!(dev.probe_error.is_none());

        // Whole disk: partition table identity.
        let mut disk = BlockDevice::default();
        disk.apply_probe(&Probe::Found(parse_blkid_export(
            "DEVNAME=/dev/loop0\nPTUUID=6F1C6E2A-0B1D-4C8E-9C57-2E3C1D4F5A6B\nPTTYPE=gpt\n",
        )));
        assert_eq!(disk.pttype.as_deref(), Some("gpt"));
        assert_eq!(
            disk.ptuuid.as_deref(),
            Some("6f1c6e2a-0b1d-4c8e-9c57-2e3c1d4f5a6b")
        );

        // Nothing found clears content fields but keeps partition identity.
        dev.apply_probe(&Probe::Nothing);
        assert!(dev.fstype.is_none() && dev.uuid.is_none());
        assert_eq!(
            dev.partuuid.as_deref(),
            Some("aaaa0000-0000-0000-0000-000000000002")
        );

        // Conflicting signatures: no filesystem type, and a reason recorded.
        dev.fstype = Some("ext4".into());
        dev.apply_probe(&Probe::Ambivalent);
        assert!(dev.fstype.is_none());
        assert!(dev.probe_error.as_ref().unwrap().contains("conflicting"));
    }

    #[test]
    fn blkid_export_edge_cases() {
        assert!(parse_blkid_export("").is_empty());
        let p = parse_blkid_export("A=\nB=x=y\nC=trailing\\\nD=\\xzz\n");
        assert_eq!(p[0], ("A".to_owned(), String::new()));
        assert_eq!(p[1], ("B".to_owned(), "x=y".to_owned()));
        assert_eq!(p[2], ("C".to_owned(), "trailing\\".to_owned()));
        assert_eq!(p[3], ("D".to_owned(), "xzz".to_owned()));
    }

    #[test]
    fn parses_modern_lsblk_output() {
        let devs = parse_lsblk_json(LSBLK_239).unwrap();
        let names: Vec<&str> = devs.iter().map(|d| d.kname.as_str()).collect();
        assert_eq!(
            names,
            ["sda", "sda1", "sda2", "sda3", "dm-0", "sdb", "sdb1"]
        );
        let sda = &devs[0];
        assert!(sda.is_top_level());
        assert_eq!(sda.size, 256_060_514_304);
        assert_eq!(sda.maj_min, Some((8, 0)));
        assert_eq!(sda.wwn.as_deref(), Some("0x5002538e40a1b2c3"));
        assert_eq!(
            sda.ptuuid.as_deref(),
            Some("6f1c6e2a-0b1d-4c8e-9c57-2e3c1d4f5a6b")
        );
        assert_eq!(sda.log_sec, Some(512));
        let esp = &devs[1];
        assert_eq!(esp.parents, ["sda"]);
        assert_eq!(esp.fstype.as_deref(), Some("vfat"));
        assert_eq!(esp.uuid.as_deref(), Some("1A2B-3C4D"));
        // PARTUUID is normalised to lower case.
        assert_eq!(
            esp.partuuid.as_deref(),
            Some("aaaaaaaa-0001-4000-8000-000000000001")
        );
        assert_eq!(esp.parttype.as_deref(), Some(PARTTYPE_ESP));
        let dm = &devs[4];
        assert_eq!(dm.parents, ["sda3"]);
        assert_eq!(dm.path, PathBuf::from("/dev/mapper/luks-7c9e"));
        assert!(devs[5].removable);
        assert_eq!(top_level_of(&devs, dm)[0].kname, "sda");
        let sub: Vec<&str> = subtree_of(&devs, sda)
            .iter()
            .map(|d| d.kname.as_str())
            .collect();
        assert_eq!(sub, ["sda", "sda1", "sda2", "sda3", "dm-0"]);
    }

    #[test]
    fn parses_old_lsblk_output_with_string_values() {
        let devs = parse_lsblk_json(LSBLK_OLD).unwrap();
        assert_eq!(devs.len(), 2);
        assert_eq!(devs[0].size, 512_110_190_592);
        assert!(!devs[0].read_only);
        assert_eq!(devs[0].log_sec, Some(512));
        assert_eq!(devs[1].parttype.as_deref(), Some(PARTTYPE_BIOS_BOOT));
        assert_eq!(devs[1].size, 1_048_576);
    }

    #[test]
    fn device_under_two_parents_is_listed_once() {
        let j = r#"{"blockdevices":[
          {"name":"sda1","kname":"sda1","type":"part","size":10,"children":[{"name":"md0","kname":"md0","type":"raid1","size":10,"uuid":"u"}]},
          {"name":"sdb1","kname":"sdb1","type":"part","size":10,"children":[{"name":"md0","kname":"md0","type":"raid1","size":10,"uuid":"u"}]}
        ]}"#;
        let devs = parse_lsblk_json(j).unwrap();
        assert_eq!(devs.len(), 3);
        let md = devs.iter().find(|d| d.kname == "md0").unwrap();
        assert_eq!(md.parents, ["sda1", "sdb1"]);
        assert_eq!(md.path, PathBuf::from("/dev/md0"));
        assert_eq!(top_level_of(&devs, md).len(), 2);
    }

    #[test]
    fn malformed_lsblk_output_is_rejected() {
        assert!(parse_lsblk_json("").is_err());
        assert!(parse_lsblk_json("NAME=\"sda\"").is_err());
        assert!(parse_lsblk_json("{}").is_err());
        assert!(parse_lsblk_json(r#"{"blockdevices":{}}"#).is_err());
        assert!(parse_lsblk_json(r#"{"blockdevices":[42]}"#).is_err());
        assert!(parse_lsblk_json(r#"{"blockdevices":[{"size":1}]}"#).is_err());
        assert!(parse_lsblk_json(r#"{"blockdevices":[{"name":"a","size":"big"}]}"#).is_err());
        assert!(parse_lsblk_json(r#"{"blockdevices":[{"name":"a","size":-1}]}"#).is_err());
        assert!(parse_lsblk_json(r#"{"blockdevices":[{"name":"a","ro":"maybe"}]}"#).is_err());
        assert!(parse_lsblk_json(r#"{"blockdevices":[{"name":"a","path":"relative"}]}"#).is_err());
        assert!(parse_lsblk_json(r#"{"blockdevices":[{"name":"a","children":7}]}"#).is_err());
        assert_eq!(parse_lsblk_json(r#"{"blockdevices":[]}"#).unwrap(), vec![]);
    }

    #[test]
    fn hostile_strings_survive_parsing_but_are_escaped_for_display() {
        let j = r#"{"blockdevices":[{"name":"sdz","kname":"sdz","type":"disk","size":1,"model":"Evil\u001b[2JDisk","label":"a\"b"}]}"#;
        let devs = parse_lsblk_json(j).unwrap();
        assert_eq!(devs[0].model.as_deref(), Some("Evil\u{1b}[2JDisk"));
        assert_eq!(devs[0].label.as_deref(), Some("a\"b"));
        let shown = devs[0].describe();
        assert!(!shown.contains('\u{1b}'));
    }

    const MOUNTINFO: &str = "\
22 28 0:21 / /proc rw,relatime - proc proc rw
28 1 8:17 / / rw,relatime shared:1 - ext4 /dev/sdb1 rw,errors=remount-ro
52 28 8:2 / /mnt/my\\040boot ro,nosuid,nodev,noexec,relatime shared:5 master:2 - ext4 /dev/sda2 ro,norecovery
60 28 0:45 /@ /data rw,noatime - btrfs /dev/sdc1 rw,space_cache
61 28 8:1 / /efi ro,relatime - vfat /dev/sda1 rw,fmask=0022
";

    #[test]
    fn parses_mountinfo() {
        let m = parse_mountinfo(MOUNTINFO).unwrap();
        assert_eq!(m.len(), 5);
        assert_eq!(m[1].maj_min, (8, 17));
        assert_eq!(m[1].mount_point, b"/");
        assert_eq!(m[1].fstype, "ext4");
        assert_eq!(m[1].source, b"/dev/sdb1");
        assert_eq!(m[1].options, ["rw", "relatime"]);
        assert!(m[1].superblock_writable());
        assert_eq!(m[2].mount_point, b"/mnt/my boot");
        assert!(!m[2].superblock_writable());
        assert!(m[2].options.contains(&"noexec".to_owned()));
        assert_eq!(m[3].fstype, "btrfs");
        // Read-only mount of a writable superblock.
        assert_eq!(m[4].options[0], "ro");
        assert!(m[4].superblock_writable());
    }

    #[test]
    fn malformed_mountinfo_is_an_error_not_an_empty_table() {
        assert!(parse_mountinfo("garbage line without separator\n").is_err());
        assert!(parse_mountinfo("1 2 x:y / / rw - ext4 /dev/a rw\n").is_err());
        assert!(parse_mountinfo("1 2 8:1 / / rw - ext4\n").is_err());
        assert_eq!(parse_mountinfo("").unwrap(), vec![]);
    }

    #[test]
    fn mounts_are_matched_by_device_number_or_source_path() {
        let devs = parse_lsblk_json(LSBLK_239).unwrap();
        let m = parse_mountinfo(MOUNTINFO).unwrap();
        let sda2 = devs.iter().find(|d| d.kname == "sda2").unwrap();
        assert_eq!(mounts_of(sda2, &m).len(), 1);
        let sda3 = devs.iter().find(|d| d.kname == "sda3").unwrap();
        assert!(mounts_of(sda3, &m).is_empty());
        // btrfs: anonymous device number, matched by source path.
        let sdc1 = BlockDevice {
            kname: "sdc1".into(),
            path: "/dev/sdc1".into(),
            maj_min: Some((8, 33)),
            ..Default::default()
        };
        assert_eq!(mounts_of(&sdc1, &m).len(), 1);
    }

    #[test]
    fn octal_unescape_edge_cases() {
        assert_eq!(unescape_octal("a\\040b"), b"a b");
        assert_eq!(unescape_octal("a\\134b"), b"a\\b");
        assert_eq!(unescape_octal("trailing\\04"), b"trailing\\04");
        assert_eq!(unescape_octal("\\999"), b"\\999");
        assert_eq!(unescape_octal("\\777"), b"\\777");
        assert_eq!(unescape_octal(""), b"");
    }

    fn devs() -> Vec<BlockDevice> {
        parse_lsblk_json(LSBLK_239).unwrap()
    }

    #[test]
    fn locator_resolves_partition_by_partuuid_on_the_recorded_disk() {
        let d = devs();
        let esp = &d[1];
        let loc = Locator::for_device(&d, esp).unwrap();
        assert!(!loc.whole_disk);
        assert_eq!(loc.disk.wwn.as_deref(), Some("0x5002538e40a1b2c3"));
        assert_eq!(loc.resolve(&d).unwrap().kname, "sda1");
        assert!(loc.weakness_notes().is_empty());
        // Device names changing does not matter.
        let mut renamed = d.clone();
        for x in &mut renamed {
            x.kname = x.kname.replace("sda", "sdq");
            for p in &mut x.parents {
                *p = p.replace("sda", "sdq");
            }
        }
        assert_eq!(loc.resolve(&renamed).unwrap().kname, "sdq1");
    }

    #[test]
    fn missing_device_is_not_found() {
        let d = devs();
        let loc = Locator::for_device(&d, &d[1]).unwrap();
        let without: Vec<BlockDevice> = d.iter().filter(|x| x.kname != "sda1").cloned().collect();
        assert_eq!(
            loc.resolve(&without).unwrap_err().kind(),
            ErrorKind::NotFound
        );
        assert_eq!(loc.resolve(&[]).unwrap_err().kind(), ErrorKind::NotFound);
    }

    #[test]
    fn duplicate_identifier_is_ambiguous_even_on_another_disk() {
        let d = devs();
        let loc = Locator::for_device(&d, &d[1]).unwrap();
        let mut with_clone = d.clone();
        // An attacker-supplied USB stick carrying a partition with the same
        // PARTUUID.
        with_clone[6].partuuid = d[1].partuuid.clone();
        let e = loc.resolve(&with_clone).unwrap_err();
        assert_eq!(e.kind(), ErrorKind::Ambiguous);
        assert!(
            e.to_string().contains("Disconnect every disk except"),
            "{e}"
        );
    }

    #[test]
    fn duplicate_filesystem_uuid_is_ambiguous_even_with_a_unique_partuuid() {
        let d = devs();
        // ESP (vfat) and /boot (ext4) located by PARTUUID; both locators also
        // record the filesystem UUID.
        for idx in [1, 2] {
            let loc = Locator::for_device(&d, &d[idx]).unwrap();
            assert!(loc.partuuid.is_some() && loc.fs_uuid.is_some());
            // Another partition on the same disk gets a filesystem with the
            // same UUID (for example a reformatted swap partition). A boot
            // loader searching by UUID may pick it instead of the measured
            // one, which itself is untouched.
            let mut dup = d.clone();
            dup[3].uuid = d[idx].uuid.clone();
            let e = loc.resolve(&dup).unwrap_err();
            assert_eq!(e.kind(), ErrorKind::Ambiguous);
            assert!(e.to_string().contains("also carried by /dev/sda3"));
            // Same on a different disk (an attacker's USB stick).
            let mut dup = d.clone();
            dup[6].uuid = d[idx].uuid.clone();
            assert_eq!(loc.resolve(&dup).unwrap_err().kind(), ErrorKind::Ambiguous);
        }
        // Whole-device targets that recorded a filesystem UUID too.
        let mut d = devs();
        d[0].fstype = Some("ext4".into());
        d[0].uuid = Some("whole-fs".into());
        let loc = Locator::for_device(&d, &d[0]).unwrap();
        assert_eq!(loc.resolve(&d).unwrap().kname, "sda");
        d[6].uuid = Some("whole-fs".into());
        assert_eq!(loc.resolve(&d).unwrap_err().kind(), ErrorKind::Ambiguous);
    }

    #[test]
    fn duplicate_of_the_current_uuid_is_ambiguous_after_a_reformat() {
        let d = devs();
        let loc = Locator::for_device(&d, &d[2]).unwrap();
        // /boot was reformatted (new filesystem UUID, same PARTUUID) and the
        // new state accepted: the locator still holds the old UUID, the
        // baseline the new one. A copy carrying the new UUID elsewhere is
        // what `search --fs-uuid` would find, so it must not go unnoticed.
        let mut now = d.clone();
        now[2].uuid = Some("11111111-2222-4333-8444-555555555555".into());
        assert_eq!(loc.resolve(&now).unwrap().kname, "sda2");
        now[6].uuid = now[2].uuid.clone();
        let e = loc.resolve(&now).unwrap_err();
        assert_eq!(e.kind(), ErrorKind::Ambiguous);
        assert!(e.to_string().contains("11111111-2222"), "{e}");
    }

    #[test]
    fn clone_on_another_disk_is_rejected_when_the_original_is_gone() {
        let d = devs();
        let loc = Locator::for_device(&d, &d[1]).unwrap();
        // The original partition's identifiers were changed; a clone with the
        // enrolled identifiers sits on a different disk. The clone must not
        // be accepted as the target.
        let mut moved = d.clone();
        moved[6].partuuid = d[1].partuuid.clone();
        moved[6].uuid = d[1].uuid.clone();
        moved[1].partuuid = Some("ffffffff-ffff-4fff-8fff-ffffffffffff".into());
        moved[1].uuid = Some("FFFF-FFFF".into());
        let e = loc.resolve(&moved).unwrap_err();
        assert_eq!(e.kind(), ErrorKind::Ambiguous);
        assert!(e.to_string().contains("different disk"));
    }

    /// lsblk output for one NVMe disk as a live system without udev shows
    /// it (serial number and model padded with spaces from sysfs, no WWN)
    /// and as the same system shows it with udev running. Taken from the
    /// test VM (tests/vm).
    fn nvme_seen_with_and_without_udev() -> (Vec<BlockDevice>, Vec<BlockDevice>) {
        let without = r#"{"blockdevices":[{"name":"nvme0n1","kname":"nvme0n1","path":"/dev/nvme0n1","maj:min":"259:0","type":"disk","size":1073741824,"ro":false,"rm":false,"pttype":"gpt","ptuuid":"0d6f1a7e-35b5-4c5b-9e2b-6a0c1b0e4f11","wwn":null,"serial":"BWVM0NVME0001       ","model":"QEMU NVMe Ctrl                          ","tran":"nvme","children":[{"name":"nvme0n1p1","kname":"nvme0n1p1","path":"/dev/nvme0n1p1","maj:min":"259:1","type":"part","size":67108864,"ro":false,"rm":false,"fstype":"vfat","uuid":"1E5F-2A3B","partuuid":"7b1d6a3c-2e44-4f0a-8c1b-1f7e0b2d3a01","pttype":"gpt","ptuuid":"0d6f1a7e-35b5-4c5b-9e2b-6a0c1b0e4f11","wwn":null,"serial":null,"model":null}]}]}"#;
        let wwn = "nvme.1b36-4257564d304e564d4530303031-51454d55204e564d65204374726c-00000001";
        let with = without
            .replace(r#""wwn":null"#, &format!(r#""wwn":"{wwn}""#))
            .replace("BWVM0NVME0001       ", "BWVM0NVME0001")
            .replace("QEMU NVMe Ctrl                          ", "QEMU NVMe Ctrl");
        (
            parse_lsblk_json(without).unwrap(),
            parse_lsblk_json(&with).unwrap(),
        )
    }

    #[test]
    fn disk_identity_does_not_depend_on_udev() {
        let (without, with) = nvme_seen_with_and_without_udev();
        assert_eq!(without[0].serial.as_deref(), Some("BWVM0NVME0001"));
        assert_eq!(without[0].model.as_deref(), Some("QEMU NVMe Ctrl"));
        // Enrolled without udev: found with and without udev.
        for idx in [0, 1] {
            let loc = Locator::for_device(&without, &without[idx]).unwrap();
            assert!(loc.disk.has_hardware_id());
            assert_eq!(loc.resolve(&without).unwrap().kname, without[idx].kname);
            assert_eq!(loc.resolve(&with).unwrap().kname, without[idx].kname);
        }
        // Stores written before the values were trimmed hold padded ones.
        let mut old = Locator::for_device(&without, &without[1]).unwrap();
        old.disk.serial = Some("BWVM0NVME0001       ".into());
        assert_eq!(old.resolve(&with).unwrap().kname, "nvme0n1p1");
        assert!(old.disk.describe().contains("serial=BWVM0NVME0001 model="));
        let mut old_disk = Locator::for_device(&without, &without[0]).unwrap();
        old_disk.disk.serial = Some("BWVM0NVME0001       ".into());
        assert_eq!(old_disk.resolve(&with).unwrap().kname, "nvme0n1");
    }

    #[test]
    fn a_wwn_missing_without_udev_is_still_an_error_but_explained() {
        let (without, with) = nvme_seen_with_and_without_udev();
        let disk = Locator::for_device(&with, &with[0]).unwrap();
        let part = Locator::for_device(&with, &with[1]).unwrap();
        assert!(disk.disk.wwn.is_some());
        // Enrolled with udev, verified without: the WWN cannot be
        // confirmed, so the targets stay errors, with the likely cause.
        let e = disk.resolve(&without).unwrap_err();
        assert_eq!(e.kind(), ErrorKind::NotFound);
        assert!(e.to_string().contains("reports no WWN now"), "{e}");
        assert!(e.to_string().contains("udev"), "{e}");
        let e = part.resolve(&without).unwrap_err();
        assert_eq!(e.kind(), ErrorKind::Ambiguous);
        assert!(e.to_string().contains("udev"), "{e}");
        // A disk with another serial number gets no such hint.
        let mut other = without.clone();
        other[0].serial = Some("SOMETHING-ELSE".into());
        let e = part.resolve(&other).unwrap_err();
        assert!(!e.to_string().contains("udev"), "{e}");
        assert!(e.to_string().contains("re-enroll"), "{e}");
        let e = disk.resolve(&other).unwrap_err();
        assert!(!e.to_string().contains("udev"), "{e}");
    }

    #[test]
    fn whole_disk_resolves_by_wwn_and_serial() {
        let d = devs();
        let loc = Locator::for_device(&d, &d[0]).unwrap();
        assert!(loc.whole_disk);
        assert_eq!(loc.resolve(&d).unwrap().kname, "sda");
        // Same serial but different WWN: not the same disk.
        let mut other = d.clone();
        other[0].wwn = Some("0x5000000000000000".into());
        assert_eq!(loc.resolve(&other).unwrap_err().kind(), ErrorKind::NotFound);
        // A second disk claiming both identifiers: ambiguous.
        let mut twin = d.clone();
        twin[5].wwn = d[0].wwn.clone();
        twin[5].serial = d[0].serial.clone();
        assert_eq!(loc.resolve(&twin).unwrap_err().kind(), ErrorKind::Ambiguous);
        // A partition never matches a whole-disk locator.
        let only_parts: Vec<BlockDevice> =
            d.iter().filter(|x| !x.is_top_level()).cloned().collect();
        assert_eq!(
            loc.resolve(&only_parts).unwrap_err().kind(),
            ErrorKind::NotFound
        );
    }

    #[test]
    fn disk_without_hardware_id_falls_back_to_ptuuid_and_says_so() {
        let mut d = devs();
        d[0].wwn = None;
        d[0].serial = None;
        let loc = Locator::for_device(&d, &d[0]).unwrap();
        assert_eq!(loc.resolve(&d).unwrap().kname, "sda");
        assert!(!loc.weakness_notes().is_empty());
        let mut changed = d.clone();
        changed[0].ptuuid = Some("other".into());
        assert_eq!(
            loc.resolve(&changed).unwrap_err().kind(),
            ErrorKind::NotFound
        );
    }

    #[test]
    fn device_without_any_identifier_cannot_be_enrolled() {
        let anon = BlockDevice {
            kname: "loop9".into(),
            path: "/dev/loop9".into(),
            dev_type: "loop".into(),
            ..Default::default()
        };
        assert_eq!(
            Locator::for_device(std::slice::from_ref(&anon), &anon)
                .unwrap_err()
                .kind(),
            ErrorKind::Unsupported
        );
        let mut d = devs();
        d[2].partuuid = None;
        d[2].uuid = None;
        assert!(Locator::for_device(&d, &d[2]).is_err());
    }

    #[test]
    fn partition_without_partuuid_resolves_by_fs_uuid() {
        let mut d = devs();
        d[2].partuuid = None;
        let loc = Locator::for_device(&d, &d[2]).unwrap();
        assert_eq!(loc.resolve(&d).unwrap().kname, "sda2");
    }

    #[test]
    fn locator_round_trips_through_the_codec() {
        let d = devs();
        for dev in [&d[0], &d[1], &d[6]] {
            let loc = Locator::for_device(&d, dev).unwrap();
            let mut w = Writer::new();
            loc.encode(&mut w);
            let bytes = w.into_bytes();
            let mut r = Reader::new(&bytes);
            assert_eq!(Locator::decode(&mut r).unwrap(), loc);
            r.finish().unwrap();
        }
    }

    #[test]
    fn find_by_spec_accepts_paths_names_and_uuid_prefixes() {
        let d = devs();
        assert_eq!(find_by_spec(&d, "/dev/sda2").unwrap().kname, "sda2");
        assert_eq!(find_by_spec(&d, "sda2").unwrap().kname, "sda2");
        assert_eq!(find_by_spec(&d, "UUID=1A2B-3C4D").unwrap().kname, "sda1");
        assert_eq!(
            find_by_spec(&d, "PARTUUID=AAAAAAAA-0003-4000-8000-000000000003")
                .unwrap()
                .kname,
            "sda3"
        );
        assert_eq!(
            find_by_spec(&d, "/dev/nope").unwrap_err().kind(),
            ErrorKind::NotFound
        );
        assert_eq!(
            find_by_spec(&d, "UUID=nope").unwrap_err().kind(),
            ErrorKind::NotFound
        );
        let mut dup = d.clone();
        dup[6].uuid = d[1].uuid.clone();
        assert_eq!(
            find_by_spec(&dup, "UUID=1A2B-3C4D").unwrap_err().kind(),
            ErrorKind::Ambiguous
        );
    }
}
