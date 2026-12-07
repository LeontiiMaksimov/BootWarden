//! Parsing of on-disk structures needed to decide *which bytes* to measure:
//! MBR, GPT and LUKS headers.
//!
//! Nothing here is trusted. The parsers only extract the few offsets needed
//! to build a [`RawPlan`], validate them against the device size, and refuse
//! anything inconsistent. The plan is computed when a target is enrolled or
//! re-baselined and stored with the baseline; verification re-reads exactly
//! the stored region.

use crate::error::{Error, ErrorKind, Result};
use std::io::{Read, Seek, SeekFrom};

/// Largest disk head region that will be enrolled. A first partition that
/// starts later than this is unusual enough to refuse rather than guess.
pub const MAX_HEAD_BYTES: u64 = 1 << 30;

/// Largest LUKS metadata region that will be enrolled.
pub const MAX_LUKS_BYTES: u64 = 1 << 30;

/// Upper bound on segments in one plan.
pub const MAX_SEGMENTS: usize = 8192;

/// What a segment of a raw region contains. Used to explain a mismatch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SegLabel {
    Data = 1,
    MbrBootCode = 2,
    MbrDiskSignature = 3,
    MbrPartitionTable = 4,
    MbrBootSignature = 5,
    SectorZeroRest = 6,
    GptHeader = 7,
    GptEntries = 8,
    Gap = 9,
    BackupGptEntries = 10,
    BackupGptHeader = 11,
    LuksHeader = 12,
    LuksSecondaryHeader = 13,
    LuksKeyslots = 14,
}

impl SegLabel {
    pub(crate) fn from_u8(v: u8) -> Result<Self> {
        Ok(match v {
            1 => Self::Data,
            2 => Self::MbrBootCode,
            3 => Self::MbrDiskSignature,
            4 => Self::MbrPartitionTable,
            5 => Self::MbrBootSignature,
            6 => Self::SectorZeroRest,
            7 => Self::GptHeader,
            8 => Self::GptEntries,
            9 => Self::Gap,
            10 => Self::BackupGptEntries,
            11 => Self::BackupGptHeader,
            12 => Self::LuksHeader,
            13 => Self::LuksSecondaryHeader,
            14 => Self::LuksKeyslots,
            other => {
                return Err(Error::new(
                    ErrorKind::StoreFormat,
                    format!("invalid segment label {other}"),
                ));
            }
        })
    }

    /// Human-readable description.
    pub fn describe(self) -> &'static str {
        match self {
            Self::Data => "data",
            Self::MbrBootCode => "MBR boot code",
            Self::MbrDiskSignature => "MBR disk signature",
            Self::MbrPartitionTable => "MBR partition table",
            Self::MbrBootSignature => "MBR boot signature",
            Self::SectorZeroRest => "rest of sector 0",
            Self::GptHeader => "primary GPT header",
            Self::GptEntries => "primary GPT partition entries",
            Self::Gap => "gap before first partition (embedded boot code area)",
            Self::BackupGptEntries => "backup GPT partition entries",
            Self::BackupGptHeader => "backup GPT header",
            Self::LuksHeader => "LUKS header",
            Self::LuksSecondaryHeader => "LUKS2 secondary header",
            Self::LuksKeyslots => "LUKS keyslot area",
        }
    }
}

/// A labelled byte range inside a region. `offset` is relative to the start
/// of the region.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Segment {
    pub label: SegLabel,
    pub offset: u64,
    pub len: u64,
}

/// A region of a device and how it is split into segments. Segments are
/// contiguous, non-empty and cover the region exactly.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawPlan {
    /// Absolute offset of the region on the device.
    pub offset: u64,
    /// Length of the region in bytes.
    pub length: u64,
    pub segments: Vec<Segment>,
}

impl RawPlan {
    /// Check that the segments tile the region exactly.
    pub fn validate(&self) -> Result<()> {
        let bad = |why: &str| {
            Err(Error::new(
                ErrorKind::StoreFormat,
                format!("invalid raw plan: {why}"),
            ))
        };
        if self.length == 0 {
            return bad("empty region");
        }
        if self.offset.checked_add(self.length).is_none() {
            return bad("region overflows");
        }
        if self.segments.is_empty() || self.segments.len() > MAX_SEGMENTS {
            return bad("segment count out of range");
        }
        let mut pos = 0u64;
        for s in &self.segments {
            if s.len == 0 || s.offset != pos {
                return bad("segments are not contiguous");
            }
            pos = match pos.checked_add(s.len) {
                Some(p) => p,
                None => return bad("segment overflows"),
            };
        }
        if pos != self.length {
            return bad("segments do not cover the region");
        }
        Ok(())
    }
}

fn layout_err(msg: impl Into<String>) -> Error {
    Error::new(ErrorKind::Unsupported, msg)
}

fn read_at<R: Read + Seek>(dev: &mut R, offset: u64, buf: &mut [u8]) -> Result<()> {
    dev.seek(SeekFrom::Start(offset))
        .map_err(|e| Error::io(format!("seek to byte {offset}"), e))?;
    dev.read_exact(buf)
        .map_err(|e| Error::io(format!("read {} bytes at byte {offset}", buf.len()), e))
}

/// Split `[start, start+len)` into at most `max_chunks` equal chunks of a
/// power-of-two size (at least 512 bytes), appending to `out`.
fn push_chunks(out: &mut Vec<Segment>, label: SegLabel, start: u64, len: u64, max_chunks: u64) {
    if len == 0 {
        return;
    }
    let mut chunk = 512u64;
    while len.div_ceil(chunk) > max_chunks.max(1) {
        chunk *= 2;
    }
    let mut pos = start;
    let end = start + len;
    while pos < end {
        let n = chunk.min(end - pos);
        out.push(Segment {
            label,
            offset: pos,
            len: n,
        });
        pos += n;
    }
}

/// CRC-32 (IEEE 802.3, reflected), as used by GPT.
pub fn crc32(data: &[u8]) -> u32 {
    let mut crc = 0xFFFF_FFFFu32;
    for &b in data {
        crc ^= u32::from(b);
        for _ in 0..8 {
            let mask = (!(crc & 1)).wrapping_add(1);
            crc = (crc >> 1) ^ (0xEDB8_8320 & mask);
        }
    }
    !crc
}

fn le32(b: &[u8]) -> u32 {
    u32::from_le_bytes([b[0], b[1], b[2], b[3]])
}

fn le64(b: &[u8]) -> u64 {
    let mut a = [0u8; 8];
    a.copy_from_slice(&b[..8]);
    u64::from_le_bytes(a)
}

/// One primary MBR partition entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MbrEntry {
    pub part_type: u8,
    pub start_lba: u32,
    pub sectors: u32,
}

/// Parsed sector 0.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mbr {
    pub entries: [MbrEntry; 4],
}

impl Mbr {
    /// True if any entry is the GPT protective type 0xEE.
    pub fn is_protective(&self) -> bool {
        self.entries.iter().any(|e| e.part_type == 0xEE)
    }
}

/// Parse the first 512 bytes of a disk. `None` if the 0x55AA signature is
/// missing.
pub fn parse_mbr(sector0: &[u8; 512]) -> Option<Mbr> {
    if sector0[510] != 0x55 || sector0[511] != 0xAA {
        return None;
    }
    let mut entries = [MbrEntry {
        part_type: 0,
        start_lba: 0,
        sectors: 0,
    }; 4];
    for (i, e) in entries.iter_mut().enumerate() {
        let b = &sector0[446 + i * 16..446 + (i + 1) * 16];
        *e = MbrEntry {
            part_type: b[4],
            start_lba: le32(&b[8..12]),
            sectors: le32(&b[12..16]),
        };
    }
    Some(Mbr { entries })
}

/// Does the first sector of a filesystem also read as a partition table
/// that a boot loader would accept? The `0x55AA` signature, a boot flag of
/// `0x00` or `0x80` in all four entries (GRUB's own validity test) and at
/// least one entry that is in use.
///
/// Linux ignores a partition table inside a partition, so the filesystem
/// is all that file mode sees. GRUB looks for partition tables inside
/// partitions too, and finds filesystems by UUID on whatever it finds: a
/// table planted in the unused part of a boot sector could lead it to a
/// copy of `/boot` that BootWarden never sees. Normal filesystems leave
/// these bytes zero (or, in boot sectors written by Windows, fill them with
/// text that fails the boot flag test).
pub fn has_partition_table(sector0: &[u8; 512]) -> bool {
    let Some(mbr) = parse_mbr(sector0) else {
        return false;
    };
    let flags_valid = (0..4).all(|i| matches!(sector0[446 + i * 16], 0x00 | 0x80));
    flags_valid
        && mbr
            .entries
            .iter()
            .any(|e| e.part_type != 0 && e.sectors != 0)
}

/// The fields of a primary GPT that matter for planning.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Gpt {
    pub sector_size: u64,
    pub alternate_lba: u64,
    pub entries_lba: u64,
    pub num_entries: u32,
    pub entry_size: u32,
    /// First LBA of every used partition entry.
    pub partition_starts: Vec<u64>,
}

impl Gpt {
    /// Size of the partition entry array rounded up to whole sectors.
    pub fn entries_bytes(&self) -> u64 {
        (u64::from(self.num_entries) * u64::from(self.entry_size))
            .next_multiple_of(self.sector_size)
    }
}

/// Read and validate the primary GPT. Returns `Ok(None)` if no GPT signature
/// is found at LBA 1 for any supported sector size, and an error if a GPT is
/// present but inconsistent (bad CRC, impossible offsets).
pub fn read_gpt<R: Read + Seek>(
    dev: &mut R,
    device_size: u64,
    sector_hint: Option<u64>,
) -> Result<Option<Gpt>> {
    let mut candidates: Vec<u64> = Vec::new();
    for s in sector_hint.into_iter().chain([512, 4096]) {
        if (s == 512 || s == 4096) && !candidates.contains(&s) {
            candidates.push(s);
        }
    }
    for s in candidates {
        if device_size < 3 * s {
            continue;
        }
        let mut hdr = vec![0u8; s as usize];
        read_at(dev, s, &mut hdr)?;
        if &hdr[0..8] != b"EFI PART" {
            continue;
        }
        return parse_gpt(dev, device_size, s, &hdr).map(Some);
    }
    Ok(None)
}

fn parse_gpt<R: Read + Seek>(dev: &mut R, device_size: u64, s: u64, hdr: &[u8]) -> Result<Gpt> {
    let header_size = le32(&hdr[12..16]) as usize;
    if !(92..=s as usize).contains(&header_size) {
        return Err(layout_err("GPT header has an invalid size field"));
    }
    let stored_crc = le32(&hdr[16..20]);
    let mut tmp = hdr[..header_size].to_vec();
    tmp[16..20].fill(0);
    if crc32(&tmp) != stored_crc {
        return Err(layout_err(
            "primary GPT header checksum is wrong; firmware would fall back to the backup table. \
             Repair the partition table before enrolling",
        ));
    }
    let my_lba = le64(&hdr[24..32]);
    let alternate_lba = le64(&hdr[32..40]);
    let entries_lba = le64(&hdr[72..80]);
    let num_entries = le32(&hdr[80..84]);
    let entry_size = le32(&hdr[84..88]);
    let entries_crc = le32(&hdr[88..92]);
    if my_lba != 1 {
        return Err(layout_err("primary GPT header does not describe LBA 1"));
    }
    if !(128..=4096).contains(&entry_size) || num_entries == 0 || num_entries > 4096 {
        return Err(layout_err(
            "GPT partition entry array has implausible dimensions",
        ));
    }
    let total_lbas = device_size / s;
    let array_bytes = u64::from(num_entries) * u64::from(entry_size);
    let array_sectors = array_bytes.div_ceil(s);
    if entries_lba < 2 || entries_lba.saturating_add(array_sectors) > total_lbas {
        return Err(layout_err(
            "GPT partition entry array lies outside the device",
        ));
    }
    let mut array = vec![0u8; array_bytes as usize];
    read_at(dev, entries_lba * s, &mut array)?;
    if crc32(&array) != entries_crc {
        return Err(layout_err(
            "primary GPT partition entry array checksum is wrong. \
             Repair the partition table before enrolling",
        ));
    }
    let mut partition_starts = Vec::new();
    for e in array.chunks_exact(entry_size as usize) {
        if e[0..16].iter().all(|b| *b == 0) {
            continue;
        }
        let first = le64(&e[32..40]);
        let last = le64(&e[40..48]);
        if first < entries_lba + array_sectors || last < first || last >= total_lbas {
            return Err(layout_err("GPT partition entry has impossible bounds"));
        }
        partition_starts.push(first);
    }
    Ok(Gpt {
        sector_size: s,
        alternate_lba,
        entries_lba,
        num_entries,
        entry_size,
        partition_starts,
    })
}

/// Plan for the head of a disk: byte 0 up to the start of the first
/// partition. Covers the MBR boot code and partition table, the primary GPT
/// header and entries, and the gap where BIOS bootloaders embed their second
/// stage.
pub fn plan_disk_head<R: Read + Seek>(
    dev: &mut R,
    device_size: u64,
    sector_hint: Option<u64>,
) -> Result<RawPlan> {
    if device_size < 512 {
        return Err(layout_err("device is smaller than one sector"));
    }
    let mut sector0 = [0u8; 512];
    read_at(dev, 0, &mut sector0)?;
    let mbr = parse_mbr(&sector0).ok_or_else(|| {
        layout_err(
            "no partition table found (sector 0 has no 0x55AA signature); \
             a disk head target needs a partitioned disk",
        )
    })?;

    let gpt =
        if mbr.is_protective() {
            Some(read_gpt(dev, device_size, sector_hint)?.ok_or_else(|| {
                layout_err("protective MBR present but no GPT header found at LBA 1")
            })?)
        } else {
            None
        };

    let (sector, first_start) = match &gpt {
        Some(g) => {
            let first =
                g.partition_starts.iter().min().ok_or_else(|| {
                    layout_err("GPT has no partitions; nothing bounds the disk head")
                })?;
            (g.sector_size, first.checked_mul(g.sector_size))
        }
        None => {
            let s = match sector_hint {
                Some(4096) => 4096,
                _ => 512,
            };
            let first = mbr
                .entries
                .iter()
                .filter(|e| e.part_type != 0 && e.sectors != 0)
                .map(|e| u64::from(e.start_lba))
                .min()
                .ok_or_else(|| layout_err("MBR has no partitions; nothing bounds the disk head"))?;
            (s, first.checked_mul(s))
        }
    };
    let length = first_start.ok_or_else(|| layout_err("first partition offset overflows"))?;
    if length < sector || length > device_size {
        return Err(layout_err(format!(
            "first partition starts at byte {length}, which is not a usable head region"
        )));
    }
    if length > MAX_HEAD_BYTES {
        return Err(layout_err(format!(
            "first partition starts {length} bytes into the disk; refusing a head region larger \
             than {MAX_HEAD_BYTES} bytes"
        )));
    }

    let mut segs = vec![
        Segment {
            label: SegLabel::MbrBootCode,
            offset: 0,
            len: 440,
        },
        Segment {
            label: SegLabel::MbrDiskSignature,
            offset: 440,
            len: 6,
        },
        Segment {
            label: SegLabel::MbrPartitionTable,
            offset: 446,
            len: 64,
        },
        Segment {
            label: SegLabel::MbrBootSignature,
            offset: 510,
            len: 2,
        },
    ];
    let mut pos = 512u64;
    if sector > 512 {
        let end = sector.min(length);
        segs.push(Segment {
            label: SegLabel::SectorZeroRest,
            offset: pos,
            len: end - pos,
        });
        pos = end;
    }
    if let Some(g) = &gpt {
        let entries_start = g.entries_lba * sector;
        let entries_end = entries_start + g.entries_bytes();
        // Label the GPT structures only when they sit where they normally do
        // and fit inside the head; otherwise everything is still measured,
        // just labelled as gap.
        if pos == sector && entries_start == 2 * sector && entries_end <= length {
            segs.push(Segment {
                label: SegLabel::GptHeader,
                offset: sector,
                len: sector,
            });
            push_chunks(
                &mut segs,
                SegLabel::GptEntries,
                entries_start,
                g.entries_bytes(),
                64,
            );
            pos = entries_end;
        }
    }
    push_chunks(&mut segs, SegLabel::Gap, pos, length - pos, 4096);

    let plan = RawPlan {
        offset: 0,
        length,
        segments: segs,
    };
    plan.validate()?;
    Ok(plan)
}

/// Plan for the backup GPT at the end of the disk: the backup partition
/// entry array followed by the backup header in the last sector.
pub fn plan_backup_gpt<R: Read + Seek>(
    dev: &mut R,
    device_size: u64,
    sector_hint: Option<u64>,
) -> Result<RawPlan> {
    let gpt = read_gpt(dev, device_size, sector_hint)?
        .ok_or_else(|| layout_err("disk has no GPT, so there is no backup GPT to measure"))?;
    let s = gpt.sector_size;
    if !device_size.is_multiple_of(s) {
        return Err(layout_err(
            "device size is not a multiple of the sector size",
        ));
    }
    let last_lba = device_size / s - 1;
    if gpt.alternate_lba != last_lba {
        return Err(layout_err(format!(
            "the GPT says its backup header is at sector {}, but the last sector of the disk is \
             {last_lba}. Repair the partition table (for example with `sgdisk -e`) before enrolling",
            gpt.alternate_lba
        )));
    }
    let entries = gpt.entries_bytes();
    let length = entries + s;
    if length > device_size {
        return Err(layout_err("backup GPT does not fit on the device"));
    }
    let mut segs = Vec::new();
    push_chunks(&mut segs, SegLabel::BackupGptEntries, 0, entries, 64);
    segs.push(Segment {
        label: SegLabel::BackupGptHeader,
        offset: entries,
        len: s,
    });
    let plan = RawPlan {
        offset: device_size - length,
        length,
        segments: segs,
    };
    plan.validate()?;
    Ok(plan)
}

/// Plan covering a whole device (for example a BIOS boot partition).
pub fn plan_whole(device_size: u64) -> Result<RawPlan> {
    if device_size == 0 {
        return Err(layout_err("device is empty"));
    }
    let mut segs = Vec::new();
    push_chunks(&mut segs, SegLabel::Data, 0, device_size, 2048);
    let plan = RawPlan {
        offset: 0,
        length: device_size,
        segments: segs,
    };
    plan.validate()?;
    Ok(plan)
}

const LUKS_MAGIC: &[u8; 6] = b"LUKS\xba\xbe";

/// Plan for the metadata area of a LUKS1 or LUKS2 device: everything from
/// byte 0 up to where the encrypted payload starts (headers and keyslots).
pub fn plan_luks_header<R: Read + Seek>(dev: &mut R, device_size: u64) -> Result<RawPlan> {
    if device_size < 4096 {
        return Err(layout_err("device is too small to hold a LUKS header"));
    }
    let mut hdr = [0u8; 4096];
    read_at(dev, 0, &mut hdr)?;
    if &hdr[0..6] != LUKS_MAGIC {
        return Err(layout_err(
            "no LUKS header found at the start of the device",
        ));
    }
    let version = u16::from_be_bytes([hdr[6], hdr[7]]);
    let mut segs = Vec::new();
    let length = match version {
        1 => {
            let payload_sectors =
                u64::from(u32::from_be_bytes([hdr[104], hdr[105], hdr[106], hdr[107]]));
            let length = payload_sectors * 512;
            if length < 4096 {
                return Err(layout_err(
                    "LUKS1 payload offset is too small (detached header?); cannot bound the header region",
                ));
            }
            segs.push(Segment {
                label: SegLabel::LuksHeader,
                offset: 0,
                len: 1024,
            });
            push_chunks(&mut segs, SegLabel::LuksKeyslots, 1024, length - 1024, 2048);
            length
        }
        2 => {
            let mut a = [0u8; 8];
            a.copy_from_slice(&hdr[8..16]);
            let hdr_size = u64::from_be_bytes(a);
            if !(16384..=4 * 1024 * 1024).contains(&hdr_size) || !hdr_size.is_power_of_two() {
                return Err(layout_err("LUKS2 header size field is invalid"));
            }
            if hdr_size > device_size {
                return Err(layout_err("LUKS2 header does not fit on the device"));
            }
            let mut json = vec![0u8; (hdr_size - 4096) as usize];
            read_at(dev, 4096, &mut json)?;
            let length = luks2_data_offset(&json)?;
            if length < 2 * hdr_size {
                return Err(layout_err(
                    "LUKS2 data offset lies inside the header area (detached header?); \
                     cannot bound the header region",
                ));
            }
            segs.push(Segment {
                label: SegLabel::LuksHeader,
                offset: 0,
                len: hdr_size,
            });
            segs.push(Segment {
                label: SegLabel::LuksSecondaryHeader,
                offset: hdr_size,
                len: hdr_size,
            });
            push_chunks(
                &mut segs,
                SegLabel::LuksKeyslots,
                2 * hdr_size,
                length - 2 * hdr_size,
                2048,
            );
            length
        }
        other => return Err(layout_err(format!("unsupported LUKS version {other}"))),
    };
    if length > device_size {
        return Err(layout_err(
            "LUKS payload offset lies beyond the end of the device",
        ));
    }
    if length > MAX_LUKS_BYTES {
        return Err(layout_err(format!(
            "LUKS metadata area is {length} bytes; refusing a region larger than {MAX_LUKS_BYTES} bytes"
        )));
    }
    let plan = RawPlan {
        offset: 0,
        length,
        segments: segs,
    };
    plan.validate()?;
    Ok(plan)
}

/// Smallest segment offset in a LUKS2 JSON metadata area.
fn luks2_data_offset(json_area: &[u8]) -> Result<u64> {
    let end = json_area
        .iter()
        .position(|b| *b == 0)
        .unwrap_or(json_area.len());
    let value: serde_json::Value = serde_json::from_slice(&json_area[..end])
        .map_err(|e| layout_err(format!("LUKS2 metadata is not valid JSON: {e}")))?;
    let segments = value
        .get("segments")
        .and_then(|s| s.as_object())
        .ok_or_else(|| layout_err("LUKS2 metadata has no segments"))?;
    let mut min: Option<u64> = None;
    for seg in segments.values() {
        let off = seg
            .get("offset")
            .and_then(|o| o.as_str())
            .and_then(|s| s.parse::<u64>().ok())
            .ok_or_else(|| layout_err("LUKS2 segment has no valid offset"))?;
        min = Some(min.map_or(off, |m| m.min(off)));
    }
    min.ok_or_else(|| layout_err("LUKS2 metadata has no segments"))
}

/// Builders for synthetic disk images, shared by unit and integration tests.
#[cfg(any(test, feature = "test-seams"))]
pub mod testimg {
    use super::crc32;

    /// A GPT disk image with 512-byte sectors and the given partitions as
    /// (first LBA, last LBA) pairs. Primary and backup tables carry valid
    /// checksums.
    pub fn gpt_disk(total_sectors: u64, parts: &[(u64, u64)]) -> Vec<u8> {
        let s = 512usize;
        let mut img = vec![0u8; total_sectors as usize * s];
        // Protective MBR.
        img[446 + 4] = 0xEE;
        img[446 + 8..446 + 12].copy_from_slice(&1u32.to_le_bytes());
        let prot = u32::try_from(total_sectors - 1).unwrap_or(u32::MAX);
        img[446 + 12..446 + 16].copy_from_slice(&prot.to_le_bytes());
        img[510] = 0x55;
        img[511] = 0xAA;

        let mut entries = vec![0u8; 128 * 128];
        for (i, (first, last)) in parts.iter().enumerate() {
            let e = &mut entries[i * 128..(i + 1) * 128];
            // Linux filesystem data type GUID, mixed-endian on disk.
            e[0..16].copy_from_slice(&[
                0xAF, 0x3D, 0xC6, 0x0F, 0x83, 0x84, 0x72, 0x47, 0x8E, 0x79, 0x3D, 0x69, 0xD8, 0x47,
                0x7D, 0xE4,
            ]);
            e[16..32].copy_from_slice(&[(i as u8) + 1; 16]);
            e[32..40].copy_from_slice(&first.to_le_bytes());
            e[40..48].copy_from_slice(&last.to_le_bytes());
        }
        let entries_crc = crc32(&entries);
        let last_lba = total_sectors - 1;

        let header = |my: u64, alt: u64, entries_lba: u64| {
            let mut h = vec![0u8; 512];
            h[0..8].copy_from_slice(b"EFI PART");
            h[8..12].copy_from_slice(&0x0001_0000u32.to_le_bytes());
            h[12..16].copy_from_slice(&92u32.to_le_bytes());
            h[24..32].copy_from_slice(&my.to_le_bytes());
            h[32..40].copy_from_slice(&alt.to_le_bytes());
            h[40..48].copy_from_slice(&34u64.to_le_bytes());
            h[48..56].copy_from_slice(&(last_lba - 33).to_le_bytes());
            h[56..72].copy_from_slice(&[0xD1; 16]);
            h[72..80].copy_from_slice(&entries_lba.to_le_bytes());
            h[80..84].copy_from_slice(&128u32.to_le_bytes());
            h[84..88].copy_from_slice(&128u32.to_le_bytes());
            h[88..92].copy_from_slice(&entries_crc.to_le_bytes());
            let crc = crc32(&h[..92]);
            h[16..20].copy_from_slice(&crc.to_le_bytes());
            h
        };
        img[s..2 * s].copy_from_slice(&header(1, last_lba, 2));
        img[2 * s..2 * s + entries.len()].copy_from_slice(&entries);
        let backup_entries_lba = last_lba - 32;
        let be = backup_entries_lba as usize * s;
        img[be..be + entries.len()].copy_from_slice(&entries);
        let bh = last_lba as usize * s;
        img[bh..bh + s].copy_from_slice(&header(last_lba, 1, backup_entries_lba));
        img
    }

    /// An MBR disk image with the given primary partitions as
    /// (type, start LBA, sector count).
    pub fn mbr_disk(total_sectors: u64, parts: &[(u8, u32, u32)]) -> Vec<u8> {
        let mut img = vec![0u8; total_sectors as usize * 512];
        for (i, (ty, start, count)) in parts.iter().enumerate() {
            let o = 446 + i * 16;
            img[o + 4] = *ty;
            img[o + 8..o + 12].copy_from_slice(&start.to_le_bytes());
            img[o + 12..o + 16].copy_from_slice(&count.to_le_bytes());
        }
        img[440..444].copy_from_slice(&0x1234_5678u32.to_le_bytes());
        img[510] = 0x55;
        img[511] = 0xAA;
        img
    }

    /// A device image starting with a LUKS2 header whose single segment
    /// starts at `data_offset`.
    pub fn luks2_device(total_bytes: usize, data_offset: u64) -> Vec<u8> {
        let mut img = vec![0u8; total_bytes];
        let hdr_size: u64 = 16384;
        for base in [0usize, hdr_size as usize] {
            img[base..base + 6].copy_from_slice(if base == 0 {
                b"LUKS\xba\xbe"
            } else {
                b"SKUL\xba\xbe"
            });
            img[base + 6..base + 8].copy_from_slice(&2u16.to_be_bytes());
            img[base + 8..base + 16].copy_from_slice(&hdr_size.to_be_bytes());
            let json = format!(
                "{{\"keyslots\":{{}},\"tokens\":{{}},\"segments\":{{\"0\":{{\"type\":\"crypt\",\
                 \"offset\":\"{data_offset}\",\"size\":\"dynamic\",\"iv_tweak\":\"0\",\
                 \"encryption\":\"aes-xts-plain64\",\"sector_size\":512}}}},\"digests\":{{}},\
                 \"config\":{{\"json_size\":\"12288\",\"keyslots_size\":\"16744448\"}}}}"
            );
            img[base + 4096..base + 4096 + json.len()].copy_from_slice(json.as_bytes());
        }
        img
    }

    /// A device image starting with a LUKS1 header whose payload starts at
    /// `payload_sectors` 512-byte sectors.
    pub fn luks1_device(total_bytes: usize, payload_sectors: u32) -> Vec<u8> {
        let mut img = vec![0u8; total_bytes];
        img[0..6].copy_from_slice(b"LUKS\xba\xbe");
        img[6..8].copy_from_slice(&1u16.to_be_bytes());
        img[104..108].copy_from_slice(&payload_sectors.to_be_bytes());
        img
    }
}

#[cfg(test)]
mod tests {
    use super::testimg::*;
    use super::*;
    use std::io::Cursor;

    #[test]
    fn partition_table_inside_a_boot_sector_is_recognised() {
        let mut s = [0u8; 512];
        // No signature, or a signature with empty entries: a plain
        // filesystem boot sector.
        assert!(!has_partition_table(&s));
        s[510] = 0x55;
        s[511] = 0xAA;
        assert!(!has_partition_table(&s));
        // One entry in use: a table a boot loader would follow.
        s[446 + 4] = 0x83;
        s[446 + 12..446 + 16].copy_from_slice(&4096u32.to_le_bytes());
        assert!(has_partition_table(&s));
        // A protective GPT entry counts as well.
        s[446 + 4] = 0xEE;
        assert!(has_partition_table(&s));
        // Boot code or message text in the entry area fails the flag test.
        s[446 + 16] = b'D';
        assert!(!has_partition_table(&s));
    }

    #[test]
    fn crc32_known_answers() {
        assert_eq!(crc32(b""), 0);
        assert_eq!(crc32(b"123456789"), 0xCBF4_3926);
        assert_eq!(
            crc32(b"The quick brown fox jumps over the lazy dog"),
            0x414F_A339
        );
    }

    #[test]
    fn chunks_tile_exactly_and_respect_the_cap() {
        for (len, max) in [
            (1u64, 4u64),
            (511, 4),
            (512, 4),
            (513, 4),
            (1 << 20, 2048),
            (12345, 3),
        ] {
            let mut v = Vec::new();
            push_chunks(&mut v, SegLabel::Data, 100, len, max);
            assert!(
                v.len() as u64 <= max,
                "len {len} max {max} gave {}",
                v.len()
            );
            assert_eq!(v[0].offset, 100);
            assert_eq!(v.iter().map(|s| s.len).sum::<u64>(), len);
            for w in v.windows(2) {
                assert_eq!(w[0].offset + w[0].len, w[1].offset);
            }
        }
        let mut v = Vec::new();
        push_chunks(&mut v, SegLabel::Data, 0, 0, 4);
        assert!(v.is_empty());
    }

    #[test]
    fn gpt_head_plan_covers_up_to_first_partition() {
        let img = gpt_disk(8192, &[(2048, 4095), (4096, 8000)]);
        let size = img.len() as u64;
        let plan = plan_disk_head(&mut Cursor::new(&img), size, None).unwrap();
        assert_eq!(plan.offset, 0);
        assert_eq!(plan.length, 2048 * 512);
        plan.validate().unwrap();
        let labels: Vec<SegLabel> = plan.segments.iter().map(|s| s.label).collect();
        assert_eq!(
            &labels[..5],
            &[
                SegLabel::MbrBootCode,
                SegLabel::MbrDiskSignature,
                SegLabel::MbrPartitionTable,
                SegLabel::MbrBootSignature,
                SegLabel::GptHeader
            ]
        );
        assert_eq!(
            labels
                .iter()
                .filter(|l| **l == SegLabel::GptEntries)
                .count(),
            32
        );
        assert_eq!(*labels.last().unwrap(), SegLabel::Gap);
        // First gap segment starts right after the entry array (LBA 34).
        let gap = plan
            .segments
            .iter()
            .find(|s| s.label == SegLabel::Gap)
            .unwrap();
        assert_eq!(gap.offset, 34 * 512);
    }

    #[test]
    fn gpt_first_partition_is_the_lowest_start_not_the_first_entry() {
        let img = gpt_disk(8192, &[(4096, 8000), (1024, 4095)]);
        let size = img.len() as u64;
        let plan = plan_disk_head(&mut Cursor::new(&img), size, None).unwrap();
        assert_eq!(plan.length, 1024 * 512);
    }

    #[test]
    fn mbr_head_plan() {
        let img = mbr_disk(8192, &[(0x83, 2048, 4096), (0x00, 0, 0), (0x83, 63, 100)]);
        let size = img.len() as u64;
        let plan = plan_disk_head(&mut Cursor::new(&img), size, None).unwrap();
        assert_eq!(plan.length, 63 * 512);
        assert_eq!(plan.segments[4].label, SegLabel::Gap);
        assert_eq!(plan.segments[4].offset, 512);
        plan.validate().unwrap();
    }

    #[test]
    fn head_plan_refuses_unpartitioned_or_inconsistent_disks() {
        // No signature.
        let img = vec![0u8; 1 << 20];
        assert!(plan_disk_head(&mut Cursor::new(&img), 1 << 20, None).is_err());
        // MBR without partitions.
        let img = mbr_disk(2048, &[]);
        assert!(plan_disk_head(&mut Cursor::new(&img), img.len() as u64, None).is_err());
        // GPT without partitions.
        let img = gpt_disk(4096, &[]);
        assert!(plan_disk_head(&mut Cursor::new(&img), img.len() as u64, None).is_err());
        // Protective MBR but GPT header wiped.
        let mut img = gpt_disk(4096, &[(2048, 3000)]);
        img[512..520].fill(0);
        assert!(plan_disk_head(&mut Cursor::new(&img), img.len() as u64, None).is_err());
        // GPT header with a wrong checksum.
        let mut img = gpt_disk(4096, &[(2048, 3000)]);
        img[512 + 56] ^= 1;
        let e = plan_disk_head(&mut Cursor::new(&img), img.len() as u64, None).unwrap_err();
        assert!(e.to_string().contains("checksum"));
        // Entry array with a wrong checksum.
        let mut img = gpt_disk(4096, &[(2048, 3000)]);
        img[1024 + 100] ^= 1;
        assert!(plan_disk_head(&mut Cursor::new(&img), img.len() as u64, None).is_err());
        // MBR partition starting beyond the device.
        let img = mbr_disk(2048, &[(0x83, 100_000, 10)]);
        assert!(plan_disk_head(&mut Cursor::new(&img), img.len() as u64, None).is_err());
        // Device smaller than a sector.
        assert!(plan_disk_head(&mut Cursor::new(&[0u8; 100]), 100, None).is_err());
    }

    #[test]
    fn backup_gpt_plan_is_the_last_33_sectors() {
        let img = gpt_disk(8192, &[(2048, 4095)]);
        let size = img.len() as u64;
        let plan = plan_backup_gpt(&mut Cursor::new(&img), size, None).unwrap();
        assert_eq!(plan.length, 33 * 512);
        assert_eq!(plan.offset, size - 33 * 512);
        assert_eq!(
            plan.segments.last().unwrap().label,
            SegLabel::BackupGptHeader
        );
        assert_eq!(plan.segments.last().unwrap().len, 512);
        plan.validate().unwrap();
        // The planned region really is where the backup header lives.
        let hdr_off = (plan.offset + plan.segments.last().unwrap().offset) as usize;
        assert_eq!(&img[hdr_off..hdr_off + 8], b"EFI PART");
    }

    #[test]
    fn backup_gpt_plan_refuses_mbr_disks_and_misplaced_backups() {
        let img = mbr_disk(8192, &[(0x83, 2048, 4096)]);
        assert!(plan_backup_gpt(&mut Cursor::new(&img), img.len() as u64, None).is_err());
        // Disk grew after the table was written: backup is no longer last.
        let mut img = gpt_disk(8192, &[(2048, 4095)]);
        img.extend_from_slice(&[0u8; 512 * 100]);
        let e = plan_backup_gpt(&mut Cursor::new(&img), img.len() as u64, None).unwrap_err();
        assert!(e.to_string().contains("backup header"));
    }

    #[test]
    fn whole_plan_covers_everything() {
        let plan = plan_whole(1_000_000).unwrap();
        assert_eq!((plan.offset, plan.length), (0, 1_000_000));
        plan.validate().unwrap();
        assert!(plan.segments.len() <= 2048);
        assert!(plan_whole(0).is_err());
    }

    #[test]
    fn luks2_plan_uses_the_data_offset_from_the_metadata() {
        let img = luks2_device(4 << 20, 2 << 20);
        let plan = plan_luks_header(&mut Cursor::new(&img), img.len() as u64).unwrap();
        assert_eq!(plan.length, 2 << 20);
        assert_eq!(plan.segments[0].label, SegLabel::LuksHeader);
        assert_eq!(plan.segments[0].len, 16384);
        assert_eq!(plan.segments[1].label, SegLabel::LuksSecondaryHeader);
        assert_eq!(plan.segments[2].label, SegLabel::LuksKeyslots);
        plan.validate().unwrap();
    }

    #[test]
    fn luks1_plan_uses_the_payload_offset() {
        let img = luks1_device(4 << 20, 4096);
        let plan = plan_luks_header(&mut Cursor::new(&img), img.len() as u64).unwrap();
        assert_eq!(plan.length, 4096 * 512);
        plan.validate().unwrap();
    }

    #[test]
    fn luks_plan_refuses_bad_headers() {
        // Not LUKS.
        let img = vec![0u8; 1 << 20];
        assert!(plan_luks_header(&mut Cursor::new(&img), 1 << 20).is_err());
        // Unknown version.
        let mut img = luks1_device(1 << 20, 4096);
        img[7] = 9;
        assert!(plan_luks_header(&mut Cursor::new(&img), 1 << 20).is_err());
        // Payload beyond the device.
        let img = luks1_device(1 << 20, 1 << 20);
        assert!(plan_luks_header(&mut Cursor::new(&img), 1 << 20).is_err());
        // Detached header (offset 0).
        let img = luks1_device(1 << 20, 0);
        assert!(plan_luks_header(&mut Cursor::new(&img), 1 << 20).is_err());
        let img = luks2_device(1 << 20, 0);
        assert!(plan_luks_header(&mut Cursor::new(&img), 1 << 20).is_err());
        // Broken JSON.
        let mut img = luks2_device(4 << 20, 2 << 20);
        img[4096] = b'!';
        assert!(plan_luks_header(&mut Cursor::new(&img), 4 << 20).is_err());
        // Invalid header size.
        let mut img = luks2_device(4 << 20, 2 << 20);
        img[8..16].copy_from_slice(&12345u64.to_be_bytes());
        assert!(plan_luks_header(&mut Cursor::new(&img), 4 << 20).is_err());
        // Too small.
        assert!(plan_luks_header(&mut Cursor::new(&[0u8; 100]), 100).is_err());
    }

    #[test]
    fn plan_validation_catches_gaps_overlaps_and_wrong_totals() {
        let seg = |offset, len| Segment {
            label: SegLabel::Data,
            offset,
            len,
        };
        let ok = RawPlan {
            offset: 10,
            length: 30,
            segments: vec![seg(0, 10), seg(10, 20)],
        };
        ok.validate().unwrap();
        let mut gap = ok.clone();
        gap.segments[1].offset = 11;
        assert!(gap.validate().is_err());
        let mut short = ok.clone();
        short.length = 31;
        assert!(short.validate().is_err());
        let mut empty_seg = ok.clone();
        empty_seg.segments[0].len = 0;
        assert!(empty_seg.validate().is_err());
        let none = RawPlan {
            offset: 0,
            length: 0,
            segments: vec![],
        };
        assert!(none.validate().is_err());
        let overflow = RawPlan {
            offset: u64::MAX,
            length: 2,
            segments: vec![seg(0, 2)],
        };
        assert!(overflow.validate().is_err());
    }

    #[test]
    fn label_codes_round_trip() {
        for code in 1..=14u8 {
            assert_eq!(SegLabel::from_u8(code).unwrap() as u8, code);
        }
        assert!(SegLabel::from_u8(0).is_err());
        assert!(SegLabel::from_u8(15).is_err());
    }
}
