//! Measurement of raw byte regions of a device.
//!
//! A region is read directly from the block device (no filesystem is
//! mounted) and hashed twice: once as a whole, so the value can be
//! cross-checked with `dd | sha256sum`, and once per segment, so a mismatch
//! can be narrowed down to "MBR boot code" or "bytes 0x4400-0x45ff of the
//! gap". The two hashes are computed on two threads.

use crate::codec::{Reader, Writer};
use crate::error::{Error, ErrorKind, Result};
use crate::layout::{RawPlan, SegLabel, Segment};
use crate::manifest::Digest;
use sha2::{Digest as _, Sha256};
use std::io::{Read, Seek, SeekFrom};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc;

/// Digest of one segment of a raw region.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SegmentDigest {
    pub label: SegLabel,
    /// Offset relative to the start of the region.
    pub offset: u64,
    pub len: u64,
    pub sha256: Digest,
}

/// Result of measuring a raw region.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawMeasurement {
    /// Size of the whole device at measurement time.
    pub device_size: u64,
    /// Absolute offset of the region on the device.
    pub offset: u64,
    /// Length of the region.
    pub length: u64,
    /// SHA-256 of the region's bytes.
    pub sha256: Digest,
    pub segments: Vec<SegmentDigest>,
}

impl RawMeasurement {
    /// The region and segmentation this measurement was taken with.
    pub fn plan(&self) -> RawPlan {
        RawPlan {
            offset: self.offset,
            length: self.length,
            segments: self
                .segments
                .iter()
                .map(|s| Segment {
                    label: s.label,
                    offset: s.offset,
                    len: s.len,
                })
                .collect(),
        }
    }

    pub(crate) fn encode(&self, w: &mut Writer) {
        w.u64(self.device_size);
        w.u64(self.offset);
        w.u64(self.length);
        w.fixed(&self.sha256);
        w.count(self.segments.len());
        for s in &self.segments {
            w.u8(s.label as u8);
            w.u64(s.offset);
            w.u64(s.len);
            w.fixed(&s.sha256);
        }
    }

    pub(crate) fn decode(r: &mut Reader<'_>) -> Result<Self> {
        let device_size = r.u64()?;
        let offset = r.u64()?;
        let length = r.u64()?;
        let sha256 = r.fixed::<32>()?;
        let n = r.count(1 + 8 + 8 + 32)?;
        let mut segments = Vec::with_capacity(n);
        for _ in 0..n {
            segments.push(SegmentDigest {
                label: SegLabel::from_u8(r.u8()?)?,
                offset: r.u64()?,
                len: r.u64()?,
                sha256: r.fixed::<32>()?,
            });
        }
        let m = Self {
            device_size,
            offset,
            length,
            sha256,
            segments,
        };
        m.plan().validate()?;
        if m.offset
            .checked_add(m.length)
            .is_none_or(|end| end > m.device_size)
        {
            return Err(Error::new(
                ErrorKind::StoreFormat,
                "raw measurement region lies outside its device",
            ));
        }
        Ok(m)
    }
}

/// Size of a device or file, by seeking to its end.
pub fn device_size<R: Seek>(dev: &mut R) -> Result<u64> {
    dev.seek(SeekFrom::End(0))
        .map_err(|e| Error::io("cannot determine device size", e))
}

/// Bytes read from the device at a time.
const CHUNK: usize = 1024 * 1024;
/// Buffers passed between the reading and the whole-region hashing thread.
const BUFFERS: usize = 3;

/// Read and hash the region described by `plan`.
///
/// Fails if the region does not lie inside the device or if fewer bytes than
/// planned can be read. `progress` receives (bytes done, total bytes).
///
/// Every byte goes through SHA-256 twice, once for its segment and once for
/// the whole region. The calling thread reads and computes the segment
/// digests; the whole-region digest is computed on a second thread from the
/// buffers already read, so the two run at the same time.
pub fn measure_raw<R: Read + Seek>(
    dev: &mut R,
    plan: &RawPlan,
    progress: &dyn Fn(u64, u64),
    cancel: &AtomicBool,
) -> Result<RawMeasurement> {
    plan.validate()
        .map_err(|e| Error::new(ErrorKind::Measure, e.to_string()))?;
    let size = device_size(dev)?;
    let end = plan.offset + plan.length; // validated not to overflow
    if end > size {
        return Err(Error::new(
            ErrorKind::Measure,
            format!(
                "region {}..{} lies beyond the end of the device ({} bytes)",
                plan.offset, end, size
            ),
        ));
    }
    dev.seek(SeekFrom::Start(plan.offset))
        .map_err(|e| Error::io(format!("seek to byte {}", plan.offset), e))?;

    // Each buffer is either being filled here, waiting in `full`, being
    // hashed by the other thread, or waiting in `free`; so neither side
    // can wait for the other forever.
    let (full_tx, full_rx) = mpsc::channel::<(Vec<u8>, usize)>();
    let (free_tx, free_rx) = mpsc::channel::<Vec<u8>>();
    let buf_len = usize::try_from(plan.length).map_or(CHUNK, |l| l.min(CHUNK));
    for _ in 0..BUFFERS {
        free_tx
            .send(vec![0u8; buf_len])
            .map_err(|_| Error::new(ErrorKind::Measure, "internal error: buffer pool"))?;
    }
    let (segments, whole) = std::thread::scope(|scope| {
        let whole = scope.spawn(move || {
            let mut h = Sha256::new();
            for (buf, n) in full_rx {
                h.update(&buf[..n]);
                // The reader stops taking buffers once it is done.
                let _ = free_tx.send(buf);
            }
            Digest::from(h.finalize())
        });
        let segments = hash_segments(dev, plan, &free_rx, &full_tx, progress, cancel);
        drop(full_tx);
        let whole = whole
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
        (segments, whole)
    });
    Ok(RawMeasurement {
        device_size: size,
        offset: plan.offset,
        length: plan.length,
        sha256: whole,
        segments: segments?,
    })
}

/// Read the region segment by segment and hash each segment. Every buffer
/// read is passed on through `full` for the whole-region digest.
fn hash_segments<R: Read>(
    dev: &mut R,
    plan: &RawPlan,
    free: &mpsc::Receiver<Vec<u8>>,
    full: &mpsc::Sender<(Vec<u8>, usize)>,
    progress: &dyn Fn(u64, u64),
    cancel: &AtomicBool,
) -> Result<Vec<SegmentDigest>> {
    let hasher_gone = || {
        Error::new(
            ErrorKind::Measure,
            "internal error: the hashing thread ended early",
        )
    };
    let end = plan.offset + plan.length;
    let mut done = 0u64;
    progress(0, plan.length);
    let mut segments = Vec::with_capacity(plan.segments.len());
    for seg in &plan.segments {
        let mut h = Sha256::new();
        let mut left = seg.len;
        while left > 0 {
            if cancel.load(Ordering::Relaxed) {
                return Err(Error::new(ErrorKind::Interrupted, "interrupted"));
            }
            let mut buf = free.recv().map_err(|_| hasher_gone())?;
            let want = left.min(buf.len() as u64) as usize;
            let n = loop {
                match dev.read(&mut buf[..want]) {
                    Ok(0) => {
                        return Err(Error::new(
                            ErrorKind::Measure,
                            format!(
                                "short read: device ended at byte {} but the region extends to \
                                 byte {}",
                                plan.offset + done,
                                end
                            ),
                        ));
                    }
                    Ok(n) => break n,
                    Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                    Err(e) => {
                        return Err(Error::new(
                            ErrorKind::Measure,
                            format!("read error at byte {}: {e}", plan.offset + done),
                        ));
                    }
                }
            };
            h.update(&buf[..n]);
            full.send((buf, n)).map_err(|_| hasher_gone())?;
            left -= n as u64;
            done += n as u64;
            progress(done, plan.length);
        }
        segments.push(SegmentDigest {
            label: seg.label,
            offset: seg.offset,
            len: seg.len,
            sha256: h.finalize().into(),
        });
    }
    Ok(segments)
}

/// A segment whose content differs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SegmentChange {
    pub label: SegLabel,
    /// Absolute byte offset on the device.
    pub abs_offset: u64,
    pub len: u64,
    pub old: Digest,
    pub new: Digest,
}

/// Differences between two raw measurements of the same target.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawDiff {
    /// (baseline, current) if the device size differs.
    pub device_size: Option<(u64, u64)>,
    /// (baseline, current) as (offset, length) if the region differs.
    pub region: Option<((u64, u64), (u64, u64))>,
    /// (baseline, current) digest of the whole region if it differs.
    pub sha256: Option<(Digest, Digest)>,
    /// Changed segments. Empty if the two measurements do not use the same
    /// segmentation (then only the whole-region digest can be compared).
    pub segments: Vec<SegmentChange>,
    /// True if both measurements use the same region and segmentation.
    pub comparable: bool,
}

impl RawDiff {
    /// Number of contiguous changed ranges with one label, as listed by
    /// [`Self::describe`].
    pub fn changed_ranges(&self) -> usize {
        self.segments
            .chunk_by(|a, b| a.label == b.label && a.abs_offset + a.len == b.abs_offset)
            .count()
    }

    /// Lines describing the difference, most significant first. The
    /// region's SHA-256 values are included only with `digests`.
    pub fn describe(&self, digests: bool) -> Vec<String> {
        let mut out = Vec::new();
        if let Some((old, new)) = self.device_size {
            out.push(format!("device size changed: {old} -> {new} bytes"));
        }
        if let Some(((oo, ol), (no, nl))) = self.region {
            out.push(format!(
                "measured region changed: offset {oo} length {ol} -> offset {no} length {nl}"
            ));
        }
        if let Some((old, new)) = self.sha256.filter(|_| digests) {
            out.push("SHA-256 of the whole region:".to_owned());
            out.push(format!("  old    {}", crate::util::hex(&old)));
            out.push(format!("  new    {}", crate::util::hex(&new)));
        }
        // Merge adjacent changed segments with the same label into ranges.
        let runs = self
            .segments
            .chunk_by(|a, b| a.label == b.label && a.abs_offset + a.len == b.abs_offset);
        for run in runs {
            let (first, last) = (&run[0], &run[run.len() - 1]);
            let end = last.abs_offset + last.len;
            out.push(format!(
                "changed   {}: bytes {:#x}..{:#x} ({} bytes)",
                first.label.describe(),
                first.abs_offset,
                end,
                end - first.abs_offset
            ));
        }
        out
    }
}

/// Compare two raw measurements. `None` exactly when they are equal.
pub fn diff_raw(old: &RawMeasurement, new: &RawMeasurement) -> Option<RawDiff> {
    if old == new {
        return None;
    }
    let comparable = old.plan() == new.plan();
    let segments = if comparable {
        old.segments
            .iter()
            .zip(&new.segments)
            .filter(|(a, b)| a.sha256 != b.sha256)
            .map(|(a, b)| SegmentChange {
                label: a.label,
                abs_offset: old.offset + a.offset,
                len: a.len,
                old: a.sha256,
                new: b.sha256,
            })
            .collect()
    } else {
        Vec::new()
    };
    Some(RawDiff {
        device_size: (old.device_size != new.device_size)
            .then_some((old.device_size, new.device_size)),
        region: ((old.offset, old.length) != (new.offset, new.length))
            .then_some(((old.offset, old.length), (new.offset, new.length))),
        sha256: (old.sha256 != new.sha256).then_some((old.sha256, new.sha256)),
        segments,
        comparable,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::layout::{self, testimg};
    use crate::manifest::sha256;
    use crate::testutil::TempDir;
    use std::fs::{self, File};
    use std::io::Cursor;

    fn np(_: u64, _: u64) {}

    fn measure_file(path: &std::path::Path, plan: &RawPlan) -> Result<RawMeasurement> {
        let mut f = File::open(path).unwrap();
        measure_raw(&mut f, plan, &np, &AtomicBool::new(false))
    }

    #[test]
    fn whole_region_digest_is_plain_sha256_of_the_bytes() {
        let t = TempDir::new("raw-kat");
        let p = t.path().join("dev");
        let data: Vec<u8> = (0..100_000u32).map(|i| (i % 251) as u8).collect();
        fs::write(&p, &data).unwrap();
        let plan = layout::plan_whole(data.len() as u64).unwrap();
        let m = measure_file(&p, &plan).unwrap();
        assert_eq!(m.sha256, sha256(&data));
        assert_eq!(m.device_size, 100_000);
        for s in &m.segments {
            let (a, b) = (s.offset as usize, (s.offset + s.len) as usize);
            assert_eq!(s.sha256, sha256(&data[a..b]));
        }
    }

    #[test]
    fn digests_are_right_across_many_buffers() {
        // More data than the buffers passed between the two hashing threads
        // hold at once, with segments that straddle buffer boundaries.
        let len = BUFFERS * CHUNK * 2 + 4097;
        let data: Vec<u8> = (0..len).map(|i| (i * 7 % 253) as u8).collect();
        let cut = [0, 1000, CHUNK + 1, 3 * CHUNK - 5, len - 3, len];
        let plan = RawPlan {
            offset: 0,
            length: len as u64,
            segments: cut
                .windows(2)
                .map(|w| Segment {
                    label: SegLabel::Data,
                    offset: w[0] as u64,
                    len: (w[1] - w[0]) as u64,
                })
                .collect(),
        };
        let m = measure_raw(&mut Cursor::new(&data), &plan, &np, &AtomicBool::new(false)).unwrap();
        assert_eq!(m.sha256, sha256(&data));
        for (s, w) in m.segments.iter().zip(cut.windows(2)) {
            assert_eq!(s.sha256, sha256(&data[w[0]..w[1]]));
        }
    }

    #[test]
    fn region_with_offset_hashes_only_that_region() {
        let data: Vec<u8> = (0..4096u32).map(|i| (i % 7) as u8).collect();
        let plan = RawPlan {
            offset: 1000,
            length: 600,
            segments: vec![
                Segment {
                    label: SegLabel::Data,
                    offset: 0,
                    len: 100,
                },
                Segment {
                    label: SegLabel::Gap,
                    offset: 100,
                    len: 500,
                },
            ],
        };
        let m = measure_raw(&mut Cursor::new(&data), &plan, &np, &AtomicBool::new(false)).unwrap();
        assert_eq!(m.sha256, sha256(&data[1000..1600]));
        assert_eq!(m.segments[0].sha256, sha256(&data[1000..1100]));
        assert_eq!(m.segments[1].sha256, sha256(&data[1100..1600]));
    }

    #[test]
    fn single_byte_change_is_localised_to_its_segment() {
        let mut img = testimg::gpt_disk(8192, &[(2048, 8000)]);
        let size = img.len() as u64;
        let plan = layout::plan_disk_head(&mut Cursor::new(&img), size, None).unwrap();
        let base =
            measure_raw(&mut Cursor::new(&img), &plan, &np, &AtomicBool::new(false)).unwrap();

        // Flip one byte of the MBR boot code.
        img[10] ^= 0xff;
        let now = measure_raw(&mut Cursor::new(&img), &plan, &np, &AtomicBool::new(false)).unwrap();
        let d = diff_raw(&base, &now).unwrap();
        assert!(d.comparable);
        assert_eq!(d.segments.len(), 1);
        assert_eq!(d.segments[0].label, SegLabel::MbrBootCode);
        assert!(d.sha256.is_some());
        assert!(d.device_size.is_none());
        img[10] ^= 0xff;

        // Flip one byte in the gap (where GRUB's core.img lives on BIOS).
        img[100 * 512 + 3] ^= 1;
        let now = measure_raw(&mut Cursor::new(&img), &plan, &np, &AtomicBool::new(false)).unwrap();
        let d = diff_raw(&base, &now).unwrap();
        assert_eq!(d.segments.len(), 1);
        assert_eq!(d.segments[0].label, SegLabel::Gap);
        assert_eq!(d.segments[0].abs_offset, 100 * 512);
        assert!(d.describe(true).iter().any(|l| l.contains("0xc800")));
        img[100 * 512 + 3] ^= 1;

        // Back to the original: equal again.
        let now = measure_raw(&mut Cursor::new(&img), &plan, &np, &AtomicBool::new(false)).unwrap();
        assert!(diff_raw(&base, &now).is_none());
    }

    #[test]
    fn every_byte_of_the_region_is_covered() {
        // Flip each byte of a small region in turn; each flip must change the
        // measurement. Bytes outside the region must not.
        let data = vec![0x5au8; 3000];
        let plan = RawPlan {
            offset: 512,
            length: 1536,
            segments: vec![
                Segment {
                    label: SegLabel::Data,
                    offset: 0,
                    len: 1000,
                },
                Segment {
                    label: SegLabel::Data,
                    offset: 1000,
                    len: 536,
                },
            ],
        };
        let base =
            measure_raw(&mut Cursor::new(&data), &plan, &np, &AtomicBool::new(false)).unwrap();
        for i in 0..data.len() {
            let mut d = data.clone();
            d[i] ^= 1;
            let m = measure_raw(&mut Cursor::new(&d), &plan, &np, &AtomicBool::new(false)).unwrap();
            let inside = (512..2048).contains(&i);
            assert_eq!(m != base, inside, "byte {i}");
        }
    }

    #[test]
    fn shrunken_device_is_an_error_not_a_measurement() {
        let t = TempDir::new("raw-short");
        let p = t.path().join("dev");
        fs::write(&p, vec![1u8; 8192]).unwrap();
        let plan = layout::plan_whole(8192).unwrap();
        measure_file(&p, &plan).unwrap();
        // Truncate: the planned region no longer fits.
        fs::write(&p, vec![1u8; 8000]).unwrap();
        let e = measure_file(&p, &plan).unwrap_err();
        assert_eq!(e.kind(), ErrorKind::Measure);
    }

    /// A reader that claims a size but returns EOF early.
    struct Liar {
        inner: Cursor<Vec<u8>>,
        claimed: u64,
    }
    impl Read for Liar {
        fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
            self.inner.read(buf)
        }
    }
    impl Seek for Liar {
        fn seek(&mut self, pos: SeekFrom) -> std::io::Result<u64> {
            match pos {
                SeekFrom::End(0) => Ok(self.claimed),
                other => self.inner.seek(other),
            }
        }
    }

    #[test]
    fn short_read_is_an_error() {
        let mut dev = Liar {
            inner: Cursor::new(vec![0u8; 1000]),
            claimed: 4096,
        };
        let plan = layout::plan_whole(4096).unwrap();
        let e = measure_raw(&mut dev, &plan, &np, &AtomicBool::new(false)).unwrap_err();
        assert_eq!(e.kind(), ErrorKind::Measure);
        assert!(e.to_string().contains("short read"));
    }

    /// A reader that fails after some bytes.
    struct Failing {
        inner: Cursor<Vec<u8>>,
        fail_after: u64,
    }
    impl Read for Failing {
        fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
            if self.inner.position() >= self.fail_after {
                return Err(std::io::Error::other("medium error"));
            }
            let max = (self.fail_after - self.inner.position()).min(buf.len() as u64) as usize;
            self.inner.read(&mut buf[..max])
        }
    }
    impl Seek for Failing {
        fn seek(&mut self, pos: SeekFrom) -> std::io::Result<u64> {
            self.inner.seek(pos)
        }
    }

    #[test]
    fn read_error_is_an_error() {
        let mut dev = Failing {
            inner: Cursor::new(vec![0u8; 4096]),
            fail_after: 2000,
        };
        let plan = layout::plan_whole(4096).unwrap();
        let e = measure_raw(&mut dev, &plan, &np, &AtomicBool::new(false)).unwrap_err();
        assert_eq!(e.kind(), ErrorKind::Measure);
        assert!(e.to_string().contains("medium error"));
    }

    #[test]
    fn grown_device_changes_the_measurement() {
        let plan = layout::plan_whole(4096).unwrap();
        let a = measure_raw(
            &mut Cursor::new(vec![0u8; 4096]),
            &plan,
            &np,
            &AtomicBool::new(false),
        )
        .unwrap();
        let b = measure_raw(
            &mut Cursor::new(vec![0u8; 8192]),
            &plan,
            &np,
            &AtomicBool::new(false),
        )
        .unwrap();
        let d = diff_raw(&a, &b).unwrap();
        assert_eq!(d.device_size, Some((4096, 8192)));
        assert!(d.sha256.is_none());
        assert!(d.segments.is_empty());
        assert!(d.describe(true)[0].contains("device size changed"));
    }

    #[test]
    fn different_segmentation_is_reported_as_not_comparable() {
        let data = vec![0u8; 4096];
        let p1 = layout::plan_whole(4096).unwrap();
        let p2 = RawPlan {
            offset: 0,
            length: 2048,
            segments: vec![Segment {
                label: SegLabel::Data,
                offset: 0,
                len: 2048,
            }],
        };
        let a = measure_raw(&mut Cursor::new(&data), &p1, &np, &AtomicBool::new(false)).unwrap();
        let b = measure_raw(&mut Cursor::new(&data), &p2, &np, &AtomicBool::new(false)).unwrap();
        let d = diff_raw(&a, &b).unwrap();
        assert!(!d.comparable);
        assert_eq!(d.region, Some(((0, 4096), (0, 2048))));
    }

    #[test]
    fn cancel_and_invalid_plan() {
        let data = vec![0u8; 4096];
        let plan = layout::plan_whole(4096).unwrap();
        let e =
            measure_raw(&mut Cursor::new(&data), &plan, &np, &AtomicBool::new(true)).unwrap_err();
        assert_eq!(e.kind(), ErrorKind::Interrupted);
        let bad = RawPlan {
            offset: 0,
            length: 10,
            segments: vec![],
        };
        assert!(measure_raw(&mut Cursor::new(&data), &bad, &np, &AtomicBool::new(false)).is_err());
    }

    #[test]
    fn encode_decode_round_trip_and_rejection() {
        let data = vec![7u8; 4096];
        let plan = layout::plan_whole(4096).unwrap();
        let m = measure_raw(&mut Cursor::new(&data), &plan, &np, &AtomicBool::new(false)).unwrap();
        let mut w = Writer::new();
        m.encode(&mut w);
        let bytes = w.into_bytes();
        let mut r = Reader::new(&bytes);
        assert_eq!(RawMeasurement::decode(&mut r).unwrap(), m);
        r.finish().unwrap();
        for cut in 0..bytes.len() {
            assert!(RawMeasurement::decode(&mut Reader::new(&bytes[..cut])).is_err());
        }
        // Region outside the device.
        let mut bad = m.clone();
        bad.device_size = 100;
        let mut w = Writer::new();
        bad.encode(&mut w);
        assert!(RawMeasurement::decode(&mut Reader::new(w.as_bytes())).is_err());
    }
}
