//! Minimal canonical binary encoding.
//!
//! All integers are fixed-width little-endian. All variable-length fields
//! carry a `u32` length prefix. There is exactly one valid encoding for any
//! value, and the decoder rejects anything else (truncation, trailing bytes,
//! invalid UTF-8, counts that cannot fit in the remaining input).
//!
//! The same encoding is used for the store payload and as the input to
//! manifest digests, so it must never be ambiguous.

use crate::error::{Error, ErrorKind, Result};

/// Append-only encoder.
#[derive(Default)]
pub struct Writer {
    buf: Vec<u8>,
}

impl Writer {
    /// Create an empty writer.
    pub fn new() -> Self {
        Self::default()
    }

    /// Consume the writer and return the encoded bytes.
    pub fn into_bytes(self) -> Vec<u8> {
        self.buf
    }

    /// Bytes written so far.
    pub fn as_bytes(&self) -> &[u8] {
        &self.buf
    }

    pub fn u8(&mut self, v: u8) {
        self.buf.push(v);
    }

    pub fn u16(&mut self, v: u16) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    pub fn u32(&mut self, v: u32) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    pub fn u64(&mut self, v: u64) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    pub fn bool(&mut self, v: bool) {
        self.buf.push(u8::from(v));
    }

    /// Raw bytes without a length prefix (fixed-size fields only).
    pub fn fixed(&mut self, v: &[u8]) {
        self.buf.extend_from_slice(v);
    }

    /// Length-prefixed byte string.
    ///
    /// # Panics
    /// Panics if `v` is longer than `u32::MAX` bytes; no field in this crate
    /// can legitimately be that large and silently truncating a length would
    /// break the framing.
    pub fn bytes(&mut self, v: &[u8]) {
        let len = u32::try_from(v.len()).expect("field longer than u32::MAX bytes");
        self.u32(len);
        self.buf.extend_from_slice(v);
    }

    /// Length-prefixed UTF-8 string.
    pub fn str(&mut self, v: &str) {
        self.bytes(v.as_bytes());
    }

    /// Element count for a following sequence.
    pub fn count(&mut self, n: usize) {
        self.u64(n as u64);
    }

    pub fn opt_u64(&mut self, v: Option<u64>) {
        match v {
            None => self.u8(0),
            Some(x) => {
                self.u8(1);
                self.u64(x);
            }
        }
    }

    pub fn opt_str(&mut self, v: Option<&str>) {
        match v {
            None => self.u8(0),
            Some(x) => {
                self.u8(1);
                self.str(x);
            }
        }
    }
}

/// Strict decoder over a byte slice.
pub struct Reader<'a> {
    data: &'a [u8],
    pos: usize,
}

fn bad(msg: impl Into<String>) -> Error {
    Error::new(ErrorKind::StoreFormat, msg)
}

impl<'a> Reader<'a> {
    /// Start decoding `data`.
    pub fn new(data: &'a [u8]) -> Self {
        Self { data, pos: 0 }
    }

    /// Number of bytes not yet consumed.
    pub fn remaining(&self) -> usize {
        self.data.len() - self.pos
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        if n > self.remaining() {
            return Err(bad("unexpected end of data"));
        }
        let out = &self.data[self.pos..self.pos + n];
        self.pos += n;
        Ok(out)
    }

    pub fn u8(&mut self) -> Result<u8> {
        Ok(self.take(1)?[0])
    }

    pub fn u16(&mut self) -> Result<u16> {
        let b = self.take(2)?;
        Ok(u16::from_le_bytes([b[0], b[1]]))
    }

    pub fn u32(&mut self) -> Result<u32> {
        let b = self.take(4)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    pub fn u64(&mut self) -> Result<u64> {
        let b = self.take(8)?;
        let mut a = [0u8; 8];
        a.copy_from_slice(b);
        Ok(u64::from_le_bytes(a))
    }

    pub fn bool(&mut self) -> Result<bool> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            other => Err(bad(format!("invalid boolean byte {other}"))),
        }
    }

    /// Fixed-size array without a length prefix.
    pub fn fixed<const N: usize>(&mut self) -> Result<[u8; N]> {
        let b = self.take(N)?;
        let mut a = [0u8; N];
        a.copy_from_slice(b);
        Ok(a)
    }

    /// Length-prefixed byte string.
    pub fn bytes(&mut self) -> Result<&'a [u8]> {
        let len = self.u32()? as usize;
        self.take(len)
    }

    /// Length-prefixed UTF-8 string.
    pub fn string(&mut self) -> Result<String> {
        let b = self.bytes()?;
        std::str::from_utf8(b)
            .map(str::to_owned)
            .map_err(|_| bad("invalid UTF-8 in string field"))
    }

    /// Element count for a following sequence. `min_elem_size` is the smallest
    /// possible encoded size of one element; the count is rejected if that
    /// many elements could not fit in the remaining input, so a corrupt count
    /// can never trigger a huge allocation.
    pub fn count(&mut self, min_elem_size: usize) -> Result<usize> {
        let n = self.u64()?;
        let max = (self.remaining() / min_elem_size.max(1)) as u64;
        if n > max {
            return Err(bad("sequence count exceeds available data"));
        }
        Ok(n as usize)
    }

    pub fn opt_u64(&mut self) -> Result<Option<u64>> {
        match self.u8()? {
            0 => Ok(None),
            1 => Ok(Some(self.u64()?)),
            other => Err(bad(format!("invalid option tag {other}"))),
        }
    }

    pub fn opt_string(&mut self) -> Result<Option<String>> {
        match self.u8()? {
            0 => Ok(None),
            1 => Ok(Some(self.string()?)),
            other => Err(bad(format!("invalid option tag {other}"))),
        }
    }

    /// Succeeds only if every byte was consumed.
    pub fn finish(self) -> Result<()> {
        if self.remaining() != 0 {
            return Err(bad("trailing bytes after end of data"));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trip_all_types() {
        let mut w = Writer::new();
        w.u8(7);
        w.u16(0xBEEF);
        w.u32(0xDEADBEEF);
        w.u64(u64::MAX - 1);
        w.bool(true);
        w.bool(false);
        w.fixed(&[1, 2, 3]);
        w.bytes(b"\x00\xff raw");
        w.str("héllo");
        w.count(3);
        w.opt_u64(None);
        w.opt_u64(Some(9));
        w.opt_str(None);
        w.opt_str(Some("x"));
        let bytes = w.into_bytes();

        let mut r = Reader::new(&bytes);
        assert_eq!(r.u8().unwrap(), 7);
        assert_eq!(r.u16().unwrap(), 0xBEEF);
        assert_eq!(r.u32().unwrap(), 0xDEADBEEF);
        assert_eq!(r.u64().unwrap(), u64::MAX - 1);
        assert!(r.bool().unwrap());
        assert!(!r.bool().unwrap());
        assert_eq!(r.fixed::<3>().unwrap(), [1, 2, 3]);
        assert_eq!(r.bytes().unwrap(), b"\x00\xff raw");
        assert_eq!(r.string().unwrap(), "héllo");
        assert_eq!(r.count(1).unwrap(), 3);
        assert_eq!(r.opt_u64().unwrap(), None);
        assert_eq!(r.opt_u64().unwrap(), Some(9));
        assert_eq!(r.opt_string().unwrap(), None);
        assert_eq!(r.opt_string().unwrap(), Some("x".to_owned()));
        r.finish().unwrap();
    }

    #[test]
    fn truncation_is_rejected_at_every_length() {
        let mut w = Writer::new();
        w.u32(5);
        w.bytes(b"hello");
        w.u64(1);
        let bytes = w.into_bytes();
        for cut in 0..bytes.len() {
            let mut r = Reader::new(&bytes[..cut]);
            let res = (|| -> Result<()> {
                r.u32()?;
                r.bytes()?;
                r.u64()?;
                Ok(())
            })();
            assert!(res.is_err(), "truncation at {cut} accepted");
        }
    }

    #[test]
    fn trailing_bytes_rejected() {
        let mut r = Reader::new(&[1, 2]);
        r.u8().unwrap();
        assert!(r.finish().is_err());
    }

    #[test]
    fn invalid_bool_option_and_utf8_rejected() {
        assert!(Reader::new(&[2]).bool().is_err());
        assert!(Reader::new(&[2, 0, 0, 0, 0, 0, 0, 0, 0]).opt_u64().is_err());
        assert!(Reader::new(&[7]).opt_string().is_err());
        let mut w = Writer::new();
        w.bytes(&[0xff, 0xfe]);
        assert!(Reader::new(w.as_bytes()).string().is_err());
    }

    #[test]
    fn oversized_length_and_count_rejected() {
        // Length prefix claims 4 GiB.
        let mut r = Reader::new(&[0xff, 0xff, 0xff, 0xff, 1, 2, 3]);
        assert!(r.bytes().is_err());
        // Count claims more elements than bytes remain.
        let mut w = Writer::new();
        w.u64(1_000_000_000);
        w.u8(0);
        let b = w.into_bytes();
        assert!(Reader::new(&b).count(1).is_err());
        // A count of exactly what fits is fine.
        let mut w = Writer::new();
        w.u64(2);
        w.u8(0);
        w.u8(0);
        let b = w.into_bytes();
        assert_eq!(Reader::new(&b).count(1).unwrap(), 2);
    }

    #[test]
    fn length_prefix_removes_concatenation_ambiguity() {
        let enc = |a: &[u8], b: &[u8]| {
            let mut w = Writer::new();
            w.bytes(a);
            w.bytes(b);
            w.into_bytes()
        };
        assert_ne!(enc(b"ab", b"c"), enc(b"a", b"bc"));
        assert_ne!(enc(b"", b"abc"), enc(b"abc", b""));
    }
}
