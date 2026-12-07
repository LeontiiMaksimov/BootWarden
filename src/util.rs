//! Small helpers: hex, safe display of untrusted bytes, time and sizes.

use crate::error::{Error, ErrorKind, Result};
use std::time::{SystemTime, UNIX_EPOCH};

/// Lowercase hex encoding.
pub fn hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        s.push(DIGITS[(b >> 4) as usize] as char);
        s.push(DIGITS[(b & 0x0f) as usize] as char);
    }
    s
}

/// Render untrusted bytes (file names, link targets) for a terminal.
///
/// Printable characters are kept. Control characters, the backslash, and any
/// byte sequence that is not valid UTF-8 are written as `\xNN`. Names on the
/// disk under test are attacker-controlled, so they must never reach the
/// terminal unescaped (escape sequences could repaint a "MISMATCH" as
/// "MATCH").
pub fn escape_bytes(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len());
    let mut rest = bytes;
    while !rest.is_empty() {
        match std::str::from_utf8(rest) {
            Ok(s) => {
                push_escaped_str(&mut out, s);
                break;
            }
            Err(e) => {
                let (good, bad) = rest.split_at(e.valid_up_to());
                // `good` is valid UTF-8 by construction.
                push_escaped_str(&mut out, std::str::from_utf8(good).unwrap_or(""));
                let bad_len = e.error_len().unwrap_or(bad.len()).max(1);
                for b in &bad[..bad_len] {
                    out.push_str(&format!("\\x{b:02x}"));
                }
                rest = &bad[bad_len..];
            }
        }
    }
    out
}

fn push_escaped_str(out: &mut String, s: &str) {
    for c in s.chars() {
        if c == '\\' {
            out.push_str("\\\\");
        } else if c.is_control() || is_format_char(c) {
            let mut buf = [0u8; 4];
            for b in c.encode_utf8(&mut buf).bytes() {
                out.push_str(&format!("\\x{b:02x}"));
            }
        } else {
            out.push(c);
        }
    }
}

/// Unicode characters that can reorder, hide or break text on a terminal:
/// bidirectional controls, zero-width and invisible characters, line and
/// paragraph separators, characters that render as blank space, and the
/// invisible tag and variation selector blocks.
fn is_format_char(c: char) -> bool {
    matches!(c,
        '\u{00ad}'
        | '\u{034f}'
        | '\u{061c}'
        | '\u{115f}'..='\u{1160}'
        | '\u{17b4}'..='\u{17b5}'
        | '\u{180b}'..='\u{180f}'
        | '\u{200b}'..='\u{200f}'
        | '\u{2028}'..='\u{202e}'
        | '\u{2060}'..='\u{206f}'
        | '\u{3164}'
        | '\u{fe00}'..='\u{fe0f}'
        | '\u{feff}'
        | '\u{ffa0}'
        | '\u{fff9}'..='\u{fffb}'
        | '\u{1d173}'..='\u{1d17a}'
        | '\u{e0000}'..='\u{e007f}'
        | '\u{e0100}'..='\u{e01ef}')
}

/// Make an untrusted string (device model, label ...) safe to print.
pub fn sanitize(s: &str) -> String {
    escape_bytes(s.as_bytes())
}

/// Current time as seconds since the Unix epoch (0 if the clock is before it).
pub fn now_unix() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
}

/// Format seconds since the Unix epoch as `YYYY-MM-DD HH:MM:SS UTC`.
pub fn fmt_time(secs: u64) -> String {
    let days = (secs / 86_400) as i64;
    let rem = secs % 86_400;
    let (y, m, d) = civil_from_days(days);
    format!(
        "{y:04}-{m:02}-{d:02} {:02}:{:02}:{:02} UTC",
        rem / 3600,
        (rem % 3600) / 60,
        rem % 60
    )
}

/// Format an optional timestamp, with `never` for `None`.
pub fn fmt_time_opt(secs: Option<u64>) -> String {
    secs.map_or_else(|| "never".to_owned(), fmt_time)
}

/// Days since 1970-01-01 to (year, month, day) in the proleptic Gregorian
/// calendar. Algorithm from Howard Hinnant's `civil_from_days`.
fn civil_from_days(z: i64) -> (i64, u32, u32) {
    let z = z + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = (doy - (153 * mp + 2) / 5 + 1) as u32;
    let m = if mp < 10 { mp + 3 } else { mp - 9 } as u32;
    (if m <= 2 { y + 1 } else { y }, m, d)
}

/// "1 target", "2 targets": a count with the right form of its noun.
pub fn count(n: usize, singular: &str, plural: &str) -> String {
    format!("{n} {}", if n == 1 { singular } else { plural })
}

/// Human-readable size with binary units.
pub fn human_size(bytes: u64) -> String {
    const UNITS: [&str; 5] = ["B", "KiB", "MiB", "GiB", "TiB"];
    if bytes < 1024 {
        return format!("{bytes} B");
    }
    let mut value = bytes as f64;
    let mut unit = 0;
    while value >= 1024.0 && unit < UNITS.len() - 1 {
        value /= 1024.0;
        unit += 1;
    }
    format!("{value:.1} {}", UNITS[unit])
}

/// Fill a fixed-size array from the operating system's CSPRNG.
pub fn random_bytes<const N: usize>() -> Result<[u8; N]> {
    let mut out = [0u8; N];
    getrandom::fill(&mut out).map_err(|e| {
        Error::new(
            ErrorKind::Io,
            format!("cannot get random bytes from the operating system: {e}"),
        )
    })?;
    Ok(out)
}

/// Rate limit for progress updates: at most one every 100 ms, plus the
/// final one. Measuring calls its progress callback for every chunk read.
pub struct Throttle(std::sync::Mutex<std::time::Instant>);

impl Throttle {
    const INTERVAL: std::time::Duration = std::time::Duration::from_millis(100);

    pub fn new() -> Self {
        Self(std::sync::Mutex::new(std::time::Instant::now()))
    }

    /// True if the update for `done` of `total` bytes should be passed on.
    pub fn ready(&self, done: u64, total: u64) -> bool {
        let Ok(mut last) = self.0.lock() else {
            return false;
        };
        if done < total && last.elapsed() < Self::INTERVAL {
            return false;
        }
        *last = std::time::Instant::now();
        true
    }
}

impl Default for Throttle {
    fn default() -> Self {
        Self::new()
    }
}

/// Set when a line could not be written to standard output.
static STDOUT_FAILED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Write one line to standard output without panicking when it is closed.
///
/// `println!` panics on a broken pipe. A security tool must not turn a closed
/// pipe into a crash, and must not report success when its verdict could not
/// be shown, so failures are remembered and checked by the caller through
/// [`stdout_failed`].
pub fn out_line(args: std::fmt::Arguments<'_>) {
    use std::io::Write;
    let mut out = std::io::stdout().lock();
    if out.write_fmt(args).is_err() || out.write_all(b"\n").is_err() {
        STDOUT_FAILED.store(true, std::sync::atomic::Ordering::Relaxed);
    }
}

/// Write one line to standard error; failures are ignored.
pub fn err_line(args: std::fmt::Arguments<'_>) {
    use std::io::Write;
    let mut err = std::io::stderr().lock();
    let _ = err.write_fmt(args);
    let _ = err.write_all(b"\n");
}

/// Flush standard output and report whether any write to it failed.
pub fn stdout_failed() -> bool {
    use std::io::Write;
    if std::io::stdout().flush().is_err() {
        STDOUT_FAILED.store(true, std::sync::atomic::Ordering::Relaxed);
    }
    STDOUT_FAILED.load(std::sync::atomic::Ordering::Relaxed)
}

/// `println!` replacement that never panics; see [`out_line`].
macro_rules! out {
    () => { $crate::util::out_line(format_args!("")) };
    ($($arg:tt)*) => { $crate::util::out_line(format_args!($($arg)*)) };
}
/// `eprintln!` replacement that never panics; see [`err_line`].
macro_rules! err {
    () => { $crate::util::err_line(format_args!("")) };
    ($($arg:tt)*) => { $crate::util::err_line(format_args!($($arg)*)) };
}
pub(crate) use {err, out};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hex_encodes() {
        assert_eq!(hex(&[]), "");
        assert_eq!(hex(&[0x00, 0x0f, 0xa5, 0xff]), "000fa5ff");
    }

    #[test]
    fn escape_keeps_printable_and_escapes_the_rest() {
        assert_eq!(
            escape_bytes(b"EFI/BOOT/BOOTX64.EFI"),
            "EFI/BOOT/BOOTX64.EFI"
        );
        assert_eq!(escape_bytes("grüb.cfg".as_bytes()), "grüb.cfg");
        assert_eq!(escape_bytes(b"a\x1b[2Jb"), "a\\x1b[2Jb");
        assert_eq!(escape_bytes(b"a\nb\rc\td"), "a\\x0ab\\x0dc\\x09d");
        assert_eq!(escape_bytes(b"back\\slash"), "back\\\\slash");
        assert_eq!(escape_bytes(b"bad\xff\xfeend"), "bad\\xff\\xfeend");
        assert_eq!(escape_bytes(b"\xe2\x82"), "\\xe2\\x82");
        // Right-to-left override must not survive.
        assert_eq!(escape_bytes("a\u{202e}b".as_bytes()), "a\\xe2\\x80\\xaeb");
        // Line and paragraph separators (a name could otherwise appear to
        // start a new line, such as a fake "RESULT: MATCH"), the Arabic
        // letter mark, soft hyphen, Hangul fillers and tag characters.
        for c in [
            '\u{2028}',
            '\u{2029}',
            '\u{061c}',
            '\u{00ad}',
            '\u{3164}',
            '\u{115f}',
            '\u{e0041}',
            '\u{fe0f}',
            '\u{206a}',
        ] {
            let out = escape_bytes(format!("a{c}b").as_bytes());
            assert!(
                out.starts_with("a\\x") && out.ends_with('b'),
                "{c:?}: {out}"
            );
            assert!(!out.contains(c), "{c:?}");
        }
        // Ordinary non-ASCII text is kept.
        assert_eq!(escape_bytes("grüße-ñ-日本".as_bytes()), "grüße-ñ-日本");
        // 0x9b is the C1 CSI control when decoded as U+009B.
        assert_eq!(escape_bytes("\u{9b}".as_bytes()), "\\xc2\\x9b");
    }

    #[test]
    fn escape_is_injective_for_distinct_inputs() {
        // A literal backslash-x sequence must not collide with an escaped byte.
        assert_ne!(escape_bytes(b"\\x1b"), escape_bytes(b"\x1b"));
    }

    #[test]
    fn time_formatting() {
        assert_eq!(fmt_time(0), "1970-01-01 00:00:00 UTC");
        assert_eq!(fmt_time(951_782_400), "2000-02-29 00:00:00 UTC");
        assert_eq!(fmt_time(1_709_251_199), "2024-02-29 23:59:59 UTC");
        assert_eq!(fmt_time(1_796_601_600), "2026-12-07 00:00:00 UTC");
        assert_eq!(fmt_time(4_102_444_800), "2100-01-01 00:00:00 UTC");
        assert_eq!(fmt_time_opt(None), "never");
    }

    #[test]
    fn sizes() {
        assert_eq!(human_size(0), "0 B");
        assert_eq!(human_size(1023), "1023 B");
        assert_eq!(human_size(1024), "1.0 KiB");
        assert_eq!(human_size(1_572_864), "1.5 MiB");
        assert_eq!(human_size(u64::MAX), "16777216.0 TiB");
    }

    #[test]
    fn throttle_passes_the_final_update_and_limits_the_rest() {
        let t = Throttle::new();
        assert!(!t.ready(1, 10));
        assert!(t.ready(10, 10));
        assert!(!t.ready(2, 10));
        std::thread::sleep(Throttle::INTERVAL);
        assert!(t.ready(3, 10));
    }

    #[test]
    fn random_bytes_are_not_constant() {
        let a: [u8; 32] = random_bytes().unwrap();
        let b: [u8; 32] = random_bytes().unwrap();
        assert_ne!(a, b);
    }
}
