//! Obtaining the store password: hidden prompt on the terminal, a file, or
//! an inherited file descriptor. Passwords are held in zeroizing buffers.

use crate::error::{Error, ErrorKind, Result};
use nix::sys::termios::{self, LocalFlags, SetArg, SpecialCharacterIndices};
use std::fs::{File, OpenOptions};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use zeroize::Zeroizing;

/// Longest accepted password in bytes.
pub const MAX_PASSWORD_BYTES: usize = 1024;

/// Where the password comes from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PasswordSource {
    /// Hidden prompt on the controlling terminal.
    Prompt,
    /// First line of a file.
    File(PathBuf),
    /// First line read from an already open file descriptor.
    Fd(u32),
}

fn pw_err(msg: impl Into<String>) -> Error {
    Error::new(ErrorKind::Password, msg)
}

/// Turn raw bytes into a password: strip one trailing line ending, require
/// UTF-8 and a sane length.
fn finish(mut buf: Zeroizing<Vec<u8>>) -> Result<Zeroizing<String>> {
    if let Some(pos) = buf.iter().position(|b| *b == b'\n') {
        buf.truncate(pos);
    }
    if buf.last() == Some(&b'\r') {
        buf.pop();
    }
    if buf.len() > MAX_PASSWORD_BYTES {
        return Err(pw_err(format!(
            "password is longer than {MAX_PASSWORD_BYTES} bytes"
        )));
    }
    let taken = std::mem::take(&mut *buf);
    match String::from_utf8(taken) {
        Ok(s) => Ok(Zeroizing::new(s)),
        Err(e) => {
            let _wipe = Zeroizing::new(e.into_bytes());
            Err(pw_err("password is not valid UTF-8"))
        }
    }
}

fn read_limited(mut r: impl Read, what: &str) -> Result<Zeroizing<String>> {
    // Capacity is fixed up front so the buffer is never reallocated (a
    // reallocation would leave an unwiped copy behind). Reading stops at the
    // first newline or once the line is provably too long.
    const LIMIT: usize = MAX_PASSWORD_BYTES + 3;
    let mut buf = Zeroizing::new(Vec::with_capacity(LIMIT));
    let mut chunk = Zeroizing::new([0u8; 256]);
    while buf.len() < LIMIT && !buf.contains(&b'\n') {
        let n = match r.read(&mut chunk[..]) {
            Ok(0) => break,
            Ok(n) => n,
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => {
                return Err(pw_err(format!(
                    "cannot read password from {what}: {}",
                    crate::error::io_text(&e)
                )));
            }
        };
        let take = n.min(LIMIT - buf.len());
        buf.extend_from_slice(&chunk[..take]);
    }
    finish(buf)
}

/// Read a password from the first line of a file.
pub fn read_password_file(path: &Path) -> Result<Zeroizing<String>> {
    let f = File::open(path).map_err(|e| {
        pw_err(format!(
            "cannot open password file {}: {}",
            path.display(),
            crate::error::io_text(&e)
        ))
    })?;
    read_limited(f, &path.display().to_string())
}

/// Read a password from the first line available on an inherited file
/// descriptor (a pipe or a regular file).
pub fn read_password_fd(fd: u32) -> Result<Zeroizing<String>> {
    let path = format!("/proc/self/fd/{fd}");
    let f = File::open(&path).map_err(|e| {
        pw_err(format!(
            "cannot read file descriptor {fd}: {}",
            crate::error::io_text(&e)
        ))
    })?;
    read_limited(f, &format!("file descriptor {fd}"))
}

/// Restores terminal settings when dropped.
struct TermiosGuard<'a> {
    tty: &'a File,
    original: termios::Termios,
}

impl Drop for TermiosGuard<'_> {
    fn drop(&mut self) {
        let _ = termios::tcsetattr(self.tty, SetArg::TCSAFLUSH, &self.original);
    }
}

fn open_tty() -> Result<File> {
    OpenOptions::new()
        .read(true)
        .write(true)
        .open("/dev/tty")
        .map_err(|_| {
            pw_err(
                "there is no terminal to ask for the password on (is this running from a \
                 script?); use --password-file FILE or --password-fd FD",
            )
        })
}

/// Ask for a password on the controlling terminal without echo.
///
/// Ctrl-C and Ctrl-D (on an empty line) cancel with
/// [`ErrorKind::Interrupted`]. The terminal state is restored on every path.
pub fn prompt_password(prompt: &str) -> Result<Zeroizing<String>> {
    let tty = open_tty()?;
    let buf = read_raw_line(tty, prompt, false, "password entry cancelled")?;
    finish(buf)
}

/// Read one line from the terminal with the line discipline switched off,
/// so that Ctrl-C arrives as a key (and cancels) instead of as a signal that
/// the blocked read would not notice. With `echo`, typed characters are
/// shown (and erased by Backspace); without, nothing is shown.
fn read_raw_line(
    mut tty: File,
    prompt: &str,
    echo: bool,
    cancelled: &str,
) -> Result<Zeroizing<Vec<u8>>> {
    let original = termios::tcgetattr(&tty)
        .map_err(|e| pw_err(format!("cannot read terminal settings: {e}")))?;
    let mut raw = original.clone();
    raw.local_flags
        .remove(LocalFlags::ECHO | LocalFlags::ECHONL | LocalFlags::ICANON | LocalFlags::ISIG);
    raw.control_chars[SpecialCharacterIndices::VMIN as usize] = 1;
    raw.control_chars[SpecialCharacterIndices::VTIME as usize] = 0;
    let guard = TermiosGuard {
        tty: &tty
            .try_clone()
            .map_err(|e| pw_err(format!("cannot use terminal: {e}")))?,
        original,
    };
    termios::tcsetattr(guard.tty, SetArg::TCSAFLUSH, &raw)
        .map_err(|e| pw_err(format!("cannot change terminal settings: {e}")))?;

    let io = |e: std::io::Error| pw_err(format!("terminal error: {}", crate::error::io_text(&e)));
    tty.write_all(prompt.as_bytes()).map_err(io)?;
    tty.flush().map_err(io)?;

    let mut buf = Zeroizing::new(Vec::with_capacity(MAX_PASSWORD_BYTES + 8));
    let mut byte = Zeroizing::new([0u8; 1]);
    let cancel = || Error::new(ErrorKind::Interrupted, cancelled);
    let outcome = loop {
        match tty.read(&mut byte[..]) {
            Ok(0) => break Err(cancel()),
            Ok(_) => {}
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => break Err(io(e)),
        }
        match byte[0] {
            b'\n' | b'\r' => break Ok(()),
            0x03 => break Err(cancel()),
            0x04 if buf.is_empty() => break Err(cancel()),
            0x04 => break Ok(()),
            0x7f | 0x08 => {
                // Remove one UTF-8 character.
                let mut removed = false;
                while let Some(b) = buf.pop() {
                    removed = true;
                    if b & 0xC0 != 0x80 {
                        break;
                    }
                }
                if echo && removed {
                    let _ = tty.write_all(b"\x08 \x08");
                }
            }
            0x15 => {
                if echo {
                    for _ in 0..String::from_utf8_lossy(&buf).chars().count() {
                        let _ = tty.write_all(b"\x08 \x08");
                    }
                }
                buf.iter_mut().for_each(|b| *b = 0);
                buf.clear();
            }
            b if b < 0x20 => {}
            b => {
                if buf.len() >= MAX_PASSWORD_BYTES {
                    break Err(pw_err(format!(
                        "input is longer than {MAX_PASSWORD_BYTES} bytes"
                    )));
                }
                buf.push(b);
                if echo {
                    let _ = tty.write_all(&[b]);
                }
            }
        }
        let _ = tty.flush();
    };
    let _ = tty.write_all(b"\n");
    drop(guard);
    outcome?;
    Ok(buf)
}

/// Read a line of visible text from the terminal (for confirmations).
/// Ctrl-C cancels: nothing is changed.
pub fn prompt_line(prompt: &str) -> Result<String> {
    let tty = OpenOptions::new()
        .read(true)
        .write(true)
        .open("/dev/tty")
        .map_err(|_| {
            Error::new(
                ErrorKind::Usage,
                "a confirmation is needed, but there is no terminal to ask on; nothing was \
                 changed. Run the command in a terminal, or add --yes to confirm without review",
            )
        })?;
    let line = read_raw_line(tty, prompt, true, "cancelled; nothing was changed")?;
    Ok(String::from_utf8_lossy(&line).trim().to_owned())
}

/// Obtain the password for an existing store.
pub fn obtain(source: &PasswordSource, prompt: &str) -> Result<Zeroizing<String>> {
    match source {
        PasswordSource::Prompt => prompt_password(prompt),
        PasswordSource::File(p) => read_password_file(p),
        PasswordSource::Fd(fd) => read_password_fd(*fd),
    }
}

/// Obtain a new password. At the prompt it must be typed twice and meet the
/// strength floor; on mismatch or weakness the user is asked again.
pub fn obtain_new(source: &PasswordSource, what: &str) -> Result<Zeroizing<String>> {
    match source {
        PasswordSource::Prompt => loop {
            let first = prompt_password(&format!("{what}: "))?;
            if let Err(e) = crate::store::check_password_strength(&first) {
                crate::util::err!("{e}");
                continue;
            }
            let second = prompt_password(&format!("{what} (again): "))?;
            if *first != *second {
                crate::util::err!("The two entries differ. Try again.");
                continue;
            }
            return Ok(first);
        },
        other => {
            let pw = obtain(other, "")?;
            crate::store::check_password_strength(&pw)?;
            Ok(pw)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::TempDir;

    /// Run [`read_raw_line`] on a pseudo-terminal fed with `keys`.
    fn raw_line_from(keys: &[u8], echo: bool) -> (Result<Zeroizing<Vec<u8>>>, Vec<u8>) {
        let pty = nix::pty::openpty(None, None).expect("openpty");
        let master = File::from(pty.master);
        let slave = File::from(pty.slave);
        // The reader discards typeahead when it switches the terminal mode
        // (TCSAFLUSH), so the keys are typed a moment after it starts.
        let mut typist = master.try_clone().unwrap();
        let keys = keys.to_vec();
        let typing = std::thread::spawn(move || {
            std::thread::sleep(std::time::Duration::from_millis(200));
            typist.write_all(&keys).unwrap();
        });
        let result = read_raw_line(slave, "> ", echo, "cancelled");
        typing.join().unwrap();
        // Everything the reader wrote; the slave side is closed by now, so
        // reading ends with an error once the output is drained.
        let mut shown = Vec::new();
        let mut chunk = [0u8; 256];
        while let Ok(n @ 1..) = nix::unistd::read(&master, &mut chunk) {
            shown.extend_from_slice(&chunk[..n]);
        }
        (result, shown)
    }

    #[test]
    fn ctrl_c_at_a_prompt_cancels_instead_of_waiting() {
        // Before, a confirmation prompt read in canonical mode: Ctrl-C only
        // set the signal flag, the read went on, and the next line typed
        // (often a new command) was taken as the answer.
        for echo in [true, false] {
            let (r, _) = raw_line_from(b"ACC\x03", echo);
            assert_eq!(r.unwrap_err().kind(), ErrorKind::Interrupted);
        }
        let (r, shown) = raw_line_from(b"ACCX\x7fEPT\r", true);
        assert_eq!(r.unwrap().as_slice(), b"ACCEPT");
        assert!(shown.windows(3).any(|w| w == b"\x08 \x08"), "{shown:?}");
        // Without echo nothing typed is shown.
        let (r, shown) = raw_line_from(b"secret\r", false);
        assert_eq!(r.unwrap().as_slice(), b"secret");
        assert!(!shown.windows(6).any(|w| w == b"secret"));
    }

    #[test]
    fn file_password_strips_one_line_ending_only() {
        let t = TempDir::new("pw");
        let p = t.path().join("pw");
        for (content, expect) in [
            (&b"secret pass\n"[..], "secret pass"),
            (b"secret pass", "secret pass"),
            (b"secret pass\r\n", "secret pass"),
            (b"  spaces kept  \n", "  spaces kept  "),
            (b"first line\nsecond line\n", "first line"),
            (b"\n", ""),
            (b"", ""),
            ("pässwörd\n".as_bytes(), "pässwörd"),
        ] {
            std::fs::write(&p, content).unwrap();
            assert_eq!(
                read_password_file(&p).unwrap().as_str(),
                expect,
                "{content:?}"
            );
        }
    }

    #[test]
    fn file_password_rejects_invalid_utf8_overlong_and_missing() {
        let t = TempDir::new("pw-bad");
        let p = t.path().join("pw");
        std::fs::write(&p, b"\xff\xfe\n").unwrap();
        assert_eq!(
            read_password_file(&p).unwrap_err().kind(),
            ErrorKind::Password
        );
        std::fs::write(&p, vec![b'a'; MAX_PASSWORD_BYTES + 50]).unwrap();
        assert_eq!(
            read_password_file(&p).unwrap_err().kind(),
            ErrorKind::Password
        );
        let mut long_line = vec![b'a'; MAX_PASSWORD_BYTES + 50];
        long_line.push(b'\n');
        std::fs::write(&p, &long_line).unwrap();
        assert_eq!(
            read_password_file(&p).unwrap_err().kind(),
            ErrorKind::Password
        );
        // Exactly at the limit is fine, with or without a newline.
        std::fs::write(&p, vec![b'a'; MAX_PASSWORD_BYTES]).unwrap();
        assert_eq!(read_password_file(&p).unwrap().len(), MAX_PASSWORD_BYTES);
        let mut max_line = vec![b'a'; MAX_PASSWORD_BYTES];
        max_line.extend_from_slice(b"\nrest of a long file ");
        max_line.extend_from_slice(&[b'x'; 5000]);
        std::fs::write(&p, &max_line).unwrap();
        assert_eq!(read_password_file(&p).unwrap().len(), MAX_PASSWORD_BYTES);
        assert_eq!(
            read_password_file(&t.path().join("missing"))
                .unwrap_err()
                .kind(),
            ErrorKind::Password
        );
    }

    #[test]
    fn fd_password_reads_from_an_open_descriptor() {
        use std::os::fd::AsRawFd;
        let t = TempDir::new("pw-fd");
        let p = t.path().join("pw");
        std::fs::write(&p, b"from fd\n").unwrap();
        let f = File::open(&p).unwrap();
        let fd = f.as_raw_fd() as u32;
        assert_eq!(read_password_fd(fd).unwrap().as_str(), "from fd");
        assert!(read_password_fd(999_999).is_err());
    }

    #[test]
    fn new_password_from_file_must_meet_the_floor() {
        let t = TempDir::new("pw-new");
        let p = t.path().join("pw");
        std::fs::write(&p, b"short\n").unwrap();
        assert!(obtain_new(&PasswordSource::File(p.clone()), "x").is_err());
        std::fs::write(&p, b"long enough passphrase\n").unwrap();
        assert_eq!(
            obtain_new(&PasswordSource::File(p), "x").unwrap().as_str(),
            "long enough passphrase"
        );
    }
}
