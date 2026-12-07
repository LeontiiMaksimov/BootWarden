//! Error type shared by the whole crate.
//!
//! Every fallible operation returns [`Error`]. The [`ErrorKind`] is what the
//! command line maps to an exit code, so it is deliberately coarse.

use std::fmt;
use std::io;

/// Coarse classification of a failure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorKind {
    /// An I/O operation failed (read, write, open, stat ...).
    Io,
    /// No store file exists at the requested path.
    StoreNotFound,
    /// The store could not be authenticated: wrong password, or the file was
    /// modified or corrupted. These cases cannot be told apart by design.
    StoreAuth,
    /// The store file is not a BootWarden store, is truncated, has an
    /// unsupported version, or its decrypted payload does not parse.
    StoreFormat,
    /// Another process holds the store lock.
    StoreBusy,
    /// A store already exists where a new one was to be created.
    StoreExists,
    /// The password could not be obtained or does not meet the floor.
    Password,
    /// Device discovery failed (lsblk, mountinfo ...).
    Device,
    /// A target's device is not present.
    NotFound,
    /// More than one device matches a target, or its identity is inconsistent.
    Ambiguous,
    /// The requested operation is not supported for this device or filesystem.
    Unsupported,
    /// Mounting or unmounting failed, or the mount could not be verified.
    Mount,
    /// The measurement could not be completed (short read, file changed ...).
    Measure,
    /// The operation was interrupted by a signal or by the user.
    Interrupted,
    /// Invalid arguments or an invalid request.
    Usage,
    /// The program must run as root for this operation.
    NotRoot,
}

/// A failure with a classification and a human-readable message.
#[derive(Debug)]
pub struct Error {
    kind: ErrorKind,
    msg: String,
}

/// Crate-wide result alias.
pub type Result<T> = std::result::Result<T, Error>;

impl Error {
    /// Build an error of the given kind.
    pub fn new(kind: ErrorKind, msg: impl Into<String>) -> Self {
        Self {
            kind,
            msg: msg.into(),
        }
    }

    /// Build an [`ErrorKind::Io`] error that names what was being done.
    pub fn io(context: impl AsRef<str>, err: io::Error) -> Self {
        Self::new(
            ErrorKind::Io,
            format!("{}: {}", context.as_ref(), io_text(&err)),
        )
    }

    /// The classification of this error.
    pub fn kind(&self) -> ErrorKind {
        self.kind
    }

    /// The message without the classification.
    pub fn message(&self) -> &str {
        &self.msg
    }

    /// Return the same error with extra leading context.
    pub fn context(mut self, context: impl AsRef<str>) -> Self {
        self.msg = format!("{}: {}", context.as_ref(), self.msg);
        self
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.msg)
    }
}

impl std::error::Error for Error {}

/// An I/O error in plain words, without the bare error number, and with the
/// usual next step where there is an obvious one.
pub fn io_text(err: &io::Error) -> String {
    use io::ErrorKind as K;
    match err.kind() {
        K::PermissionDenied => "permission denied (run BootWarden as root)".to_owned(),
        K::NotFound => "no such file or directory".to_owned(),
        K::AlreadyExists => "it already exists".to_owned(),
        K::ReadOnlyFilesystem => "the filesystem is read-only".to_owned(),
        K::StorageFull => "no space left on the device".to_owned(),
        K::OutOfMemory => "not enough memory".to_owned(),
        K::NotADirectory => "a part of the path is not a directory".to_owned(),
        K::IsADirectory => "it is a directory, not a file".to_owned(),
        K::Interrupted => "interrupted".to_owned(),
        _ => match err.raw_os_error() {
            Some(code) => {
                // "Input/output error (os error 5)" -> "input/output error (errno 5)"
                let text = err.to_string();
                let text = text.split(" (os error").next().unwrap_or(&text).to_owned();
                let mut chars = text.chars();
                let text = match chars.next() {
                    Some(c) => c.to_lowercase().chain(chars).collect(),
                    None => text,
                };
                format!("{text} (errno {code})")
            }
            None => err.to_string(),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn io_errors_are_plain_words() {
        let e = Error::io("cannot open store /x", io::Error::from_raw_os_error(13));
        assert_eq!(
            e.to_string(),
            "cannot open store /x: permission denied (run BootWarden as root)"
        );
        let t = io_text(&io::Error::from_raw_os_error(5));
        assert_eq!(t, "input/output error (errno 5)");
        assert!(!io_text(&io::Error::from_raw_os_error(2)).contains("os error"));
    }
}
