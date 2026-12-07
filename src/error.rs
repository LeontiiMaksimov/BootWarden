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
        Self::new(ErrorKind::Io, format!("{}: {}", context.as_ref(), err))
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
