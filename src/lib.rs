//! BootWarden: detect tampering with the unencrypted boot material of a
//! machine that uses full-disk encryption.
//!
//! The library holds everything that can be tested without root: the store
//! format ([`store`]), manifests and their comparison ([`manifest`],
//! [`diff`]), raw-region measurement ([`layout`], [`raw`]), device discovery
//! parsers ([`device`]), and the verification rules ([`verify`]). The parts
//! that touch the real machine sit behind [`system::System`].
//!
//! See `docs/DESIGN.md` for formats and procedures and
//! `docs/THREAT_MODEL.md` for what is and is not covered.

#![forbid(unsafe_code)]

pub mod cli;
pub mod codec;
pub mod device;
pub mod diff;
pub mod efivars;
pub mod error;
pub mod layout;
pub mod legacy;
pub mod manifest;
pub mod measure;
pub mod model;
pub mod mount;
pub mod ops;
pub mod password;
pub mod raw;
pub mod store;
pub mod system;
#[cfg(feature = "tui")]
pub mod tui;
pub mod util;
pub mod verify;

#[cfg(test)]
pub(crate) mod testutil;

pub use error::{Error, ErrorKind, Result};
