//! Measurement of security-relevant UEFI variables.
//!
//! Reads a fixed set of variables from efivarfs and records each one as a
//! manifest entry (name, size, SHA-256 of the file content, which is the
//! 4-byte attribute word followed by the variable data). A changed boot
//! order, a new boot entry, a different Secure Boot state or a modified key
//! database shows up as an added, removed or modified entry.
//!
//! This target is noisy by nature: firmware may rewrite boot entries when a
//! USB stick is plugged in, and booting the live USB changes some state.
//! `BootCurrent` is excluded because it always reflects the live USB.

use crate::error::{Error, ErrorKind, Result};
use crate::manifest::{Entry, Manifest, sha256};
use std::fs;
use std::io::Read;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;

/// EFI global variable GUID.
pub const GUID_GLOBAL: &str = "8be4df61-93ca-11d2-aa0d-00e098032b8c";
/// EFI image security database GUID (db, dbx ...).
pub const GUID_SECURITY_DB: &str = "d719b2cb-3d3a-4596-a3bc-dad00e67656f";
/// shim lock GUID (Machine Owner Key mirrors).
pub const GUID_SHIM: &str = "605dab50-e046-4300-abb6-3dd810dd8b23";

/// Largest variable that will be read.
const MAX_VAR_BYTES: u64 = 16 * 1024 * 1024;

const GLOBAL_EXACT: [&str; 10] = [
    "BootOrder",
    "BootNext",
    "DriverOrder",
    "SysPrepOrder",
    "SecureBoot",
    "SetupMode",
    "AuditMode",
    "DeployedMode",
    "PK",
    "KEK",
];
const GLOBAL_NUMBERED: [&str; 3] = ["Boot", "Driver", "SysPrep"];
const SECURITY_DB_EXACT: [&str; 4] = ["db", "dbx", "dbt", "dbr"];
const SHIM_EXACT: [&str; 2] = ["MokListRT", "MokListXRT"];

/// Is this efivarfs file name (`Name-guid`) one of the measured variables?
pub fn is_tracked(file_name: &[u8]) -> bool {
    let Ok(name) = std::str::from_utf8(file_name) else {
        return false;
    };
    // The GUID is the last 36 characters, preceded by a dash. Names come
    // from firmware variables an attacker can set, so every split is checked.
    let Some((var, guid)) = name
        .len()
        .checked_sub(37)
        .filter(|&at| at > 0)
        .and_then(|at| name.split_at_checked(at))
    else {
        return false;
    };
    let Some(guid) = guid.strip_prefix('-') else {
        return false;
    };
    match guid.to_ascii_lowercase().as_str() {
        GUID_GLOBAL => {
            GLOBAL_EXACT.contains(&var)
                || GLOBAL_NUMBERED.iter().any(|prefix| {
                    // The specification prints the number in upper-case
                    // hex, but firmware parsers (EDK2's among them) also
                    // accept lower case, so both spellings are measured.
                    var.strip_prefix(prefix)
                        .is_some_and(|n| n.len() == 4 && n.bytes().all(|b| b.is_ascii_hexdigit()))
                })
        }
        GUID_SECURITY_DB => SECURITY_DB_EXACT.contains(&var),
        GUID_SHIM => SHIM_EXACT.contains(&var),
        _ => false,
    }
}

/// Measure the tracked variables found in `dir`.
///
/// Fails if the directory cannot be listed, if any tracked variable cannot
/// be read, or if no tracked variable exists at all (which means efivarfs is
/// not really there).
pub fn measure_efivars(dir: &Path) -> Result<Manifest> {
    let err = |what: &str, e: std::io::Error| {
        Error::new(ErrorKind::Measure, format!("{what} {}: {e}", dir.display()))
    };
    let mut entries = Vec::new();
    for ent in fs::read_dir(dir).map_err(|e| err("cannot list UEFI variables in", e))? {
        let ent = ent.map_err(|e| err("cannot list UEFI variables in", e))?;
        let name = ent.file_name();
        let name_bytes = name.as_bytes();
        if !is_tracked(name_bytes) {
            continue;
        }
        let path = ent.path();
        let meta = fs::symlink_metadata(&path).map_err(|e| {
            Error::new(
                ErrorKind::Measure,
                format!("cannot stat UEFI variable {}: {e}", path.display()),
            )
        })?;
        if !meta.is_file() {
            return Err(Error::new(
                ErrorKind::Measure,
                format!("UEFI variable {} is not a regular file", path.display()),
            ));
        }
        let mut data = Vec::new();
        fs::File::open(&path)
            .and_then(|f| f.take(MAX_VAR_BYTES + 1).read_to_end(&mut data))
            .map_err(|e| {
                Error::new(
                    ErrorKind::Measure,
                    format!("cannot read UEFI variable {}: {e}", path.display()),
                )
            })?;
        if data.len() as u64 > MAX_VAR_BYTES {
            return Err(Error::new(
                ErrorKind::Measure,
                format!("UEFI variable {} is implausibly large", path.display()),
            ));
        }
        entries.push(Entry::file(
            name_bytes.to_vec(),
            data.len() as u64,
            sha256(&data),
        ));
    }
    if entries.is_empty() {
        return Err(Error::new(
            ErrorKind::Measure,
            format!(
                "no UEFI boot or Secure Boot variables found in {}; is the system booted in UEFI \
                 mode with efivarfs mounted?",
                dir.display()
            ),
        ));
    }
    Manifest::from_entries(entries).map_err(|e| Error::new(ErrorKind::Measure, e.to_string()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::diff::{ChangeKind, diff_manifests};
    use crate::testutil::TempDir;

    fn var(name: &str, guid: &str) -> String {
        format!("{name}-{guid}")
    }

    #[test]
    fn tracked_variable_selection() {
        for name in [
            "BootOrder",
            "BootNext",
            "Boot0000",
            "Boot00AF",
            "Boot00af",
            "Driver0001",
            "SysPrep0003",
            "SecureBoot",
            "SetupMode",
            "PK",
            "KEK",
            "DriverOrder",
        ] {
            assert!(is_tracked(var(name, GUID_GLOBAL).as_bytes()), "{name}");
        }
        for name in ["db", "dbx", "dbt", "dbr"] {
            assert!(is_tracked(var(name, GUID_SECURITY_DB).as_bytes()), "{name}");
        }
        assert!(is_tracked(var("MokListRT", GUID_SHIM).as_bytes()));
        // Upper-case GUID is the same variable.
        assert!(is_tracked(
            var("BootOrder", &GUID_GLOBAL.to_ascii_uppercase()).as_bytes()
        ));

        for name in [
            "BootCurrent",
            "Boot000",
            "Boot00000",
            "Boot00GZ",
            "Boot 0af",
            "Timeout",
            "Lang",
            "OsIndications",
            "db",
            "Bootorder",
            "",
        ] {
            assert!(!is_tracked(var(name, GUID_GLOBAL).as_bytes()), "{name}");
        }
        // Right name, wrong vendor GUID.
        assert!(!is_tracked(var("BootOrder", GUID_SHIM).as_bytes()));
        assert!(!is_tracked(
            var("PK", "11111111-2222-3333-4444-555555555555").as_bytes()
        ));
        assert!(!is_tracked(var("db", GUID_GLOBAL).as_bytes()));
        // Malformed names.
        assert!(!is_tracked(b"BootOrder"));
        assert!(!is_tracked(b""));
        assert!(!is_tracked(b"\xff\xfe"));
        assert!(!is_tracked(format!("BootOrder_{GUID_GLOBAL}").as_bytes()));
        assert!(!is_tracked(format!("-{GUID_GLOBAL}").as_bytes()));
        // A multi-byte character where the dash belongs used to panic.
        assert!(!is_tracked(format!("Ké{}", &GUID_GLOBAL[1..]).as_bytes()));
        assert!(!is_tracked(format!("é{}", &GUID_GLOBAL[1..]).as_bytes()));
    }

    fn populate(dir: &Path) {
        fs::write(
            dir.join(var("BootOrder", GUID_GLOBAL)),
            b"\x07\0\0\0\x01\0\x00\0",
        )
        .unwrap();
        fs::write(dir.join(var("Boot0000", GUID_GLOBAL)), b"\x07\0\0\0entry0").unwrap();
        fs::write(dir.join(var("Boot0001", GUID_GLOBAL)), b"\x07\0\0\0entry1").unwrap();
        fs::write(dir.join(var("SecureBoot", GUID_GLOBAL)), b"\x06\0\0\0\x01").unwrap();
        fs::write(
            dir.join(var("BootCurrent", GUID_GLOBAL)),
            b"\x06\0\0\0\x01\0",
        )
        .unwrap();
        fs::write(dir.join(var("db", GUID_SECURITY_DB)), b"\x27\0\0\0certs").unwrap();
        fs::write(
            dir.join("Unrelated-11111111-2222-3333-4444-555555555555"),
            b"x",
        )
        .unwrap();
    }

    #[test]
    fn measures_only_tracked_variables_and_explains_changes() {
        let t = TempDir::new("efi");
        populate(t.path());
        let base = measure_efivars(t.path()).unwrap();
        assert_eq!(base.len(), 5);
        assert!(
            base.get(var("BootCurrent", GUID_GLOBAL).as_bytes())
                .is_none()
        );

        // Untracked variables changing does not matter.
        fs::write(
            t.path().join(var("BootCurrent", GUID_GLOBAL)),
            b"\x06\0\0\0\x02\0",
        )
        .unwrap();
        fs::write(
            t.path()
                .join("Unrelated-11111111-2222-3333-4444-555555555555"),
            b"y",
        )
        .unwrap();
        assert_eq!(measure_efivars(t.path()).unwrap(), base);

        // A new boot entry, a changed order and Secure Boot switched off.
        fs::write(
            t.path().join(var("Boot0002", GUID_GLOBAL)),
            b"\x07\0\0\0evil",
        )
        .unwrap();
        fs::write(
            t.path().join(var("BootOrder", GUID_GLOBAL)),
            b"\x07\0\0\0\x02\0\x01\0",
        )
        .unwrap();
        fs::write(
            t.path().join(var("SecureBoot", GUID_GLOBAL)),
            b"\x06\0\0\0\x00",
        )
        .unwrap();
        fs::remove_file(t.path().join(var("Boot0000", GUID_GLOBAL))).unwrap();
        let now = measure_efivars(t.path()).unwrap();
        let d = diff_manifests(&base, &now);
        let got: Vec<(String, ChangeKind)> = d
            .iter()
            .map(|c| {
                (
                    String::from_utf8_lossy(&c.path)
                        .split('-')
                        .next()
                        .unwrap()
                        .to_owned(),
                    c.kind(),
                )
            })
            .collect();
        assert_eq!(
            got,
            vec![
                ("Boot0000".to_owned(), ChangeKind::Removed),
                ("Boot0002".to_owned(), ChangeKind::Added),
                ("BootOrder".to_owned(), ChangeKind::Modified),
                ("SecureBoot".to_owned(), ChangeKind::Modified),
            ]
        );
    }

    #[test]
    fn missing_or_empty_directory_is_an_error() {
        assert_eq!(
            measure_efivars(Path::new("/nonexistent/efivars"))
                .unwrap_err()
                .kind(),
            ErrorKind::Measure
        );
        let t = TempDir::new("efi-empty");
        assert!(measure_efivars(t.path()).is_err());
        fs::write(
            t.path()
                .join("Unrelated-11111111-2222-3333-4444-555555555555"),
            b"x",
        )
        .unwrap();
        assert!(measure_efivars(t.path()).is_err());
    }

    #[test]
    fn unreadable_tracked_variable_is_an_error() {
        let t = TempDir::new("efi-unreadable");
        populate(t.path());
        // A directory where a variable file should be cannot be read.
        let p = t.path().join(var("PK", GUID_GLOBAL));
        fs::create_dir(&p).unwrap();
        assert_eq!(
            measure_efivars(t.path()).unwrap_err().kind(),
            ErrorKind::Measure
        );
    }
}
