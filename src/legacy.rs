//! Detection of files written by the old `efisigner` versions.
//!
//! Those versions kept `uuid.aes` and `hashes.db` in the current directory,
//! encrypted with unauthenticated AES-CBC, and their hashes used a different
//! construction. Nothing is imported from them: a file that cannot be
//! authenticated is not a trustworthy baseline. They are only detected so
//! the user can be told to re-enroll.

use std::path::{Path, PathBuf};

/// Names of the legacy files.
pub const LEGACY_FILES: [&str; 2] = ["uuid.aes", "hashes.db"];

/// Legacy files found in the given directories (duplicates removed).
pub fn find_legacy_files(dirs: &[&Path]) -> Vec<PathBuf> {
    let mut out: Vec<PathBuf> = Vec::new();
    for dir in dirs {
        for name in LEGACY_FILES {
            let p = dir.join(name);
            if p.is_file() {
                let canon = std::fs::canonicalize(&p).unwrap_or(p);
                if !out.contains(&canon) {
                    out.push(canon);
                }
            }
        }
    }
    out
}

/// The notice shown when legacy files exist.
pub fn legacy_notice(found: &[PathBuf]) -> Option<String> {
    if found.is_empty() {
        return None;
    }
    let list = found
        .iter()
        .map(|p| p.display().to_string())
        .collect::<Vec<_>>()
        .join(", ");
    Some(format!(
        "Found files from an old version (efisigner): {list}. They are NOT used and NOT imported: \
         the old format is unauthenticated and its hashes are not comparable. Enroll your targets \
         again with this version, then delete the old files."
    ))
}

fn legacy_dirs(store_path: &Path) -> Vec<PathBuf> {
    let mut dirs = Vec::new();
    if let Ok(cwd) = std::env::current_dir() {
        dirs.push(cwd);
    }
    if let Some(p) = store_path.parent()
        && !p.as_os_str().is_empty()
    {
        dirs.push(p.to_path_buf());
    }
    dirs
}

/// The legacy-file notice for a store at `store_path`: legacy files are
/// looked for in the current directory and next to the store.
pub fn notice_for_store(store_path: &Path) -> Option<String> {
    let dirs = legacy_dirs(store_path);
    let refs: Vec<&Path> = dirs.iter().map(PathBuf::as_path).collect();
    legacy_notice(&find_legacy_files(&refs))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::TempDir;

    #[test]
    fn finds_legacy_files_once_and_builds_a_notice() {
        let t = TempDir::new("legacy");
        assert!(find_legacy_files(&[t.path()]).is_empty());
        assert!(legacy_notice(&[]).is_none());
        std::fs::write(t.path().join("uuid.aes"), b"x").unwrap();
        std::fs::write(t.path().join("hashes.db"), b"x").unwrap();
        std::fs::create_dir(t.path().join("sub")).unwrap();
        let found = find_legacy_files(&[t.path(), t.path(), &t.path().join("sub")]);
        assert_eq!(found.len(), 2);
        let notice = legacy_notice(&found).unwrap();
        assert!(notice.contains("uuid.aes"));
        assert!(notice.contains("NOT imported"));
        // A directory with a legacy name is not a legacy file.
        let t2 = TempDir::new("legacy-dir");
        std::fs::create_dir(t2.path().join("uuid.aes")).unwrap();
        assert!(find_legacy_files(&[t2.path()]).is_empty());
    }
}
