//! Helpers for unit tests.

use std::fs;
use std::path::{Path, PathBuf};

/// A temporary directory removed on drop.
pub struct TempDir {
    path: PathBuf,
}

impl TempDir {
    /// Create a fresh directory with a random name under the system temp dir.
    pub fn new(tag: &str) -> Self {
        let rnd: [u8; 8] = crate::util::random_bytes().expect("random bytes");
        let path = std::env::temp_dir().join(format!("bw-test-{tag}-{}", crate::util::hex(&rnd)));
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }

    /// Path of the directory.
    pub fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}
