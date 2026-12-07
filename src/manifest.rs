//! File-level manifests of a directory tree.
//!
//! A manifest lists every entry below a root directory: its path relative to
//! the root (raw bytes, `/` separated), its type, its size and a SHA-256
//! digest of its content (for symbolic links: of the link target, which is
//! also stored). Entries are sorted by path bytes. The encoding is canonical:
//! one manifest has exactly one byte representation.
//!
//! Building a manifest fails on the first thing that cannot be read. There is
//! no "skip and continue": a partial manifest is never returned.

use crate::codec::{Reader, Writer};
use crate::error::{Error, ErrorKind, Result};
use sha2::{Digest as _, Sha256};
use std::ffi::OsStr;
use std::fs::{self, File, OpenOptions};
use std::io::Read;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::{FileTypeExt, MetadataExt, OpenOptionsExt};
use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};

/// A SHA-256 digest.
pub type Digest = [u8; 32];

/// Digest value used for entries that have no content (directories, nodes).
pub const ZERO_DIGEST: Digest = [0u8; 32];

/// Upper bound on entries in one manifest. A boot partition has a few
/// thousand at most; the bound stops a hostile filesystem from exhausting
/// memory.
pub const MAX_ENTRIES: usize = 1_000_000;

/// Upper bound on the total length of all relative paths in one manifest.
/// Without it, a hostile filesystem with a million entries below a
/// directory chain close to `PATH_MAX` would make the walk hold gigabytes of
/// path names and could get the process killed for lack of memory.
pub const MAX_PATH_BYTES: usize = 128 * 1024 * 1024;

/// Domain separator for manifest digests.
const MANIFEST_DOMAIN: &[u8] = b"BootWarden manifest v1\n";

/// SHA-256 of a byte slice.
pub fn sha256(data: &[u8]) -> Digest {
    Sha256::digest(data).into()
}

/// Type of a manifest entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EntryKind {
    Dir = 1,
    File = 2,
    Symlink = 3,
    BlockDevice = 4,
    CharDevice = 5,
    Fifo = 6,
    Socket = 7,
}

impl EntryKind {
    fn from_u8(v: u8) -> Result<Self> {
        Ok(match v {
            1 => Self::Dir,
            2 => Self::File,
            3 => Self::Symlink,
            4 => Self::BlockDevice,
            5 => Self::CharDevice,
            6 => Self::Fifo,
            7 => Self::Socket,
            other => {
                return Err(Error::new(
                    ErrorKind::StoreFormat,
                    format!("invalid manifest entry type {other}"),
                ));
            }
        })
    }

    /// Short human-readable name.
    pub fn name(self) -> &'static str {
        match self {
            Self::Dir => "directory",
            Self::File => "file",
            Self::Symlink => "symlink",
            Self::BlockDevice => "block device node",
            Self::CharDevice => "character device node",
            Self::Fifo => "fifo",
            Self::Socket => "socket",
        }
    }
}

/// One entry of a manifest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    /// Path relative to the root, raw bytes, components separated by `/`.
    pub path: Vec<u8>,
    pub kind: EntryKind,
    /// Content length for files, target length for symlinks, 0 otherwise.
    pub size: u64,
    /// SHA-256 of the content (files) or of the target (symlinks); all zero
    /// for everything else.
    pub digest: Digest,
    /// Link target for symlinks, empty otherwise.
    pub link_target: Vec<u8>,
}

impl Entry {
    /// A directory entry.
    pub fn dir(path: impl Into<Vec<u8>>) -> Self {
        Self::bare(path, EntryKind::Dir)
    }

    /// A regular file entry with the given content digest.
    pub fn file(path: impl Into<Vec<u8>>, size: u64, digest: Digest) -> Self {
        Self {
            path: path.into(),
            kind: EntryKind::File,
            size,
            digest,
            link_target: Vec::new(),
        }
    }

    /// A symbolic link entry.
    pub fn symlink(path: impl Into<Vec<u8>>, target: impl Into<Vec<u8>>) -> Self {
        let target = target.into();
        Self {
            path: path.into(),
            kind: EntryKind::Symlink,
            size: target.len() as u64,
            digest: sha256(&target),
            link_target: target,
        }
    }

    /// An entry without content (directory, device node, fifo, socket).
    pub fn bare(path: impl Into<Vec<u8>>, kind: EntryKind) -> Self {
        Self {
            path: path.into(),
            kind,
            size: 0,
            digest: ZERO_DIGEST,
            link_target: Vec::new(),
        }
    }

    /// Check the invariants that make the encoding canonical.
    fn validate(&self) -> Result<()> {
        let bad = |why: &str| {
            Err(Error::new(
                ErrorKind::StoreFormat,
                format!(
                    "invalid manifest entry '{}': {why}",
                    crate::util::escape_bytes(&self.path)
                ),
            ))
        };
        if self.path.is_empty() {
            return bad("empty path");
        }
        if u32::try_from(self.path.len()).is_err() || u32::try_from(self.link_target.len()).is_err()
        {
            return bad("path too long");
        }
        for comp in self.path.split(|b| *b == b'/') {
            if comp.is_empty() || comp == b"." || comp == b".." || comp.contains(&0) {
                return bad("path is not a normalised relative path");
            }
        }
        match self.kind {
            EntryKind::File => {
                if !self.link_target.is_empty() {
                    return bad("file with a link target");
                }
            }
            EntryKind::Symlink => {
                if self.size != self.link_target.len() as u64
                    || self.digest != sha256(&self.link_target)
                {
                    return bad("symlink size or digest does not match its target");
                }
            }
            _ => {
                if self.size != 0 || self.digest != ZERO_DIGEST || !self.link_target.is_empty() {
                    return bad("entry without content carries content fields");
                }
            }
        }
        Ok(())
    }

    fn encode(&self, w: &mut Writer) {
        w.bytes(&self.path);
        w.u8(self.kind as u8);
        w.u64(self.size);
        w.fixed(&self.digest);
        w.bytes(&self.link_target);
    }

    /// Smallest possible encoded entry: two length prefixes, one path byte,
    /// type, size and digest.
    const MIN_ENCODED: usize = 4 + 1 + 1 + 8 + 32 + 4;

    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        let path = r.bytes()?.to_vec();
        let kind = EntryKind::from_u8(r.u8()?)?;
        let size = r.u64()?;
        let digest = r.fixed::<32>()?;
        let link_target = r.bytes()?.to_vec();
        let e = Self {
            path,
            kind,
            size,
            digest,
            link_target,
        };
        e.validate()?;
        Ok(e)
    }
}

/// A sorted, validated list of entries.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Manifest {
    entries: Vec<Entry>,
}

impl Manifest {
    /// Build a manifest from entries in any order. Fails on invalid entries
    /// and on duplicate paths.
    pub fn from_entries(mut entries: Vec<Entry>) -> Result<Self> {
        for e in &entries {
            e.validate()?;
        }
        entries.sort_by(|a, b| a.path.cmp(&b.path));
        for pair in entries.windows(2) {
            if pair[0].path == pair[1].path {
                return Err(Error::new(
                    ErrorKind::StoreFormat,
                    format!(
                        "duplicate manifest path '{}'",
                        crate::util::escape_bytes(&pair[0].path)
                    ),
                ));
            }
        }
        Ok(Self { entries })
    }

    /// Entries in path order.
    pub fn entries(&self) -> &[Entry] {
        &self.entries
    }

    /// Number of entries.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// True if there are no entries.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Sum of the sizes of all regular files.
    pub fn total_file_bytes(&self) -> u64 {
        self.entries
            .iter()
            .filter(|e| e.kind == EntryKind::File)
            .fold(0u64, |acc, e| acc.saturating_add(e.size))
    }

    /// Look up one entry by exact path.
    pub fn get(&self, path: &[u8]) -> Option<&Entry> {
        self.entries
            .binary_search_by(|e| e.path.as_slice().cmp(path))
            .ok()
            .map(|i| &self.entries[i])
    }

    /// Canonical encoding: entry count, then each entry.
    pub fn encode(&self, w: &mut Writer) {
        w.count(self.entries.len());
        for e in &self.entries {
            e.encode(w);
        }
    }

    /// Strict decoding: entries must be valid and strictly ascending by path.
    pub fn decode(r: &mut Reader<'_>) -> Result<Self> {
        let n = r.count(Entry::MIN_ENCODED)?;
        let mut entries: Vec<Entry> = Vec::with_capacity(n);
        for _ in 0..n {
            let e = Entry::decode(r)?;
            if let Some(prev) = entries.last()
                && prev.path >= e.path
            {
                return Err(Error::new(
                    ErrorKind::StoreFormat,
                    "manifest entries are not strictly sorted",
                ));
            }
            entries.push(e);
        }
        Ok(Self { entries })
    }

    /// SHA-256 over a domain separator and the canonical encoding.
    pub fn digest(&self) -> Digest {
        let mut w = Writer::new();
        self.encode(&mut w);
        let mut h = Sha256::new();
        h.update(MANIFEST_DOMAIN);
        h.update(w.as_bytes());
        h.finalize().into()
    }
}

/// Options for [`walk_tree`].
#[derive(Clone, Copy, Debug)]
pub struct WalkOptions {
    /// Fail if any entry lives on a different device number than the root
    /// (another filesystem mounted inside the tree).
    pub same_device: bool,
    /// Fail once the relative paths of all entries add up to more than this
    /// many bytes.
    pub max_path_bytes: usize,
}

impl Default for WalkOptions {
    fn default() -> Self {
        Self {
            same_device: true,
            max_path_bytes: MAX_PATH_BYTES,
        }
    }
}

/// An entry found by the listing pass, to be hashed by the second pass.
/// Only the relative path is kept; the absolute one is rebuilt when needed.
struct Pending {
    rel: Vec<u8>,
    kind: EntryKind,
    size: u64,
    dev: u64,
    ino: u64,
}

fn measure_err(path: &Path, what: &str, e: std::io::Error) -> Error {
    Error::new(
        ErrorKind::Measure,
        format!(
            "{what} '{}': {e}",
            crate::util::escape_bytes(path.as_os_str().as_bytes())
        ),
    )
}

fn interrupted() -> Error {
    Error::new(ErrorKind::Interrupted, "interrupted")
}

/// Build the manifest of everything below `root`.
///
/// Symbolic links are recorded, never followed. `progress` is called with
/// (bytes hashed so far, total bytes to hash). `cancel` aborts the walk with
/// [`ErrorKind::Interrupted`].
///
/// Any failure to list a directory, stat an entry or read a file aborts the
/// walk with an error.
pub fn walk_tree(
    root: &Path,
    opts: WalkOptions,
    progress: &dyn Fn(u64, u64),
    cancel: &AtomicBool,
) -> Result<Manifest> {
    let root_meta = fs::symlink_metadata(root).map_err(|e| measure_err(root, "cannot stat", e))?;
    if !root_meta.is_dir() {
        return Err(Error::new(
            ErrorKind::Measure,
            format!("'{}' is not a directory", root.display()),
        ));
    }
    let root_dev = root_meta.dev();

    // Pass 1: enumerate every entry.
    let mut pending: Vec<Pending> = Vec::new();
    let mut path_bytes: usize = 0;
    // Directories still to be listed, by relative path.
    let mut stack: Vec<Vec<u8>> = vec![Vec::new()];
    while let Some(rel) = stack.pop() {
        let dir = root.join(OsStr::from_bytes(&rel));
        if cancel.load(Ordering::Relaxed) {
            return Err(interrupted());
        }
        let rd = fs::read_dir(&dir).map_err(|e| measure_err(&dir, "cannot list directory", e))?;
        for ent in rd {
            let ent = ent.map_err(|e| measure_err(&dir, "cannot read directory entry in", e))?;
            let name = ent.file_name();
            let abs = dir.join(&name);
            let mut child_rel = rel.clone();
            if !child_rel.is_empty() {
                child_rel.push(b'/');
            }
            child_rel.extend_from_slice(name.as_bytes());

            let meta =
                fs::symlink_metadata(&abs).map_err(|e| measure_err(&abs, "cannot stat", e))?;
            if opts.same_device && meta.dev() != root_dev {
                return Err(Error::new(
                    ErrorKind::Measure,
                    format!(
                        "'{}' is on a different filesystem than the tree root; refusing to cross",
                        crate::util::escape_bytes(&child_rel)
                    ),
                ));
            }
            let ft = meta.file_type();
            let kind = if ft.is_dir() {
                EntryKind::Dir
            } else if ft.is_file() {
                EntryKind::File
            } else if ft.is_symlink() {
                EntryKind::Symlink
            } else if ft.is_block_device() {
                EntryKind::BlockDevice
            } else if ft.is_char_device() {
                EntryKind::CharDevice
            } else if ft.is_fifo() {
                EntryKind::Fifo
            } else if ft.is_socket() {
                EntryKind::Socket
            } else {
                return Err(Error::new(
                    ErrorKind::Measure,
                    format!(
                        "'{}' has an unknown file type",
                        crate::util::escape_bytes(&child_rel)
                    ),
                ));
            };
            path_bytes = path_bytes.saturating_add(child_rel.len());
            if path_bytes > opts.max_path_bytes {
                return Err(Error::new(
                    ErrorKind::Measure,
                    format!(
                        "the path names add up to more than {} bytes; refusing to continue. \
                         Boot partitions hold far less: treat this as tampering until you know \
                         why, and do not enroll this filesystem again to get past it",
                        opts.max_path_bytes
                    ),
                ));
            }
            if kind == EntryKind::Dir {
                stack.push(child_rel.clone());
            }
            pending.push(Pending {
                rel: child_rel,
                kind,
                size: if kind == EntryKind::File {
                    meta.len()
                } else {
                    0
                },
                dev: meta.dev(),
                ino: meta.ino(),
            });
            if pending.len() > MAX_ENTRIES {
                return Err(Error::new(
                    ErrorKind::Measure,
                    format!(
                        "more than {MAX_ENTRIES} entries; refusing to continue. Boot partitions \
                         hold a few hundred: treat this as tampering until you know why, and do \
                         not enroll this filesystem again to get past it"
                    ),
                ));
            }
        }
    }
    pending.sort_by(|a, b| a.rel.cmp(&b.rel));

    // Pass 2: hash contents in path order.
    let total: u64 = pending.iter().fold(0u64, |a, p| a.saturating_add(p.size));
    let mut done: u64 = 0;
    progress(0, total);
    let mut buf = vec![0u8; 1024 * 1024];
    let mut entries = Vec::with_capacity(pending.len());
    for p in pending {
        if cancel.load(Ordering::Relaxed) {
            return Err(interrupted());
        }
        let entry = match p.kind {
            EntryKind::File => {
                let abs = root.join(OsStr::from_bytes(&p.rel));
                let (size, digest) =
                    hash_file(&abs, &p, &mut buf, &mut done, total, progress, cancel)?;
                Entry::file(p.rel, size, digest)
            }
            EntryKind::Symlink => {
                let abs = root.join(OsStr::from_bytes(&p.rel));
                let target =
                    fs::read_link(&abs).map_err(|e| measure_err(&abs, "cannot read link", e))?;
                Entry::symlink(p.rel, target.into_os_string().into_vec())
            }
            other => Entry::bare(p.rel, other),
        };
        entries.push(entry);
    }
    progress(total, total);
    Manifest::from_entries(entries).map_err(|e| Error::new(ErrorKind::Measure, e.to_string()))
}

fn hash_file(
    abs: &Path,
    p: &Pending,
    buf: &mut [u8],
    done: &mut u64,
    total: u64,
    progress: &dyn Fn(u64, u64),
    cancel: &AtomicBool,
) -> Result<(u64, Digest)> {
    // O_NONBLOCK: if the entry is no longer a regular file (it was replaced
    // by a FIFO, say), opening it must not wait for a writer. The type check
    // below then rejects it. On regular files the flag has no effect.
    let nofollow = nix::fcntl::OFlag::O_NOFOLLOW.bits()
        | nix::fcntl::OFlag::O_NOCTTY.bits()
        | nix::fcntl::OFlag::O_NONBLOCK.bits();
    let mut f: File = OpenOptions::new()
        .read(true)
        .custom_flags(nofollow)
        .open(abs)
        .map_err(|e| measure_err(abs, "cannot open", e))?;
    let meta = f
        .metadata()
        .map_err(|e| measure_err(abs, "cannot stat open file", e))?;
    if !meta.is_file() || meta.dev() != p.dev || meta.ino() != p.ino {
        return Err(Error::new(
            ErrorKind::Measure,
            format!(
                "'{}' changed between listing and opening",
                crate::util::escape_bytes(&p.rel)
            ),
        ));
    }
    let mut h = Sha256::new();
    let mut read_total: u64 = 0;
    loop {
        if cancel.load(Ordering::Relaxed) {
            return Err(interrupted());
        }
        let n = match f.read(buf) {
            Ok(0) => break,
            Ok(n) => n,
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(measure_err(abs, "read error in", e)),
        };
        h.update(&buf[..n]);
        read_total += n as u64;
        *done = done.saturating_add(n as u64);
        progress(*done, total);
    }
    if read_total != p.size {
        return Err(Error::new(
            ErrorKind::Measure,
            format!(
                "'{}' changed size while being read (listed {} bytes, read {})",
                crate::util::escape_bytes(&p.rel),
                p.size,
                read_total
            ),
        ));
    }
    Ok((read_total, h.finalize().into()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::TempDir;
    use std::os::unix::fs::symlink;

    fn no_progress(_: u64, _: u64) {}

    fn walk(root: &Path) -> Result<Manifest> {
        walk_tree(
            root,
            WalkOptions::default(),
            &no_progress,
            &AtomicBool::new(false),
        )
    }

    fn enc(m: &Manifest) -> Vec<u8> {
        let mut w = Writer::new();
        m.encode(&mut w);
        w.into_bytes()
    }

    #[test]
    fn file_digest_is_plain_sha256_of_content() {
        // Known answer: sha256("abc").
        let d = sha256(b"abc");
        assert_eq!(
            crate::util::hex(&d),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        let t = TempDir::new("mf-kat");
        fs::write(t.path().join("f"), b"abc").unwrap();
        let m = walk(t.path()).unwrap();
        assert_eq!(m.entries()[0].digest, d);
        assert_eq!(m.entries()[0].size, 3);
    }

    #[test]
    fn walk_records_all_entry_types_sorted_by_path_bytes() {
        let t = TempDir::new("mf-walk");
        let r = t.path();
        fs::create_dir_all(r.join("EFI/BOOT")).unwrap();
        fs::create_dir(r.join("empty")).unwrap();
        fs::write(r.join("EFI/BOOT/BOOTX64.EFI"), b"loader").unwrap();
        fs::write(r.join("a.b"), b"").unwrap();
        fs::write(r.join("a"), b"x").unwrap();
        symlink("EFI/BOOT/BOOTX64.EFI", r.join("link")).unwrap();
        symlink("/nonexistent/dangling", r.join("dangling")).unwrap();

        let m = walk(r).unwrap();
        let paths: Vec<&[u8]> = m.entries().iter().map(|e| e.path.as_slice()).collect();
        assert_eq!(
            paths,
            vec![
                b"EFI".as_slice(),
                b"EFI/BOOT",
                b"EFI/BOOT/BOOTX64.EFI",
                b"a",
                b"a.b",
                b"dangling",
                b"empty",
                b"link",
            ]
        );
        assert_eq!(m.get(b"empty").unwrap().kind, EntryKind::Dir);
        assert_eq!(m.get(b"a.b").unwrap().size, 0);
        assert_eq!(m.get(b"a.b").unwrap().digest, sha256(b""));
        let link = m.get(b"link").unwrap();
        assert_eq!(link.kind, EntryKind::Symlink);
        assert_eq!(link.link_target, b"EFI/BOOT/BOOTX64.EFI");
        assert_eq!(link.digest, sha256(b"EFI/BOOT/BOOTX64.EFI"));
        // Dangling links are recorded, not followed.
        assert_eq!(
            m.get(b"dangling").unwrap().link_target,
            b"/nonexistent/dangling"
        );
        assert_eq!(m.total_file_bytes(), 7);
    }

    #[test]
    fn symlink_to_directory_is_not_followed() {
        let t = TempDir::new("mf-symdir");
        let outside = TempDir::new("mf-outside");
        fs::write(outside.path().join("secret"), b"s").unwrap();
        symlink(outside.path(), t.path().join("escape")).unwrap();
        let m = walk(t.path()).unwrap();
        assert_eq!(m.len(), 1);
        assert_eq!(m.entries()[0].kind, EntryKind::Symlink);
    }

    #[test]
    fn non_utf8_names_are_preserved_exactly() {
        let t = TempDir::new("mf-nonutf8");
        let name = OsStr::from_bytes(b"k\xffrnel\xfe");
        fs::write(t.path().join(name), b"1").unwrap();
        // The lossy rendering of both names is identical; the manifest must
        // still tell them apart.
        let name2 = OsStr::from_bytes(b"k\xfernel\xfe");
        fs::write(t.path().join(name2), b"1").unwrap();
        let m = walk(t.path()).unwrap();
        assert_eq!(m.len(), 2);
        assert_eq!(m.entries()[0].path, b"k\xfernel\xfe");
        assert_eq!(m.entries()[1].path, b"k\xffrnel\xfe");
        let m2 = Manifest::decode(&mut Reader::new(&enc(&m))).unwrap();
        assert_eq!(m, m2);
    }

    #[test]
    fn framing_cannot_be_confused() {
        // Old scheme hashed path || 0x00 || content. These pairs collided or
        // were ambiguous there; they must all differ here.
        let m = |entries: Vec<Entry>| Manifest::from_entries(entries).unwrap().digest();
        // Moving bytes between path and content.
        let a = m(vec![Entry::file("ab", 1, sha256(b"c"))]);
        let b = m(vec![Entry::file("a", 2, sha256(b"bc"))]);
        assert_ne!(a, b);
        // One file versus two files whose concatenation looks the same.
        let one = m(vec![Entry::file("a", 3, sha256(b"x\0b"))]);
        let two = m(vec![
            Entry::file("a", 1, sha256(b"x")),
            Entry::file("b", 0, sha256(b"")),
        ]);
        assert_ne!(one, two);
        // Directory versus empty file versus symlink at the same path.
        let d = m(vec![Entry::dir("x")]);
        let f = m(vec![Entry::file("x", 0, sha256(b""))]);
        let l = m(vec![Entry::symlink("x", "")]);
        assert_ne!(d, f);
        assert_ne!(f, l);
        assert_ne!(d, l);
        // Empty manifest is distinct from anything else.
        assert_ne!(m(vec![]), d);
        // Symlink target versus file content with the same bytes.
        let lt = m(vec![Entry::symlink("x", "t")]);
        let ft = m(vec![Entry::file("x", 1, sha256(b"t"))]);
        assert_ne!(lt, ft);
    }

    #[test]
    fn empty_directory_changes_the_digest() {
        let base = Manifest::from_entries(vec![Entry::file("a", 0, sha256(b""))]).unwrap();
        let with_dir =
            Manifest::from_entries(vec![Entry::file("a", 0, sha256(b"")), Entry::dir("d")])
                .unwrap();
        assert_ne!(base.digest(), with_dir.digest());
    }

    #[test]
    fn order_of_input_does_not_matter() {
        let a = Manifest::from_entries(vec![
            Entry::dir("b"),
            Entry::file("a", 0, sha256(b"")),
            Entry::file("b/c", 0, sha256(b"")),
        ])
        .unwrap();
        let b = Manifest::from_entries(vec![
            Entry::file("b/c", 0, sha256(b"")),
            Entry::file("a", 0, sha256(b"")),
            Entry::dir("b"),
        ])
        .unwrap();
        assert_eq!(a, b);
        assert_eq!(enc(&a), enc(&b));
        assert_eq!(a.digest(), b.digest());
    }

    #[test]
    fn invalid_entries_are_rejected() {
        let bad = [
            Entry::file("", 0, ZERO_DIGEST),
            Entry::file("/abs", 0, ZERO_DIGEST),
            Entry::file("a//b", 0, ZERO_DIGEST),
            Entry::file("a/", 0, ZERO_DIGEST),
            Entry::file("a/../b", 0, ZERO_DIGEST),
            Entry::file("./a", 0, ZERO_DIGEST),
            Entry::file(b"a\0b".to_vec(), 0, ZERO_DIGEST),
        ];
        for e in bad {
            assert!(
                Manifest::from_entries(vec![e.clone()]).is_err(),
                "accepted {:?}",
                e.path
            );
        }
        // Directory carrying a size.
        let mut d = Entry::dir("d");
        d.size = 1;
        assert!(Manifest::from_entries(vec![d]).is_err());
        // Symlink whose digest does not match its target.
        let mut l = Entry::symlink("l", "t");
        l.digest = ZERO_DIGEST;
        assert!(Manifest::from_entries(vec![l]).is_err());
        // Duplicate path.
        assert!(Manifest::from_entries(vec![Entry::dir("x"), Entry::dir("x")]).is_err());
    }

    #[test]
    fn decode_rejects_unsorted_duplicate_truncated_and_bad_type() {
        let m = Manifest::from_entries(vec![
            Entry::file("a", 1, sha256(b"1")),
            Entry::file("b", 1, sha256(b"2")),
        ])
        .unwrap();
        let good = enc(&m);
        assert_eq!(Manifest::decode(&mut Reader::new(&good)).unwrap(), m);

        // Swap the two entries: same bytes, wrong order.
        let entry_len = (good.len() - 8) / 2;
        let mut swapped = good[..8].to_vec();
        swapped.extend_from_slice(&good[8 + entry_len..]);
        swapped.extend_from_slice(&good[8..8 + entry_len]);
        assert!(Manifest::decode(&mut Reader::new(&swapped)).is_err());

        // Duplicate the first entry.
        let mut dup = good[..8].to_vec();
        dup.extend_from_slice(&good[8..8 + entry_len]);
        dup.extend_from_slice(&good[8..8 + entry_len]);
        assert!(Manifest::decode(&mut Reader::new(&dup)).is_err());

        // Every truncation fails.
        for cut in 0..good.len() {
            assert!(Manifest::decode(&mut Reader::new(&good[..cut])).is_err());
        }

        // Invalid type byte (offset: count 8 + len 4 + path 1).
        let mut bad_type = good.clone();
        bad_type[13] = 99;
        assert!(Manifest::decode(&mut Reader::new(&bad_type)).is_err());
    }

    #[test]
    fn unreadable_entries_fail_the_walk() {
        // A root that does not exist.
        assert!(walk(Path::new("/nonexistent/bootwarden/root")).is_err());
        // A root that is a file.
        let t = TempDir::new("mf-notdir");
        let f = t.path().join("f");
        fs::write(&f, b"").unwrap();
        assert_eq!(walk(&f).unwrap_err().kind(), ErrorKind::Measure);
    }

    #[test]
    fn unreadable_directory_fails_the_walk_when_not_root() {
        use std::os::unix::fs::PermissionsExt;
        if nix::unistd::geteuid().is_root() {
            // Root bypasses permission bits; the equivalent failure is covered
            // by the nonexistent-root case above.
            return;
        }
        let t = TempDir::new("mf-perm");
        let d = t.path().join("locked");
        fs::create_dir(&d).unwrap();
        fs::write(d.join("f"), b"x").unwrap();
        fs::set_permissions(&d, fs::Permissions::from_mode(0o000)).unwrap();
        let res = walk(t.path());
        fs::set_permissions(&d, fs::Permissions::from_mode(0o700)).unwrap();
        assert_eq!(res.unwrap_err().kind(), ErrorKind::Measure);
    }

    #[test]
    fn total_path_length_is_bounded() {
        let t = TempDir::new("mf-pathbytes");
        let long = "n".repeat(200);
        for i in 0..10 {
            fs::write(t.path().join(format!("{long}{i}")), b"x").unwrap();
        }
        let opts = |max| WalkOptions {
            max_path_bytes: max,
            ..WalkOptions::default()
        };
        let np = &no_progress;
        let c = &AtomicBool::new(false);
        assert_eq!(walk_tree(t.path(), opts(2010), np, c).unwrap().len(), 10);
        let e = walk_tree(t.path(), opts(2009), np, c).unwrap_err();
        assert_eq!(e.kind(), ErrorKind::Measure);
        assert!(e.to_string().contains("path names"));
    }

    #[test]
    fn a_file_replaced_by_a_fifo_fails_instead_of_blocking() {
        let t = TempDir::new("mf-fifo");
        let p = t.path().join("f");
        fs::write(&p, b"x").unwrap();
        let meta = fs::symlink_metadata(&p).unwrap();
        let pending = Pending {
            rel: b"f".to_vec(),
            kind: EntryKind::File,
            size: 1,
            dev: meta.dev(),
            ino: meta.ino(),
        };
        fs::remove_file(&p).unwrap();
        nix::unistd::mkfifo(&p, nix::sys::stat::Mode::from_bits_truncate(0o600)).unwrap();
        // Run in a thread: without O_NONBLOCK, opening a FIFO with no writer
        // never returns.
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let mut buf = vec![0u8; 64];
            let mut done = 0;
            let r = hash_file(
                &p,
                &pending,
                &mut buf,
                &mut done,
                1,
                &no_progress,
                &AtomicBool::new(false),
            );
            let _ = tx.send(r.map(|_| ()));
        });
        let r = rx
            .recv_timeout(std::time::Duration::from_secs(10))
            .expect("opening the FIFO blocked");
        let e = r.unwrap_err();
        assert!(
            e.to_string()
                .contains("changed between listing and opening")
        );
    }

    #[test]
    fn cancel_aborts_with_interrupted() {
        let t = TempDir::new("mf-cancel");
        fs::write(t.path().join("f"), b"x").unwrap();
        let err = walk_tree(
            t.path(),
            WalkOptions::default(),
            &no_progress,
            &AtomicBool::new(true),
        )
        .unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Interrupted);
    }

    #[test]
    fn deep_trees_do_not_overflow_the_stack() {
        let t = TempDir::new("mf-deep");
        let mut p = t.path().to_path_buf();
        for _ in 0..300 {
            p.push("d");
        }
        fs::create_dir_all(&p).unwrap();
        fs::write(p.join("leaf"), b"x").unwrap();
        let m = walk(t.path()).unwrap();
        assert_eq!(m.len(), 301);
    }

    #[test]
    fn progress_reports_total_and_reaches_it() {
        use std::sync::Mutex;
        let t = TempDir::new("mf-progress");
        fs::write(t.path().join("a"), vec![0u8; 5000]).unwrap();
        fs::write(t.path().join("b"), vec![1u8; 7000]).unwrap();
        let seen = Mutex::new(Vec::new());
        walk_tree(
            t.path(),
            WalkOptions::default(),
            &|d, tot| seen.lock().unwrap().push((d, tot)),
            &AtomicBool::new(false),
        )
        .unwrap();
        let seen = seen.into_inner().unwrap();
        assert_eq!(seen.first(), Some(&(0, 12000)));
        assert_eq!(seen.last(), Some(&(12000, 12000)));
        assert!(seen.windows(2).all(|w| w[0].0 <= w[1].0));
    }
}
