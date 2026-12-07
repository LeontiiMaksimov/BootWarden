//! The encrypted, authenticated store file.
//!
//! Layout (all integers little-endian):
//!
//! ```text
//! offset size  field
//!      0    8  magic "BOOTWRDN"
//!      8    2  format version (1)
//!     10    1  KDF id (1 = Argon2id v1.3)
//!     11    1  AEAD id (1 = XChaCha20-Poly1305)
//!     12    4  Argon2 memory cost in KiB
//!     16    4  Argon2 time cost
//!     20    4  Argon2 parallelism
//!     24   32  salt
//!     56   24  nonce
//!     80    8  ciphertext length (including the 16-byte tag)
//!     88    n  ciphertext || tag
//! ```
//!
//! The 88 header bytes are the AEAD associated data, so no header field can
//! be changed without failing authentication. The key is
//! `Argon2id(password, salt)`; the salt is fixed for the life of a password
//! and a fresh random nonce is drawn for every write.
//!
//! A wrong password and a modified file are indistinguishable and reported
//! as one error. Nothing in this module ever deletes, renames away or resets
//! a store that fails to open.

use crate::error::{Error, ErrorKind, Result};
use crate::model::StoreData;
use argon2::{Algorithm, Argon2, Params, Version};
use chacha20poly1305::aead::{Aead, KeyInit, Payload};
use chacha20poly1305::{XChaCha20Poly1305, XNonce};
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Write};
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use zeroize::Zeroizing;

/// File magic.
pub const MAGIC: &[u8; 8] = b"BOOTWRDN";
/// Current format version.
pub const FORMAT_VERSION: u16 = 1;
/// Header length in bytes.
pub const HEADER_LEN: usize = 88;
/// Poly1305 tag length.
pub const TAG_LEN: usize = 16;
/// Largest store file that will be read.
pub const MAX_STORE_BYTES: u64 = 512 * 1024 * 1024;

const KDF_ARGON2ID: u8 = 1;
const AEAD_XCHACHA20POLY1305: u8 = 1;

/// Minimum password length for a new store or a password change.
pub const MIN_PASSWORD_CHARS: usize = 10;

/// Argon2id cost parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KdfParams {
    /// Memory in KiB.
    pub m_cost_kib: u32,
    /// Passes over memory.
    pub t_cost: u32,
    /// Lanes.
    pub p_cost: u32,
}

impl KdfParams {
    /// Default for new stores: 256 MiB, 3 passes, 1 lane.
    pub const DEFAULT: Self = Self {
        m_cost_kib: 256 * 1024,
        t_cost: 3,
        p_cost: 1,
    };
    /// Lowest memory cost accepted when creating a store (OWASP minimum
    /// configuration for Argon2id is 19 MiB with 2 passes).
    pub const MIN_M_COST_KIB: u32 = 19 * 1024;
    /// Lowest time cost accepted when creating a store.
    pub const MIN_T_COST: u32 = 2;
    /// Highest memory cost accepted anywhere. Also bounds what a hostile
    /// header can make the program allocate.
    pub const MAX_M_COST_KIB: u32 = 1024 * 1024;
    /// Highest time cost accepted anywhere.
    pub const MAX_T_COST: u32 = 64;
    /// Highest parallelism accepted anywhere.
    pub const MAX_P_COST: u32 = 16;

    /// Bounds applied to parameters read from a file. These only protect
    /// against resource exhaustion; a header with weakened parameters fails
    /// authentication anyway because it derives a different key.
    fn check_readable(&self) -> Result<()> {
        if self.p_cost == 0
            || self.p_cost > Self::MAX_P_COST
            || self.t_cost == 0
            || self.t_cost > Self::MAX_T_COST
            || self.m_cost_kib < 8 * self.p_cost
            || self.m_cost_kib > Self::MAX_M_COST_KIB
        {
            return Err(Error::new(
                ErrorKind::StoreFormat,
                "store header has key derivation parameters outside the supported range \
                 (corrupted or tampered header)",
            ));
        }
        Ok(())
    }

    /// Bounds applied when a store is created or re-keyed.
    pub fn check_for_creation(&self) -> Result<()> {
        self.check_readable().map_err(|_| {
            Error::new(
                ErrorKind::Usage,
                format!(
                    "key derivation settings out of range: --kdf-memory-mib must be at most \
                         {} and --kdf-passes at most {}",
                    Self::MAX_M_COST_KIB / 1024,
                    Self::MAX_T_COST
                ),
            )
        })?;
        if self.m_cost_kib < Self::MIN_M_COST_KIB || self.t_cost < Self::MIN_T_COST {
            return Err(Error::new(
                ErrorKind::Usage,
                format!(
                    "key derivation settings too weak: use at least --kdf-memory-mib {} and \
                     --kdf-passes {}",
                    Self::MIN_M_COST_KIB / 1024,
                    Self::MIN_T_COST
                ),
            ));
        }
        Ok(())
    }

    /// Tiny parameters so unit tests stay fast. Not available outside tests.
    #[cfg(test)]
    pub(crate) fn fast_for_tests() -> Self {
        Self {
            m_cost_kib: 64,
            t_cost: 1,
            p_cost: 1,
        }
    }
}

/// The derived 256-bit store key. Zeroized on drop.
pub struct StoreKey(Zeroizing<[u8; 32]>);

impl StoreKey {
    /// Derive the key from a password with Argon2id.
    pub fn derive(password: &[u8], kdf: &KdfParams, salt: &[u8; 32]) -> Result<Self> {
        let params =
            Params::new(kdf.m_cost_kib, kdf.t_cost, kdf.p_cost, Some(32)).map_err(|e| {
                Error::new(
                    ErrorKind::StoreFormat,
                    format!("invalid Argon2 parameters: {e}"),
                )
            })?;
        let blocks = params.block_count();
        let argon = Argon2::new(Algorithm::Argon2id, Version::V0x13, params);
        let mut key = Zeroizing::new([0u8; 32]);
        // The working memory holds values from which the key follows
        // directly (its last block, for one lane), so it is allocated here
        // and wiped when dropped rather than left to the library, which
        // frees it without wiping.
        let mut memory: Vec<argon2::Block> = Vec::new();
        let memory = memory
            .try_reserve_exact(blocks)
            .map(|()| {
                memory.resize(blocks, argon2::Block::new());
                Zeroizing::new(memory)
            })
            .map_err(|_| argon2::Error::OutOfMemory);
        memory
            .and_then(|mut memory| {
                argon.hash_password_into_with_memory(
                    password,
                    salt,
                    key.as_mut(),
                    memory.as_mut_slice(),
                )
            })
            .map_err(|e| {
                if e == argon2::Error::OutOfMemory {
                    Error::new(
                        ErrorKind::StoreFormat,
                        format!(
                            "not enough memory for the key derivation, which needs {} MiB. Close \
                             other programs or boot the live system with more RAM. When creating \
                             a store, choose less with --kdf-memory-mib. When opening a store you \
                             created with less than this (the default is 256 MiB), its header was \
                             modified: treat the stick as tampered with, and do not create a new \
                             store to get past this",
                            kdf.m_cost_kib / 1024
                        ),
                    )
                } else {
                    Error::new(
                        ErrorKind::StoreFormat,
                        format!("key derivation failed: {e}"),
                    )
                }
            })?;
        Ok(Self(key))
    }
}

/// Parsed store header.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Header {
    pub kdf: KdfParams,
    pub salt: [u8; 32],
    pub nonce: [u8; 24],
    pub ct_len: u64,
}

impl Header {
    fn to_bytes(&self) -> [u8; HEADER_LEN] {
        let mut h = [0u8; HEADER_LEN];
        h[0..8].copy_from_slice(MAGIC);
        h[8..10].copy_from_slice(&FORMAT_VERSION.to_le_bytes());
        h[10] = KDF_ARGON2ID;
        h[11] = AEAD_XCHACHA20POLY1305;
        h[12..16].copy_from_slice(&self.kdf.m_cost_kib.to_le_bytes());
        h[16..20].copy_from_slice(&self.kdf.t_cost.to_le_bytes());
        h[20..24].copy_from_slice(&self.kdf.p_cost.to_le_bytes());
        h[24..56].copy_from_slice(&self.salt);
        h[56..80].copy_from_slice(&self.nonce);
        h[80..88].copy_from_slice(&self.ct_len.to_le_bytes());
        h
    }
}

fn fmt_err(msg: impl Into<String>) -> Error {
    Error::new(ErrorKind::StoreFormat, msg)
}

/// Split a store file into header and ciphertext, validating everything that
/// can be validated without the key.
pub fn parse_file(bytes: &[u8]) -> Result<(Header, &[u8])> {
    if bytes.len() < 8 || &bytes[0..8] != MAGIC {
        return Err(fmt_err("not a BootWarden store (bad magic)"));
    }
    if bytes.len() < HEADER_LEN {
        return Err(fmt_err("store file is truncated (incomplete header)"));
    }
    let version = u16::from_le_bytes([bytes[8], bytes[9]]);
    if version != FORMAT_VERSION {
        return Err(fmt_err(format!(
            "unsupported store format version {version} (this build understands version {FORMAT_VERSION})"
        )));
    }
    if bytes[10] != KDF_ARGON2ID || bytes[11] != AEAD_XCHACHA20POLY1305 {
        return Err(fmt_err("store uses an unknown key derivation or cipher id"));
    }
    let le32 = |o: usize| u32::from_le_bytes([bytes[o], bytes[o + 1], bytes[o + 2], bytes[o + 3]]);
    let kdf = KdfParams {
        m_cost_kib: le32(12),
        t_cost: le32(16),
        p_cost: le32(20),
    };
    kdf.check_readable()?;
    let mut salt = [0u8; 32];
    salt.copy_from_slice(&bytes[24..56]);
    let mut nonce = [0u8; 24];
    nonce.copy_from_slice(&bytes[56..80]);
    let mut l = [0u8; 8];
    l.copy_from_slice(&bytes[80..88]);
    let ct_len = u64::from_le_bytes(l);
    let body = &bytes[HEADER_LEN..];
    if ct_len != body.len() as u64 {
        return Err(fmt_err(
            "store file length does not match its header (truncated or has trailing data)",
        ));
    }
    if body.len() < TAG_LEN {
        return Err(fmt_err("store file is truncated (no authentication tag)"));
    }
    Ok((
        Header {
            kdf,
            salt,
            nonce,
            ct_len,
        },
        body,
    ))
}

fn auth_error() -> Error {
    Error::new(
        ErrorKind::StoreAuth,
        "cannot unlock the store: wrong password, or the store file has been modified or corrupted",
    )
}

/// Encrypt `plaintext` into a complete store file image with a fresh nonce.
pub fn seal(key: &StoreKey, kdf: &KdfParams, salt: &[u8; 32], plaintext: &[u8]) -> Result<Vec<u8>> {
    let nonce: [u8; 24] = crate::util::random_bytes()?;
    let header = Header {
        kdf: *kdf,
        salt: *salt,
        nonce,
        ct_len: (plaintext.len() + TAG_LEN) as u64,
    };
    let hb = header.to_bytes();
    let cipher = XChaCha20Poly1305::new_from_slice(key.0.as_ref())
        .map_err(|_| Error::new(ErrorKind::StoreFormat, "invalid key length"))?;
    let ct = cipher
        .encrypt(
            &XNonce::from(nonce),
            Payload {
                msg: plaintext,
                aad: &hb,
            },
        )
        .map_err(|_| Error::new(ErrorKind::StoreFormat, "encryption failed"))?;
    debug_assert_eq!(ct.len() as u64, header.ct_len);
    let mut out = Vec::with_capacity(HEADER_LEN + ct.len());
    out.extend_from_slice(&hb);
    out.extend_from_slice(&ct);
    Ok(out)
}

/// Decrypt a store file image with an already derived key.
pub fn unseal_with_key(key: &StoreKey, bytes: &[u8]) -> Result<Zeroizing<Vec<u8>>> {
    let (header, body) = parse_file(bytes)?;
    let cipher = XChaCha20Poly1305::new_from_slice(key.0.as_ref())
        .map_err(|_| Error::new(ErrorKind::StoreFormat, "invalid key length"))?;
    cipher
        .decrypt(
            &XNonce::from(header.nonce),
            Payload {
                msg: body,
                aad: &bytes[..HEADER_LEN],
            },
        )
        .map(Zeroizing::new)
        .map_err(|_| auth_error())
}

/// Decrypt a store file image with a password. Returns the key (for later
/// saves), the header and the plaintext.
pub fn unseal(password: &[u8], bytes: &[u8]) -> Result<(StoreKey, Header, Zeroizing<Vec<u8>>)> {
    let (header, _) = parse_file(bytes)?;
    let key = StoreKey::derive(password, &header.kdf, &header.salt)?;
    let plain = unseal_with_key(&key, bytes)?;
    Ok((key, header, plain))
}

/// Check a new password against the floor: at least
/// [`MIN_PASSWORD_CHARS`] characters and at least five different ones.
pub fn check_password_strength(password: &str) -> Result<()> {
    let chars: Zeroizing<Vec<char>> = Zeroizing::new(password.chars().collect());
    let mut distinct = chars.clone();
    distinct.sort_unstable();
    distinct.dedup();
    if chars.len() < MIN_PASSWORD_CHARS {
        return Err(Error::new(
            ErrorKind::Password,
            format!(
                "password too short: use at least {MIN_PASSWORD_CHARS} characters (a passphrase of several words is best)"
            ),
        ));
    }
    if distinct.len() < 5 {
        return Err(Error::new(
            ErrorKind::Password,
            "password too simple: use at least 5 different characters",
        ));
    }
    Ok(())
}

/// What exists at a store path.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StoreState {
    /// A store file exists.
    Present,
    /// No store file. `backup_exists` tells whether `<path>.bak` is there.
    Missing { backup_exists: bool },
}

/// Path of the backup copy kept next to a store.
pub fn backup_path(path: &Path) -> PathBuf {
    let mut s = path.as_os_str().to_owned();
    s.push(".bak");
    PathBuf::from(s)
}

fn lock_path(path: &Path) -> PathBuf {
    let mut s = path.as_os_str().to_owned();
    s.push(".lock");
    PathBuf::from(s)
}

/// Look at a store path without opening the store.
pub fn probe(path: &Path) -> Result<StoreState> {
    match fs::symlink_metadata(path) {
        Ok(m) if m.is_file() => Ok(StoreState::Present),
        Ok(m) => Err(Error::new(
            ErrorKind::StoreFormat,
            if m.is_dir() {
                format!(
                    "{} is a directory. Give the path of the store file itself, for example {}",
                    path.display(),
                    path.join("bootwarden.store").display()
                )
            } else {
                format!("{} exists but is not a regular file", path.display())
            },
        )),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(StoreState::Missing {
            backup_exists: backup_path(path).exists(),
        }),
        Err(e) => Err(Error::io(format!("cannot stat {}", path.display()), e)),
    }
}

/// The message shown when no store exists where one was expected.
pub fn missing_store_message(path: &Path, backup_exists: bool) -> String {
    let mut s = format!(
        "no store found at {}. If you have used BootWarden on this medium before, the store was \
         deleted, moved, or you are pointing at the wrong path: treat that as suspicious. If \
         the store is somewhere else, give its path with --store PATH or set BOOTWARDEN_STORE.",
        path.display()
    );
    if backup_exists {
        s.push_str(&format!(
            " A backup copy exists at {}; it holds the store as it was before its last save. \
             Copy it into place only if you understand why the store itself is gone.",
            backup_path(path).display()
        ));
    }
    s
}

#[cfg(test)]
thread_local! {
    /// Test-only failure injection for [`atomic_write`]: fail at this stage.
    pub(crate) static FAIL_AT: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
}

fn failpoint(_stage: &'static str) -> std::io::Result<()> {
    #[cfg(test)]
    if FAIL_AT.with(|f| f.get()) == Some(_stage) {
        return Err(std::io::Error::other(format!(
            "injected failure at {_stage}"
        )));
    }
    Ok(())
}

fn fsync_dir(dir: &Path) -> std::io::Result<()> {
    File::open(dir)?.sync_all()
}

/// Replace `path` with `bytes` so that a crash at any point leaves either
/// the old or the new content, never a mix.
///
/// 1. Write a new temporary file in the same directory and fsync it.
/// 2. If a store exists, copy it to `<path>.bak` (temp file, fsync, rename).
/// 3. Rename the temporary file over `path` and fsync the directory.
///
/// On failure the temporary files are removed and `path` is left untouched.
pub fn atomic_write(path: &Path, bytes: &[u8]) -> Result<()> {
    let dir = match path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p.to_path_buf(),
        _ => PathBuf::from("."),
    };
    let file_name = path
        .file_name()
        .ok_or_else(|| Error::new(ErrorKind::Usage, "store path has no file name"))?
        .to_owned();
    let rnd: [u8; 8] = crate::util::random_bytes()?;
    let suffix = crate::util::hex(&rnd);
    let mut tmp_name = file_name.clone();
    tmp_name.push(format!(".tmp.{suffix}"));
    let tmp = dir.join(&tmp_name);
    let mut bak_tmp_name = file_name;
    bak_tmp_name.push(format!(".bak.tmp.{suffix}"));
    let bak_tmp = dir.join(&bak_tmp_name);

    let result = (|| -> std::io::Result<()> {
        let mut f = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&tmp)?;
        f.write_all(bytes)?;
        failpoint("after-write")?;
        f.sync_all()?;
        drop(f);

        if path.exists() {
            let mut src = File::open(path)?;
            let mut dst = OpenOptions::new()
                .write(true)
                .create_new(true)
                .mode(0o600)
                .open(&bak_tmp)?;
            std::io::copy(&mut src, &mut dst)?;
            dst.sync_all()?;
            drop(dst);
            failpoint("before-backup-rename")?;
            fs::rename(&bak_tmp, backup_path(path))?;
        }
        failpoint("before-rename")?;
        fs::rename(&tmp, path)?;
        fsync_dir(&dir)?;
        Ok(())
    })();

    if let Err(e) = result {
        let _ = fs::remove_file(&tmp);
        let _ = fs::remove_file(&bak_tmp);
        return Err(Error::io(
            format!("cannot write store {}", path.display()),
            e,
        ));
    }
    Ok(())
}

fn read_store_file(path: &Path) -> Result<Vec<u8>> {
    let f = OpenOptions::new()
        .read(true)
        .custom_flags(nix::fcntl::OFlag::O_NOFOLLOW.bits())
        .open(path)
        .map_err(|e| Error::io(format!("cannot open store {}", path.display()), e))?;
    let meta = f
        .metadata()
        .map_err(|e| Error::io(format!("cannot stat store {}", path.display()), e))?;
    if !meta.is_file() {
        return Err(fmt_err(format!("{} is not a regular file", path.display())));
    }
    if meta.len() > MAX_STORE_BYTES {
        return Err(fmt_err(format!(
            "store file is {} bytes, larger than the {} byte limit",
            meta.len(),
            MAX_STORE_BYTES
        )));
    }
    let mut bytes = Vec::with_capacity(meta.len() as usize);
    f.take(MAX_STORE_BYTES + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| Error::io(format!("cannot read store {}", path.display()), e))?;
    Ok(bytes)
}

/// Exclusive advisory lock held for the life of a [`Session`].
struct StoreLock {
    _lock: nix::fcntl::Flock<File>,
}

fn acquire_lock(path: &Path) -> Result<Option<StoreLock>> {
    let lp = lock_path(path);
    // Never follow a symbolic link (one planted next to the store would make
    // this root process create or open a file of the planter's choosing)
    // and never block on a FIFO planted there.
    let planted = || {
        Error::new(
            ErrorKind::StoreFormat,
            format!(
                "the lock file {} is not a regular file. BootWarden did not create it that way: \
                 someone changed the files next to the store. Treat the stick as tampered with",
                lp.display()
            ),
        )
    };
    let file = match OpenOptions::new()
        .write(true)
        .create(true)
        .truncate(false)
        .mode(0o600)
        .custom_flags((nix::fcntl::OFlag::O_NOFOLLOW | nix::fcntl::OFlag::O_NONBLOCK).bits())
        .open(&lp)
    {
        Ok(f) if f.metadata().is_ok_and(|m| m.is_file()) => f,
        Ok(_) => return Err(planted()),
        // ELOOP: a symbolic link; ENXIO: a FIFO without a reader.
        Err(e)
            if matches!(
                e.raw_os_error().map(nix::errno::Errno::from_raw),
                Some(nix::errno::Errno::ELOOP | nix::errno::Errno::ENXIO)
            ) =>
        {
            return Err(planted());
        }
        // A read-only medium cannot hold a lock file. Saving will fail there
        // too, so two writers cannot race.
        Err(e)
            if matches!(
                e.kind(),
                std::io::ErrorKind::ReadOnlyFilesystem | std::io::ErrorKind::PermissionDenied
            ) =>
        {
            return Ok(None);
        }
        Err(e) => {
            return Err(Error::io(
                format!("cannot create lock file {}", lp.display()),
                e,
            ));
        }
    };
    match nix::fcntl::Flock::lock(file, nix::fcntl::FlockArg::LockExclusiveNonblock) {
        Ok(lock) => Ok(Some(StoreLock { _lock: lock })),
        Err((_, nix::errno::Errno::EWOULDBLOCK)) => Err(Error::new(
            ErrorKind::StoreBusy,
            format!(
                "the store {} is in use by another BootWarden process. Finish or close that \
                 one (another terminal?) and try again",
                path.display()
            ),
        )),
        Err((_, e)) => Err(Error::new(
            ErrorKind::Io,
            format!("cannot lock {}: {e}", lp.display()),
        )),
    }
}

/// An unlocked store: the decrypted data plus what is needed to save it
/// again.
pub struct Session {
    path: PathBuf,
    key: StoreKey,
    kdf: KdfParams,
    salt: [u8; 32],
    /// The decrypted content. Change it through [`StoreData`]'s methods and
    /// call [`Session::save`].
    pub data: StoreData,
    _lock: Option<StoreLock>,
}

impl Session {
    /// Create a new store. Fails if anything already exists at `path`.
    pub fn create(path: &Path, password: &str, kdf: KdfParams, now: u64) -> Result<Self> {
        kdf.check_for_creation()?;
        check_password_strength(password)?;
        Self::create_unchecked(path, password, kdf, now)
    }

    fn create_unchecked(path: &Path, password: &str, kdf: KdfParams, now: u64) -> Result<Self> {
        if fs::symlink_metadata(path).is_ok() {
            return Err(Error::new(
                ErrorKind::StoreExists,
                format!(
                    "{} already exists; refusing to overwrite it",
                    path.display()
                ),
            ));
        }
        if let Some(dir) = path.parent()
            && !dir.as_os_str().is_empty()
            && !dir.exists()
        {
            fs::DirBuilder::new()
                .recursive(true)
                .create(dir)
                .map_err(|e| Error::io(format!("cannot create {}", dir.display()), e))?;
            use std::os::unix::fs::PermissionsExt;
            let _ = fs::set_permissions(dir, fs::Permissions::from_mode(0o700));
        }
        let lock = acquire_lock(path)?;
        let salt: [u8; 32] = crate::util::random_bytes()?;
        let key = StoreKey::derive(password.as_bytes(), &kdf, &salt)?;
        let mut session = Self {
            path: path.to_path_buf(),
            key,
            kdf,
            salt,
            data: StoreData::new(now),
            _lock: lock,
        };
        // Write with create_new semantics: never replace something that
        // appeared in the meantime.
        if fs::symlink_metadata(path).is_ok() {
            return Err(Error::new(
                ErrorKind::StoreExists,
                format!(
                    "{} already exists; refusing to overwrite it",
                    path.display()
                ),
            ));
        }
        session.save()?;
        Ok(session)
    }

    /// Open an existing store.
    pub fn open(path: &Path, password: &str) -> Result<Self> {
        match probe(path)? {
            StoreState::Present => {}
            StoreState::Missing { backup_exists } => {
                return Err(Error::new(
                    ErrorKind::StoreNotFound,
                    missing_store_message(path, backup_exists),
                ));
            }
        }
        let lock = acquire_lock(path)?;
        let bytes = read_store_file(path)?;
        let (key, header, plain) = unseal(password.as_bytes(), &bytes)?;
        let data = StoreData::decode(&plain)?;
        Ok(Self {
            path: path.to_path_buf(),
            key,
            kdf: header.kdf,
            salt: header.salt,
            data,
            _lock: lock,
        })
    }

    /// Path of the store file.
    pub fn path(&self) -> &Path {
        &self.path
    }

    /// Key derivation parameters of this store.
    pub fn kdf(&self) -> KdfParams {
        self.kdf
    }

    /// Encrypt and atomically write the store. The generation counter is
    /// incremented; if writing fails it is restored and the file on disk is
    /// unchanged.
    pub fn save(&mut self) -> Result<()> {
        let previous = self.data.generation;
        self.data.generation = previous.saturating_add(1);
        let plain = Zeroizing::new(self.data.encode());
        let result = seal(&self.key, &self.kdf, &self.salt, &plain)
            .and_then(|bytes| atomic_write(&self.path, &bytes));
        if result.is_err() {
            self.data.generation = previous;
        }
        result
    }

    /// Re-key the store under a new password (new salt, new key) and save.
    pub fn change_password(&mut self, new_password: &str, kdf: KdfParams, now: u64) -> Result<()> {
        kdf.check_for_creation()?;
        check_password_strength(new_password)?;
        let salt: [u8; 32] = crate::util::random_bytes()?;
        let key = StoreKey::derive(new_password.as_bytes(), &kdf, &salt)?;
        let old = (
            std::mem::replace(&mut self.key, key),
            std::mem::replace(&mut self.kdf, kdf),
            std::mem::replace(&mut self.salt, salt),
        );
        let events_before = self.data.events.clone();
        self.data.note_password_change(now);
        if let Err(e) = self.save() {
            (self.key, self.kdf, self.salt) = old;
            self.data.events = events_before;
            return Err(e);
        }
        Ok(())
    }

    /// Create a store with weak KDF parameters and no password floor.
    #[cfg(test)]
    pub(crate) fn create_for_tests(path: &Path, password: &str) -> Result<Self> {
        Self::create_unchecked(path, password, KdfParams::fast_for_tests(), 1_000_000)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::TargetKind;
    use crate::model::tests::{files_measurement, locator};
    use crate::testutil::TempDir;

    fn fail_at(stage: Option<&'static str>) {
        FAIL_AT.with(|f| f.set(stage));
    }

    fn populated(path: &Path) -> Session {
        let mut s = Session::create_for_tests(path, "pw").unwrap();
        s.data
            .enroll(
                "boot",
                TargetKind::Files,
                locator(1),
                "desc",
                files_measurement(&[("vmlinuz", b"kernel"), ("initrd.img", b"initrd")]),
                5,
            )
            .unwrap();
        s.save().unwrap();
        s
    }

    #[test]
    fn round_trip() {
        let t = TempDir::new("store-rt");
        let p = t.path().join("s.store");
        let s = populated(&p);
        let data = s.data.clone();
        drop(s);
        let s2 = Session::open(&p, "pw").unwrap();
        assert_eq!(s2.data, data);
        assert_eq!(s2.data.generation, 2);
        assert_eq!(s2.kdf(), KdfParams::fast_for_tests());
        // File is private.
        use std::os::unix::fs::PermissionsExt;
        assert_eq!(
            fs::metadata(&p).unwrap().permissions().mode() & 0o777,
            0o600
        );
    }

    #[test]
    fn wrong_password_is_auth_error_and_leaves_the_file_alone() {
        let t = TempDir::new("store-wrongpw");
        let p = t.path().join("s.store");
        drop(populated(&p));
        let before = fs::read(&p).unwrap();
        let mut names_before: Vec<_> = fs::read_dir(t.path())
            .unwrap()
            .map(|e| e.unwrap().file_name())
            .collect();
        names_before.sort();
        for pw in ["", "PW", "pw ", "pwx", "another password entirely"] {
            let e = Session::open(&p, pw).err().unwrap();
            assert_eq!(e.kind(), ErrorKind::StoreAuth, "password {pw:?}");
        }
        // No reset, no rename, no new files.
        assert_eq!(fs::read(&p).unwrap(), before);
        let mut names_after: Vec<_> = fs::read_dir(t.path())
            .unwrap()
            .map(|e| e.unwrap().file_name())
            .collect();
        names_after.sort();
        assert_eq!(names_before, names_after);
        assert!(Session::open(&p, "pw").is_ok());
    }

    #[test]
    fn planted_lock_file_is_refused_and_never_followed() {
        let t = TempDir::new("store-lock");
        let p = t.path().join("s.store");
        drop(populated(&p));
        let lock = lock_path(&p);
        let _ = fs::remove_file(&lock);
        // A symbolic link: following it would create the target as root.
        let target = t.path().join("created-by-root");
        std::os::unix::fs::symlink(&target, &lock).unwrap();
        let e = Session::open(&p, "pw").err().unwrap();
        assert_eq!(e.kind(), ErrorKind::StoreFormat);
        assert!(e.to_string().contains("tampered"), "{e}");
        assert!(!target.exists(), "the symbolic link was followed");
        // A FIFO: opening it for writing would block forever.
        fs::remove_file(&lock).unwrap();
        nix::unistd::mkfifo(&lock, nix::sys::stat::Mode::from_bits_truncate(0o600)).unwrap();
        let e = Session::open(&p, "pw").err().unwrap();
        assert_eq!(e.kind(), ErrorKind::StoreFormat);
        // A directory.
        fs::remove_file(&lock).unwrap();
        fs::create_dir(&lock).unwrap();
        assert!(Session::open(&p, "pw").is_err());
        fs::remove_dir(&lock).unwrap();
        assert!(Session::open(&p, "pw").is_ok());
    }

    #[test]
    fn missing_store_is_distinct_from_wrong_password() {
        let t = TempDir::new("store-missing");
        let p = t.path().join("nope.store");
        assert_eq!(
            probe(&p).unwrap(),
            StoreState::Missing {
                backup_exists: false
            }
        );
        let e = Session::open(&p, "pw").err().unwrap();
        assert_eq!(e.kind(), ErrorKind::StoreNotFound);
        assert!(e.to_string().contains("suspicious"));
        // Opening a missing store never creates one.
        assert!(!p.exists());
        // With a backup lying around the message says so.
        fs::write(backup_path(&p), b"x").unwrap();
        assert_eq!(
            probe(&p).unwrap(),
            StoreState::Missing {
                backup_exists: true
            }
        );
        let e = Session::open(&p, "pw").err().unwrap();
        assert!(e.to_string().contains("backup copy exists"));
    }

    #[test]
    fn create_refuses_to_overwrite() {
        let t = TempDir::new("store-exists");
        let p = t.path().join("s.store");
        drop(populated(&p));
        let before = fs::read(&p).unwrap();
        let e = Session::create_for_tests(&p, "pw").err().unwrap();
        assert_eq!(e.kind(), ErrorKind::StoreExists);
        assert_eq!(fs::read(&p).unwrap(), before);
        // Even a dangling symlink at the path blocks creation.
        let link = t.path().join("link.store");
        std::os::unix::fs::symlink("/nonexistent/x", &link).unwrap();
        assert_eq!(
            Session::create_for_tests(&link, "pw").err().unwrap().kind(),
            ErrorKind::StoreExists
        );
    }

    #[test]
    fn every_single_byte_tamper_is_detected() {
        let t = TempDir::new("store-tamper");
        let p = t.path().join("s.store");
        drop(populated(&p));
        let good = fs::read(&p).unwrap();
        assert!(good.len() > HEADER_LEN + TAG_LEN + 100);
        let (key, _, plain) = unseal(b"pw", &good).unwrap();
        assert!(StoreData::decode(&plain).is_ok());

        // Header: full unlock path (parse, derive, authenticate) per byte.
        // Three different bit positions per byte.
        for i in 0..HEADER_LEN {
            for bit in [0x01u8, 0x10, 0x80] {
                let mut bad = good.clone();
                bad[i] ^= bit;
                let res = unseal(b"pw", &bad);
                let kind = res.err().map(|e| e.kind());
                assert!(
                    matches!(kind, Some(ErrorKind::StoreAuth | ErrorKind::StoreFormat)),
                    "header byte {i} bit {bit:#x} accepted: {kind:?}"
                );
            }
        }
        // Body and tag: every byte, every bit, with the real key.
        for i in HEADER_LEN..good.len() {
            for bit in 0..8 {
                let mut bad = good.clone();
                bad[i] ^= 1 << bit;
                let e = unseal_with_key(&key, &bad).expect_err("tamper accepted");
                assert_eq!(e.kind(), ErrorKind::StoreAuth, "body byte {i} bit {bit}");
            }
        }
        // The header bytes are really bound: with the correct key, any header
        // change that still parses fails authentication.
        for i in 0..HEADER_LEN {
            let mut bad = good.clone();
            bad[i] ^= 0x01;
            assert!(
                unseal_with_key(&key, &bad).is_err(),
                "header byte {i} not bound"
            );
        }
    }

    #[test]
    fn truncation_and_extension_are_detected() {
        let t = TempDir::new("store-trunc");
        let p = t.path().join("s.store");
        drop(populated(&p));
        let good = fs::read(&p).unwrap();
        let (key, _, _) = unseal(b"pw", &good).unwrap();
        for cut in 0..good.len() {
            let e = unseal_with_key(&key, &good[..cut]).expect_err("truncation accepted");
            assert_eq!(e.kind(), ErrorKind::StoreFormat, "cut at {cut}");
        }
        let mut longer = good.clone();
        longer.push(0);
        assert_eq!(
            unseal_with_key(&key, &longer).err().unwrap().kind(),
            ErrorKind::StoreFormat
        );
        // Through the file path as well.
        fs::write(&p, &good[..good.len() - 1]).unwrap();
        assert_eq!(
            Session::open(&p, "pw").err().unwrap().kind(),
            ErrorKind::StoreFormat
        );
        fs::write(&p, b"").unwrap();
        assert_eq!(
            Session::open(&p, "pw").err().unwrap().kind(),
            ErrorKind::StoreFormat
        );
    }

    #[test]
    fn version_and_algorithm_ids_are_checked() {
        let t = TempDir::new("store-version");
        let p = t.path().join("s.store");
        drop(populated(&p));
        let good = fs::read(&p).unwrap();
        let mut v2 = good.clone();
        v2[8] = 2;
        let e = parse_file(&v2).unwrap_err();
        assert_eq!(e.kind(), ErrorKind::StoreFormat);
        assert!(e.to_string().contains("version 2"));
        fs::write(&p, &v2).unwrap();
        let e = Session::open(&p, "pw").err().unwrap();
        assert!(e.to_string().contains("unsupported store format version"));
        for idx in [10, 11] {
            let mut bad = good.clone();
            bad[idx] = 9;
            assert_eq!(parse_file(&bad).unwrap_err().kind(), ErrorKind::StoreFormat);
        }
        let mut magic = good.clone();
        magic[0] = b'X';
        assert!(
            parse_file(&magic)
                .unwrap_err()
                .to_string()
                .contains("magic")
        );
        // Legacy files are not stores.
        assert!(parse_file(&[0u8; 64]).is_err());
    }

    #[test]
    fn key_derivation_equals_the_library_default() {
        // The key is derived with working memory that BootWarden allocates
        // and wipes itself; it must be exactly the key the library derives
        // on its own, or existing stores would no longer open.
        for (m, t, p) in [(64, 1, 1), (128, 2, 2), (256, 3, 4)] {
            let kdf = KdfParams {
                m_cost_kib: m,
                t_cost: t,
                p_cost: p,
            };
            let salt = [7u8; 32];
            let ours = StoreKey::derive(b"correct horse", &kdf, &salt).unwrap();
            let params = Params::new(m, t, p, Some(32)).unwrap();
            let mut theirs = [0u8; 32];
            Argon2::new(Algorithm::Argon2id, Version::V0x13, params)
                .hash_password_into(b"correct horse", &salt, &mut theirs)
                .unwrap();
            assert_eq!(*ours.0, theirs, "m={m} t={t} p={p}");
        }
    }

    #[test]
    fn hostile_kdf_parameters_are_rejected_before_any_allocation() {
        let t = TempDir::new("store-kdf");
        let p = t.path().join("s.store");
        drop(populated(&p));
        let good = fs::read(&p).unwrap();
        let set = |off: usize, v: u32| {
            let mut b = good.clone();
            b[off..off + 4].copy_from_slice(&v.to_le_bytes());
            b
        };
        for bytes in [
            set(12, u32::MAX),
            set(12, KdfParams::MAX_M_COST_KIB + 1),
            set(12, 0),
            set(16, 0),
            set(16, KdfParams::MAX_T_COST + 1),
            set(20, 0),
            set(20, KdfParams::MAX_P_COST + 1),
        ] {
            assert_eq!(
                unseal(b"pw", &bytes).err().unwrap().kind(),
                ErrorKind::StoreFormat
            );
        }
    }

    #[test]
    fn each_save_uses_a_fresh_nonce_and_same_salt() {
        let t = TempDir::new("store-nonce");
        let p = t.path().join("s.store");
        let mut s = populated(&p);
        let a = fs::read(&p).unwrap();
        s.save().unwrap();
        let b = fs::read(&p).unwrap();
        let (ha, _) = parse_file(&a).unwrap();
        let (hb, _) = parse_file(&b).unwrap();
        assert_ne!(ha.nonce, hb.nonce);
        assert_eq!(ha.salt, hb.salt);
        assert_ne!(a[HEADER_LEN..], b[HEADER_LEN..]);
    }

    #[test]
    fn save_keeps_previous_copy_as_backup() {
        let t = TempDir::new("store-bak");
        let p = t.path().join("s.store");
        let mut s = populated(&p);
        let before = fs::read(&p).unwrap();
        s.data
            .record_verification(&[], crate::model::Overall::Incomplete, 9);
        s.save().unwrap();
        assert_eq!(fs::read(backup_path(&p)).unwrap(), before);
        drop(s);
        // The backup is itself a valid, older store.
        fs::copy(backup_path(&p), t.path().join("old.store")).unwrap();
        let old = Session::open(&t.path().join("old.store"), "pw").unwrap();
        assert_eq!(old.data.verify_count, 0);
        let new = Session::open(&p, "pw").unwrap();
        assert_eq!(new.data.verify_count, 1);
        assert!(new.data.generation > old.data.generation);
    }

    #[test]
    fn failed_save_leaves_old_store_intact_and_no_temp_files() {
        let t = TempDir::new("store-atomic");
        let p = t.path().join("s.store");
        let mut s = populated(&p);
        let before = fs::read(&p).unwrap();
        let gen_before = s.data.generation;
        for stage in ["after-write", "before-backup-rename", "before-rename"] {
            s.data
                .record_verification(&[], crate::model::Overall::Incomplete, 9);
            fail_at(Some(stage));
            let e = s.save().expect_err("save should fail");
            fail_at(None);
            assert_eq!(e.kind(), ErrorKind::Io, "{stage}");
            assert_eq!(fs::read(&p).unwrap(), before, "store changed at {stage}");
            assert_eq!(
                s.data.generation, gen_before,
                "generation advanced at {stage}"
            );
            let leftovers: Vec<_> = fs::read_dir(t.path())
                .unwrap()
                .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
                .filter(|n| n.contains(".tmp."))
                .collect();
            assert!(leftovers.is_empty(), "{stage}: {leftovers:?}");
        }
        // The untouched store still opens with the old content.
        drop(s);
        let reopened = Session::open(&p, "pw").unwrap();
        assert_eq!(reopened.data.verify_count, 0);
        assert_eq!(reopened.data.generation, gen_before);
    }

    #[test]
    fn atomic_write_into_missing_directory_fails_cleanly() {
        let t = TempDir::new("store-nodir");
        let p = t.path().join("missing-dir").join("s.store");
        let e = atomic_write(&p, b"data").unwrap_err();
        assert_eq!(e.kind(), ErrorKind::Io);
    }

    #[test]
    fn second_session_on_the_same_store_is_refused() {
        let t = TempDir::new("store-lock");
        let p = t.path().join("s.store");
        let s = populated(&p);
        let e = Session::open(&p, "pw").err().unwrap();
        assert_eq!(e.kind(), ErrorKind::StoreBusy);
        drop(s);
        assert!(Session::open(&p, "pw").is_ok());
    }

    #[test]
    fn password_change_rekeys_with_new_salt() {
        let t = TempDir::new("store-passwd");
        let p = t.path().join("s.store");
        let mut s = populated(&p);
        let (h_old, _) = parse_file(&fs::read(&p).unwrap()).unwrap();
        let kdf = KdfParams {
            m_cost_kib: KdfParams::MIN_M_COST_KIB,
            t_cost: KdfParams::MIN_T_COST,
            p_cost: 1,
        };
        // Floor applies.
        assert_eq!(
            s.change_password("short", kdf, 7).err().unwrap().kind(),
            ErrorKind::Password
        );
        s.change_password("a much longer passphrase", kdf, 7)
            .unwrap();
        let data = s.data.clone();
        drop(s);
        let (h_new, _) = parse_file(&fs::read(&p).unwrap()).unwrap();
        assert_ne!(h_old.salt, h_new.salt);
        assert_eq!(
            Session::open(&p, "pw").err().unwrap().kind(),
            ErrorKind::StoreAuth
        );
        let s = Session::open(&p, "a much longer passphrase").unwrap();
        assert_eq!(s.data, data);
        assert_eq!(
            s.data.events.last().unwrap().kind,
            crate::model::EventKind::PasswordChanged
        );
    }

    #[test]
    fn failed_password_change_keeps_the_old_password_working() {
        let t = TempDir::new("store-passwd-fail");
        let p = t.path().join("s.store");
        let mut s = populated(&p);
        let kdf = KdfParams {
            m_cost_kib: KdfParams::MIN_M_COST_KIB,
            t_cost: KdfParams::MIN_T_COST,
            p_cost: 1,
        };
        fail_at(Some("before-rename"));
        assert!(
            s.change_password("a much longer passphrase", kdf, 7)
                .is_err()
        );
        fail_at(None);
        // The session still saves under the old key.
        s.save().unwrap();
        drop(s);
        assert!(Session::open(&p, "pw").is_ok());
    }

    #[test]
    fn creation_enforces_password_and_kdf_floors() {
        let t = TempDir::new("store-floor");
        let p = t.path().join("s.store");
        let ok_kdf = KdfParams {
            m_cost_kib: KdfParams::MIN_M_COST_KIB,
            t_cost: KdfParams::MIN_T_COST,
            p_cost: 1,
        };
        for weak in ["", "short", "123456789", "aaaaaaaaaaaa", "abababababab"] {
            let e = Session::create(&p, weak, ok_kdf, 0).err().unwrap();
            assert_eq!(e.kind(), ErrorKind::Password, "{weak:?}");
        }
        let weak_kdf = KdfParams {
            m_cost_kib: 1024,
            t_cost: 1,
            p_cost: 1,
        };
        assert_eq!(
            Session::create(&p, "correct horse battery", weak_kdf, 0)
                .err()
                .unwrap()
                .kind(),
            ErrorKind::Usage
        );
        assert!(!p.exists());
        let s = Session::create(&p, "correct horse battery", ok_kdf, 0).unwrap();
        assert_eq!(s.data.generation, 1);
        assert!(KdfParams::DEFAULT.check_for_creation().is_ok());
    }

    #[test]
    fn creates_missing_parent_directory_privately() {
        let t = TempDir::new("store-mkdir");
        let dir = t.path().join("a").join("b");
        let p = dir.join("s.store");
        drop(Session::create_for_tests(&p, "pw").unwrap());
        use std::os::unix::fs::PermissionsExt;
        assert_eq!(
            fs::metadata(&dir).unwrap().permissions().mode() & 0o777,
            0o700
        );
    }

    #[test]
    fn non_regular_store_path_is_rejected() {
        let t = TempDir::new("store-dir");
        let p = t.path().join("dir.store");
        fs::create_dir(&p).unwrap();
        assert!(probe(&p).is_err());
        assert!(Session::open(&p, "pw").is_err());
    }

    #[test]
    fn swapping_in_a_store_made_with_another_password_fails_auth() {
        let t = TempDir::new("store-swap");
        let mine = t.path().join("mine.store");
        let theirs = t.path().join("theirs.store");
        drop(populated(&mine));
        drop(Session::create_for_tests(&theirs, "attacker").unwrap());
        fs::copy(&theirs, &mine).unwrap();
        assert_eq!(
            Session::open(&mine, "pw").err().unwrap().kind(),
            ErrorKind::StoreAuth
        );
    }
}
