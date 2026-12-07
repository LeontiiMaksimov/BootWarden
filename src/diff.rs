//! Differences between two manifests.

use crate::manifest::{Entry, EntryKind, Manifest};
use crate::util::{escape_bytes, hex};
use std::cmp::Ordering;

/// What happened to one path.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChangeKind {
    Added,
    Removed,
    Modified,
}

/// One differing path. `old` is the baseline entry, `new` the current one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Change {
    pub path: Vec<u8>,
    pub old: Option<Entry>,
    pub new: Option<Entry>,
}

impl Change {
    /// Classify the change.
    pub fn kind(&self) -> ChangeKind {
        match (&self.old, &self.new) {
            (None, Some(_)) => ChangeKind::Added,
            (Some(_), None) => ChangeKind::Removed,
            _ => ChangeKind::Modified,
        }
    }

    /// One-line description with sizes and full digests, safe to print.
    pub fn describe(&self) -> String {
        self.lines(true).join(" ")
    }

    /// Description, safe to print. The first line says what happened to
    /// the path, with sizes. With `digests`, the SHA-256 of the content
    /// follows on lines of its own ("sha256", or "old" and "new" for a
    /// modified file), so that it can be compared with `sha256sum` output.
    pub fn lines(&self, digests: bool) -> Vec<String> {
        let path = escape_bytes(&self.path);
        let digest_line = |label: &str, e: &Entry| {
            (digests && e.kind == EntryKind::File)
                .then(|| format!("{DIGEST_INDENT}{label:<7}{}", hex(&e.digest)))
        };
        match (&self.old, &self.new) {
            (None, Some(n)) => {
                std::iter::once(format!("added     {path}  ({})", brief_entry(n, digests)))
                    .chain(digest_line("sha256", n))
                    .collect()
            }
            (Some(o), None) => std::iter::once(format!(
                "removed   {path}  (was {})",
                brief_entry(o, digests)
            ))
            .chain(digest_line("sha256", o))
            .collect(),
            (Some(o), Some(n)) => {
                let what = if o.kind != n.kind {
                    format!(
                        "type changed: {} -> {}",
                        brief_entry(o, digests),
                        brief_entry(n, digests)
                    )
                } else {
                    match o.kind {
                        EntryKind::File => format!(
                            "content changed, {} -> {}",
                            size_text(o.size, digests),
                            size_text(n.size, digests)
                        ),
                        EntryKind::Symlink => format!(
                            "link target changed: '{}' -> '{}'",
                            escape_bytes(&o.link_target),
                            escape_bytes(&n.link_target)
                        ),
                        _ => "changed".to_owned(),
                    }
                };
                std::iter::once(format!("modified  {path}  ({what})"))
                    .chain(digest_line("old", o))
                    .chain(digest_line("new", n))
                    .collect()
            }
            (None, None) => vec![format!("unchanged {path}")],
        }
    }
}

/// Indentation of a digest line under its change. Short, so that a line
/// with a full SHA-256 digest fits in 80 columns.
const DIGEST_INDENT: &str = "  ";

/// A size: rounded for reading, or exact (next to digests, for checking).
fn size_text(bytes: u64, exact: bool) -> String {
    if bytes < 1024 || exact {
        crate::util::count(bytes as usize, "byte", "bytes")
    } else {
        crate::util::human_size(bytes)
    }
}

/// Describe one entry briefly: type and size, no digest.
fn brief_entry(e: &Entry, exact: bool) -> String {
    match e.kind {
        EntryKind::File => format!("file, {}", size_text(e.size, exact)),
        EntryKind::Symlink => format!("symlink -> '{}'", escape_bytes(&e.link_target)),
        other => other.name().to_owned(),
    }
}

/// Compare two manifests. The result is in path order and is empty exactly
/// when the manifests are equal.
pub fn diff_manifests(old: &Manifest, new: &Manifest) -> Vec<Change> {
    let (a, b) = (old.entries(), new.entries());
    let (mut i, mut j) = (0, 0);
    let mut out = Vec::new();
    while i < a.len() || j < b.len() {
        let ord = match (a.get(i), b.get(j)) {
            (Some(x), Some(y)) => x.path.cmp(&y.path),
            (Some(_), None) => Ordering::Less,
            (None, Some(_)) => Ordering::Greater,
            (None, None) => break,
        };
        match ord {
            Ordering::Less => {
                out.push(Change {
                    path: a[i].path.clone(),
                    old: Some(a[i].clone()),
                    new: None,
                });
                i += 1;
            }
            Ordering::Greater => {
                out.push(Change {
                    path: b[j].path.clone(),
                    old: None,
                    new: Some(b[j].clone()),
                });
                j += 1;
            }
            Ordering::Equal => {
                if a[i] != b[j] {
                    out.push(Change {
                        path: a[i].path.clone(),
                        old: Some(a[i].clone()),
                        new: Some(b[j].clone()),
                    });
                }
                i += 1;
                j += 1;
            }
        }
    }
    out
}

/// Counts of (added, removed, modified).
pub fn summarize(changes: &[Change]) -> (usize, usize, usize) {
    let mut s = (0, 0, 0);
    for c in changes {
        match c.kind() {
            ChangeKind::Added => s.0 += 1,
            ChangeKind::Removed => s.1 += 1,
            ChangeKind::Modified => s.2 += 1,
        }
    }
    s
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::manifest::sha256;

    fn m(entries: Vec<Entry>) -> Manifest {
        Manifest::from_entries(entries).unwrap()
    }

    fn f(path: &str, content: &[u8]) -> Entry {
        Entry::file(path, content.len() as u64, sha256(content))
    }

    #[test]
    fn identical_manifests_have_no_changes() {
        let a = m(vec![
            f("a", b"1"),
            Entry::dir("d"),
            Entry::symlink("l", "a"),
        ]);
        assert!(diff_manifests(&a, &a.clone()).is_empty());
        assert!(diff_manifests(&m(vec![]), &m(vec![])).is_empty());
    }

    #[test]
    fn added_removed_modified_are_reported_in_path_order() {
        let old = m(vec![
            f("grub/grub.cfg", b"cfg"),
            f("initramfs.img", b"old-initramfs"),
            f("old-kernel", b"k0"),
            f("vmlinuz", b"kernel"),
        ]);
        let new = m(vec![
            f("grub/grub.cfg", b"cfg"),
            f("initramfs.img", b"new-initramfs!"),
            f("new-kernel", b"k1"),
            f("vmlinuz", b"kernel"),
        ]);
        let d = diff_manifests(&old, &new);
        let got: Vec<(&[u8], ChangeKind)> =
            d.iter().map(|c| (c.path.as_slice(), c.kind())).collect();
        assert_eq!(
            got,
            vec![
                (b"initramfs.img".as_slice(), ChangeKind::Modified),
                (b"new-kernel".as_slice(), ChangeKind::Added),
                (b"old-kernel".as_slice(), ChangeKind::Removed),
            ]
        );
        assert_eq!(summarize(&d), (1, 1, 1));
        let text = d[0].describe();
        assert!(text.contains("initramfs.img"));
        assert!(text.contains(&hex(&sha256(b"old-initramfs"))));
        assert!(text.contains(&hex(&sha256(b"new-initramfs!"))));
    }

    #[test]
    fn everything_added_or_removed_against_empty() {
        let full = m(vec![f("a", b"1"), f("b", b"2")]);
        let empty = m(vec![]);
        assert_eq!(summarize(&diff_manifests(&empty, &full)), (2, 0, 0));
        assert_eq!(summarize(&diff_manifests(&full, &empty)), (0, 2, 0));
    }

    #[test]
    fn type_change_and_link_retarget_are_modifications() {
        let old = m(vec![f("x", b"data"), Entry::symlink("l", "vmlinuz-1")]);
        let new = m(vec![Entry::dir("x"), Entry::symlink("l", "vmlinuz-2")]);
        let d = diff_manifests(&old, &new);
        assert_eq!(d.len(), 2);
        assert!(d[0].describe().contains("link target changed"));
        assert!(d[0].describe().contains("vmlinuz-2"));
        assert!(d[1].describe().contains("type changed"));
    }

    #[test]
    fn same_size_content_change_is_detected() {
        let old = m(vec![f("k", b"AAAA")]);
        let new = m(vec![f("k", b"AAAB")]);
        assert_eq!(summarize(&diff_manifests(&old, &new)), (0, 0, 1));
    }

    #[test]
    fn describe_escapes_hostile_names() {
        let old = m(vec![]);
        let new = m(vec![f("evil\x1b[2J", b"")]);
        let d = diff_manifests(&old, &new);
        assert!(!d[0].describe().contains('\x1b'));
        assert!(d[0].describe().contains("\\x1b"));
    }

    #[test]
    fn diff_is_empty_iff_manifests_equal() {
        let a = m(vec![f("a", b"1"), f("b", b"2")]);
        let b = m(vec![f("a", b"1"), f("b", b"3")]);
        assert_eq!(diff_manifests(&a, &b).is_empty(), a == b);
        assert_eq!(diff_manifests(&a, &a).is_empty(), a == a.clone());
    }
}
