use std::fmt;
use std::path::Path;

use crate::MercError;

/// The first line of every snapshot file, which records the version it was written in.
fn header(version: u32) -> String {
    format!("snapshot version {version}\n")
}

/// Compares the [`Display`](fmt::Display) form of `result` against the snapshot stored at
/// `snapshot_path`. If the snapshot exists and was written in `version`, the two are compared
/// with `assert_eq!`. Otherwise (a missing snapshot, or one written in another version) the
/// snapshot is (re)written. Creates the parent directory of `snapshot_path` if it does not exist
/// yet.
///
/// Bump the version a crate passes in whenever its snapshot format changes (e.g. a
/// pretty-printer's output changes) to force its snapshots to be regenerated instead of compared.
///
/// The version is recorded in the first line of every snapshot rather than in a file shared by
/// the snapshots of a directory. Test cases commonly run as separate processes (e.g. under
/// `cargo nextest`), and with a shared file only the first process would see a version bump,
/// while the others would compare against stale snapshots.
pub fn check_snapshot<T: fmt::Display>(result: &T, snapshot_path: &Path, version: u32) -> Result<(), MercError> {
    let snapshot_dir = snapshot_path
        .parent()
        .expect("snapshot_path must have a parent directory");
    // The snapshots are not checked in, so create the directory on first use.
    std::fs::create_dir_all(snapshot_dir)?;

    let header = header(version);
    let result = format!("{result}");
    let expected = std::fs::read_to_string(snapshot_path)
        .ok()
        .and_then(|contents| contents.strip_prefix(&header).map(str::to_string));

    match expected {
        Some(expected) => assert_eq!(
            result, expected,
            "Result does not match the stored snapshot at {snapshot_path:?}"
        ),
        // Write a new snapshot if the file does not exist, or was written in another version.
        None => std::fs::write(snapshot_path, header + &result)?,
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[cfg_attr(miri, ignore)] // miri does not support file system access with isolation.
    fn test_check_snapshot() {
        let dir = std::env::temp_dir().join(format!("merc_snapshot_test_{}", std::process::id()));
        let path = dir.join("snapshot.txt");

        // Written on first use, and compared afterwards.
        check_snapshot(&"a", &path, 1).unwrap();
        check_snapshot(&"a", &path, 1).unwrap();
        assert!(std::panic::catch_unwind(|| check_snapshot(&"b", &path, 1)).is_err());

        // A version bump regenerates the snapshot, regardless of the other snapshots.
        check_snapshot(&"b", &path, 2).unwrap();
        check_snapshot(&"b", &path, 2).unwrap();
        assert_eq!(std::fs::read_to_string(&path).unwrap(), "snapshot version 2\nb");

        std::fs::remove_dir_all(dir).unwrap();
    }
}
