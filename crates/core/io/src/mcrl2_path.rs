use std::path::PathBuf;

/// Returns the directory with the tools of the mCRL2 toolset that a test compares with, which is
/// the value of the environment variable `MCRL2_PATH`.
///
/// Returns `None` when the variable is not set, and prints that the test is skipped, since the test
/// passes without having compared anything.
pub fn mcrl2_path() -> Option<PathBuf> {
    let path = std::env::var_os("MCRL2_PATH").map(PathBuf::from);
    if path.is_none() {
        println!("Skipping test: MCRL2_PATH not set");
    }
    path
}
