use std::error::Error;

use duct::cmd;

/// Runs the given cargo command with the loom tests enabled.
pub(crate) fn loom(arguments: Vec<String>) -> Result<(), Box<dyn Error>> {
    cmd("cargo", arguments).env("RUSTFLAGS", "--cfg loom").run()?;

    Ok(())
}
