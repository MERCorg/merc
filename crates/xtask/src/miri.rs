use std::error::Error;

use duct::cmd;

/// Runs `cargo miri` with the given arguments and the Miri flags that CI uses.
///
/// Requires the nightly toolchain with the `miri` and `rust-src` components.
pub(crate) fn miri(mut arguments: Vec<String>) -> Result<(), Box<dyn Error>> {
    arguments.insert(0, "miri".to_string());

    cmd("cargo", arguments)
        .env("MIRIFLAGS", "-Zmiri-disable-isolation --cfg chacha20_force_soft")
        .run()?;

    Ok(())
}
