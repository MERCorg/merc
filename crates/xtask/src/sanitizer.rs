use std::error::Error;
use std::path::Path;

pub(crate) use duct::cmd;

/// Adds an explicit `--target <host triple>` so that `-Zbuild-std` has a concrete target.
///
/// The triple is derived from the host architecture and OS rather than hardcoded, so the
/// sanitizers also work on aarch64 hosts (e.g. Apple Silicon).
fn add_target_flag(arguments: &mut Vec<String>) {
    let arch = if cfg!(target_arch = "aarch64") {
        "aarch64"
    } else {
        "x86_64"
    };

    let triple = if cfg!(target_os = "linux") {
        Some(format!("{arch}-unknown-linux-gnu"))
    } else if cfg!(target_os = "macos") {
        Some(format!("{arch}-apple-darwin"))
    } else {
        None
    };

    if let Some(triple) = triple {
        arguments.push("--target".to_string());
        arguments.push(triple);
    }
}

/// Runs the given cargo command under AddressSanitizer and LeakSanitizer to detect memory
/// issues in unsafe code.
///
/// Requires the nightly toolchain and only works on Linux and macOS.
pub(crate) fn address_sanitizer(mut arguments: Vec<String>) -> Result<(), Box<dyn Error>> {
    arguments.push("-Zbuild-std".to_string());

    add_target_flag(&mut arguments);

    let leak_sanitizer_suppress = Path::new(env!("CARGO_MANIFEST_DIR")).join("data/leak_sanitizer.suppress");

    cmd("cargo", arguments)
        .env(
            "LSAN_OPTIONS",
            format!("suppressions={}", leak_sanitizer_suppress.to_string_lossy()),
        )
        .env("RUSTFLAGS", "-Zsanitizer=address,leak")
        .env("RUSTDOCFLAGS", "-Zsanitizer=address,leak")
        .env("CFLAGS", "-fsanitize=address,leak")
        .env("CXXFLAGS", "-fsanitize=address,leak")
        .run()?;
    println!("ok.");

    Ok(())
}

/// Runs the given cargo command under ThreadSanitizer to detect data race conditions.
///
/// Requires the nightly toolchain and only works on Linux and macOS.
pub(crate) fn thread_sanitizer(mut arguments: Vec<String>) -> Result<(), Box<dyn Error>> {
    arguments.push("-Zbuild-std".to_string());

    add_target_flag(&mut arguments);

    let thread_sanitizer_suppress = Path::new(env!("CARGO_MANIFEST_DIR")).join("data/thread_sanitizer.suppress");

    cmd("cargo", arguments)
        .env(
            "TSAN_OPTIONS",
            format!("suppressions={}", thread_sanitizer_suppress.to_string_lossy()),
        )
        .env("RUSTFLAGS", "-Zsanitizer=thread")
        .env("RUSTDOCFLAGS", "-Zsanitizer=thread")
        .env("CFLAGS", "-fsanitize=thread")
        .env("CXXFLAGS", "-fsanitize=thread")
        .run()?;
    println!("ok.");

    Ok(())
}

/// Runs the given cargo command with UndefinedBehaviorSanitizer enabled for the C and C++
/// code, and the undefined behaviour checks of the standard library enabled for Rust.
///
/// Rust has no UBSan instrumentation of its own, so the UBSan runtime is linked by using the
/// C++ compiler (`CXX`, defaulting to `c++`) as the linker. This makes the runtime match the
/// compiler that instrumented the C and C++ code, both for clang and gcc. Any reported error
/// that is not suppressed aborts the program; suppressions only apply to recoverable checks,
/// so `halt_on_error` is used instead of `-fno-sanitize-recover`.
pub(crate) fn undefined_behaviour_sanitizer(mut arguments: Vec<String>) -> Result<(), Box<dyn Error>> {
    // Only the target artifacts must be linked with the sanitizer runtime, not build scripts.
    add_target_flag(&mut arguments);

    let linker = std::env::var("CXX").unwrap_or_else(|_| "c++".to_string());

    // Clang adds its (static) runtime for `-fsanitize=undefined`, but gcc omits `-lubsan`
    // because rustc links with `-nodefaultlibs`, so it must be linked explicitly.
    let is_clang = cmd!(&linker, "--version").read()?.contains("clang");
    let runtime = if is_clang { "-fsanitize=undefined" } else { "-lubsan" };
    let rustflags = format!("-Zub-checks=yes -Clinker={linker} -Clink-arg=-Wl,--no-as-needed -Clink-arg={runtime}");
    let cflags = "-fsanitize=undefined -fno-omit-frame-pointer";

    let undefined_behaviour_sanitizer_suppress =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("data/undefined_behaviour_sanitizer.suppress");

    cmd("cargo", arguments)
        .env(
            "UBSAN_OPTIONS",
            format!(
                "print_stacktrace=1:halt_on_error=1:suppressions={}",
                undefined_behaviour_sanitizer_suppress.to_string_lossy()
            ),
        )
        .env("RUSTFLAGS", &rustflags)
        .env("RUSTDOCFLAGS", &rustflags)
        .env("CFLAGS", cflags)
        .env("CXXFLAGS", cflags)
        .run()?;
    println!("ok.");

    Ok(())
}
