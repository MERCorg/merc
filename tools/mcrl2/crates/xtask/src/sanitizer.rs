use std::error::Error;

pub(crate) use duct::cmd;

fn add_target_flag(arguments: &mut Vec<String>) {
    // Derive the architecture from the host so the sanitizer build targets the
    // machine it runs on (e.g. aarch64 on Apple Silicon, not hardcoded x86_64).
    let arch = if cfg!(target_arch = "aarch64") {
        "aarch64"
    } else {
        "x86_64"
    };

    #[cfg(target_os = "linux")]
    {
        arguments.push("--target".to_string());
        arguments.push(format!("{arch}-unknown-linux-gnu"));
    }

    #[cfg(target_os = "macos")]
    {
        arguments.push("--target".to_string());
        arguments.push(format!("{arch}-apple-darwin"));
    }

    // On other hosts no explicit target is added; silence the unused warning.
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    let _ = (arch, &arguments);
}

///
/// Run the tests with the address sanitizer enabled to detect memory issues in unsafe code.
///
/// This only works under Linux and MacOS currently and requires the nightly toolchain.
///
pub(crate) fn address_sanitizer(mut arguments: Vec<String>) -> Result<(), Box<dyn Error>> {
    arguments.push("-Zbuild-std".to_string());

    add_target_flag(&mut arguments);

    cmd("cargo", arguments)
        .env("RUSTFLAGS", "-Zsanitizer=address,leak")
        .env("RUSTDOCFLAGS", "-Zsanitizer=address,leak")
        .env("CFLAGS", "-fsanitize=address,leak")
        .env("CXXFLAGS", "-fsanitize=address,leak")
        .run()?;
    println!("ok.");

    Ok(())
}

///
/// Run the tests with the thread sanitizer enabled to detect data race conditions.
///
/// This only works under Linux and MacOS currently and requires the nightly toolchain.
///
pub(crate) fn thread_sanitizer(mut arguments: Vec<String>) -> Result<(), Box<dyn Error>> {
    arguments.push("-Zbuild-std".to_string());

    add_target_flag(&mut arguments);

    cmd("cargo", arguments)
        .env("RUSTFLAGS", "-Zsanitizer=thread")
        .env("RUSTDOCFLAGS", "-Zsanitizer=thread")
        .env("CFLAGS", "-fsanitize=thread")
        .env("CXXFLAGS", "-fsanitize=thread")
        .run()?;
    println!("ok.");

    Ok(())
}

///
/// Run the tests with the undefined behaviour sanitizer enabled for the C and C++ code, and the
/// undefined behaviour checks of the standard library enabled for Rust.
///
/// Rust has no UBSan instrumentation of its own, so the C++ compiler (`CXX`, defaulting to `c++`)
/// is used as the linker to link the runtime that matches the instrumented C and C++ code.
///
/// This only works under Linux currently and requires the nightly toolchain.
///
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

    cmd("cargo", arguments)
        .env("UBSAN_OPTIONS", "print_stacktrace=1:halt_on_error=1")
        .env("RUSTFLAGS", &rustflags)
        .env("RUSTDOCFLAGS", &rustflags)
        .env("CFLAGS", cflags)
        .env("CXXFLAGS", cflags)
        .run()?;
    println!("ok.");

    Ok(())
}
