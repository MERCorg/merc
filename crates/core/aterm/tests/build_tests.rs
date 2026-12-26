/// The compiler diagnostics differ between releases, so they are only compared for the minimal supported Rust
/// version, which the test workflow uses. To update the expected diagnostics, run
/// `TRYBUILD=overwrite cargo +1.95.0 test -p merc_aterm --test build_tests`.
#[rustversion::stable(1.95.0)]
#[test]
#[cfg_attr(miri, ignore)]
fn test_soundness() {
    let t = trybuild::TestCases::new();
    t.compile_fail("tests/input/aterm_lifetime.rs");
    t.compile_fail("tests/input/aterm_container_lifetime.rs");
    t.compile_fail("tests/input/derived_term_lifetime.rs");
    t.compile_fail("tests/input/protected_write_lifetime.rs");
}

/// Compares the `rust-version` of the manifest, not the compiler that runs the tests, so this passes with every
/// compiler. It fails when `rust-version` changes without the version of `test_soundness`, which would then no longer
/// be compiled by the test workflow.
#[test]
fn test_manifest_rust_version_is_the_one_of_test_soundness() {
    assert_eq!(
        env!("CARGO_PKG_RUST_VERSION"),
        "1.95.0",
        "update the version of test_soundness and its expected diagnostics, and the toolchain in test.yml"
    );
}
