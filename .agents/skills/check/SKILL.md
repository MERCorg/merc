---
name: check
description: Run the merc validation suite (tests, formatting, clippy, docs, cargo deny) the same way CI does. Use before committing, after finishing a code change, or when asked to run the tests, lints or checks.
---

# Validate changes

Run each step in every affected workspace (see `AGENTS.md`): a change under `crates/` can break
`tools/mcrl2` or `tools/gui`. For a change to one crate, run its tests first with `-p <crate>`.

```bash
# Tests, as CI runs them (fall back to `cargo test -- --include-ignored` without nextest)
cargo nextest run --no-fail-fast -- --include-ignored

# Release mode: disables debug_assertions and overflow checks. Needed when a change touches
# arithmetic, assertions or deep recursion.
RUST_MIN_STACK=104857600 cargo nextest run --release --no-fail-fast -- --include-ignored

# Formatting needs nightly: stable rustfmt silently ignores `imports_granularity = "Item"`
cargo +nightly fmt --all -- --check

# CI fails on warnings; fix them instead of adding #[allow]
cargo clippy --all-targets

# When doc comments or public APIs changed
cargo test --doc
RUSTDOCFLAGS="-D warnings" cargo doc --no-deps

# When a Cargo.toml changed
cargo deny check
```

Debug a failure with `RUST_BACKTRACE=full RUST_LOG=debug`.

Not covered by a local run:

- Tests that compare with mCRL2 skip silently unless `MCRL2_PATH` is set.
- `cargo semver-checks` runs on published crates: breaking the public API of a `crates/*` crate
  needs a version bump. MSRV is `rust-version` in `Cargo.toml`.
- `unsafe` or concurrent code also needs the `unsafe-verify` skill.

## Report

Give the commands you ran and the relevant lines of their output, and say which steps you
skipped and why. "The tests pass" without the output is not a result. Never make a check pass by
weakening a test, ignoring it, or loosening an assertion.
