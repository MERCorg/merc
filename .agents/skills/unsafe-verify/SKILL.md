---
name: unsafe-verify
description: Verify unsafe or concurrent code with miri, loom, kani and the address and thread sanitizers, as merc CI does. Use when a change touches unsafe blocks, atomics, locks, allocators, FFI or term sharing and garbage collection.
---

# Verify unsafe and concurrent code

Passing tests are not evidence for `unsafe` or lock-free code. Run the verifiers that apply,
scoped with `-p <crate>` because they are slow. Every `unsafe` block needs a `// SAFETY:`
comment that states the invariant the code upholds.

```bash
# miri: undefined behaviour, aliasing, leaks. Nightly with the miri and rust-src components.
# The xtask sets the MIRIFLAGS that CI uses. CI runs it without --include-ignored; keep it that way.
cargo +nightly xtask miri nextest run --no-fail-fast -p <crate>

# loom: interleavings. Tests are behind cfg(loom) (grep -rln "cfg(loom)" crates) and have
# `loom` in their name.
cargo xtask loom nextest run --no-fail-fast --release -- --include-ignored loom

# sanitizers on the real build; arguments after the task go to cargo. Also in tools/mcrl2,
# where miri cannot run (FFI).
cargo +nightly xtask address-sanitizer test --no-fail-fast
cargo +nightly xtask thread-sanitizer test --no-fail-fast

# kani proof harnesses (grep -rln "kani::proof" crates), in the crate directory, if installed
cargo kani
```

Randomized tests are too slow under miri and are marked `#[cfg_attr(miri, ignore)]`. Give miri a
small deterministic test of the same property; `grep -rln "miri" --include=*.rs crates` finds
existing ones to follow.

## Report

Which verifiers ran, with their output, and which were skipped and why (for example, kani not
installed). A green `cargo test` alone does not validate an unsafe change.
