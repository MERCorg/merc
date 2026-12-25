# Agent instructions: `tools/mcrl2`

This is a separate cargo workspace for `merc-lps`, `merc-pbes` and the Rust bindings to the mCRL2
C++ toolset. The repository-wide instructions in [../../AGENTS.md](../../AGENTS.md) also apply;
this file only adds what differs here. Run cargo from this directory.

## Things to know

- The C++ code comes from the `mcrl2-sys` git dependency, pinned by `rev` in
  [Cargo.toml](Cargo.toml). There is no `build.rs` in this workspace: `mcrl2-sys` compiles mCRL2 with
  `cc` and `cxx` (C++20), so it needs a C++ compiler, and cmake only for the `cpptrace` feature. To
  change the bindings, clone mCRL2-sys into `crates/mCRL2-sys` and enable the commented-out
  `[patch]` in `Cargo.toml`. Do not commit that patch.
- The first build and every `cargo clean` recompile the template-heavy mCRL2 sources, which takes
  several minutes. Avoid `cargo clean`. Use `RUSTC_WRAPPER=sccache` when it is available.
- The workspace has its own `Cargo.lock`, `deny.toml` and MSRV (`rust-version` in `Cargo.toml`),
  separate from the root ones. `oxidd` is patched to a fork.
- Many `merc_*` dependencies are path dependencies on `../../crates`. After changing those crates,
  build this workspace as well.
- The tests also use the `merc_lps` of the root workspace, so name the one of this workspace with its
  version: `cargo test -p merc_lps@1.0.0`.
- Tests read their inputs from the root `examples/` directory.
- Tests that compare with upstream mCRL2 tools pass silently when `MCRL2_PATH` is unset; see the
  check skill. Miri does not run on this workspace (FFI); the address and thread
  sanitizers do, through this workspace's own `xtask`.
- `merc-pbes graph-symmetry` shells out to GAP (`gap` on `PATH`).

## Skills

The skills in `../../.agents/skills` cover this workspace; list them as `../../AGENTS.md` says.
FFI and `unsafe` changes need the sanitizers from the `unsafe-verify` skill.
