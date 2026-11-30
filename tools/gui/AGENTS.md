# Agent instructions: `tools/gui`

This is a separate cargo workspace for `merc-ltsgraph`, the Slint-based LTS visualiser. It is
separate because Slint adds about 600 dependencies. The repository-wide instructions in
[../../AGENTS.md](../../AGENTS.md) also apply; this file only adds what differs here. Run cargo from
this directory.

## Things to know

- The workspace has its own `Cargo.lock`, `deny.toml` and MSRV (`rust-version` in `Cargo.toml`).
  `deny.toml` ignores several advisories pulled in through Slint and femtovg; check whether an entry
  is still needed before adding another.
- Keep the `femtovg` version in step with the one Slint uses (see the comment in `Cargo.toml`).
- The `merc_*` dependencies are path dependencies on `../../crates`. After changing those crates,
  build this workspace as well.
- The tests run headless: renderers are tested on the CPU, and the wgpu test skips itself when no GPU
  adapter is available. Running the app itself needs a display.
- The renderer is picked with `--viewer`. The vello renderers reject the Windows WARP software
  adapter on purpose.
- The installers (including the Windows MSI with WiX) are built from the root workspace by
  `cargo xtask package`. Their templates are in `crates/xtask`, not here.

## Skills

The skills of the repository root apply here as well: see "Skills and agents" in
[../../AGENTS.md](../../AGENTS.md). Run their commands from this directory; the notes above say
where this workspace differs.
