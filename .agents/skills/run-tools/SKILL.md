---
name: run-tools
description: Build and run the merc command-line tools (merc-lts, merc-sym, merc-rewrite, merc-vpg, merc-lps, merc-pbes, merc-ltsgraph) against the bundled example inputs. Use when asked to run or demo a tool, reproduce behaviour end-to-end, or check that a change works on real input.
---

# Run the merc tools

Every tool is a cargo binary; run it with `cargo run --release --bin <tool> -- <args>`. Use `--release` for anything beyond trivial inputs — state-space exploration and reduction are orders of magnitude slower in debug mode. Ready-made inputs live in `examples/`.

| Tool | Workspace | Purpose |
|---|---|---|
| `merc-lts` | root | LTS reduction, comparison, refinement, conversion, composition |
| `merc-sym` | root | symbolic (LDD/BDD) state-space exploration and reduction |
| `merc-rewrite` | root | REC term rewriting with Sabre |
| `merc-vpg` | root | (variability) parity game solving |
| `merc-lps` | `tools/mcrl2` | mCRL2 linear process specification exploration |
| `merc-pbes` | `tools/mcrl2` | PBES symmetry identification |
| `merc-ltsgraph` | `tools/gui` | GUI visualization of LTSs (needs a display; skip in headless environments) |

For the `tools/mcrl2` and `tools/gui` binaries, run cargo from that workspace directory. Never pass `--target-dir` (see `AGENTS.md`).

Functionality that shells out to the upstream mCRL2 toolset (e.g. symbolic exploration in `merc-lps`, refinement comparisons) reads the `MCRL2_PATH` environment variable, which must point at a built mCRL2 `build/stage/bin` directory. When it is unset those code paths are skipped or unavailable — say so in your report instead of concluding they work.

## Instructions

### Step 1: Discover the exact CLI

Subcommands and flags change; always confirm with `--help` before constructing a command:

```bash
cargo run --release --bin merc-lts -- --help
cargo run --release --bin merc-lts -- reduce --help
```

All tools share global flags such as `--timings` and a verbosity flag.

### Step 2: Run against an example

A smoke test; find other inputs in `examples/`:

```bash
# Print information about an LTS
cargo run --release --bin merc-lts -- info examples/lts/abp.aut
```

Start with a small input: a number in a file name usually indicates the size of the model.

### Step 3: Verify the outcome

Check the exit code and that the reported numbers (states, transitions, timing) are plausible; when a change should alter behaviour, run the same command on `main` or with the old flag for comparison rather than eyeballing a single run. A tool that exits 0 has not necessarily done the right thing — inspect the output file or reported statistics before claiming success.
