---
name: run-tools
description: Build and run the merc command-line tools on the bundled example inputs. Use when asked to run or demo a tool, to reproduce behaviour end to end, or to check that a change works on real input.
---

# Run the tools

```bash
cargo run --release --bin <tool> -- --help              # always check the current CLI first
cargo run --release --bin <tool> -- <subcommand> --help
```

- Use `--release`: exploration and reduction are orders of magnitude slower in debug mode.
- Run cargo in the workspace that holds the tool (see `AGENTS.md`); the GUI needs a display.
- Inputs are in `examples/`, one directory per format (`ls examples`). Start with the smallest
  model (`ls -S -r examples/<format>`).
- Features that call the mCRL2 tools need `MCRL2_PATH` (mCRL2's `build/stage/bin`). Without it
  they are skipped or unavailable: report that instead of concluding they work.

## Verify the outcome

Exit code 0 does not mean the result is right. Check the output file or the reported numbers
(states, transitions), and when a change should alter behaviour, compare with the same command on
the base commit.
