---
name: benchmark
description: Run the criterion benchmarks and compare performance before and after a change using saved baselines. Use when asked to benchmark, measure performance or check for regressions, and before claiming that a change makes something faster.
---

# Benchmarks

Benchmarks are separate crates in `benchmarks/` directories next to the crate they measure
(`ls -d crates/*/*/benchmarks tools/*/*/benchmarks`); the package name is in their
`Cargo.toml`. Run only the package of the changed crate, never all of them: a full run takes
very long. `cargo bench --no-run` only checks that they compile, which is all CI does.

A single run proves nothing. Save a baseline on the unmodified code, then compare:

```bash
git stash                                        # if committed: git switch <base>
cargo bench -p <package> -- --save-baseline before [<filter>]
git stash pop                                    # if committed: git switch -
cargo bench -p <package> -- --baseline before [<filter>]
```

Use the same filter for both runs and nothing else running on the machine.

## Report

Quote criterion's change estimate and its significance verdict, not raw times. Treat differences
under about 5% as noise unless criterion marks them significant in repeated runs. If an
optimisation does not measurably help, say so.
