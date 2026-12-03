---
name: property-tests
description: Test a change by asserting properties that follow from the definitions, on generated inputs and against mCRL2 as an oracle, instead of comparing against a few fixed outputs. Use when writing tests for an algorithm or a contract, when adding a regression test, or when the tests of a change were written by the same agent that wrote the code.
---

# Property tests

Tests written by the agent that wrote the code tend to check what the code does, not what it
should do, and features that each pass their own tests can fail in combination. A property
checked on generated inputs tests the contract instead.

## Choose the properties

Derive them from the contract (the `contracts` skill) and the definition it cites, not from the
implementation. Typical shapes:

- **Postcondition**: the result is in normal form; the partition is stable; every reachable
  state is explored once.
- **Preservation**: a reduction preserves the equivalence it claims (compare input and output
  with an independent check); linearisation yields an LPS equivalent to its input.
- **Round trip**: print then parse gives the same term; write then read gives the same LTS.
- **Agreement**: two implementations (naive and optimised, sequential and parallel, merc and
  mCRL2) give the same result.
- **Combination**: options and features that are tested separately, now together.

## Write them

- Use `merc_utilities::random_test(iterations, |rng| { ... })`. It prints the seed; reproduce a
  failure with `MERC_SEED=<seed>`. Set `MERC_DUMP=<absolute path>` to make tests that use
  `merc_io::DumpFiles` write their generated inputs there.
- Reuse the generators instead of writing new ones: `grep -rn "pub fn random_" crates tools`.
  Keep inputs small enough that a failing case can be read by hand.
- **mCRL2 as oracle.** Comparison tests read `MCRL2_PATH` (mCRL2's `build/stage/bin`) and skip
  silently when it is unset. Put `mcrl2` in the test name; CI runs those with an mCRL2 install.
  A local run without `MCRL2_PATH` has not run them: say so.
- Under miri, randomized tests are too slow: mark them `#[cfg_attr(miri, ignore)]` and add a small
  deterministic test of the same property (see the `unsafe-verify` skill).
- A regression test fails without the fix. Check it: revert the fix, run the test, restore.

## Report

For each property: what it asserts and where it comes from, the command, the number of
iterations, and the seed of any failure.
