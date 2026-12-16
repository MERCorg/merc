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
- **Round trip**: print then parse gives the same term; write then read gives the same LTS. A
  format that is wrong in the same way on both sides passes, so also compare one small output with
  its exact text or bytes.
- **Agreement**: two implementations (naive and optimised, sequential and parallel, merc and
  mCRL2) give the same result.
- **Combination**: options and features that are tested separately, now together.

Assert what a caller can rely on, not internal shape: no node or block numbers, no rewrite step
counts. Such a test fails on a correct refactoring. Assert the number of summands or equations of
an intermediate form only when the contract or a cited paper gives it.

An oracle is independent of the code under test: a literal value, the definition computed
naively, or another algorithm. An expected value computed with the function under test, or with a
helper it shares with the implementation, repeats its mistakes.

## Write them

- Use `merc_utilities::random_test(iterations, |rng| { ... })`. It prints the seed; reproduce a
  failure with `MERC_SEED=<seed>`. Set `MERC_DUMP=<absolute path>` to make tests that use
  `merc_io::DumpFiles` write their generated inputs there.
- Reuse the generators instead of writing new ones: `grep -rn "pub fn random_" crates tools`.
  Keep inputs small enough that a failing case can be read by hand.
- **mCRL2 as oracle.** Comparison tests read `MCRL2_PATH` (mCRL2's `build/stage/bin`) and skip
  silently when it is unset. Put `mcrl2` in the test name; CI runs those with an mCRL2 install.
  A local run without `MCRL2_PATH` has not run them: say so.
- A regression test fails without the fix. Check it: revert the fix, run the test, restore.
- Check any other test by breaking the code: drop a branch, flip a comparison, skip a step, run
  the test, and restore. For more than one or two changes, use a separate copy of the repository,
  so that no broken code is left behind. Limit the time and memory of these runs, because a change
  can make the code run forever. If the test still passes, either the change does not affect
  behaviour, and you can say why, or the test is too weak. A common cause is a generator that
  rarely produces the interesting case.

## Report

For each property: what it asserts and where it comes from, the command, the number of
iterations, the seed of any failure, and the changes to the code that it caught or missed.
