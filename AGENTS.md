# Agent instructions

Instructions for coding agents working in this repository. The human-facing documentation is in
[README.md](README.md) and [CONTRIBUTING.md](CONTRIBUTING.md).

## Workspaces

The repository has three independent cargo workspaces. Run cargo in the workspace that contains
the crate or tool you work on; a `cargo run --bin merc-lps` from the root fails with
"no bin target named `merc-lps`".

| Workspace | Directory | Contents |
|---|---|---|
| root | repository root | all `crates/*`, and the `merc-*` tools |
| mCRL2 | `tools/mcrl2` | `merc-*` and their `tools/mcrl2/crates/*`; links the mCRL2 C++ toolset, so it needs a C++ compiler. See [tools/mcrl2/AGENTS.md](tools/mcrl2/AGENTS.md) |
| GUI | `tools/gui` | `merc-*` (needs `libfontconfig1-dev`, `libfreetype6-dev` on Linux). See [tools/gui/AGENTS.md](tools/gui/AGENTS.md) |

- `tools/mcrl2` and `tools/gui` set `target-dir = "../../target"`, so every binary ends up in the
  root `target/`, for example `target/release/merc-lps`. Never pass `--target-dir` or set
  `CARGO_TARGET_DIR`: that builds every dependency a second time.
- The crates under `crates/` are path dependencies of the other workspaces, so a change there can
  break `tools/mcrl2` or `tools/gui` without breaking the root workspace. Build the affected
  workspaces after such a change.
- Release builds carry line tables (`debug = "line-tables-only"`), so they can be profiled directly.

## Tests

Test behaviour, not structure: what a caller can observe and the contract promises, for valid input
and for input that is rejected with an error. A useful test meets all three conditions:

- It survives every correct refactoring. If only the internals change, no test should.
- It fails for some plausible wrong implementation. A test without an assertion, or one whose
  assertion also holds for the wrong result, checks nothing.
- No other test already catches the same mistakes. A small deterministic test next to a random one
  is fine, for miri or as a readable example.

Do not test:

- **Debug assertions.** Input that violates a `debug_assert!` is outside the contract, so there is
  no behaviour to test. The assertions are extra checks while the other tests run, not a subject of
  their own. If the condition is a function, such as `check_well_typed`, test that function
  directly. A panic is behaviour only if it occurs in every build profile and is documented under
  `# Panics`; test it with `#[should_panic(expected = "...")]`.
- **Structure.** Struct layout, `Send`, `Sync`, private helpers, trivial getters and `Debug` output.
  Keep a layout invariant as a `const _: () = assert!(...)` next to the `unsafe` that relies on it.
- **The text of an error**, when its variant can be matched.

In a test, use `assert!` and never `debug_assert!`: the nightly CI runs the tests in release mode.

Prefer randomized tests with `merc_utilities::random_test`, which assert the postcondition over
arbitrary inputs; `MERC_SEED=<seed>` reproduces a failure. They are far too slow for miri: mark them
`#[cfg_attr(miri, ignore)]` and add a small deterministic test of the same postcondition. The
`property-tests` skill says which properties to test.

Write the input of a test as text when it has a syntax: an mCRL2 specification, a term, an `.aut`
file. Parse it, and type check and lower it when the code under test works on the lowered form. Text
is shorter, reads like the definition, and does not change when a constructor does. Build a
structure by hand only for input that the syntax cannot express or the type checker rejects, or in a
crate that has no parser or lowering for it. Compare with text too, unless the test is about
something that printing hides, such as sorts.

Put every test that can be written against the public API in the crate's `tests/` directory, where
the compiler ensures that it uses nothing else. An inline `#[cfg(test)]` module is only for what
cannot be tested that way, such as an algorithm inside a private module that deserves its own
random test. Never make an item public, or add a feature, only to move its test.

Every file in `tests/` is a separate crate that is linked on its own, so add a test to the
existing file that covers the same module or feature rather than creating a new file. A new file
needs a reason, such as needing a separate process for a global setting or a custom harness. Name
the test function after the property it asserts.

## Conventions

Rules the code does not make obvious. Code that breaks one is a review finding.

- No `unwrap` outside tests: use `expect("why this cannot fail")`. Input-dependent failures
  return `merc_utilities::MercError` or a `thiserror` enum, never `anyhow`.
- One `use` per item and no glob imports, except `use super::*` in tests. Formatting needs
  nightly: `cargo +nightly fmt`.
- Terms are maximally shared and can be very deep: never recurse natively over terms or syntax
  trees, and keep the work linear in the number of distinct subterms. Use the existing
  traversals instead of adding another.
- Every `unsafe` block has a `// SAFETY:` comment that names the invariant it relies on; for a
  borrowed term, that is what protects it. Modules without `unsafe` keep
  `#![forbid(unsafe_code)]`.
- No one-line helpers that only rename another call, and no `#[allow(dead_code)]`: delete the
  code, or use `#[expect(..., reason = "...")]`.
- Comments describe the code as it is: no history ("previously", "no longer"), no `TODO` that
  asks whether something is correct (answer it with a test or an issue), and no references to
  private items elsewhere, which rot when those are renamed.
- The aterm binary stream is mCRL2's format: never change the encoding. A new dependency needs
  `cargo deny check` and a reason.

## Contracts

Many functions have pre- and postconditions that come from the mathematics. A contract is part of
the specification: code that violates it is a defect, and a contract is never weakened to make a
test or a proof pass. Before you implement or change such a function, follow the `contracts`
skill.

## Documentation

- Rustdoc holds the contract and item-level behaviour; a crate `README.md` its purpose and usage.
  Definitions, algorithms, correctness arguments, measurements and design choices go on
  [merc-website](https://github.com/MERCorg/merc-website) (its policy is
  `docs/contributing/documentation.md`), Lean statements in
  [merc-verified](https://github.com/MERCorg/merc-verified). Both are usually checked out next to
  this repository. Never write the same explanation in two places.
- Rust code never links to the website, not in comments nor in a `README.md` included as crate
  documentation: rustdoc does not check external links. Cite the paper and its definition number
  instead. The website links to the code.
- `//!` docs of a private `mod` that is re-exported with `pub use` never render. Put them on the
  crate or on the item.
- The website names public items. Before renaming or removing a crate or public item, or changing
  behaviour a page describes, run `grep -rn <name> ../merc-website/docs`, update those pages in
  the same piece of work, and say so in the summary.

## When instructions and code disagree

If these instructions name a file, command or item that does not exist, or describe the code
differently from how it is, follow the code and list each mismatch in your final reply. This does
not apply to rules, contracts and specifications: code that violates one of those is a defect to
report, not a reason to ignore the rule.

## Skills and agents

Task-specific instructions are skills in `.agents/skills/<name>/SKILL.md`. Not every agent
discovers that directory by itself. At the start of a task, list them with their descriptions,
`grep -H "^description:" .agents/skills/*/SKILL.md`, read every skill that matches the task, and
follow it. "The `X` skill" means `.agents/skills/X/SKILL.md`.

Subagent definitions are in `.agents/agents/`. If your harness cannot register them, give a
general-purpose subagent the file as its instructions.

Bridges for a specific harness, such as a `CLAUDE.md` or links in `.claude/`, are optional and
local. Never commit them.
