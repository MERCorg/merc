# Agent instructions

Instructions for coding agents working in this repository. The human-facing documentation is in
[README.md](README.md) and [CONTRIBUTING.md](CONTRIBUTING.md).

## Workspaces

The repository has three independent cargo workspaces. Run cargo in the workspace that contains
the crate or tool you work on; a `cargo run --bin merc-lps` from the root fails with
"no bin target named `merc-lps`".

| Workspace | Directory | Contents |
|---|---|---|
| root | repository root | all `crates/*`, and the `merc-lts`, `merc-rewrite`, `merc-sym`, `merc-vpg` tools |
| mCRL2 | `tools/mcrl2` | `merc-lps`, `merc-pbes` and their crates; links the mCRL2 C++ toolset, so it needs a C++ compiler. See [tools/mcrl2/AGENTS.md](tools/mcrl2/AGENTS.md) |
| GUI | `tools/gui` | `merc-ltsgraph` (needs `libfontconfig1-dev`, `libfreetype6-dev` on Linux). See [tools/gui/AGENTS.md](tools/gui/AGENTS.md) |

- `tools/mcrl2` and `tools/gui` set `target-dir = "../../target"`, so every binary ends up in the
  root `target/`, for example `target/release/merc-lps`. Never pass `--target-dir` or set
  `CARGO_TARGET_DIR`: that builds every dependency a second time.
- The crates under `crates/` are path dependencies of the other workspaces, so a change there can
  break `tools/mcrl2` or `tools/gui` without breaking the root workspace. Build the affected
  workspaces after such a change.
- Release builds carry line tables (`debug = "line-tables-only"`), so they can be profiled directly.

## Tests

Prefer randomized tests with `merc_utilities::random_test`, which assert the postcondition over
arbitrary inputs; `MERC_SEED=<seed>` reproduces a failure. They are far too slow for miri: mark them
`#[cfg_attr(miri, ignore)]` and add a small deterministic test of the same postcondition. The
`property-tests` skill says which properties to test.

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
