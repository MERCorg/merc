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
`#[cfg_attr(miri, ignore)]` and add a small deterministic test of the same postcondition.

## When instructions and code disagree

If these instructions name a file, command or item that does not exist, or describe the code
differently from how it is, follow the code and list each mismatch in your final reply. This does
not apply to rules, contracts and specifications: code that violates one of those is a defect to
report, not a reason to ignore the rule.

## Skills and agents

Task-specific instructions are skills in `.agents/skills/<name>/SKILL.md`, and subagent
definitions are in `.agents/agents/<name>.md`. Do not rely on your harness having loaded them:

- At the start of a task, list the skills with their descriptions, for example
  `grep -H "^description:" .agents/skills/*/SKILL.md`. Read the `SKILL.md` of every skill whose
  description matches the task before you start, and follow it.
- When a task calls for one of the subagents and your harness has not registered it, give a
  general-purpose subagent the definition file as its instructions.
- Bridges for a specific harness, such as a `CLAUDE.md` or links in `.claude/`, are optional and
  local. One of the skills describes them. Never commit them.

## Related repositories

- [merc-website](https://github.com/MERCorg/merc-website), served at
  <https://mercorg.github.io/merc-website/>: definitions, algorithms and correctness arguments.
- [merc-verified](https://github.com/MERCorg/merc-verified): Lean statements and proofs.

Changes to them are made and committed in those repositories, which have their own `AGENTS.md`.
Local checkouts, when present, are conventionally sibling directories (`../merc-website`,
`../merc-verified`). Without one, read the published website or the sources on GitHub.
