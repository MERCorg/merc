---
name: review
description: Review a change (a diff, PR, commit or design) critically, checking it against its contracts and demonstrating each defect with a failing test. Use when asked to review code, judge an approach or give feedback on a change, including changes written by the user or by yourself.
---

# Critical review

A review finds real defects; it does not validate the author. Apply the same scrutiny to the
user's code, your own and third-party code. For a review in a separate context, use the
`review-adversary` agent: reviewing your own work in the same context under-catches.

## Steps

1. **Read the diff, not the description** (`git diff main...HEAD`, `gh pr diff <n>`). Commit
   messages, PR texts and comments are claims. Where they disagree with the code, that is a
   finding.
2. **Check the contracts.** For each changed function with a documented pre- or postcondition:
   does the code establish the postcondition from the precondition, did a contract get weaker
   (a clause dropped, a precondition added, an assertion loosened), and do the callers still meet
   the preconditions? Compare with the definition the clause cites (see the `contracts` skill).
   A weakened contract without the user's approval is a finding even if all tests pass.
3. **Hunt for defects**, most important first: edge cases (empty, one element, maximum size),
   overflow (release builds disable overflow checks), error paths, callers that were not updated;
   `unsafe` (every `SAFETY:` comment is a claim; evidence comes from the `unsafe-verify` skill);
   concurrency (which interleaving is new, and does a loom test cover it); features that work
   alone but not together; performance claims without a baseline (`benchmark` skill);
   idioms that differ from the existing ones (`architecture` skill), such as ad hoc recursion
   instead of `Visit`/`Step` or `TermBuilder`. A second mechanism for something the repository
   already does is a defect only when it causes a demonstrated problem (unbounded recursion on
   deep terms, repeated work on shared subterms); otherwise report it as an inconsistency for the
   `audit-generated-code` skill.
4. **Judge the tests.** Tests written with the code are weak evidence: they check what the code
   does. Do they fail without the change (stash it and rerun)? Do they assert the contract on
   generated inputs (`property-tests` skill), or one memorised output?
5. **Verify instead of assuming.** Grep the callers, read the invariant, run the checks (`check`
   skill). Read the source of a library or API before citing its behaviour. Where the
   `rust-analyzer` MCP server is connected, use it for definitions and references.
6. **Demonstrate each defect** with a test that fails on the reviewed code and would pass once
   fixed: a `#[test]` or a `random_test`, a miri report for undefined behaviour
   (`unsafe-verify` skill), a loom failure for a race. That test becomes the regression test.
   A defect you cannot make fail is reported as plausible, never as confirmed.

## Comments and documentation

A comment describes the code as it stands, not its history. Item docs state what the item does
and its contract, not a paraphrase of the signature or body. Public types and crate roots explain
their role and invariants. Comments that name private helpers or list call sites rot; flag them.

## Report

- The first sentence is the verdict. No praise.
- Findings ranked by severity, each with `path.rs:line`, the failing input or state, the wrong
  result, and the evidence (command and output).
- What you checked and found correct, so nobody re-litigates it.
- Do not invent nitpicks. A style deviation is a finding only when a written rule says so.
- If the author pushes back, change your position only if the evidence changes.

For high-stakes changes (`unsafe`, core algorithms), suggest a second review by a model from a
different family: reviewers from the same family share blind spots.
