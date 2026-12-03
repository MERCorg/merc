---
name: contracts
description: Write the pre- and postconditions of a function before implementing it, put what can be checked into types and debug assertions, and get the contract approved before writing the code. Use when adding or changing a function whose correctness comes from a definition (rewriting, process algebra, LTS or PBES algorithms, fixpoints), when a test fails against a documented contract, or when asked to specify an API.
---

# Contracts first

The statement is the part a human must own; agents are good at meeting a contract and weak at
choosing one. So the contract is written and approved before the implementation.

## Steps

1. **Find the definition.** The website ([merc-website](https://mercorg.github.io/merc-website/),
   checked out next to this repository) and the paper it cites define the concept; merc-verified
   may hold a Lean statement of it. Read the definition, not your memory of it.
2. **Write the contract** in the rustdoc of the item, under `# Preconditions` and
   `# Postconditions`, plus `# Panics`, `# Errors` or `# Safety` where they apply. Every clause
   cites where it comes from: the paper and its definition or theorem number (a key
   and number such as "[LWW22], Definition 4"), or the caller invariant it relies on. Rust code does not link to the website
   (rustdoc cannot check those links); the website anchor and the Lean theorem go in the plan and
   the PR description. Do not write clauses that no definition or caller needs.
3. **Move checkable clauses into code.** A precondition that a type can carry (a newtype with a
   private field and a fallible constructor, a typestate) goes into the type. A cheap
   precondition or postcondition the type cannot carry becomes a `debug_assert!` that the tests
   reach. Prose is the last resort: an agent can violate it silently.
4. **Stop for approval.** Show the contract and its sources to the user before implementing. In
   a plan, the contract is the part they review.
5. **Implement and test** against the contract, with the `property-tests` skill.

## Rules

- **Never weaken a contract to make a test or proof pass.** When code and contract disagree,
  classify it and report:
  - *the contract is wrong or too weak*: it does not say what the definition says;
  - *mismatch*: the contract and the definition use different notions (sets versus multisets,
    strong versus branching bisimilarity);
  - *implementation bug*: the code violates a correct contract. Give a counterexample (the input,
    the expected and the actual result), the violated clause, and a suggested fix.

  Only the first two change the contract, and only with the user's approval.
- **Helpers promise little.** A low-level function promises only what every caller can rely on.
  Stronger guarantees belong to the callers that have the invariants to support them.
- A contract that changes is an API change: update the callers' contracts and any website page
  or Lean statement that describes it, or say in the summary that they need updating.
