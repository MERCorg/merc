# Overview

The `merc_linearisation` crate linearises a type checked mCRL2 process
specification, as produced by `merc_process`, into a linear process
specification (LPS) of `merc_lps`, which is strongly bisimilar to it. The
definitions, the phases and the reasons for the optimisations are described in
the [linearisation](https://mercorg.github.io/merc-website/language/linearisation/)
section of the website.

The input of the linearisation is a [Mcrl2ProcessSpecification], which
[lower_process_specification] produces from a type checked specification: every
action and process instance refers to the overload that the type checker
resolved, instances in assignment notation are positional, and every data
expression is a typed `merc_data` term at the sort that its context expects.

[Lineariser] supports sequential processes, built from actions,
multi-actions, `tau`, `delta`, `+`, `.`, conditions, `sum` and process
instances, and the operators `||`, `comm`, `allow`, `block`, `hide` and
`rename` above them, as `mcrl22lps` does. It runs twelve phases, which the
documentation of the code refers to by number:

- `preprocess`: the equations reachable from `init` (Phase 1), merging
  duplicate equations (Phase 2), the check of the supported fragment (Phase 3),
  the classification into sequential components and the operators above them
  (Phase 4), and hygiene (Phase 5);
- `normal_form`: pre-Greibach normal form (Phase 6), Greibach normal form with
  the guardedness check (Phase 7), and regularisation of the tails (Phase 8),
  as mCRL2's method `regular2`;
- `linear`: the assembly of the linear process with its control state and the
  elimination of its constant parameters (Phase 9), the specification
  (Phase 11) and its cleanup (Phase 12), which applies transformations of
  `merc_lps` that `merc-lps` also offers on their own;
- `operators`: `||`, `comm`, `allow`, `block`, `hide` and `rename` on linear
  processes (Phase 10). An `allow` or `block` is applied while the operators
  below it build their summands: it is passed down through `comm`, `rename` and
  the operands of `||` as the multi-actions that can still become allowed
  ones, the alphabet reduction of `mcrl22lps`.

[LineariseOptions] enables a number of optimisations that keep the behaviour of
the result, and [LineariseOptions::naive] disables all of them, which gives the
textbook linearisation from the same phases. One of them,
[LineariseOptions::rewrite_conditions], rewrites the conditions of the summands
with the rewriter that is given to [Lineariser::new], which is any
`merc_sabre::RewriteEngine` for the data specification; disabling it is the
`-o` (`--no-rewrite`) of `mcrl22lps`.

Successful termination becomes the action `Terminate`, followed by deadlock, as
in `mcrl22lps`; a parallel composition terminates when both of its operands do.
Time, `<<`, `||_` and `dist` are rejected with
`LinearisationError::UnsupportedConstruct`.

## Testing against the mCRL2 toolset

The integration tests compare with the mCRL2 toolset. They run the `mcrl22lps`
and `lps2lts` binaries from the directory in the `MCRL2_PATH` environment
variable, for example `mCRL2/build/stage/bin`, and skip that comparison when it
is not set. `tests/examples.rs` and `tests/regression.rs` compare example and
ticket regression models, and the `linearization_test*.rs` files are generated
from mCRL2's own linearisation tests by `scripts/port_mcrl2_tests.py`.
`tests/book_test.rs` has the examples of Groote and Mousavi that FSAlib
formalises, and `tests/operators_test.rs` hand-written cases of the operators.

## Testing without the toolset

`tests/common/reference.rs` has a naive explorer of process specifications by
their structural operational semantics, and `lps_to_process`, which turns a
linear process specification back into a process specification. It uses only
the public interface of the crate, and its own substitution of closed values,
so that it shares no code with the linearisation that it checks. Every test case
whose state space it can explore, with sums over finite sorts only, is checked
with it: the specification, its linearisation and its naive linearisation must
be strongly bisimilar. `tests/random_test.rs` does the same for generated
specifications with finite sorts, guarded and regular recursion, and parallel
operators in `init`. In a debug build both also check the pre- and
postconditions that the phases assert.

## Testing against FSAlib

FSAlib is a formalisation of the linearisation in Lean 4. The unit test
`test_communication_agrees_with_fsalib` compares `comm` with FSAlib's
`commExpr`, which is proved correct, on generated multi-actions: for every
valuation of their variables, both must give the same multi-actions. It runs
`lake env lean` in the FSAlib checkout in the `FSALIB_PATH` environment
variable, which must be built, and is skipped when that variable is not set.
The unit tests of the phases check the book's examples against the results
that FSAlib computes for them.

## Usage

```rust
use merc_linearisation::Lineariser;
use merc_linearisation::LineariseOptions;
use merc_linearisation::lower_process_specification;
use merc_process::ProcessSpecification;
use merc_sabre::InnermostRewriter;
use merc_sabre::RewriteSpecification;
use merc_syntax::UntypedProcessSpecification;

let spec = UntypedProcessSpecification::parse("act a; proc P = a . P; init P;").unwrap();
let spec = ProcessSpecification::from_untyped(spec).unwrap();

let lowered = lower_process_specification(&spec);
assert_eq!(lowered.to_string(), "act a;
proc
    P = (a . P);
init P;
");

// The rewriter, which decides the conditions of the summands, is built from the data
// specification of the specification that is linearised.
let rewriter = InnermostRewriter::new(&RewriteSpecification::from_data_specification(&lowered.data_specification));
let mut lineariser = Lineariser::new(rewriter, LineariseOptions::default());

// The linear process starts in P and has the summand of P. P has one control state, so the
// control parameter never changes, and is eliminated as a constant.
let lps = lineariser.linearise(&lowered).unwrap();
assert!(lps.process_parameters.is_empty());
assert_eq!(lps.action_summands.len(), 1);
```

## Safety

This crate contains no unsafe code.

## Minimum Supported Rust Version

We do not maintain an official minimum supported rust version (MSRV), and it
may be upgraded at any time when necessary.

## License

All MERC crates are licensed under the `BSL-1.0` license. See the
[LICENSE](https://raw.githubusercontent.com/MERCorg/merc/refs/heads/main/LICENSE)
file in the repository root for more information.
