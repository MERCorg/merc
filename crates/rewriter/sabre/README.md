# Overview

The Set Automaton Based Rewrite Engine (abbreviated Sabre) is a library that
implements rewriting on top of the (sorted) data expressions defined in the
`merc_data` crate. For the purpose of rewriting, these sorts are irrelevant, but
it is important that we can have function symbols with the same name and arity
but different sorts.

## Usage

Typically one parses the rewrite rules from a file writing the mCRL2 language,
or the Rewrite Engine Competition (REC) format, but it can also be constructed
programmatically for demonstration purposes, or for testing.

```rust
use merc_aterm::ATerm;

use merc_sabre::test_utility::create_rewrite_rule;
use merc_sabre::InnerRewriter;
use merc_sabre::RewriteSpecification;
use merc_sabre::SabreRewriter;

use merc_data::to_untyped_data_expression;

// Peano arithmetic rewrite rules
let rule_zero = create_rewrite_rule("plus(x, 0)", "x", &["x"]).unwrap();
let rule_succ = create_rewrite_rule("plus(x, S(y))", "S(plus(x, y))", &["x", "y"]).unwrap();

let spec = RewriteSpecification::new(vec![rule_zero, rule_succ]);

let rewriter = SabreRewriter::new(&spec);
let mut context = rewriter.create_context();
let term = to_untyped_data_expression(ATerm::from_string("plus(S(S(0)), S(0))").unwrap(), None);

let rewritten_term = rewriter.rewrite(&mut context, &term);
assert_eq!(rewritten_term.to_string(), "S(S(S(0)))");
```

This crate implements a `NaiveRewriter` for reference testing, an
`InnermostRewriter` that is strictly innermost and uses Adaptive Pattern
Matching, a `JittyRewriter` that only rewrites the arguments that a rule needs,
and the full `SabreRewriter` that uses the Set Automaton construction for
matching.

Each of these implements `InnerRewriter`: the rewriter itself does not change
while rewriting, so threads can share it by reference, and everything that does
change is in a context, of which every thread creates its own. A `BoundRewriter`
borrows a rewriter and a context, and implements `Rewriter`, which rewrites
without naming the context. The `merc_rewriter` crate selects one of the
rewriters at run time.

## Changelog

### 4.0.0

Added the `JittyRewriter`, which evaluates the arguments of a function symbol
in the order that its rewrite rules need them, for example only the selected
branch of `if`.

A rewriter is split into a part that threads can share and a context:

- The trait `RewriteEngine` is renamed to `Rewriter`.
- The rewriters implement the new trait `InnerRewriter` instead, whose `rewrite`
  takes a context made by `create_context`. Use
  `BoundRewriter::new(&rewriter, &mut context)` where a `RewriteEngine` was used
  before.
- The trait `Enumerator` has an associated `Context`, and `decide` takes it.
- `DataRewriter` and the enum `Rewriter`, now called `RewriterKind`, are moved to
  the `merc_rewriter` crate, together with the feature `clap`.

All rewriters now apply functions that are given as a value: lambdas, variables and symbols with a
curried left-hand side. They also rewrite where clauses, and use rules with binders and where
clauses in the right-hand side and the conditions. The module `higher_order` has what they share.
Function updates are brought into a normal form.

The `SabreRewriter` can be used for the rules of a typed mCRL2 specification. It constructs the set
automaton while it rewrites, since the complete automaton of such a specification is too large. It
also evaluates machine numbers natively, and decides quantifiers with an `Enumerator`, given with
`SabreRewriter::with_enumerator`. `SabreRewriter` and `SabreContext` therefore have the enumerator as
a type parameter.

- `RewriteSpecification::native_symbols` returns a `NativeOperation` for every symbol.
- `is_supported_rule` no longer excludes rules for their right-hand side or conditions. Use
  `is_first_order_rule` in addition to select the rules without binders, where clauses and applied
  variables.
- `Transition`, the type of the transitions of a `SetAutomaton`, is exported.
- The module `strategies` has the strategies and compiled rules of the `JittyRewriter`.

`RewritingStatistics` is replaced by `RewriteMetrics`, which is only gathered
with the feature `metrics`.

### 3.0.0

The `InnermostRewriter` can now rewrite terms containing binders, such as
lambdas and quantifiers. Quantifiers are decided by an `Enumerator`, given with
`InnermostRewriter::with_enumerator`, of which the `merc_enumerate` crate
provides an implementation.

Other additions:

- `RewriteEngine::rewrite_with` rewrites a term under a substitution, given by
  the `RewriteSubstitution` trait, of which the replacements are already in
  normal form.

Fixed the `SabreRewriter` rewriting infinitely for non-linear rules such as
`eq(x, x) -> true`, and fixed the set automaton construction not terminating
for some sets of rewrite rules.

## Safety

This crate contains minimal `unsafe` code, but modules that don't use `unsafe` code
are clearly marked as such.

## Related work

The Set Automaton Based Rewrite Engine (abbreviated Sabre) was first described
in the following article:

  > "Term Rewriting Based On Set Automaton Matching". Mark Bouwman, Rick Erkens. [DOI](https://arxiv.org/abs/2202.08687).

The Set automaton construction that is used for matching is based on the following article:
  
 > "Erkens, R., Groote, J.F. (2021). A Set Automaton to Locate All Pattern Matches in a Term". In: Cerone, A., Ölveczky, P.C. (eds) Theoretical Aspects of Computing – ICTAC 2021. ICTAC 2021. Lecture Notes in Computer Science, vol 12819. Springer, Cham. [DOI](https://doi.org/10.1007/978-3-030-85315-0_5)

## Authors

The original `sabre` crate was implemented by Mark Bouwman, with theoretical contributions by Rick Erkens and Jan Friso Groote. This version has been adapted to use the `merc_aterm` crate for the term representation, by Maurice Laveaux.

## Minimum Supported Rust Version

We do not maintain an official minimum supported rust version (MSRV), and it may be upgraded at any time when necessary.

## License

All MERC crates are licensed under the `BSL-1.0` license. See the [LICENSE](https://raw.githubusercontent.com/MERCorg/merc/refs/heads/main/LICENSE) file in the repository root for more information.