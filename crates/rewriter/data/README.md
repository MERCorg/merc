# Overview

This crate defines a higher level representation of data expressions on top of
the first-order terms as provided by the `merc_aterm` crate. This is done by
introducing dedicated function symbols that are used as recognisers for various
types of data expressions, such as (sorted) variables, function applications,
abstractions (lambdas), and quantifiers. 

We use the same representation for data expressions as used in the
[mCRL2](https://mcrl2.org) toolset, since the choice for these function symbols
is rather arbitrary. In the future one could consider adding traits for data
expressions to make the representation independent of the actual representation,
but this has not been done yet.

Data expressions are typically sorted (or typed), and these sorts are represented
by `SortExpression`s. Like the data expressions themselves, a `SortExpression` is a
thin wrapper around a `merc_aterm` term. For rewriting purposes the types are not
important, so we can also represent untyped data expressions, which can (easily) be
constructed from terms as shown below.

This crate also demonstrates how to define higher-level structure on top of the
first-order terms provided by `merc_aterm`.

```rust
use ahash::AHashSet;

use merc_aterm::ATerm;
use merc_data::to_untyped_data_expression;

let term = ATerm::from_string("f(a, g(x))").unwrap();

// Consider 'x' as a variable, and everything else as function applications (or constants)
let data_expr = to_untyped_data_expression(term, Some(&AHashSet::from_iter(["x".to_string()])));
```

## Changelog

### 4.0.0

Added `NativeOperation`, the operations that rewriters evaluate in code, and the terms of structured
sorts (`StructuredSort`).

### 3.0.0

The placeholder `DataSpecification` has been replaced by
`Mcrl2DataSpecification`, which stores the sorts, aliases, constructors,
mappings and equations of an mCRL2 data specification. It can be read from and
written to the binary ATerm format.

Added `DataExpression::kind`, which returns a `DataExpressionKind` to match on
the different kinds of data expressions. Data expressions can be traversed with
the `TermTraverse` methods of `DataExpressionRef`, such as `visit_with`. Added constructors for
the boolean connectives (e.g. `DataExpression::and`), the standard sorts (e.g.
`SortExpression::nat`), evaluation of machine word operations with
`try_evaluate_machine_word`.

## Safety

This crate contains no unsafe code.

## Minimum Supported Rust Version

We do not maintain an official minimum supported rust version (MSRV), and it may be upgraded at any time when necessary.

## License

All MERC crates are licensed under the `BSL-1.0` license. See the [LICENSE](https://raw.githubusercontent.com/MERCorg/merc/refs/heads/main/LICENSE) file in the repository root for more information.