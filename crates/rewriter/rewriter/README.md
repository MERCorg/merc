# Overview

Rewrites the data expressions of an mCRL2 data specification to normal form, with a rewrite engine
that is selected at run time, and enumerates the solutions of conditions.

This crate combines the engines of `merc_sabre`, the compiling rewriter of `merc_sabre-compiling`
(with the feature `compiling`) and the enumerator of `merc_enumerate`. The innermost, jitty and Sabre
engines use the enumerator to decide quantifiers, up to the default limits of the enumerator.

## Usage

A `DataRewriter` is constructed from a data specification, and is used on a single thread.

```rust
use merc_data::DataExpression;
use merc_data::Mcrl2DataSpecification;
use merc_rewriter::DataRewriter;
use merc_rewriter::RewriterKind;
use merc_sabre::Rewriter;

let mut rewriter = DataRewriter::new(RewriterKind::Jitty, &Mcrl2DataSpecification::default()).unwrap();
let term = DataExpression::bool_literal(true);
assert_eq!(rewriter.rewrite(&term), term);
```

Threads can share an `InnerDataRewriter` by reference. What changes while rewriting is in a
`DataRewriterContext`, of which every thread creates its own.

```rust
use merc_data::DataExpression;
use merc_data::Mcrl2DataSpecification;
use merc_rewriter::InnerDataRewriter;
use merc_rewriter::RewriterKind;
use merc_sabre::InnerRewriter;

let rewriter = InnerDataRewriter::new(RewriterKind::Innermost, &Mcrl2DataSpecification::default()).unwrap();
let term = DataExpression::bool_literal(true);

std::thread::scope(|scope| {
    for _ in 0..2 {
        scope.spawn(|| {
            let mut context = rewriter.create_context();
            assert_eq!(rewriter.rewrite(&mut context, &term), term);
        });
    }
});
```

## Changelog

### 1.0.0

Initial release.
