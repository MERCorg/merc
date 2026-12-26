# Overview

The `merc_lps` crate defines the linear process specifications (LPS) of the
mCRL2 toolset, and reads and writes them in its binary `.lps` format.

A linear process is a single process `P(x: D)` whose body is a choice between
summands. An action summand `sum e: E . c -> a(f) . P(g)` is represented by its
summation variables, its condition `c`, its multi-action `a(f)` and the next
state `g`, which has a value for every process parameter. Only these data
expressions are terms of `merc_data`; unlike in mCRL2 the summands, actions and
the process itself are plain Rust values. Stochastic linear processes are not
supported.

A `.lps` file stores only the user defined part of the data specification.
Reading one normalises its sorts and adds the system defined part, so that a
rewriter can be built from the result, and writing leaves that part out again. An
LPS that is lowered from text is normalised and complete in the same way; one that
is built term by term is assumed to be.

The crate also explores the state space of a linear process explicitly,
optionally in parallel, or symbolically, using only the term rewriters and
enumerator of MERC. The explorers accept every well-typed LPS, together with a
rewriter for its data specification, which the caller selects and builds, and a
list of [`LpsTransformation`]s that they apply first. The [`TransformedLps`] that
this gives records what the transformations did. The usual lists, such as [`EXPLICIT_LPS_PREPROCESSING`], instantiate the global variables
and make the exploration faster. The `transformations` module has most of them
as functions from an LPS to an LPS as well.

## Usage

```rust,no_run
use std::fs::File;

use merc_lps::read_lps;
use merc_lps::write_lps;

let lps = read_lps(File::open("abp.lps").unwrap()).unwrap();
for summand in &lps.action_summands {
    println!("{} -> {}", summand.condition, summand.action);
}
write_lps(&lps, File::create("copy.lps").unwrap()).unwrap();
```

A specification that is already linear can also be written as text, which
`LinearProcessSpecification::from_text` parses, type checks and lowers to terms.
Nothing is linearised or simplified:

```rust
use merc_lps::LinearProcessSpecification;

let lps = LinearProcessSpecification::from_text("
    act a: Nat;
    proc P(n: Nat) =
        sum b: Bool . (n < 3) -> a(n) . P(n = if(b, n + 1, 0))
      + (n == 3) -> delta;
    init P(0);
").unwrap();
assert_eq!(lps.action_summands.len(), 1);
assert_eq!(lps.deadlock_summands.len(), 1);
```

The `merc-lps` tool in `tools/lps` exposes the exploration.

## Safety

This crate contains no unsafe code.

## Minimum Supported Rust Version

We do not maintain an official minimum supported rust version (MSRV), and it
may be upgraded at any time when necessary.

## License

All MERC crates are licensed under the `BSL-1.0` license. See the
[LICENSE](https://raw.githubusercontent.com/MERCorg/merc/refs/heads/main/LICENSE)
file in the repository root for more information.
