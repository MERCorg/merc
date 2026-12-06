# Overview

 > ⚠️ **important** This is an internal crate and is not intended for public use.

Internal MERC crate that provides a safe interface to the list decision diagram
(LDD, or MDD) operations of [Sylvan](https://github.com/trolando/sylvan), based
on the `sylvan-sys` bindings. It is used to implement the `LddBackend` trait of
`merc_symbolic`.

Sylvan has process-global state: one table of nodes, and one pool of Lace worker
threads. This is reflected in the interface. `Sylvan::initialise` starts the
library once per process and returns a token, and an `Ldd` can only be created
from that token. An `Ldd` is a reference counted root, so it protects its nodes
from garbage collection for as long as it lives.

Every operation runs on a Lace worker, and takes its result under protection
before any garbage collection can run, so an `Ldd` is always valid and can be
shared between threads.

## Safety

This crate contains the unsafe code that is needed to call `sylvan-sys`, and is
the only crate that uses it. The invariants that make the interface safe are:

- Sylvan and Lace are started exactly once per process and never stopped, so
  that every `Ldd` stays valid until the process ends. This is why
  `Sylvan::initialise` ignores the configuration when it is called a second
  time.
- Every Sylvan operation is executed on a Lace worker. Threads submit one at a
  time, because Lace crashes when several external threads submit concurrently.
- An `Ldd` holds a reference in Sylvan's reference table (`lddmc_ref`), taken
  inside the same Lace task that computed it. Garbage collection only starts at
  a safe point inside a Sylvan operation, so the freshly computed node cannot be
  collected before it is referenced.

## Minimum Supported Rust Version

We do not maintain an official minimum supported rust version (MSRV), and it may be upgraded at any time when necessary.

## License

All MERC crates are licensed under the `BSL-1.0` license. See the [LICENSE](https://raw.githubusercontent.com/MERCorg/merc/refs/heads/main/LICENSE) file in the repository root for more information.
