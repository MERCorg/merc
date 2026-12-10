# Overview

This crate implements the transformations of the parameters of a parameterised
equation system once, for every kind of system of the
[mCRL2](https://www.mcrl2.org/) toolset: a linear process (LPS), a
parameterised Boolean equation system (PBES) and a parameterised real equation
system (PRES).

A kind of system implements [ParameterisedSystem], which presents every
equation as the data expressions it observes and the instantiations of
equations it contains, each with the guards and bound variables on its path.
`merc_lps` implements it for a `LinearProcessSpecification`, which has a single
equation, and `merc_pbes` for an `IndexedPbes`. The transformations are:

- [instantiate_global_variables], which replaces every global variable by a
  representative of its sort;
- [remove_unused_global_variables], which removes the global variables that do
  not occur;
- [eliminate_constant_parameters], as mCRL2's `lpsconstelm`, `pbesconstelm` and
  `presconstelm`, which replaces the parameters that have the same value in
  every reachable instantiation;
- [remove_unused_parameters], as mCRL2's `lpsparelm`, `pbesparelm` and
  `presparelm`, which removes the parameters that the observed data does not
  depend on.

## Usage

The transformations are generic over the system, and change it in place.

```rust
use merc_equations::ParameterisedSystem;
use merc_equations::eliminate_constant_parameters;
use merc_equations::remove_unused_parameters;
use merc_sabre::RewriteEngine;

/// Removes the constant parameters of `system`, and then the ones that do not
/// influence its behaviour or solution.
fn simplify<S: ParameterisedSystem, R: RewriteEngine>(system: &mut S, rewriter: &mut R) {
    let constants = eliminate_constant_parameters(system, rewriter);
    let unused = remove_unused_parameters(system);
    for (equation, (constants, unused)) in constants.iter().zip(&unused).enumerate() {
        println!("equation {equation}: {} constant, {} unused", constants.len(), unused.len());
    }
}
```

## Safety

This crate contains no unsafe code.

## Minimum Supported Rust Version

We do not maintain an official minimum supported rust version (MSRV), and it may be upgraded at any time when necessary.

## License

All MERC crates are licensed under the `BSL-1.0` license. See the [LICENSE](https://raw.githubusercontent.com/MERCorg/merc/refs/heads/main/LICENSE) file in the repository root for more information.
