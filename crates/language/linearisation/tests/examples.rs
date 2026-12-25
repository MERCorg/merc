//! Compares the linearisation of example specifications with the mCRL2 toolset, up to strong
//! bisimilarity of their state spaces, see `run_example`. The models are the examples that the FFI
//! explorer is compared on.
//!
//! Every model is also run in the *pass-through* mode, which checks the harness and the binary
//! `.lps` format without the linearisation.
//!
//! The state space of `onebit` has 81 920 states, more than [common::MAX_STATES], so it has a
//! bound of its own.

mod common;

use test_case::test_case;

use common::Bound;
use common::pass_through_example;
use common::run_example;

#[test_case("examples/mCRL2/academic/abp/abp.mcrl2", Bound::MustNotBeReached ; "abp")]
#[test_case("examples/mCRL2/academic/allow/allow.mcrl2", Bound::MustNotBeReached ; "allow")]
#[test_case("examples/mCRL2/academic/block/block.mcrl2", Bound::MustNotBeReached ; "block")]
#[test_case("examples/mCRL2/academic/cabp/cabp.mcrl2", Bound::MustNotBeReached ; "cabp")]
#[test_case("examples/mCRL2/academic/dining/dining3.mcrl2", Bound::MustNotBeReached ; "dining3")]
#[test_case("examples/mCRL2/academic/onebit/onebit.mcrl2", Bound::Within(100_000) ; "onebit")]
#[test_case("examples/mCRL2/academic/par/par.mcrl2", Bound::MustNotBeReached ; "par")]
#[cfg_attr(miri, ignore)]
fn example(path: &str, bound: Bound) {
    pass_through_example(path, bound);
    run_example(path, bound);
}
