mod common;

use common::bes::explore;
use common::random::check_random_evidence;
use common::random::random_bes;
use merc_utilities::random_test;

/// The evidence of random BESs is sound, and agrees with a direct solution.
#[test]
#[cfg_attr(miri, ignore)] // Too slow under miri
fn test_random_evidence_is_sound() {
    random_test(5000, |rng| {
        check_random_evidence(&random_bes(rng), explore);
    });
}
