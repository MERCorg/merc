use merc_process::ProcessSpecification;
use merc_syntax::insert_ill_typed_expression;
use merc_syntax::random_process_specification;
use merc_syntax::replace_random_expression;
use merc_utilities::random_test;
use rand::RngExt;

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn random_process_specification_with_data_specification_type_checks() {
    random_test(100, |rng| {
        let equation_count = rng.random_range(1..=3usize);
        let depth = rng.random_range(1..=3usize);
        let use_integers = rng.random_bool(0.5);

        let spec = random_process_specification(rng, 2, 1, equation_count, depth, use_integers);
        if let Err(error) = ProcessSpecification::from_untyped(spec.clone()) {
            panic!("expected the random process specification to type check:\n{spec}\nerror: {error}");
        }
    });
}

/// An expression without a type is reported wherever it occurs in a process specification.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn random_ill_typed_process_specification_is_rejected() {
    random_test(100, |rng| {
        let mut spec = random_process_specification(rng, 2, 2, 2, 2, true);
        if insert_ill_typed_expression(rng, &mut spec) {
            let text = spec.to_string();
            assert!(
                ProcessSpecification::from_untyped(spec).is_err(),
                "expected the specification to be rejected:\n{text}"
            );
        }
    });
}

/// The type checker accepts or rejects a process specification in which random expressions are replaced by others, and
/// does not panic.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn random_mutated_process_specification_is_type_checked() {
    let mut accepted = 0;
    let iterations = 100;
    random_test(iterations, |rng| {
        let mut spec = random_process_specification(rng, 2, 2, 2, 2, true);
        for _ in 0..rng.random_range(1..=3) {
            replace_random_expression(rng, &mut spec);
        }
        accepted += usize::from(ProcessSpecification::from_untyped(spec).is_ok());
    });
    assert!(
        (1..iterations).contains(&accepted),
        "both outcomes occur, but {accepted} were accepted"
    );
}
