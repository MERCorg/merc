use merc_syntax::IdDecl;
use merc_syntax::SortExpression;
use merc_syntax::SortExpressionKind;
use merc_syntax::insert_ill_typed_expression;
use merc_syntax::random_data_specification;
use merc_syntax::random_value_expression;
use merc_syntax::replace_random_expression;
use merc_typecheck::DataSpecification;
use merc_utilities::Span;
use merc_utilities::random_test;
use rand::RngExt;

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn random_data_specification_type_checks() {
    random_test(100, |rng| {
        let sort_count = rng.random_range(1..=4);
        let spec = random_data_specification(rng, sort_count, 2);
        if let Err(error) = DataSpecification::from_untyped(spec.clone()) {
            panic!("expected the random data specification to type check:\n{spec}\nerror: {error}");
        }
    });
}

/// For every sort of the specification, a random expression over a variable of each sort has that
/// sort: a mapping with the expression as its definition type checks.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn random_value_expression_type_checks_for_every_generated_sort() {
    random_test(100, |rng| {
        let generated = random_data_specification(rng, 3, 2);
        let sorts: Vec<SortExpression> = generated
            .sort_declarations
            .iter()
            .map(|declaration| SortExpressionKind::Reference(declaration.identifier.clone()).into())
            .collect();
        let variables: Vec<IdDecl> = sorts
            .iter()
            .enumerate()
            .map(|(index, sort)| IdDecl::new(format!("v{index}"), sort.clone(), Span::default()))
            .collect();

        let mut spec = generated.clone();
        for (index, sort) in sorts.iter().enumerate() {
            let value = random_value_expression(rng, &generated, sort, &variables, 3);
            spec.define(&format!("g{index}"), variables.clone(), sort.clone(), value);
        }

        if let Err(error) = DataSpecification::from_untyped(spec.clone()) {
            panic!("expected the random values to type check:\n{spec}\nerror: {error}");
        }
    });
}

/// An expression without a type is reported wherever it occurs in a data specification.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn random_ill_typed_data_specification_is_rejected() {
    random_test(100, |rng| {
        let mut spec = random_data_specification(rng, 3, 2);
        if insert_ill_typed_expression(rng, &mut spec) {
            let text = spec.to_string();
            assert!(
                DataSpecification::from_untyped(spec).is_err(),
                "expected the specification to be rejected:\n{text}"
            );
        }
    });
}

/// The type checker accepts or rejects a data specification in which random expressions are replaced by others, and
/// does not panic.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn random_mutated_data_specification_is_type_checked() {
    let mut accepted = 0;
    let iterations = 100;
    random_test(iterations, |rng| {
        let mut spec = random_data_specification(rng, 3, 2);
        for _ in 0..rng.random_range(1..=3) {
            replace_random_expression(rng, &mut spec);
        }
        accepted += usize::from(DataSpecification::from_untyped(spec).is_ok());
    });
    assert!(
        (1..iterations).contains(&accepted),
        "both outcomes occur, but {accepted} were accepted"
    );
}
