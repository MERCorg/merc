use std::convert::Infallible;
use std::ops::ControlFlow;

use merc_pbes::Pbes;
use merc_pbes::PbesSpecification;
use merc_syntax::FinitePbesConfig;
use merc_syntax::PbesExpr;
use merc_syntax::PbesExprBinaryOp;
use merc_syntax::PbesExprKind;
use merc_syntax::Traverse;
use merc_syntax::insert_ill_typed_expression;
use merc_syntax::random_finite_data_specification;
use merc_syntax::random_finite_pbes;
use merc_syntax::random_pbes;
use merc_syntax::replace_random_expression;
use merc_utilities::Step;
use merc_utilities::Visit;
use merc_utilities::random_test;
use rand::RngExt;

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn random_pbes_with_data_specification_type_checks() {
    random_test(100, |rng| {
        let equation_count = rng.random_range(1..=3usize);
        let atom_count = rng.random_range(1..=3usize);
        let propvar_count = rng.random_range(0..=2usize);
        let use_quantifiers = rng.random_bool(0.5);
        let use_integers = rng.random_bool(0.5);

        let pbes = random_pbes(
            rng,
            2,
            1,
            equation_count,
            atom_count,
            propvar_count,
            use_quantifiers,
            use_integers,
        );
        if let Err(error) = PbesSpecification::from_untyped(pbes.clone()) {
            panic!("expected the random PBES to type check:\n{pbes}\nerror: {error}");
        }
    });
}

/// Whether `formula` contains an instantiation.
fn has_instantiation(formula: &PbesExpr) -> bool {
    formula
        .visit_with((), |node, ()| -> Visit<Infallible, (), (), Infallible> {
            Ok(match node.node {
                PbesExprKind::PropVarInst(_) => ControlFlow::Break(()),
                _ => ControlFlow::Continue(Step::Into(())),
            })
        })
        .expect("the visit cannot fail")
        .is_some()
}

/// The PBESs of [random_finite_pbes] type check, are monotone and, when asked for, normalised.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn random_finite_pbes_type_checks_and_is_monotone() {
    random_test(100, |rng| {
        let data = random_finite_data_specification(rng);
        let config = FinitePbesConfig {
            variables: &["a", "b", "c", "d"],
            equations: &["X0", "X1", "X2"],
            depth: 3,
            normalised: rng.random_bool(0.5),
        };
        let pbes = random_finite_pbes(rng, &data, &config);

        for equation in &pbes.equations {
            let mut scope: Vec<&str> = equation
                .variable
                .parameters
                .iter()
                .map(|parameter| parameter.identifier.as_str())
                .collect();
            let _: Option<()> = equation
                .formula
                .visit_scoped(
                    (),
                    &mut scope,
                    |node, (), scope| -> Visit<Infallible, (), (), Infallible> {
                        match &node.node {
                            PbesExprKind::Negation(operand)
                            | PbesExprKind::Binary {
                                op: PbesExprBinaryOp::Implies,
                                lhs: operand,
                                ..
                            } => {
                                assert!(!config.normalised, "a normalised formula has a '!' or '=>':\n{pbes}");
                                assert!(!has_instantiation(operand), "the PBES is not monotone:\n{pbes}");
                            }
                            PbesExprKind::Quantifier { variables, .. } => {
                                for variable in variables {
                                    let name = variable.identifier.as_str();
                                    assert!(
                                        !config.normalised || !scope.contains(&name),
                                        "a normalised formula rebinds '{name}':\n{pbes}"
                                    );
                                    scope.push(name);
                                }
                            }
                            _ => {}
                        }
                        Ok(ControlFlow::Continue(Step::Into(())))
                    },
                    |node, (), scope| {
                        if let PbesExprKind::Quantifier { variables, .. } = &node.node {
                            scope.truncate(scope.len() - variables.len());
                        }
                    },
                )
                .expect("the visit cannot fail");
        }

        if let Err(error) = PbesSpecification::from_untyped(pbes.clone()) {
            panic!("expected the random PBES to type check:\n{pbes}\nerror: {error}");
        }
    });
}

/// An expression without a type is reported wherever it occurs in a PBES.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn random_ill_typed_pbes_is_rejected() {
    random_test(100, |rng| {
        let mut pbes = random_pbes(rng, 2, 2, 2, 3, 2, true, true);
        if insert_ill_typed_expression(rng, &mut pbes) {
            let text = pbes.to_string();
            assert!(
                PbesSpecification::from_untyped(pbes).is_err(),
                "expected the PBES to be rejected:\n{text}"
            );
        }
    });
}

/// A PBES in which random expressions are replaced by others is rejected, or gives a well typed PBES.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn random_mutated_pbes_is_rejected_or_well_typed() {
    let mut accepted = 0;
    let iterations = 100;
    random_test(iterations, |rng| {
        let mut pbes = random_pbes(rng, 2, 1, 2, 2, 2, true, true);
        for _ in 0..rng.random_range(1..=3) {
            replace_random_expression(rng, &mut pbes);
        }
        let text = pbes.to_string();
        if let Ok(spec) = PbesSpecification::from_untyped(pbes) {
            accepted += 1;
            assert_eq!(
                Pbes::from_specification(&spec).check_well_typed(),
                Ok(()),
                "for\n{text}"
            );
        }
    });
    assert!(
        (1..iterations).contains(&accepted),
        "both outcomes occur, but {accepted} were accepted"
    );
}
