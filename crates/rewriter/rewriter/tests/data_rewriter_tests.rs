//! Tests that the data rewriter gives the normal forms of the engine it wraps, decides quantifiers
//! and enumerates solutions, for every kind that supports it.

use std::collections::HashSet;
use std::ops::ControlFlow;

use merc_data::BinderType;
use merc_data::DataAbstraction;
use merc_data::DataExpression;
use merc_data::DataVariable;
use merc_data::Mcrl2DataSpecification;
use merc_enumerate::Outcome;
use merc_lowering::add_expression_sorts;
use merc_lowering::lower_data_specification;
use merc_lowering::lower_expression;
use merc_rewriter::DataRewriter;
use merc_rewriter::InnerDataRewriter;
use merc_rewriter::RewriterKind;
use merc_sabre::BoundRewriter;
use merc_sabre::InnerRewriter;
use merc_sabre::InnermostRewriter;
use merc_sabre::JittyRewriter;
use merc_sabre::NaiveRewriter;
use merc_sabre::RewriteSpecification;
use merc_sabre::Rewriter;
use merc_sabre::test_utility::assert_contexts_are_independent;
use merc_sabre::test_utility::create_rewrite_rule;
use merc_sabre::utilities::SliceSubstitution;
use merc_syntax::ComplexSort;
use merc_syntax::DataExpr;
use merc_syntax::DataExprBinaryOp;
use merc_syntax::Sort;
use merc_syntax::SortExpression;
use merc_syntax::SortExpressionKind;
use merc_syntax::SourceMap;
use merc_syntax::UntypedDataSpecification;
use merc_syntax::random_finite_data_specification;
use merc_syntax::random_value_expression;
use merc_typecheck::DataSpecification;
use merc_typecheck::NumberEncoding;
use merc_utilities::random_test;
use rand::Rng;
use rand::RngExt;
use rand::seq::IndexedRandom;

/// The kinds that decide quantifiers.
const DECIDING: [RewriterKind; 2] = [RewriterKind::Innermost, RewriterKind::Jitty];

/// Returns the lowered specification, and the definitions of its constants `goal0`, `goal1`, etc.
fn lower_goals(untyped: UntypedDataSpecification) -> (Mcrl2DataSpecification, Vec<DataExpression>) {
    let data_spec = lower_data_specification(&DataSpecification::from_untyped(untyped).unwrap());
    let goals = data_spec
        .equations()
        .iter()
        .filter(|equation| {
            let lhs = equation.lhs().protect();
            lhs.try_data_function_symbol()
                .is_some_and(|symbol| symbol.name().value().starts_with("goal"))
        })
        .map(|equation| equation.rhs().protect())
        .collect();
    (data_spec, goals)
}

/// Returns a random specification with ten terms to rewrite.
fn random_goals<R: Rng>(rng: &mut R) -> (Mcrl2DataSpecification, Vec<DataExpression>) {
    let mut untyped = random_finite_data_specification(rng);
    let declared = SortExpressionKind::Reference(untyped.sort_declarations[0].identifier.clone());
    let mut sorts: Vec<SortExpression> = [Sort::Bool, Sort::Pos, Sort::Nat, Sort::Int, Sort::Real]
        .map(|sort| SortExpressionKind::Simple(sort).into())
        .to_vec();
    sorts.push(declared.into());
    sorts.extend(
        sorts
            .clone()
            .into_iter()
            .map(|sort| SortExpressionKind::Complex(ComplexSort::List, Box::new(sort)).into()),
    );
    for index in 0..10 {
        let mut sort = sorts.choose(rng).expect("there are sorts").clone();
        let mut value = random_value_expression(rng, &untyped, &sort, &[], 3);
        if rng.random_bool(0.5) {
            let other = random_value_expression(rng, &untyped, &sort, &[], 3);
            let operators = [DataExprBinaryOp::Equal, DataExprBinaryOp::LessEqual];
            value = DataExpr::binary(operators.choose(rng).expect("not empty").clone(), value, other);
            sort = SortExpressionKind::Simple(Sort::Bool).into();
        }
        untyped.define(&format!("goal{index}"), Vec::new(), sort, value);
    }
    let (data_spec, terms) = lower_goals(untyped);
    assert_eq!(terms.len(), 10);
    (data_spec, terms)
}

/// Asserts that the data rewriter for `kind` agrees with `engine` on `terms`.
fn assert_agrees<R: Rewriter>(
    kind: RewriterKind,
    data_spec: &Mcrl2DataSpecification,
    engine: &mut R,
    terms: &[DataExpression],
) {
    let mut rewriter = DataRewriter::new(kind, data_spec).unwrap();
    for term in terms {
        assert_eq!(rewriter.rewrite(term), engine.rewrite(term), "{kind:?} on {term}");
    }
}

/// Every interpreted kind rewrites as the engine it wraps.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_random_rewriters_agree_with_their_engine() {
    random_test(3, |rng| {
        let (data_spec, terms) = random_goals(rng);
        let spec = RewriteSpecification::from_data_specification(&data_spec);

        let naive = NaiveRewriter::new(&spec);
        assert_agrees(
            RewriterKind::Naive,
            &data_spec,
            &mut BoundRewriter::new(&naive, &mut naive.create_context()),
            &terms,
        );
        let innermost = InnermostRewriter::new(&spec);
        let mut innermost_context = innermost.create_context();
        let mut innermost = BoundRewriter::new(&innermost, &mut innermost_context);
        assert_agrees(RewriterKind::Innermost, &data_spec, &mut innermost, &terms);
        let jitty = JittyRewriter::new(&spec);
        let mut jitty_context = jitty.create_context();
        let mut jitty = BoundRewriter::new(&jitty, &mut jitty_context);
        assert_agrees(RewriterKind::Jitty, &data_spec, &mut jitty, &terms);
    });
}

/// The compiling rewriter agrees with the innermost rewriter. Every iteration compiles a crate.
#[cfg(feature = "compiling")]
#[test]
#[cfg_attr(miri, ignore)] // Compiles a crate
fn test_random_compiling_rewriter_agrees_with_innermost() {
    random_test(1, |rng| {
        let (data_spec, terms) = random_goals(rng);
        let innermost = InnermostRewriter::new(&RewriteSpecification::from_data_specification(&data_spec));
        let mut context = innermost.create_context();
        let mut innermost = BoundRewriter::new(&innermost, &mut context);
        assert_agrees(RewriterKind::InnermostCompiling, &data_spec, &mut innermost, &terms);
    });
}

/// Every kind can be built from rules only. This includes Sabre, for which building the set automaton
/// of the system defined equations takes too long.
#[test]
#[cfg_attr(miri, ignore)] // Building the strategies uses bitvec, which violates Stacked Borrows.
fn test_rewriters_from_rules() {
    let spec = RewriteSpecification::new(vec![
        create_rewrite_rule("plus(x, zero)", "x", &["x"]).unwrap(),
        create_rewrite_rule("plus(x, s(y))", "s(plus(x, y))", &["x", "y"]).unwrap(),
    ]);
    let term = |input: &str| DataExpression::from_string(input).unwrap();

    for kind in [
        RewriterKind::Naive,
        RewriterKind::Innermost,
        RewriterKind::Jitty,
        RewriterKind::Sabre,
    ] {
        let rewriter = InnerDataRewriter::from_rules(kind, &spec).unwrap();
        let mut rewriter = DataRewriter::from(rewriter);
        let result = rewriter.rewrite(&term("plus(s(zero), s(s(zero)))"));
        assert_eq!(result, term("s(s(s(zero)))"), "{kind:?}");
    }
}

/// Quantifiers with the value that they have by definition.
const QUANTIFIERS: [(&str, bool); 8] = [
    ("exists n: Nat . n == 3", true),
    ("forall n: Nat . n < 5", false),
    ("exists b: Bool . b && !b", false),
    ("forall b: Bool . b || !b", true),
    ("exists n: Nat . n < 4 && (exists m: Nat . m + m == n && m > 0)", true),
    ("forall b: Bool . exists c: Bool . b == c", true),
    ("exists c: Bool . forall b: Bool . b == c", false),
    ("!(exists p: Pos . p < 1) && (exists p: Pos . p == 1)", true),
];

/// The innermost and jitty kinds decide quantifiers, and also when threads share the rewriter.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_quantifiers_are_decided() {
    let text: String = QUANTIFIERS
        .iter()
        .enumerate()
        .map(|(index, (expression, _))| format!("map goal{index}: Bool; eqn goal{index} = {expression};\n"))
        .collect();
    let (data_spec, terms) = lower_goals(UntypedDataSpecification::parse(&text).unwrap());

    for kind in DECIDING {
        let mut rewriter = DataRewriter::new(kind, &data_spec).unwrap();
        for ((expression, expected), term) in QUANTIFIERS.iter().zip(&terms) {
            let result = rewriter.rewrite(term);
            assert_eq!(
                result,
                DataExpression::bool_literal(*expected),
                "{kind:?} on {expression}"
            );
        }

        assert_contexts_are_independent(&InnerDataRewriter::new(kind, &data_spec).unwrap(), &terms, 4);
    }
}

/// The solutions are enumerated also when deciding the body takes a search of its own, and the
/// rewriter that the consumer gets decides quantifiers as well.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_enumerate_solutions_of_a_body_with_a_quantifier() {
    let text = "map goal0: Nat -> Bool; eqn goal0 = lambda n: Nat . n < 7 && exists m: Nat . m <= n && m + m == n;";
    let (data_spec, lambdas) = lower_goals(UntypedDataSpecification::parse(text).unwrap());
    let lambda = DataAbstraction::from(lambdas[0].clone());
    let variables: Vec<DataVariable> = lambda.variables().into_iter().collect();
    let body: DataExpression = lambda.body().protect();

    for kind in DECIDING {
        let mut rewriter = DataRewriter::new(kind, &data_spec).unwrap();

        let mut solutions = Vec::new();
        let outcome: Outcome = rewriter.enumerate(&variables, &body, |_, _, solution| {
            solutions.push(solution.values()[0].to_string());
            ControlFlow::Continue(())
        });
        assert!(matches!(outcome, Outcome::Exhausted), "{kind:?} gives {outcome:?}");
        assert_eq!(
            solutions.len(),
            4,
            "0, 2, 4 and 6 are the solutions, {kind:?} gives {solutions:?}"
        );

        // The body is true for every solution.
        let outcome = rewriter.enumerate(&variables, &body, |rewriter, context, solution| {
            let sigma = SliceSubstitution::new(&variables, solution.values());
            ControlFlow::Break(rewriter.rewrite_with(context, &body, &sigma))
        });
        match outcome {
            Outcome::Stopped(value) => assert_eq!(value, DataExpression::bool_literal(true)),
            outcome => panic!("the first solution stops the search, {kind:?} gives {outcome:?}"),
        }
    }
}

/// A consumer can start a search over the same variables, of a finite and an infinite sort, for every
/// solution of the outer one.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_nested_enumeration_finds_all_pairs() {
    let text = "map goal0: Bool # Nat -> Bool; eqn goal0 = lambda b: Bool, n: Nat . n < 3 && (b || n < 2);";
    let (data_spec, lambdas) = lower_goals(UntypedDataSpecification::parse(text).unwrap());
    let lambda = DataAbstraction::from(lambdas[0].clone());
    let variables: Vec<DataVariable> = lambda.variables().into_iter().collect();
    let body: DataExpression = lambda.body().protect();

    for kind in DECIDING {
        let mut pairs = Vec::new();
        let outcome: Outcome =
            DataRewriter::new(kind, &data_spec)
                .unwrap()
                .enumerate(&variables, &body, |rewriter, context, outer| {
                    let outcome: Outcome = rewriter.enumerate(context, &variables, &body, |_, inner| {
                        pairs.push([outer.values().to_vec(), inner.values().to_vec()]);
                        ControlFlow::Continue(())
                    });
                    assert!(matches!(outcome, Outcome::Exhausted), "{kind:?} gives {outcome:?}");
                    ControlFlow::Continue(())
                });
        assert!(matches!(outcome, Outcome::Exhausted), "{kind:?} gives {outcome:?}");

        assert_eq!(pairs.len(), 25, "5 solutions for each of the 5, with {kind:?}");
        let distinct: HashSet<_> = pairs.into_iter().collect();
        assert_eq!(distinct.len(), 25, "a pair is reported twice with {kind:?}");
    }
}

/// Without a data specification there are no sorts to enumerate, so a quantifier stays.
#[test]
fn test_quantifiers_are_left_without_a_data_specification() {
    let x = DataVariable::new("x");
    let quantifier: DataExpression =
        DataAbstraction::new(BinderType::Exists, std::slice::from_ref(&x), x.clone().into()).into();

    for kind in DECIDING {
        let mut rewriter =
            DataRewriter::from(InnerDataRewriter::from_rules(kind, &RewriteSpecification::new(vec![])).unwrap());
        assert_eq!(rewriter.rewrite(&quantifier), quantifier, "{kind:?}");
    }
}

/// Type checks the `expressions` against the specification `source`, adds their sorts to it, and
/// returns their normal forms.
fn normal_forms_of_standalone(
    kind: RewriterKind,
    source: &str,
    expressions: &[String],
    encoding: NumberEncoding,
) -> Vec<DataExpression> {
    let untyped = UntypedDataSpecification::parse(source).unwrap();
    let mut typed = DataSpecification::from_untyped_with(untyped, encoding, &mut SourceMap::new()).unwrap();
    let terms: Vec<DataExpression> = expressions
        .iter()
        .map(|expression| {
            let checked = typed
                .typecheck_expression(&DataExpr::parse(expression).unwrap())
                .unwrap();
            lower_expression(&typed, &checked)
        })
        .collect();
    add_expression_sorts(&mut typed, &terms).unwrap();
    let data_spec = lower_data_specification(&typed);
    let mut rewriter = DataRewriter::new(kind, &data_spec).unwrap();
    terms.iter().map(|term| rewriter.rewrite(term)).collect()
}

/// Asserts that every one of the `expressions` is rewritten to `true`.
fn assert_standalone_hold(source: &str, expressions: &[&str], encoding: NumberEncoding) {
    let expressions: Vec<String> = expressions.iter().map(|expression| expression.to_string()).collect();
    for kind in DECIDING {
        let results = normal_forms_of_standalone(kind, source, &expressions, encoding);
        for (expression, result) in expressions.iter().zip(results) {
            assert_eq!(
                result,
                DataExpression::bool_literal(true),
                "{expression} with {kind:?} and {encoding:?}"
            );
        }
    }
}

/// An expression is evaluated when the specification does not use its sorts.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_standalone_expression_with_unused_sorts_is_evaluated() {
    for encoding in [NumberEncoding::Binary, NumberEncoding::MachineWord] {
        assert_standalone_hold(
            "map f: Bool; eqn f = true;",
            &["3 == 3", "[1] ++ [2] == [1, 2]", "{1} == {1}", "#[true, false] == 2"],
            encoding,
        );
    }
}

/// The equations are those of the given number encoding, also when the numbers of the expression
/// do not determine it: `@c1` occurs in both encodings.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_standalone_expression_uses_the_given_encoding() {
    let results = normal_forms_of_standalone(
        RewriterKind::Innermost,
        "map f: Bool;",
        &["1 + 1".to_string()],
        NumberEncoding::Binary,
    );
    assert_eq!(results[0].to_string(), "@cDub(false, @c1)");
}

/// The recognisers, projections and comparisons of structured sorts, named or not, and the
/// equations of the user are available to the expression.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_standalone_expression_over_structured_sorts_is_evaluated() {
    assert_standalone_hold(
        "sort A = Nat; D = struct d1(p: A, q: struct e1 | e2)?r1 | d2?r2;
         map g: D; h: struct u | v;
         eqn g = d1(3, e1);",
        &[
            "p(g) == 3",
            "q(g) == e1",
            "r1(g) && !r2(g)",
            "g != d2",
            "[g, d2] . 1 == d2",
            "[e1] != [e2]",
            "[h] == [h]",
        ],
        NumberEncoding::Binary,
    );
}

/// A structured sort that is only non-empty because of a separately declared constructor does not
/// prevent an expression from being evaluated.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_standalone_expression_with_constructor_outside_the_structured_sort() {
    assert_standalone_hold(
        "sort D = struct c(D); cons e: D;",
        &["e == e", "c(e) == c(e)", "#[e, c(e)] == 2"],
        NumberEncoding::Binary,
    );
}

/// An expression has the same normal form as when an equation of the specification contains it.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_random_standalone_expression_agrees_with_specification() {
    random_test(3, |rng| {
        let mut goals = UntypedDataSpecification::default();
        let bool_sort: SortExpression = SortExpressionKind::Simple(Sort::Bool).into();
        let list_sort: SortExpression =
            SortExpressionKind::Complex(ComplexSort::List, Box::new(bool_sort.clone())).into();
        let mut expressions = Vec::new();
        for index in 0..20 {
            let [lhs, rhs] = [(); 2].map(|_| {
                let elements: Vec<String> = (0..rng.random_range(1..4))
                    .map(|_| {
                        random_value_expression(rng, &UntypedDataSpecification::default(), &bool_sort, &[], 2)
                            .to_string()
                    })
                    .collect();
                format!("[{}]", elements.join(", "))
            });
            let expression = format!("{lhs} ++ {rhs}");
            let body = DataExpr::parse(&expression).unwrap();
            goals.define(&format!("goal{index}"), Vec::new(), list_sort.clone(), body);
            expressions.push(expression);
        }
        let (data_spec, terms) = lower_goals(goals);
        assert_eq!(terms.len(), expressions.len());
        for kind in DECIDING {
            let mut rewriter = DataRewriter::new(kind, &data_spec).unwrap();
            let expected: Vec<DataExpression> = terms.iter().map(|term| rewriter.rewrite(term)).collect();
            assert_eq!(
                normal_forms_of_standalone(kind, "map f: Bool;", &expressions, NumberEncoding::default()),
                expected,
                "{expressions:?} with {kind:?}"
            );
        }
    });
}
