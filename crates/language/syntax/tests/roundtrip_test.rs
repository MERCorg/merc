//! Regression tests for parser bugs fixed during the crate review, plus
//! randomized print/parse round-trip (string-fixpoint) property tests.

use std::ops::ControlFlow;

use rand::Rng;
use rand::RngExt;
use rand::seq::IndexedRandom;
use test_case::test_case;

use merc_syntax::ActFrmKind;
use merc_syntax::Assignment;
use merc_syntax::Bound;
use merc_syntax::DataExpr;
use merc_syntax::DataExprBinaryOp;
use merc_syntax::DataExprKind;
use merc_syntax::DataExprUnaryOp;
use merc_syntax::DataExprUpdate;
use merc_syntax::IdDecl;
use merc_syntax::PbesExprKind;
use merc_syntax::ProcExprBinaryOp;
use merc_syntax::ProcessExprKind;
use merc_syntax::Quantifier;
use merc_syntax::RegFrmKind;
use merc_syntax::Sort;
use merc_syntax::SortExpressionKind;
use merc_syntax::StateFrmKind;
use merc_syntax::Traverse;
use merc_syntax::UntypedDataSpecification;
use merc_syntax::UntypedPbes;
use merc_syntax::UntypedPres;
use merc_syntax::UntypedProcessSpecification;
use merc_syntax::UntypedStateFrmSpec;
use merc_syntax::random_lps;
use merc_syntax::random_pbes;
use merc_syntax::random_process_specification;
use merc_utilities::Span;
use merc_utilities::random_test;

/// PBES quantifiers used to panic because `forall`/`exists` were registered as
/// prefix operators but only handled in the postfix closure.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn pbes_quantifiers_parse() {
    let pbes = UntypedPbes::parse("pbes mu X = forall n: Nat . val(n < 3) => exists m: Nat . val(m < n); init X;")
        .expect("PBES with quantifiers should parse");

    let formula = &pbes.equations[0].formula;
    assert!(
        matches!(
            formula.node,
            PbesExprKind::Quantifier { .. } | PbesExprKind::Binary { .. }
        ),
        "unexpected formula: {formula:?}"
    );
}

/// `sum`/`inf`/`sup` state-formula operators used to all collapse to `Bound::Sup`.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn state_formula_bounds_are_distinct() {
    for (input, expected) in [
        ("sum n: Nat . val(n < 3)", Bound::Sum),
        ("inf n: Nat . val(n < 3)", Bound::Inf),
        ("sup n: Nat . val(n < 3)", Bound::Sup),
    ] {
        let spec = UntypedStateFrmSpec::parse(input).expect("state formula should parse");
        match spec.formula.into_node() {
            StateFrmKind::Bound { bound, .. } => assert_eq!(bound, expected, "for input {input:?}"),
            other => panic!("expected a Bound for {input:?}, got {other:?}"),
        }
    }
}

/// The process `<<` (until) operator used to hit `unimplemented!`.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn process_until_operator_parses() {
    let spec = UntypedProcessSpecification::parse("init a << b;").expect("`<<` should parse");
    match spec.init.expect("init present").into_node() {
        ProcessExprKind::Binary { op, .. } => assert_eq!(op, ProcExprBinaryOp::Until),
        other => panic!("expected a binary Until, got {other:?}"),
    }
}

/// A bare `delay` / `yaled` (without `@time`) used to fail to parse.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn bare_delay_and_yaled_parse() {
    assert!(matches!(
        UntypedStateFrmSpec::parse("delay").unwrap().formula.node,
        StateFrmKind::Delay(None)
    ));
    assert!(matches!(
        UntypedStateFrmSpec::parse("yaled").unwrap().formula.node,
        StateFrmKind::Yaled(None)
    ));
    assert!(matches!(
        UntypedStateFrmSpec::parse("delay@(3)").unwrap().formula.node,
        StateFrmKind::Delay(Some(_))
    ));
}

/// The action-formula `@` (timed action) postfix operator used to panic in the Pratt parser: it
/// was registered as a postfix operator (`Rule::ActFrmAt`) but had no `ActFrmKind` variant and no
/// `.map_postfix` handler, so pest's `unwrap()` on the missing mapping crashed.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn action_formula_at_parses() {
    let spec = UntypedStateFrmSpec::parse("<a@3>true").expect("`@` on an action formula should parse");
    let StateFrmKind::Modality { formula, .. } = &spec.formula.node else {
        panic!("expected a modality, got {:?}", spec.formula.node);
    };
    let RegFrmKind::Action(action) = &formula.node else {
        panic!("expected an action formula, got {:?}", formula.node);
    };
    assert!(
        matches!(action.node, ActFrmKind::At { .. }),
        "expected ActFrmKind::At, got {:?}",
        action.node
    );
}

/// The left-merge operator must print as `||_` so that the output reparses.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn left_merge_round_trips() {
    let printed = format!("{}", UntypedProcessSpecification::parse("init a ||_ b;").unwrap());
    assert!(printed.contains("||_"), "left merge should print as ||_: {printed}");
    UntypedProcessSpecification::parse(&printed).expect("printed left merge should reparse");
}

#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn action_formula_at_round_trips() {
    let printed = format!("{}", UntypedStateFrmSpec::parse("<a@3>true").unwrap());
    UntypedStateFrmSpec::parse(&printed).expect("printed `@` action formula should reparse");
}

/// A PRES used the `pbes` keyword, dropped infix operators, and mismatched the
/// constant-multiply rules. Exercise a spec that touches all of those.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn pres_specification_parses() {
    let pres = UntypedPres::parse(
        "pres \
           mu X(n: Nat) = (val(n < 3) => X(n)) && eqinf(X(n)) + val(2) * X(n); \
           nu Y = sup m: Nat . (Y + condsm(Y, Y, Y)); \
         init X(0);",
    )
    .expect("PRES should parse");
    assert_eq!(pres.equations.len(), 2);
}

/// Test that PRES examples print and parse back to the same form.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn pres_examples_print_parse_fixpoint() {
    let examples = [
        "pres mu X = true; init X;",
        "pres mu X = false; init X;",
        "pres mu X = val(1); init X;",
        "pres mu X = Y; nu Y = X; init Y;",
        "pres mu X = eqinf(val(1)); init X;",
        "pres mu X = eqninf(val(1)); init X;",
        "pres mu X = condsm(val(1), val(2), val(3)); init X;",
        "pres mu X = condeq(val(1), val(2), val(3)); init X;",
        "pres mu X = -val(1); init X;",
        "pres mu X = val(2) * val(1); init X;",
        "pres mu X = val(1) * val(2); init X;",
        "pres mu X = val(1) + val(2); init X;",
        "pres mu X = val(1) => val(2); init X;",
        "pres mu X = val(1) || val(2); init X;",
        "pres mu X = val(1) && val(2); init X;",
        "pres mu X(n: Nat) = inf n: Nat . val(n); init X(0);",
        "pres mu X(n: Nat) = sup n: Nat . val(n); init X(0);",
        "pres mu X(n: Nat) = sum n: Nat . val(n); init X(0);",
        "pres \
           mu X(n: Nat) = (val(n < 3) => X(n)) && eqinf(X(n)) + val(2) * X(n); \
           nu Y = sup m: Nat . (Y + condsm(Y, Y, Y)); \
         init X(0);",
    ];

    for input in examples {
        let spec = UntypedPres::parse(input).unwrap_or_else(|e| panic!("failed to parse {input:?}: {e}"));
        let printed = format!("{spec}");
        let reparsed = UntypedPres::parse(&printed)
            .unwrap_or_else(|e| panic!("printed PRES failed to reparse:\n{printed}\nerror: {e}"));
        assert_eq!(
            printed,
            format!("{reparsed}"),
            "PRES print/parse not a fixpoint for input {input:?}"
        );
    }
}

/// `visit_*` must return a `Break` value produced by a nested (non-root) node.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn visitor_breaks_from_nested_node() {
    // The `Y` identifier only appears below the top-level conjunction.
    let spec = UntypedStateFrmSpec::parse("true && (mu X. (X && Y))").unwrap();

    let found = spec.formula.visit(|frm| {
        if let StateFrmKind::Id(name, _) = &frm.node
            && name.node == "Y"
        {
            return ControlFlow::Break(name.node.clone());
        }
        ControlFlow::Continue(())
    });

    assert_eq!(found.as_deref(), Some("Y"), "Break value from a nested node was lost");
}

/// An `EqnSpec` without a `var` declaration section must not emit an empty
/// `var` section when printed. The grammar requires at least one declaration
/// after `var`, so printing an empty `var\n` block produces output that cannot
/// be parsed back.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn eqn_spec_without_variables_no_empty_var_section() {
    let spec = UntypedDataSpecification::parse("eqn true = false;").expect("eqn without var should parse");
    let printed = format!("{spec}");
    assert!(
        !printed.contains("var\n"),
        "empty var section must not be emitted:\n{printed}"
    );
    UntypedDataSpecification::parse(&printed).expect("re-printed form must parse");
}

/// Action declarations with sort arguments used to be printed as `id(s1, s2)`
/// instead of the correct `id: s1 # s2` form. The incorrect form would fail to
/// reparse because the grammar expects a colon-separated sort product.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn act_decl_with_args_prints_colon_hash() {
    let spec = UntypedProcessSpecification::parse("act a: Bool # Nat;")
        .expect("action declaration with sort args should parse");
    let printed = format!("{spec}");
    assert!(
        printed.contains("a: Bool # Nat"),
        "ActDecl with args must use ':' and '#':\n{printed}"
    );
    UntypedProcessSpecification::parse(&printed).expect("printed form must reparse");
}

/// A nullary struct constructor's `?is_foo` recognizer was dropped when printing:
/// `ConstructorDecl::fmt` returned early for the no-`args` case before checking
/// `self.recogniser`, so e.g. `struct b1?is_b1 | b2?is_b2` reprinted without either
/// recognizer, silently losing the generated `is_b1`/`is_b2` projection functions.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn nullary_struct_constructor_recognizer_is_printed() {
    let spec = UntypedProcessSpecification::parse("sort D = struct b1?is_b1 | b2?is_b2;\ninit delta;")
        .expect("struct with nullary-constructor recognizers should parse");
    let printed = format!("{spec}");
    assert!(
        printed.contains("b1?is_b1"),
        "recognizer on b1 must be printed:\n{printed}"
    );
    assert!(
        printed.contains("b2?is_b2"),
        "recognizer on b2 must be printed:\n{printed}"
    );
    UntypedProcessSpecification::parse(&printed).expect("printed form must reparse");
}

/// Property: for every generated AST, the printed form parses, and printing the
/// reparsed AST yields exactly the same string (a fixpoint of `parse ∘ display`).
/// This catches Display/grammar mismatches without depending on `PartialEq`
/// surviving parenthesization.

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn random_lps_print_parse_fixpoint() {
    random_test(100, |rng| {
        let spec = random_lps(rng, 4, 3, 0.6);
        let printed = format!("{spec}");
        let reparsed = UntypedProcessSpecification::parse(&printed)
            .unwrap_or_else(|e| panic!("failed to reparse generated LPS:\n{printed}\nerror: {e}"));
        assert_eq!(printed, format!("{reparsed}"), "LPS print/parse not a fixpoint");
    });
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn random_process_spec_print_parse_fixpoint() {
    random_test(100, |rng| {
        let use_integers = rng.random_bool(0.5);
        let spec = random_process_specification(rng, 4, 2, 3, 4, use_integers);
        let printed = format!("{spec}");
        let reparsed = UntypedProcessSpecification::parse(&printed)
            .unwrap_or_else(|e| panic!("failed to reparse generated process spec:\n{printed}\nerror: {e}"));
        assert_eq!(
            printed,
            format!("{reparsed}"),
            "process spec print/parse not a fixpoint"
        );
    });
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn random_pbes_print_parse_fixpoint() {
    random_test(100, |rng| {
        let use_quantifiers = rng.random_bool(0.5);
        let use_integers = rng.random_bool(0.5);
        let pbes = random_pbes(rng, 4, 2, 3, 4, 4, use_quantifiers, use_integers);
        let printed = format!("{pbes}");
        let reparsed = UntypedPbes::parse(&printed)
            .unwrap_or_else(|e| panic!("failed to reparse generated PBES:\n{printed}\nerror: {e}"));
        assert_eq!(printed, format!("{reparsed}"), "PBES print/parse not a fixpoint");
    });
}

/// Pretty printing a data expression writes only the parentheses that its grouping requires, and
/// parsing the printed text gives back the same expression, as it does for the fully
/// parenthesised [Display](std::fmt::Display).
#[test_case("a + b * c", "a + b * c" ; "precedence")]
#[test_case("(a + b) * c", "(a + b) * c" ; "weaker operand")]
#[test_case("a - (b - c)", "a - (b - c)" ; "left associative")]
#[test_case("(a |> b) |> c", "(a |> b) |> c" ; "right associative")]
#[test_case("-(a * b)", "-(a * b)" ; "prefix over same level infix")]
#[test_case("(-a) * b", "-a * b" ; "prefix in same level infix")]
#[test_case("-a + b", "-a + b" ; "prefix in weaker infix")]
#[test_case("-a * b", "-a * b" ; "prefix stops before same level infix")]
#[test_case("!a . b", "!a . b" ; "negation stops before element at")]
#[test_case("-f(a) * b", "-f(a) * b" ; "prefix over application")]
#[test_case("!(a && b) || c", "!(a && b) || c" ; "negation")]
#[test_case("(a && (forall x: Nat. b)) || c", "(a && forall x: Nat. b) || c" ; "binder captures the rest")]
#[test_case("a && (forall x: Nat. b)", "a && forall x: Nat. b" ; "binder at the end")]
#[test_case("(lambda x: Nat. x)(1)", "(lambda x: Nat. x)(1)" ; "applied lambda")]
#[test_case("(x + 1) whr x = 2 end", "x + 1 whr x = 2 end" ; "where clause")]
#[test_case("a + (x whr x = 2 end)", "a + (x whr x = 2 end)" ; "where clause operand")]
#[test_case("(forall x: Nat. b) whr b = true end", "forall x: Nat. b whr b = true end" ; "binder before where clause")]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn data_expression_minimal_parentheses(input: &str, printed: &str) {
    let expr = DataExpr::parse(input).expect("the input should parse");
    assert_eq!(expr.pretty().to_string(), printed);
    assert_eq!(DataExpr::parse(printed).expect("the printed form should parse"), expr);
}

/// The [Display](std::fmt::Display) of a data expression puts every operand that does not bind like
/// an application between parentheses, and parsing it gives back the same expression.
#[test_case("a + b * c", "a + (b * c)" ; "precedence")]
#[test_case("a - b - c", "(a - b) - c" ; "left associative")]
#[test_case("-a * b", "(-a) * b" ; "prefix")]
#[test_case("-(a * b)", "-(a * b)" ; "prefix over infix")]
#[test_case("f(a + b) + g(c)", "f(a + b) + g(c)" ; "applications")]
#[test_case("forall x: Nat. a && b", "forall x: Nat. (a && b)" ; "binder")]
#[test_case("x + 1 whr x = 2 + 3 end", "(x + 1) whr x = 2 + 3 end" ; "where clause")]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn data_expression_full_parentheses(input: &str, printed: &str) {
    let expr = DataExpr::parse(input).expect("the input should parse");
    assert_eq!(expr.pretty().to_string(), printed);
    assert_eq!(DataExpr::parse(printed).expect("the printed form should parse"), expr);
    assert_eq!(
        DataExpr::parse(&expr.to_string()).expect("the displayed form should parse"),
        expr
    );
}

/// A random syntax tree of at most `depth` levels of operators.
fn random_expr<R: Rng>(rng: &mut R, depth: usize) -> DataExpr {
    if depth == 0 || rng.random_bool(0.2) {
        return match rng.random_range(0..2) {
            0 => DataExprKind::Id(["a", "b", "c", "x"].choose(rng).expect("non-empty").to_string()).into(),
            _ => DataExprKind::Number("1".to_string()).into(),
        };
    }

    let sub = |rng: &mut R| Box::new(random_expr(rng, depth - 1));
    let variable = || {
        IdDecl::new(
            "x".to_string(),
            SortExpressionKind::Simple(Sort::Nat).into(),
            Span::default(),
        )
    };

    match rng.random_range(0..8) {
        0 | 1 | 2 => DataExprKind::Binary {
            op: DataExprBinaryOp::ALL.choose(rng).expect("non-empty").clone(),
            lhs: sub(rng),
            rhs: sub(rng),
        },
        3 => DataExprKind::Unary {
            op: DataExprUnaryOp::ALL.choose(rng).expect("non-empty").clone(),
            expr: sub(rng),
        },
        4 => {
            let body = sub(rng);
            match rng.random_range(0..3) {
                0 => DataExprKind::Lambda {
                    variables: vec![variable()],
                    body,
                },
                1 => DataExprKind::Quantifier {
                    op: Quantifier::Forall,
                    variables: vec![variable()],
                    body,
                },
                _ => DataExprKind::Quantifier {
                    op: Quantifier::Exists,
                    variables: vec![variable()],
                    body,
                },
            }
        }
        5 => DataExprKind::Application {
            function: sub(rng),
            arguments: (0..rng.random_range(1..=2))
                .map(|_| random_expr(rng, depth - 1))
                .collect(),
        },
        6 => DataExprKind::FunctionUpdate {
            expr: sub(rng),
            update: Box::new(DataExprUpdate {
                expr: random_expr(rng, depth - 1),
                update: random_expr(rng, depth - 1),
            }),
        },
        _ => DataExprKind::Whr {
            expr: sub(rng),
            assignments: vec![Assignment::new("x".to_string(), random_expr(rng, depth - 1))],
        },
    }
    .into()
}

/// The printed text of a data expression parses back to the same syntax tree (spans are ignored
/// by equality).
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn random_data_expression_print_parse_same_tree() {
    random_test(2000, |rng| {
        let expr = random_expr(rng, 4);
        for printed in [expr.to_string(), expr.pretty().to_string()] {
            let reparsed = DataExpr::parse(&printed)
                .unwrap_or_else(|error| panic!("'{printed}' does not parse: {error}\n{expr:?}"));
            assert_eq!(reparsed, expr, "printing '{printed}' changes the syntax tree");
        }
    });
}

/// The cases that the random test found, kept as a deterministic test of the same property.
#[test_case("a - -b" ; "minus after minus")]
#[test_case("--a" ; "double minus")]
#[test_case("!!a" ; "double negation")]
#[test_case("a < -b" ; "minus after less")]
#[test_case("a => (b whr x = 1 end)" ; "where clause on the right")]
#[test_case("f[a -> b](c)" ; "applied update")]
#[test_case("(-a)[b -> c]" ; "updated prefix")]
#[test_case("(a whr x = 1 end)(b)" ; "applied where clause")]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn data_expression_print_parse_same_tree(input: &str) {
    let expr = DataExpr::parse(input).expect("the input should parse");
    for printed in [expr.to_string(), expr.pretty().to_string()] {
        let reparsed = DataExpr::parse(&printed).unwrap_or_else(|error| panic!("'{printed}' does not parse: {error}"));
        assert_eq!(reparsed, expr, "printing '{printed}' changes the syntax tree");
    }
}

/// A boolean literal printed before a keyword operator (`whr`, `in`, `div`, `mod`) parses back as
/// an identifier, since the grammar's `"true" ~ !Id` skips the whitespace before the keyword.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn boolean_literal_before_keyword_print_parse_same_tree() {
    for op in [DataExprBinaryOp::In, DataExprBinaryOp::IntDiv, DataExprBinaryOp::Mod] {
        let expr: DataExpr = DataExprKind::Binary {
            op,
            lhs: Box::new(DataExprKind::Bool(true).into()),
            rhs: Box::new(DataExprKind::Id("a".to_string()).into()),
        }
        .into();
        let printed = expr.to_string();
        let reparsed = DataExpr::parse(&printed).expect("the printed form should parse");
        assert_eq!(reparsed, expr, "printing '{printed}' changes the syntax tree");
    }
}
