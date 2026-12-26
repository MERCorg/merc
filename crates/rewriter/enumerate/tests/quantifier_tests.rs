use merc_aterm::Term;
use merc_data::DataExpression;
use merc_data::Mcrl2DataSpecification;
use merc_data::free_variables;
use merc_data::is_data_binder;
use merc_enumerate::EnumerationLimits;
use merc_enumerate::EnumerationPlans;
use merc_enumerate::Enumerator;
use merc_enumerate::FreshVariableGenerator;
use merc_lowering::lower_data_specification;
use merc_sabre::InnerRewriter;
use merc_sabre::InnermostRewriter;
use merc_sabre::JittyRewriter;
use merc_sabre::RewriteSpecification;
use merc_sabre::SabreRewriter;
use merc_sabre::test_utility::assert_contexts_are_independent;
use merc_syntax::DataExpr;
use merc_syntax::DataExprBinaryOp;
use merc_syntax::DataExprKind;
use merc_syntax::DataExprUnaryOp;
use merc_syntax::IdDecl;
use merc_syntax::Quantifier;
use merc_syntax::Sort;
use merc_syntax::SortExpressionKind;
use merc_syntax::UntypedDataSpecification;
use merc_typecheck::DataSpecification;
use merc_unsafety::NoCloneArc;
use merc_utilities::Span;
use merc_utilities::random_test;
use rand::RngExt;
use rand::rngs::StdRng;

/// Parses and type-checks `map b: Bool; eqn b = <goal>;`, returning the lowered spec.
fn lower(goal: &str) -> Mcrl2DataSpecification {
    let source = format!("map b: Bool;\neqn b = {goal};");
    let untyped = UntypedDataSpecification::parse(&source).unwrap();
    let data_spec = DataSpecification::from_untyped(untyped).unwrap();
    lower_data_specification(&data_spec)
}

/// Returns the right-hand side of `b`'s (nullary) defining equation.
fn goal_body(spec: &Mcrl2DataSpecification) -> DataExpression {
    spec.equations()
        .iter()
        .find(|eq| eq.lhs().data_function_symbol().name().value() == "b")
        .expect("no equation for b")
        .rhs()
        .protect()
}

fn rewriter_with_enumerator(data_spec: &Mcrl2DataSpecification) -> InnermostRewriter<Enumerator> {
    let spec = RewriteSpecification::from_data_specification(data_spec);
    let plans = NoCloneArc::new(EnumerationPlans::build(data_spec));
    let generator = FreshVariableGenerator::new("v", std::iter::empty());
    InnermostRewriter::with_enumerator(&spec, Enumerator::new(plans, generator))
}

#[test]
#[cfg_attr(miri, ignore)]
fn test_exists_over_nat_is_decided_true() {
    let data_spec = lower("exists n: Nat . n == 5");
    let body = goal_body(&data_spec);

    let rewriter = rewriter_with_enumerator(&data_spec);
    let result = rewriter.rewrite(&mut rewriter.create_context(), &body);
    assert_eq!(result, DataExpression::bool_literal(true));
}

#[test]
#[cfg_attr(miri, ignore)]
fn test_forall_over_nat_is_decided_false() {
    let data_spec = lower("forall n: Nat . n == 5");
    let body = goal_body(&data_spec);

    let rewriter = rewriter_with_enumerator(&data_spec);
    let result = rewriter.rewrite(&mut rewriter.create_context(), &body);
    assert_eq!(result, DataExpression::bool_literal(false));
}

/// A quantifier nested directly in another's body.
#[test]
#[cfg_attr(miri, ignore)]
fn test_a_directly_nested_quantifier_is_also_decided() {
    let data_spec = lower("exists n: Nat . n == 0 && forall m: Nat . m == m");
    let body = goal_body(&data_spec);

    let rewriter = rewriter_with_enumerator(&data_spec);
    let result = rewriter.rewrite(&mut rewriter.create_context(), &body);
    assert_eq!(result, DataExpression::bool_literal(true));
}

/// A nested quantifier over the outer quantifier's variable, which can only be
/// decided once the outer enumeration has substituted a value for it.
#[test]
#[cfg_attr(miri, ignore)]
fn test_a_dependent_nested_quantifier_is_decided() {
    for (goal, expected) in [
        ("forall x: Bool . exists y: Bool . x != y", true),
        ("exists x: Bool . forall y: Bool . x == y", false),
        ("exists n: Nat . forall b: Bool . b || n == 3", true),
    ] {
        let data_spec = lower(goal);
        let body = goal_body(&data_spec);

        let rewriter = rewriter_with_enumerator(&data_spec);
        let result = rewriter.rewrite(&mut rewriter.create_context(), &body);
        assert_eq!(result, DataExpression::bool_literal(expected), "{goal}");
    }
}

/// While the outer body is rewritten with `x` free, the inner quantifier cannot be decided
/// and stays a binder in an argument position that the rules for `=>` inspect.
#[test]
#[cfg_attr(miri, ignore)]
fn test_an_undecided_quantifier_under_an_operator_is_matched_as_a_normal_form() {
    let data_spec = lower("forall x: Nat . x < 3 => exists y: Nat . y < 3 && x + y == 2");
    let body = goal_body(&data_spec);

    let rewriter = rewriter_with_enumerator(&data_spec);
    let result = rewriter.rewrite(&mut rewriter.create_context(), &body);
    assert_eq!(result, DataExpression::bool_literal(true));
}

/// A quantifier in a rule's right-hand side is instantiated with the matched
/// argument and then decided.
#[test]
#[cfg_attr(miri, ignore)]
fn test_a_quantifier_in_a_right_hand_side_is_decided() {
    let spec = "map g: Bool -> Bool;
                var x: Bool;
                eqn g(x) = exists y: Bool. x && y;";

    assert_rewrites_to(spec, "g(true)", "true");
    assert_rewrites_to(spec, "g(false)", "false");
}

// The tests below are ported from mCRL2's `libraries/data/test/quantifier_test.cpp`.

/// Lowers `spec` extended with `b = <expr>` and `e = <expected>`, and checks
/// that rewriting `b` with an [Enumerator] yields `e`'s normal form.
fn assert_rewrites_to(spec: &str, expr: &str, expected: &str) {
    let source = format!("{spec}\nmap b, e: Bool;\neqn b = {expr};\n    e = {expected};");
    let untyped = UntypedDataSpecification::parse(&source).unwrap();
    let data_spec = lower_data_specification(&DataSpecification::from_untyped(untyped).unwrap());

    let rhs = |name: &str| {
        data_spec
            .equations()
            .iter()
            .find(|eq| eq.lhs().data_function_symbol().name().value() == name)
            .unwrap_or_else(|| panic!("no equation for {name}"))
            .rhs()
            .protect()
    };

    let rewriter = rewriter_with_enumerator(&data_spec);
    let mut context = rewriter.create_context();
    let result = rewriter.rewrite(&mut context, &rhs("b"));
    let expected_result = rewriter.rewrite(&mut context, &rhs("e"));
    assert_eq!(result, expected_result, "{expr} should rewrite to {expected}");
}

#[test]
#[cfg_attr(miri, ignore)]
fn test_quantifiers_over_bool() {
    assert_rewrites_to("", "exists x: Bool. x == false", "true");
    assert_rewrites_to("", "forall x: Bool. x == false", "false");
    assert_rewrites_to("", "exists x: Bool. x == true", "true");
    assert_rewrites_to("", "forall x: Bool. x == true", "false");
    assert_rewrites_to("", "forall x: Bool. x == true && x == false", "false");
    assert_rewrites_to("", "exists x: Bool. x == true && x == false", "false");
    assert_rewrites_to("", "forall x: Bool. x == true || x == false", "true");
    assert_rewrites_to("", "exists x: Bool. x == true || x == false", "true");
    assert_rewrites_to("", "forall x: Bool. exists y: Bool. x == y", "true");
    assert_rewrites_to("", "exists x: Bool. forall y: Bool. x == y", "false");
    assert_rewrites_to("", "forall b: Bool. b", "false");
}

#[test]
#[cfg_attr(miri, ignore)]
fn test_quantifiers_over_nat_and_pos() {
    assert_rewrites_to("", "exists x: Nat. x in {1, 2, 25, 600} && 25 == x", "true");

    // Only small solutions are found within the enumeration bound.
    assert_rewrites_to("", "exists n: Nat. n div 2 == 1", "true");
    assert_rewrites_to("", "forall n: Nat. n div 2 == 1", "false");

    assert_rewrites_to("", "forall x: Nat. x == 3", "false");
    assert_rewrites_to("", "exists x: Nat. x == 3", "true");
    assert_rewrites_to("", "forall x: Pos. exists y: Pos. x == y + 1", "false");
    assert_rewrites_to("", "forall x: Pos. exists y1, y2: Pos. x == y1 + y2", "false");

    assert_rewrites_to("", "forall n: Nat. n < 2", "false");
    assert_rewrites_to("", "exists n: Nat. n < 2", "true");
}

/// Quantifiers occurring as subterms are eliminated as well.
#[test]
#[cfg_attr(miri, ignore)]
fn test_quantifiers_inside_a_term() {
    assert_rewrites_to("", "(exists x_0: Bool. false) && (forall x_0: Nat. true)", "false");
    assert_rewrites_to("", "(forall x_0: Pos. true) || (exists x_0: Bool. false)", "true");
}

/// `Real` is not enumerable, so these must be left in place rather than decided.
#[test]
#[cfg_attr(miri, ignore)]
fn test_quantifiers_over_real_are_left_undecided() {
    assert_rewrites_to("", "forall r: Real. r < 5", "forall r: Real. r < 5");
    assert_rewrites_to("", "exists r: Real. r >= 10", "exists r: Real. r >= 10");
}

#[test]
#[cfg_attr(miri, ignore)]
fn test_quantifiers_over_structs_and_lists() {
    let spec = "sort S = struct s1?is_s1 | s2?is_s2;
                sort T = struct t;
                sort L = List(T);";

    assert_rewrites_to(spec, "exists s: S. is_s1(s) && is_s2(s)", "false");
    assert_rewrites_to(spec, "exists s: S. s == s2 && is_s2(s)", "true");
    assert_rewrites_to(spec, "forall y: T. y in [t]", "true");
}

/// Substituting `y` for `x` in `g`'s body must not capture `g`'s own bound
/// `y`, which would turn `x != y` into `y != y` and make `f` false.
#[test]
#[cfg_attr(miri, ignore)]
fn test_quantifier_in_rewrite_rules_avoids_capture() {
    let spec = "map f: Bool;
                    g: Bool -> Bool;
                var x: Bool;
                eqn f = forall y: Bool. g(y);
                    g(x) = exists y: Bool. x != y;";

    assert_rewrites_to(spec, "f", "true");
}

#[test]
#[cfg_attr(miri, ignore)]
fn test_mixed_enumerable_and_non_enumerable_variables() {
    assert_rewrites_to("", "exists x: Real, p: Pos. p == 1 && x > 4", "exists x: Real. x > 4");
    assert_rewrites_to("", "exists x: Real, p: Pos. p == 1", "true");
    assert_rewrites_to("", "exists x: Real, p: Pos. x > 4", "exists x: Real. x > 4");
    assert_rewrites_to("", "forall x: Real, p: Pos. p != 1 || x > 4", "forall x: Real. x > 4");
}

/// A search over finite sorts is not bounded by the enumeration limits: deciding xor
/// associativity over 12 Bools takes more steps than the default limit allows.
#[test]
#[cfg_attr(miri, ignore)]
fn test_a_quantifier_over_finite_sorts_is_decided_beyond_the_limits() {
    let variables: Vec<String> = (1..=12).map(|i| format!("b{i}")).collect();
    let left = variables[1..]
        .iter()
        .fold(variables[0].clone(), |acc, v| format!("({acc} != {v})"));
    let right = variables[..11]
        .iter()
        .rev()
        .fold(variables[11].clone(), |acc, v| format!("({v} != {acc})"));
    let goal = format!("{left} == {right}");

    assert_rewrites_to("", &format!("forall {}: Bool . {goal}", variables.join(", ")), "true");
    assert_rewrites_to(
        "",
        &format!("exists {}: Bool . !({goal})", variables.join(", ")),
        "false",
    );
}

/// When every leaf is decided or undecided, the quantifier is replaced by the disjunction (or
/// conjunction) of the undecided leaves, instead of being kept.
#[test]
#[cfg_attr(miri, ignore)]
fn test_an_exhausted_search_with_undecided_leaves_eliminates_the_quantifier() {
    let spec = "map c, d: Bool;";
    assert_rewrites_to(spec, "exists y: Bool . y && c", "c");
    assert_rewrites_to(spec, "forall y: Bool . y || c", "c");
    assert_rewrites_to(spec, "exists y: Bool . (y && c) || (!y && d)", "c || d");
    assert_rewrites_to(spec, "forall y: Bool . (y => c) && (!y => d)", "c && d");
    assert_rewrites_to(spec, "exists n: Nat . n < 2 && c", "c");
}

/// Returns a random formula over the variables in `scope`, with quantifiers nested `depth` deep.
fn random_formula(rng: &mut StdRng, depth: usize, scope: &mut Vec<IdDecl>) -> DataExpr {
    if depth > 0 && rng.random_bool(0.7) {
        let op = if rng.random_bool(0.5) {
            Quantifier::Exists
        } else {
            Quantifier::Forall
        };
        let sort = [Sort::Bool, Sort::Nat, Sort::Pos, Sort::Real][rng.random_range(0..4)];
        let variable = variable(&format!("x{}", scope.len()), sort);

        scope.push(variable.clone());
        let body = Box::new(random_formula(rng, depth - 1, scope));
        scope.pop();
        return DataExprKind::Quantifier {
            op,
            variables: vec![variable],
            body,
        }
        .into();
    }

    match rng.random_range(0..5) {
        0 if depth > 0 => DataExpr::unary(DataExprUnaryOp::Negation, random_formula(rng, depth - 1, scope)),
        1..=2 if depth > 0 => {
            let operators = [
                DataExprBinaryOp::Conj,
                DataExprBinaryOp::Disj,
                DataExprBinaryOp::Implies,
            ];
            let operator = operators[rng.random_range(0..3)].clone();
            let left = random_formula(rng, depth - 1, scope);
            DataExpr::binary(operator, left, random_formula(rng, depth - 1, scope))
        }
        _ => {
            let is_boolean = |variable: &IdDecl| variable.sort.node == SortExpressionKind::Simple(Sort::Bool);
            let variable = &scope[rng.random_range(0..scope.len())];
            let other = &scope[rng.random_range(0..scope.len())];
            let (name, other_name) = [variable, other].map(|v| DataExpr::id(v.identifier.as_str())).into();
            match (is_boolean(variable), is_boolean(other)) {
                (true, true) => DataExpr::binary(DataExprBinaryOp::Equal, name, other_name),
                (true, false) => name,
                (false, true) => DataExpr::binary(
                    DataExprBinaryOp::LessThan,
                    name,
                    DataExpr::number(rng.random_range(1..4)),
                ),
                (false, false) => {
                    let operator =
                        [DataExprBinaryOp::Equal, DataExprBinaryOp::LessThan][rng.random_range(0..2)].clone();
                    let successor = DataExpr::binary(DataExprBinaryOp::Add, other_name, DataExpr::number(1));
                    DataExpr::binary(operator, name, successor)
                }
            }
        }
    }
}

/// The declaration of a variable with a basic sort.
fn variable(name: &str, sort: Sort) -> IdDecl {
    IdDecl::new(
        name.to_string(),
        SortExpressionKind::Simple(sort).into(),
        Span::default(),
    )
}

/// Returns a specification of `count` random formulas over `p: Bool` and `k: Nat`, and the formulas.
/// One specification holds all of them, since building a rewriter takes the most time.
fn random_formulas(rng: &mut StdRng, count: usize) -> (Mcrl2DataSpecification, Vec<DataExpression>) {
    let mut untyped = UntypedDataSpecification::default();
    for index in 0..count {
        let mut scope = vec![variable("p", Sort::Bool), variable("k", Sort::Nat)];
        let formula = random_formula(rng, 4, &mut scope);
        untyped.define(
            &format!("b{index}"),
            scope,
            SortExpressionKind::Simple(Sort::Bool).into(),
            formula,
        );
    }
    let data_spec = lower_data_specification(&DataSpecification::from_untyped(untyped).unwrap());

    let formulas: Vec<DataExpression> = data_spec
        .equations()
        .iter()
        .filter(|equation| {
            // The equations for function updates apply a term that is not a symbol.
            let lhs = equation.lhs().protect();
            lhs.try_data_function_symbol()
                .is_some_and(|symbol| symbol.name().value().starts_with('b'))
        })
        .map(|equation| equation.rhs().protect())
        .collect();
    assert_eq!(formulas.len(), count);
    (data_spec, formulas)
}

/// Returns an enumerator that gives up early, so that some random formulas stay undecided.
fn limited_enumerator(plans: &mut NoCloneArc<EnumerationPlans>) -> Enumerator {
    let limits = EnumerationLimits {
        max_items: 20,
        max_depth: 3,
    };
    Enumerator::new(plans.share(), FreshVariableGenerator::new("v", std::iter::empty())).with_limits(limits)
}

/// Rewriting introduces no free variables, so the fresh variables of a search do not escape from
/// it, also when it reaches a limit or leaves a quantifier over `Real` undecided.
#[test]
#[cfg_attr(miri, ignore)]
fn test_random_search_leaves_no_fresh_variable_free() {
    random_test(1, |rng| {
        let (data_spec, formulas) = random_formulas(rng, 60);
        let spec = RewriteSpecification::from_data_specification(&data_spec);
        let mut plans = NoCloneArc::new(EnumerationPlans::build(&data_spec));
        let innermost = InnermostRewriter::with_enumerator(&spec, limited_enumerator(&mut plans));
        let mut innermost_context = innermost.create_context();
        let jitty = JittyRewriter::with_enumerator(&spec, limited_enumerator(&mut plans));
        let mut jitty_context = jitty.create_context();
        let sabre = SabreRewriter::with_enumerator(&spec, limited_enumerator(&mut plans));
        let mut sabre_context = sabre.create_context();

        let mut undecided = 0;
        for formula in &formulas {
            let free = free_variables(formula);
            for result in [
                innermost.rewrite(&mut innermost_context, formula),
                jitty.rewrite(&mut jitty_context, formula),
                sabre.rewrite(&mut sabre_context, formula),
            ] {
                for variable in free_variables(&result) {
                    assert!(
                        free.contains(&variable),
                        "{variable} is free in {result}, but not in {formula}"
                    );
                }
                undecided += usize::from(result.iter().any(|subterm| is_data_binder(&subterm)));
            }
        }
        assert!(undecided > 0, "no search was given up");
    });
}

/// Threads that share a rewriter with an enumerator find the normal forms that a new context gives.
/// No variable is substituted by a term with a variable that the formula binds, so none is renamed.
#[test]
#[cfg_attr(miri, ignore)]
fn test_random_contexts_with_an_enumerator_are_independent() {
    random_test(1, |rng| {
        let (data_spec, formulas) = random_formulas(rng, 20);
        let spec = RewriteSpecification::from_data_specification(&data_spec);
        let mut plans = NoCloneArc::new(EnumerationPlans::build(&data_spec));

        let innermost = InnermostRewriter::with_enumerator(&spec, limited_enumerator(&mut plans));
        assert_contexts_are_independent(&innermost, &formulas, 4);
        let jitty = JittyRewriter::with_enumerator(&spec, limited_enumerator(&mut plans));
        assert_contexts_are_independent(&jitty, &formulas, 4);
        let sabre = SabreRewriter::with_enumerator(&spec, limited_enumerator(&mut plans));
        assert_contexts_are_independent(&sabre, &formulas, 4);
    });
}
