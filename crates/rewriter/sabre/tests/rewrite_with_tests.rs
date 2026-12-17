//! Tests for rewriting under a substitution, see [merc_sabre::Rewriter::rewrite_with].

use ahash::AHashSet;
use ahash::HashMap;
use ahash::HashMapExt;

use merc_data::DataExpression;
use merc_data::DataVariable;
use merc_data::collect_variables;
use merc_sabre::Condition;
use merc_sabre::InnerRewriter;
use merc_sabre::InnermostRewriter;
use merc_sabre::NaiveRewriter;
use merc_sabre::RewriteSpecification;
use merc_sabre::Rule;
use merc_sabre::SabreRewriter;
use merc_sabre::test_utility::create_rewrite_rule;
use merc_sabre::utilities::EmptySubstitution;
use merc_sabre::utilities::RewriteSubstitution;
use merc_sabre::utilities::Shadowed;
use merc_sabre::utilities::apply_substitution;
use merc_utilities::random_test;
use rand::RngExt;
use rand::rngs::StdRng;

/// Parses `input` treating every name in `variables` as a variable.
fn term(input: &str, variables: &[&str]) -> DataExpression {
    let variables: AHashSet<String> = variables.iter().map(|v| v.to_string()).collect();
    DataExpression::from_string_untyped(input, &variables).unwrap()
}

/// Builds a substitution mapping each name to the corresponding parsed closed term.
fn substitution(entries: &[(&str, &str)]) -> HashMap<DataVariable, DataExpression> {
    let mut sigma = HashMap::new();
    for (name, value) in entries {
        sigma.insert(DataVariable::new(*name), term(value, &[]));
    }
    sigma
}

/// Asserts that all three engines rewrite `input` under `sigma` to `expected`.
///
/// The innermost engine consumes the substitution while it decomposes the term, whereas the
/// other two fall back on eagerly substituting first, so this pins the fused path to the simple
/// baseline.
fn assert_all_engines(
    spec: &RewriteSpecification,
    input: &DataExpression,
    sigma: &HashMap<DataVariable, DataExpression>,
    expected: &DataExpression,
) {
    let innermost = InnermostRewriter::new(spec);
    assert_eq!(
        &innermost.rewrite_with(&mut innermost.create_context(), input, sigma),
        expected,
        "InnermostRewriter result mismatch"
    );
    let sabre = SabreRewriter::new(spec);
    assert_eq!(
        &sabre.rewrite_with(&mut sabre.create_context(), input, sigma),
        expected,
        "SabreRewriter result mismatch"
    );
    let naive = NaiveRewriter::new(spec);
    assert_eq!(
        &naive.rewrite_with(&mut naive.create_context(), input, sigma),
        expected,
        "NaiveRewriter result mismatch"
    );
}

/// `plus(x, zero) = x` and `plus(x, s(y)) = s(plus(x, y))`, neither of which observes the first
/// argument, so it may hold a free variable.
fn plus_spec() -> RewriteSpecification {
    RewriteSpecification::new(vec![
        create_rewrite_rule("plus(x, zero)", "x", &["x", "y"]).unwrap(),
        create_rewrite_rule("plus(x, s(y))", "s(plus(x, y))", &["x", "y"]).unwrap(),
    ])
}

/// The empty substitution must leave the plain rewrite path untouched.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_empty_substitution_reproduces_rewrite() {
    let spec = plus_spec();
    let input = term("plus(s(zero), s(s(zero)))", &[]);
    let expected = term("s(s(s(zero)))", &[]);
    let innermost = InnermostRewriter::new(&spec);

    assert_eq!(innermost.rewrite(&mut innermost.create_context(), &input), expected);
    assert_eq!(
        innermost.rewrite_with(&mut innermost.create_context(), &input, &EmptySubstitution),
        expected
    );
    let sabre = SabreRewriter::new(&spec);

    assert_eq!(sabre.rewrite(&mut sabre.create_context(), &input), expected);
    assert_eq!(
        sabre.rewrite_with(&mut sabre.create_context(), &input, &EmptySubstitution),
        expected
    );
    let naive = NaiveRewriter::new(&spec);

    assert_eq!(naive.rewrite(&mut naive.create_context(), &input), expected);
    assert_eq!(
        naive.rewrite_with(&mut naive.create_context(), &input, &EmptySubstitution),
        expected
    );
}

/// A bare variable input is replaced by its image, which is already a normal form.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_bare_variable_input() {
    let spec = plus_spec();

    assert_all_engines(
        &spec,
        &term("x", &["x"]),
        &substitution(&[("x", "s(zero)")]),
        &term("s(zero)", &[]),
    );
}

/// `plus(x, zero)` with `x` mapped to `s(zero)` must yield `s(zero)`, not `plus(s(zero), zero)`:
/// the rule fires after the substitution has been applied.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_rule_fires_across_substitution_boundary() {
    let spec = plus_spec();

    assert_all_engines(
        &spec,
        &term("plus(x, zero)", &["x"]),
        &substitution(&[("x", "s(zero)")]),
        &term("s(zero)", &[]),
    );
}

/// A variable outside the domain of the substitution is its own normal form, including when it
/// ends up as the result.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_variable_outside_domain_is_unchanged() {
    let spec = plus_spec();

    assert_all_engines(
        &spec,
        &term("plus(y, zero)", &["y"]),
        &substitution(&[("x", "s(zero)")]),
        &term("y", &["y"]),
    );
}

/// A variable also blocks a match when it sits at a position a left-hand side observes: it has
/// no head symbol, so no pattern applies and the surrounding term is in normal form.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_variable_at_an_observed_position_blocks_the_match() {
    let spec = plus_spec();

    // The second argument decides between the two rules, so a variable there matches neither.
    assert_all_engines(
        &spec,
        &term("plus(zero, y)", &["y"]),
        &substitution(&[("x", "s(zero)")]),
        &term("plus(zero, y)", &["y"]),
    );
}

/// Open terms are normal forms for a plain rewrite too, without any substitution involved.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_plain_rewrite_leaves_open_terms_alone() {
    let spec = plus_spec();
    let input = term("plus(zero, y)", &["y"]);
    let innermost = InnermostRewriter::new(&spec);

    assert_eq!(innermost.rewrite(&mut innermost.create_context(), &input), input);
    let sabre = SabreRewriter::new(&spec);
    assert_eq!(sabre.rewrite(&mut sabre.create_context(), &input), input);
    let naive = NaiveRewriter::new(&spec);
    assert_eq!(naive.rewrite(&mut naive.create_context(), &input), input);
}

/// The image of a variable is assumed to be in normal form and is spliced in without being
/// rewritten again, which is observable both in the result and in the number of rewrite steps.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_substituted_value_is_not_rewritten() {
    let spec = RewriteSpecification::new(vec![
        create_rewrite_rule("f(x)", "g(x)", &["x"]).unwrap(),
        create_rewrite_rule("a", "b", &[]).unwrap(),
    ]);

    let rewriter = InnermostRewriter::new(&spec);
    let mut context = rewriter.create_context();
    let substituted = rewriter.rewrite_with(&mut context, &term("f(x)", &["x"]), &substitution(&[("x", "a")]));
    assert_eq!(substituted, term("g(a)", &[]));
    assert_eq!(context.metrics().rewrite_steps, 1);

    // Rewriting the same term with `a` spelled out instead normalises it to `b` first, which
    // costs the extra rewrite step that the normal-form assumption saves.
    let rewritten = rewriter.rewrite(&mut context, &term("f(a)", &[]));
    assert_eq!(rewritten, term("g(b)", &[]));
    assert_eq!(context.metrics().rewrite_steps, 2);
}

/// A non-linear pattern whose repeated variable is only equal after substituting.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_nonlinear_pattern_with_substituted_variable() {
    let spec = RewriteSpecification::new(vec![create_rewrite_rule("eq(x, x)", "t", &["x"]).unwrap()]);

    assert_all_engines(
        &spec,
        &term("eq(x, a)", &["x"]),
        &substitution(&[("x", "a")]),
        &term("t", &[]),
    );

    // With a different image the equivalence check fails and the term is already in normal form.
    assert_all_engines(
        &spec,
        &term("eq(x, a)", &["x"]),
        &substitution(&[("x", "b")]),
        &term("eq(b, a)", &[]),
    );
}

/// A condition that only holds once the substitution has been applied.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_condition_depends_on_substituted_subterm() {
    let spec = RewriteSpecification::new(vec![Rule::with_condition(
        vec![Condition::new(term("x", &["x"]), term("a", &[]), true)],
        term("f(x)", &["x"]),
        term("t", &["x"]),
    )]);

    assert_all_engines(
        &spec,
        &term("f(y)", &["y"]),
        &substitution(&[("y", "a")]),
        &term("t", &[]),
    );

    // The condition fails for a different image, leaving the substituted term in normal form.
    assert_all_engines(
        &spec,
        &term("f(y)", &["y"]),
        &substitution(&[("y", "b")]),
        &term("f(b)", &[]),
    );
}

/// The names from which [random_shadowed] draws its variables.
const NAMES: [&str; 5] = ["x", "y", "z", "u", "v"];

/// A random substitution over [NAMES] whose images are `a` or `f(w)` for a variable `w`, and a
/// random subset of [NAMES] to shadow.
fn random_shadowed(rng: &mut StdRng) -> (HashMap<DataVariable, DataExpression>, Vec<DataVariable>) {
    let mut sigma = HashMap::new();
    let mut shadowed = Vec::new();
    for name in NAMES {
        if rng.random_bool(0.6) {
            let image = if rng.random_bool(0.5) {
                term("a", &[])
            } else {
                let w = NAMES[rng.random_range(0..NAMES.len())];
                term(&format!("f({w})"), &[w])
            };
            sigma.insert(DataVariable::new(name), image);
        }
        if rng.random_bool(0.4) {
            shadowed.push(DataVariable::new(name));
        }
    }
    (sigma, shadowed)
}

/// Asserts the postconditions of [Shadowed] for `sigma` with `shadowed` removed from its domain.
fn assert_shadowed_postconditions(sigma: &HashMap<DataVariable, DataExpression>, shadowed: &[DataVariable]) {
    let restricted = Shadowed::new(sigma, shadowed);

    // `get` is `sigma.get` outside of `shadowed`, and `None` on it.
    for name in NAMES {
        let variable = DataVariable::new(name);
        let expected = if shadowed.contains(&variable) {
            None
        } else {
            sigma.get(&variable).cloned()
        };
        assert_eq!(restricted.get(&variable.copy()).map(|image| image.protect()), expected);
    }

    // `for_each_binding` reports exactly the bindings of `sigma` outside of `shadowed`.
    let mut reported: HashMap<DataVariable, DataExpression> = HashMap::new();
    restricted.for_each_binding(&mut |variable, image| {
        reported.insert(variable.protect(), image.protect());
    });
    let expected: HashMap<DataVariable, DataExpression> = sigma
        .iter()
        .filter(|(variable, _)| !shadowed.contains(variable))
        .map(|(variable, image)| (variable.clone(), image.clone()))
        .collect();
    assert_eq!(reported, expected);

    // `is_empty` may only hold when no variable has an image.
    if restricted.is_empty() {
        assert!(expected.is_empty());
    }

    // `range` contains every variable in an image; no image here is a bare variable.
    let range = restricted.range();
    for image in expected.values() {
        let mut variables = AHashSet::new();
        collect_variables(image, &mut variables);
        assert!(
            variables.is_subset(&range),
            "{variables:?} is not in the range {range:?}"
        );
    }
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_shadowed_removes_exactly_the_shadowed_variables() {
    random_test(200, |rng| {
        let (sigma, shadowed) = random_shadowed(rng);
        assert_shadowed_postconditions(&sigma, &shadowed);

        // Shadowing again removes the union of both sets.
        let (_, more) = random_shadowed(rng);
        let both: Vec<DataVariable> = shadowed.iter().chain(&more).cloned().collect();
        let inner = Shadowed::new(&sigma, &shadowed);
        let nested = Shadowed::new(&inner, &more);
        let flat = Shadowed::new(&sigma, &both);
        for name in NAMES {
            let variable = DataVariable::new(name);
            assert_eq!(nested.get(&variable.copy()), flat.get(&variable.copy()));
        }
    });
}

#[test]
fn test_shadowed_variable_is_not_substituted() {
    let sigma = substitution(&[("x", "a"), ("y", "b")]);
    let shadowed = [DataVariable::new("x")];
    assert_shadowed_postconditions(&sigma, &shadowed);

    assert_eq!(
        apply_substitution(&term("f(x, y)", &["x", "y"]), &Shadowed::new(&sigma, &shadowed)),
        term("f(x, b)", &["x"])
    );
}

/// Rewriting under a shadowed substitution leaves the shadowed variable free.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_rewrite_under_shadowed_substitution() {
    let spec = plus_spec();
    let sigma = substitution(&[("x", "s(zero)"), ("y", "zero")]);
    let shadowed = [DataVariable::new("x")];
    let input = term("plus(x, y)", &["x", "y"]);
    let expected = term("x", &["x"]);

    let sigma = Shadowed::new(&sigma, &shadowed);
    let innermost = InnermostRewriter::new(&spec);
    assert_eq!(
        innermost.rewrite_with(&mut innermost.create_context(), &input, &sigma),
        expected
    );
    let sabre = SabreRewriter::new(&spec);
    assert_eq!(
        sabre.rewrite_with(&mut sabre.create_context(), &input, &sigma),
        expected
    );
    let naive = NaiveRewriter::new(&spec);
    assert_eq!(
        naive.rewrite_with(&mut naive.create_context(), &input, &sigma),
        expected
    );
}
