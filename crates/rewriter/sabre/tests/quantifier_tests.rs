//! Tests for the handling of binder terms (`exists`, `forall`, `lambda`), of where clauses and of
//! functions that are applied as a value, independent of any [merc_sabre::Enumerator] — see
//! `crates/rewriter/enumerate/tests` for tests that wire one in and have quantifiers decided.

use ahash::AHashSet;
use ahash::HashMap;
use ahash::HashMapExt;

use rand::Rng;
use rand::RngExt;

use merc_data::BinderType;
use merc_data::DataAbstraction;
use merc_data::DataApplication;
use merc_data::DataExpression;
use merc_data::DataExpressionKind;
use merc_data::DataFunctionSymbol;
use merc_data::DataVariable;
use merc_data::DataWhereClause;
use merc_data::DataWhrDecl;
use merc_data::SortArrow;
use merc_data::SortExpression;
use merc_data::is_data_binder;
use merc_lowering::lower_data_specification;
use merc_sabre::Condition;
use merc_sabre::InnerRewriter;
use merc_sabre::InnermostRewriter;
use merc_sabre::JittyRewriter;
use merc_sabre::NaiveRewriter;
use merc_sabre::RewriteSpecification;
use merc_sabre::Rule;
use merc_sabre::SabreRewriter;
use merc_sabre::test_utility::create_rewrite_rule;
use merc_sabre::utilities::apply_substitution;
use merc_syntax::SourceMap;
use merc_syntax::UntypedDataSpecification;
use merc_typecheck::DataSpecification;
use merc_typecheck::NumberEncoding;
use merc_utilities::random_test;

/// Parses `input` treating every name in `variables` as a variable.
fn term(input: &str, variables: &[&str]) -> DataExpression {
    let variables: AHashSet<String> = variables.iter().map(|v| v.to_string()).collect();
    DataExpression::from_string_untyped(input, &variables).unwrap()
}

/// `f(x) = x`, so a rewritten body of `f(n)` (`n` free) collapses to `n`, making it easy to
/// tell whether a binder's body was rewritten at all.
fn identity_spec() -> RewriteSpecification {
    RewriteSpecification::new(vec![create_rewrite_rule("f(x)", "x", &["x"]).unwrap()])
}

/// `InnermostRewriter::new` builds a rewriter with no [merc_sabre::Enumerator] wired in
/// ([merc_sabre::NoQuantifierEnumerator]), so a quantifier it reaches is left in place, over
/// its rewritten body — it must not panic the way an unhandled binder used to.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_exists_without_an_enumerator_is_left_unevaluated_over_its_rewritten_body() {
    let spec = identity_spec();
    let n = DataVariable::new("n");
    let input: DataExpression =
        DataAbstraction::new(BinderType::Exists, std::slice::from_ref(&n), term("f(n)", &["n"])).into();
    let expected: DataExpression = DataAbstraction::new(BinderType::Exists, &[n], term("n", &["n"])).into();
    let rewriter = InnermostRewriter::new(&spec);

    assert_eq!(rewriter.rewrite(&mut rewriter.create_context(), &input), expected);
}

/// A `lambda` (or `set`/`bag` comprehension) that is not applied is reconstructed over its
/// rewritten body.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_unapplied_lambda_rewrites_its_body() {
    let spec = identity_spec();
    let n = DataVariable::new("n");
    let input: DataExpression =
        DataAbstraction::new(BinderType::Lambda, std::slice::from_ref(&n), term("f(n)", &["n"])).into();
    let expected: DataExpression = DataAbstraction::new(BinderType::Lambda, &[n], term("n", &["n"])).into();
    let rewriter = InnermostRewriter::new(&spec);

    let result = rewriter.rewrite(&mut rewriter.create_context(), &input);
    assert!(is_data_binder(&result), "expected a binder, got {result}");
    assert_eq!(result, expected);
}

/// A binder's own bound variable shadows an enclosing substitution of the same name: rewriting
/// `exists n. f(n)` under `{n := g}` must leave the bound `n` alone, not splice `g` in.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_bound_variable_shadows_an_enclosing_substitution_of_the_same_name() {
    let spec = identity_spec();
    let n = DataVariable::new("n");
    let input: DataExpression =
        DataAbstraction::new(BinderType::Exists, std::slice::from_ref(&n), term("f(n)", &["n"])).into();
    let expected: DataExpression =
        DataAbstraction::new(BinderType::Exists, std::slice::from_ref(&n), term("n", &["n"])).into();

    let mut sigma = HashMap::new();
    sigma.insert(n, term("g", &[]));
    let rewriter = InnermostRewriter::new(&spec);

    let result = rewriter.rewrite_with(&mut rewriter.create_context(), &input, &sigma);
    assert_eq!(
        result, expected,
        "the bound `n` must shadow the substitution, not be replaced by `g`"
    );
}

/// A nested binder of the same variable is not renamed: `x` shadows the outer `x` it would
/// otherwise be renamed apart from.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_nested_binder_of_the_same_variable_is_not_renamed() {
    let spec = identity_spec();
    let x = DataVariable::new("x");
    let inner: DataExpression =
        DataAbstraction::new(BinderType::Exists, std::slice::from_ref(&x), term("g(x)", &["x"])).into();
    let input: DataExpression = DataAbstraction::new(BinderType::Forall, std::slice::from_ref(&x), inner).into();
    let rewriter = InnermostRewriter::new(&spec);

    assert_eq!(rewriter.rewrite(&mut rewriter.create_context(), &input), input);
}

/// Returns the single bound variable and the body of `binder`.
fn single_bound_variable(binder: &DataExpression) -> (DataVariable, DataExpression) {
    assert!(is_data_binder(binder), "expected a binder, got {binder}");
    let abstraction = DataAbstraction::from(binder.clone());
    let variables: Vec<DataVariable> = abstraction.variables().into_iter().collect();
    assert_eq!(variables.len(), 1, "expected one bound variable in {binder}");
    (variables[0].clone(), abstraction.body().protect())
}

/// Returns `g(y, renamed)`; the name of `renamed` cannot be parsed.
fn renamed_body(renamed: &DataVariable) -> DataExpression {
    let mut sigma = HashMap::new();
    sigma.insert(DataVariable::new("z"), DataExpression::from(renamed.clone()));
    apply_substitution(&term("g(y, z)", &["y", "z"]), &sigma)
}

/// Rewriting `exists y. g(x, y)` under `{x := y}` must rename the bound `y` apart, since the
/// substituted `y` would otherwise be captured.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_bound_variable_is_renamed_apart_from_a_substituted_image() {
    let spec = identity_spec();
    let y = DataVariable::new("y");
    let input: DataExpression = DataAbstraction::new(
        BinderType::Exists,
        std::slice::from_ref(&y),
        term("g(x, y)", &["x", "y"]),
    )
    .into();

    let mut sigma = HashMap::new();
    sigma.insert(DataVariable::new("x"), DataExpression::from(y.clone()));
    let rewriter = InnermostRewriter::new(&spec);

    let result = rewriter.rewrite_with(&mut rewriter.create_context(), &input, &sigma);
    let (renamed, body) = single_bound_variable(&result);
    assert_ne!(renamed, y, "the bound `y` must be renamed in {result}");
    assert_eq!(body, renamed_body(&renamed));
}

/// The new name occurs neither in the substituted images nor in the binder: `exists y . g(x, y)`
/// under `{x := h(y, y@0)}` renames `y` to `y@1`. Its name does not depend on what was rewritten before.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_new_name_does_not_occur_in_a_substituted_image() {
    let spec = identity_spec();
    let y = DataVariable::new("y");
    let input: DataExpression = DataAbstraction::new(
        BinderType::Exists,
        std::slice::from_ref(&y),
        term("g(x, y)", &["x", "y"]),
    )
    .into();
    let image = DataApplication::with_args(
        &DataExpression::from(DataFunctionSymbol::new("h")),
        &[y, DataVariable::new("y@0")],
    );
    let sigma: HashMap<DataVariable, DataExpression> = [(DataVariable::new("x"), image.into())].into_iter().collect();

    let rewriter = InnermostRewriter::new(&spec);
    let mut context = rewriter.create_context();
    for _ in 0..2 {
        let (renamed, _) = single_bound_variable(&rewriter.rewrite_with(&mut context, &input, &sigma));
        assert_eq!(renamed, DataVariable::new("y@1"));
    }
}

/// The same for a binder in a right-hand side: instantiating `h(x) = exists y. g(x, y)` for
/// `h(y)` must not capture the matched `y`.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_right_hand_side_binder_is_renamed_apart_from_a_matched_value() {
    let y = DataVariable::new("y");
    let mut rule = create_rewrite_rule("h(x)", "x", &["x"]).unwrap();
    rule.rhs = DataAbstraction::new(
        BinderType::Exists,
        std::slice::from_ref(&y),
        term("g(x, y)", &["x", "y"]),
    )
    .into();
    let spec = RewriteSpecification::new(vec![rule]);
    let rewriter = InnermostRewriter::new(&spec);

    let result = rewriter.rewrite(&mut rewriter.create_context(), &term("h(y)", &["y"]));
    let (renamed, body) = single_bound_variable(&result);
    assert_ne!(renamed, y, "the bound `y` must be renamed in {result}");
    assert_eq!(body, renamed_body(&renamed));
}

/// `lambda variables . body`, for a body that is parsed.
fn lambda(variables: &[&str], body: DataExpression) -> DataExpression {
    let variables: Vec<DataVariable> = variables.iter().map(|name| DataVariable::new(*name)).collect();
    DataAbstraction::new(BinderType::Lambda, &variables, body).into()
}

/// `head(arguments..)`, for a head that is not a function symbol.
fn apply(head: &DataExpression, arguments: &[DataExpression]) -> DataExpression {
    DataApplication::with_args(head, arguments).into()
}

/// Asserts that `rewriter` rewrites `input` under `sigma` to `expected`.
#[track_caller]
fn assert_engine_rewrites_to<R: InnerRewriter>(
    rewriter: &R,
    name: &str,
    input: &DataExpression,
    sigma: &HashMap<DataVariable, DataExpression>,
    expected: &DataExpression,
) {
    let result = rewriter.rewrite_with(&mut rewriter.create_context(), input, sigma);
    assert_eq!(result, *expected, "{name} on {input}");
}

/// Asserts that every rewriter rewrites `input` under `sigma` to `expected`.
#[track_caller]
fn assert_rewrites_to(
    spec: &RewriteSpecification,
    input: &DataExpression,
    sigma: &HashMap<DataVariable, DataExpression>,
    expected: &DataExpression,
) {
    assert_engine_rewrites_to(&InnermostRewriter::new(spec), "innermost", input, sigma, expected);
    assert_engine_rewrites_to(&JittyRewriter::new(spec), "jitty", input, sigma, expected);
    assert_engine_rewrites_to(&NaiveRewriter::new(spec), "naive", input, sigma, expected);
    assert_engine_rewrites_to(&SabreRewriter::new(spec), "sabre", input, sigma, expected);
}

/// `body whr variables = values end`.
fn where_clause(body: DataExpression, declarations: &[(&str, DataExpression)]) -> DataExpression {
    let declarations: Vec<DataWhrDecl> = declarations
        .iter()
        .map(|(name, value)| DataWhrDecl::new(DataVariable::new(*name), value.clone()))
        .collect();
    DataWhereClause::new(body, &declarations).into()
}

/// The values of a where clause are outside its scope, and are not captured by a binder in its body.
#[test]
#[cfg_attr(miri, ignore)] // Building the strategies uses bitvec, which violates Stacked Borrows.
fn test_where_clause_binds_the_normal_forms_of_its_values() {
    let spec = identity_spec();
    let v = |name: &str| term(name, &[name]);

    // The variables are swapped, not replaced one after the other.
    let swapped = where_clause(
        term("g(x, y)", &["x", "y"]),
        &[("x", term("f(y)", &["y"])), ("y", term("f(x)", &["x"]))],
    );
    assert_rewrites_to(&spec, &swapped, &HashMap::new(), &term("g(y, x)", &["x", "y"]));

    // The substitution applies to the values and to the variables that the clause does not declare.
    let sigma: HashMap<DataVariable, DataExpression> =
        [(DataVariable::new("x"), v("y")), (DataVariable::new("y"), v("z"))]
            .into_iter()
            .collect();
    let clause = where_clause(term("g(x, y)", &["x", "y"]), &[("x", term("g(x, y)", &["x", "y"]))]);
    assert_rewrites_to(&spec, &clause, &sigma, &term("g(g(y, z), z)", &["y", "z"]));

    let renamed = DataVariable::new("y@0");
    let captured = where_clause(lambda(&["y"], term("g(x, y)", &["x", "y"])), &[("x", v("y"))]);
    let expected = DataAbstraction::new(
        BinderType::Lambda,
        std::slice::from_ref(&renamed),
        renamed_body(&renamed),
    );
    assert_rewrites_to(&spec, &captured, &HashMap::new(), &expected.into());
}

/// The body of a where clause is only rewritten for its values: `down(x)` does not terminate for a
/// variable.
#[test]
#[cfg_attr(miri, ignore)] // Building the strategies uses bitvec, which violates Stacked Borrows.
fn test_body_of_a_where_clause_is_only_rewritten_for_its_values() {
    let spec = RewriteSpecification::new(vec![
        create_rewrite_rule("down(x)", "if(iszero(x), zero, down(pred(x)))", &["x"]).unwrap(),
        create_rewrite_rule("if(true, x, y)", "x", &["x", "y"]).unwrap(),
        create_rewrite_rule("if(false, x, y)", "y", &["x", "y"]).unwrap(),
        create_rewrite_rule("iszero(zero)", "true", &[]).unwrap(),
        create_rewrite_rule("iszero(s(x))", "false", &["x"]).unwrap(),
        create_rewrite_rule("pred(s(x))", "x", &["x"]).unwrap(),
    ]);
    let clause = where_clause(term("down(x)", &["x"]), &[("x", term("s(s(zero))", &[]))]);
    assert_engine_rewrites_to(
        &JittyRewriter::new(&spec),
        "jitty",
        &clause,
        &HashMap::new(),
        &term("zero", &[]),
    );
}

/// Conditions can have binders and where clauses. Both rules always apply, but instantiating them
/// for `y` without renaming would capture it.
#[test]
#[cfg_attr(miri, ignore)] // Building the strategies uses bitvec, which violates Stacked Borrows.
fn test_conditions_with_scopes() {
    let mut rules = functional_spec().rewrite_rules().to_vec();
    rules.push(Rule::with_condition(
        vec![Condition::new(
            lambda(&["y"], term("g(x, y)", &["x", "y"])),
            term("part(x)", &["x"]),
            true,
        )],
        term("binder(x)", &["x"]),
        term("a", &[]),
    ));
    rules.push(Rule::with_condition(
        vec![Condition::new(
            where_clause(
                term("g(x, y)", &["x", "y"]),
                &[("y", term("x", &["x"])), ("x", term("b", &[]))],
            ),
            term("g(b, x)", &["x"]),
            true,
        )],
        term("clause(x)", &["x"]),
        term("a", &[]),
    ));
    let spec = RewriteSpecification::new(rules);
    for input in ["binder(y)", "binder(b)", "clause(y)", "clause(a)"] {
        assert_rewrites_to(&spec, &term(input, &["y"]), &HashMap::new(), &term("a", &[]));
    }
}

/// Substituting in a term with binders and where clauses gives a term with the same normal form as
/// rewriting it under the substitution, so no variable is captured. The random property below checks
/// that more generally through the Sabre rewriter, which substitutes first.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_substitution_does_not_capture() {
    let sigma: HashMap<DataVariable, DataExpression> =
        [(DataVariable::new("x"), term("y", &["y"]))].into_iter().collect();
    let renamed = DataVariable::new("y@0");

    let binder = lambda(&["y"], term("g(x, y)", &["x", "y"]));
    let expected = DataAbstraction::new(
        BinderType::Lambda,
        std::slice::from_ref(&renamed),
        renamed_body(&renamed),
    );
    assert_eq!(apply_substitution(&binder, &sigma), expected.into());

    let clause = where_clause(term("g(x, y)", &["x", "y"]), &[("y", term("f(x)", &["x"]))]);
    let expected = DataWhereClause::new(
        renamed_body(&renamed),
        &[DataWhrDecl::new(renamed, term("f(y)", &["y"]))],
    );
    assert_eq!(apply_substitution(&clause, &sigma), expected.into());
}

/// `(lambda x . lambda y . g(x, y))(y)` is `lambda y@0 . g(y, y@0)`: the argument is not captured.
/// Applying that to `x` puts no `@` in the result.
#[test]
#[cfg_attr(miri, ignore)] // Building the strategies uses bitvec, which violates Stacked Borrows.
fn test_argument_of_a_lambda_is_not_captured() {
    let spec = identity_spec();
    let curried = lambda(&["x"], lambda(&["y"], term("g(x, y)", &["x", "y"])));
    let applied = apply(&curried, &[term("y", &["y"])]);

    let renamed = DataVariable::new("y@0");
    let expected = DataAbstraction::new(
        BinderType::Lambda,
        std::slice::from_ref(&renamed),
        renamed_body(&renamed),
    )
    .into();
    assert_rewrites_to(&spec, &applied, &HashMap::new(), &expected);

    let twice = apply(&applied, &[term("x", &["x"])]);
    assert_rewrites_to(&spec, &twice, &HashMap::new(), &term("g(y, x)", &["x", "y"]));
}

/// The substitution is applied once: neither the variables in the image of a head, nor those in the
/// arguments, are replaced again when the lambda is applied.
#[test]
#[cfg_attr(miri, ignore)] // Building the strategies uses bitvec, which violates Stacked Borrows.
fn test_substitution_is_applied_once_to_an_applied_lambda() {
    let spec = identity_spec();
    let variable = |name: &str| term(name, &[name]);
    let sigma: HashMap<DataVariable, DataExpression> = [
        (DataVariable::new("h"), lambda(&["z"], term("g(z, y)", &["y", "z"]))),
        (DataVariable::new("x"), variable("y")),
        (DataVariable::new("y"), variable("x")),
    ]
    .into_iter()
    .collect();

    let head = apply(&variable("h"), &[variable("x")]);
    assert_rewrites_to(&spec, &head, &sigma, &term("g(y, y)", &["y"]));

    let swapped = apply(&lambda(&["z"], term("g(z, y)", &["y", "z"])), &[variable("x")]);
    assert_rewrites_to(&spec, &swapped, &sigma, &term("g(y, x)", &["x", "y"]));
}

/// The machine does not use the system stack for the nested redex
/// `(lambda x . f(x))((lambda x . f(x))(.. (a)))`.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_deeply_nested_applications_do_not_overflow_the_stack() {
    let spec = identity_spec();
    // The consistency checks of debug builds are quadratic in the stack size.
    let depth = if cfg!(debug_assertions) { 2_000 } else { 100_000 };
    let identity = lambda(&["x"], term("f(x)", &["x"]));
    let mut input = term("a", &[]);
    for _ in 0..depth {
        input = apply(&identity, &[input]);
    }
    // The naive and Sabre rewriters do use the system stack.
    let expected = term("a", &[]);
    assert_engine_rewrites_to(
        &InnermostRewriter::new(&spec),
        "innermost",
        &input,
        &HashMap::new(),
        &expected,
    );
    assert_engine_rewrites_to(&JittyRewriter::new(&spec), "jitty", &input, &HashMap::new(), &expected);
}

/// A curried application that has the shape of a left-hand side, but that no rule matches, is left as
/// it is.
#[test]
#[cfg_attr(miri, ignore)] // Building the strategies uses bitvec, which violates Stacked Borrows.
fn test_curried_application_without_a_matching_rule_is_a_normal_form() {
    let head = term("add(x)", &["x"]);
    let spec = RewriteSpecification::new(vec![
        Rule::new(apply(&head, &[term("zero", &[])]), term("x", &["x"])),
        create_rewrite_rule("f(x)", "x", &["x"]).unwrap(),
    ]);
    for (argument, expected) in [("f(b)", None), ("f(y)", None), ("f(zero)", Some("c"))] {
        let input = apply(&term("add(f(c))", &[]), &[term(argument, &["y"])]);
        let expected = match expected {
            Some(expected) => term(expected, &[]),
            None => {
                let argument = &argument[2..argument.len() - 1];
                apply(&term("add(c)", &[]), &[term(argument, &["y"])])
            }
        };
        assert_rewrites_to(&spec, &input, &HashMap::new(), &expected);
    }
}

/// Nested applications of a variable to an applied lambda. Exploring the normal form of an inner
/// application more than once for every level around it would take exponential time.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_nested_function_values() {
    let spec = identity_spec();
    let head = term("v", &["v"]);
    let wrap = lambda(&["x"], term("k(f(x))", &["x"]));
    let mut input = term("a", &[]);
    let mut expected = input.clone();
    for _ in 0..40 {
        input = apply(&head, &[apply(&wrap, &[input])]);
        expected = apply(
            &head,
            &[DataApplication::with_args(&DataFunctionSymbol::new("k"), &[expected]).into()],
        );
    }
    assert_rewrites_to(&spec, &input, &HashMap::new(), &expected);
}

/// A term over the constants of [functional_spec].
#[derive(Clone, Debug)]
enum Lambda {
    Variable(String),
    Constant(&'static str),
    Apply(Box<Lambda>, Vec<Lambda>),
    Abstract(Vec<String>, Box<Lambda>),
    Where(Box<Lambda>, Vec<(String, Lambda)>),
}

/// The type of a [Lambda]. A random term is typed since rewriting it terminates then.
#[derive(Clone, Debug, PartialEq)]
enum Type {
    Base,
    Function(Vec<Type>, Box<Type>),
}

impl Lambda {
    fn apply(self, arguments: Vec<Lambda>) -> Lambda {
        Lambda::Apply(Box::new(self), arguments)
    }

    fn abstraction(variables: &[&str], body: Lambda) -> Lambda {
        Lambda::Abstract(variables.iter().map(|name| name.to_string()).collect(), Box::new(body))
    }

    fn variable(name: &str) -> Lambda {
        Lambda::Variable(name.to_string())
    }

    fn to_data(&self) -> DataExpression {
        match self {
            Lambda::Variable(name) => DataVariable::new(name.as_str()).into(),
            Lambda::Constant("twice0") => twice0(),
            Lambda::Constant(name) => DataFunctionSymbol::new(*name).into(),
            Lambda::Apply(head, arguments) => {
                let arguments: Vec<DataExpression> = arguments.iter().map(Lambda::to_data).collect();
                apply(&head.to_data(), &arguments)
            }
            Lambda::Abstract(variables, body) => {
                let variables: Vec<&str> = variables.iter().map(String::as_str).collect();
                lambda(&variables, body.to_data())
            }
            Lambda::Where(body, declarations) => {
                let declarations: Vec<(&str, DataExpression)> = declarations
                    .iter()
                    .map(|(name, value)| (name.as_str(), value.to_data()))
                    .collect();
                where_clause(body.to_data(), &declarations)
            }
        }
    }

    /// Returns the term as text in which a bound variable is the position of its binder, so that
    /// it is the same for terms that are equal up to the names of bound variables.
    fn nameless(&self, scope: &mut Vec<String>) -> String {
        match self {
            Lambda::Variable(name) => match scope.iter().rev().position(|bound| bound == name) {
                Some(index) => format!("#{index}"),
                None => name.clone(),
            },
            Lambda::Constant(name) => format!("'{name}"),
            Lambda::Apply(head, arguments) => {
                let arguments: Vec<String> = arguments.iter().map(|argument| argument.nameless(scope)).collect();
                format!("{}({})", head.nameless(scope), arguments.join(","))
            }
            Lambda::Abstract(variables, body) => {
                scope.extend(variables.iter().cloned());
                let body = body.nameless(scope);
                scope.truncate(scope.len() - variables.len());
                format!("[{} {body}]", variables.len())
            }
            Lambda::Where(..) => unreachable!("a normal form has no where clause"),
        }
    }

    /// Replaces variables, and gives every binder new variables so that none is captured.
    fn substitute(&self, sigma: &HashMap<String, Lambda>, next: &mut usize) -> Lambda {
        match self {
            Lambda::Variable(name) => sigma.get(name).cloned().unwrap_or_else(|| self.clone()),
            Lambda::Constant(_) => self.clone(),
            Lambda::Apply(head, arguments) => head.substitute(sigma, next).apply(
                arguments
                    .iter()
                    .map(|argument| argument.substitute(sigma, next))
                    .collect(),
            ),
            Lambda::Abstract(variables, body) => {
                let mut inner = sigma.clone();
                let mut renamed = Vec::new();
                for variable in variables {
                    let name = format!("new{next}");
                    *next += 1;
                    inner.insert(variable.clone(), Lambda::Variable(name.clone()));
                    renamed.push(name);
                }
                Lambda::Abstract(renamed, Box::new(body.substitute(&inner, next)))
            }
            Lambda::Where(body, declarations) => {
                let mut inner = sigma.clone();
                let mut renamed = Vec::new();
                for (variable, value) in declarations {
                    let name = format!("new{next}");
                    *next += 1;
                    inner.insert(variable.clone(), Lambda::Variable(name.clone()));
                    renamed.push((name, value.substitute(sigma, next)));
                }
                Lambda::Where(Box::new(body.substitute(&inner, next)), renamed)
            }
        }
    }

    /// The reference: the normal form for [functional_spec], where applying a lambda performs the
    /// substitution.
    fn normalise(&self, next: &mut usize) -> Lambda {
        match self {
            Lambda::Constant("twice0") => Lambda::abstraction(
                &["x"],
                Lambda::Constant("g").apply(vec![Lambda::variable("x"), Lambda::variable("x")]),
            ),
            Lambda::Variable(_) | Lambda::Constant(_) => self.clone(),
            Lambda::Abstract(variables, body) => Lambda::Abstract(variables.clone(), Box::new(body.normalise(next))),
            Lambda::Apply(head, arguments) => {
                let head = head.normalise(next);
                let arguments: Vec<Lambda> = arguments.iter().map(|argument| argument.normalise(next)).collect();
                head.normalise_application(arguments, next)
            }
            Lambda::Where(body, declarations) => {
                let sigma = declarations
                    .iter()
                    .map(|(name, value)| (name.clone(), value.normalise(next)))
                    .collect();
                body.substitute(&sigma, next).normalise(next)
            }
        }
    }

    fn normalise_application(self, arguments: Vec<Lambda>, next: &mut usize) -> Lambda {
        if let Lambda::Abstract(variables, body) = &self {
            let sigma = variables.iter().cloned().zip(arguments).collect();
            return body.substitute(&sigma, next).normalise(next);
        }

        let constant = |name: &'static str| Lambda::Constant(name);
        match (&self, &arguments[..]) {
            (Lambda::Constant("twice"), [f, x]) => {
                let once = f.clone().normalise_application(vec![x.clone()], next);
                f.clone().normalise_application(vec![once], next)
            }
            (Lambda::Constant("part"), [x]) => {
                let body = constant("g").apply(vec![x.clone(), Lambda::variable("own")]);
                Lambda::abstraction(&["own"], body)
            }
            (Lambda::Constant("sel" | "if"), [Lambda::Constant("a"), x, _]) => x.clone(),
            (Lambda::Constant("sel" | "if"), [Lambda::Constant("b"), _, y]) => y.clone(),
            (Lambda::Constant("sel"), _) => constant("if").apply(arguments),
            (Lambda::Apply(head, first), [y]) if matches!(**head, Lambda::Constant("flip")) => {
                constant("g").apply(vec![y.clone(), first[0].clone()])
            }
            _ => self.apply(arguments),
        }
    }
}

/// Returns `expression` as a [Lambda], with the names of its variables.
fn from_data(expression: &DataExpression) -> String {
    fn convert(expression: &DataExpression, scope: &mut Vec<String>) -> String {
        match expression.kind() {
            DataExpressionKind::Variable(variable) => Lambda::variable(variable.name()).nameless(scope),
            DataExpressionKind::FunctionSymbol(symbol) => format!("'{}", symbol.name()),
            DataExpressionKind::Application(_) => {
                let arguments: Vec<String> = expression
                    .data_arguments()
                    .map(|argument| convert(&argument.protect(), scope))
                    .collect();
                format!(
                    "{}({})",
                    convert(&expression.data_head().protect(), scope),
                    arguments.join(",")
                )
            }
            DataExpressionKind::Abstraction(abstraction) => {
                let variables = abstraction.variables().to_vec();
                scope.extend(variables.iter().map(|variable| variable.name().to_string()));
                let body = convert(&abstraction.body().protect(), scope);
                scope.truncate(scope.len() - variables.len());
                format!("[{} {body}]", variables.len())
            }
            _ => unreachable!("no other terms are generated"),
        }
    }
    convert(expression, &mut Vec::new())
}

/// The function with the rule `twice0 = lambda x . g(x, x)`. Only the symbol of such a rule needs its
/// sort.
fn twice0() -> DataExpression {
    let sort = DataVariable::new("x").sort().protect();
    DataFunctionSymbol::with_sort(
        "twice0",
        SortExpression::from(SortArrow::new(std::slice::from_ref(&sort), &sort)).copy(),
    )
    .into()
}

/// Rules with every way to use a function value: an applied variable, a lambda in a right-hand side,
/// a rule for a function itself and one for a curried application, and a selection that the jitty
/// rewriter is lazy in.
fn functional_spec() -> RewriteSpecification {
    let variables = ["x", "y", "z"];
    let v = |name: &str| term(name, &[name]);
    let rule = |lhs: DataExpression, rhs: DataExpression| Rule::new(lhs, rhs);
    RewriteSpecification::new(vec![
        rule(
            term("twice(x, y)", &variables),
            apply(&v("x"), &[apply(&v("x"), &[v("y")])]),
        ),
        rule(term("part(x)", &variables), lambda(&["y"], term("g(x, y)", &variables))),
        rule(twice0(), lambda(&["x"], term("g(x, x)", &variables))),
        rule(
            apply(&term("flip(x)", &variables), &[v("y")]),
            term("g(y, x)", &variables),
        ),
        rule(term("sel(x, y, z)", &variables), term("if(x, y, z)", &variables)),
        rule(term("if(a, y, z)", &variables), v("y")),
        rule(term("if(b, y, z)", &variables), v("z")),
    ])
}

/// Returns a random term of type `ty` whose variables are those in `scope`. There are few names, so
/// that binders often shadow or capture.
fn random_lambda<R: Rng>(rng: &mut R, ty: &Type, scope: &mut Vec<(String, Type)>, depth: usize) -> Lambda {
    let unary = Type::Function(vec![Type::Base], Box::new(Type::Base));
    let binary = Type::Function(vec![Type::Base; 2], Box::new(Type::Base));
    let ternary = Type::Function(vec![Type::Base; 3], Box::new(Type::Base));

    // The innermost binder of a name decides its type.
    let visible: Vec<String> = ["x", "y", "z"]
        .iter()
        .filter(|name| {
            scope
                .iter()
                .rev()
                .find(|(bound, _)| bound == *name)
                .is_some_and(|(_, bound)| bound == ty)
        })
        .map(|name| name.to_string())
        .collect();
    if !visible.is_empty() && (depth == 0 || rng.random_bool(0.3)) {
        return Lambda::Variable(visible[rng.random_range(0..visible.len())].clone());
    }

    if depth > 0 && rng.random_bool(0.1) {
        let mut names = ["x", "y", "z"].map(str::to_string).to_vec();
        names.rotate_left(rng.random_range(0..3));
        names.truncate(rng.random_range(1..=2));
        let declarations: Vec<(String, Type, Lambda)> = names
            .into_iter()
            .map(|name| {
                let ty = if rng.random_bool(0.5) {
                    Type::Base
                } else {
                    unary.clone()
                };
                let value = random_lambda(rng, &ty, scope, depth - 1);
                (name, ty, value)
            })
            .collect();
        scope.extend(declarations.iter().map(|(name, ty, _)| (name.clone(), ty.clone())));
        let body = random_lambda(rng, ty, scope, depth - 1);
        scope.truncate(scope.len() - declarations.len());
        let declarations = declarations.into_iter().map(|(name, _, value)| (name, value)).collect();
        return Lambda::Where(Box::new(body), declarations);
    }

    match ty {
        Type::Function(domain, codomain) => {
            if *ty == unary && rng.random_bool(0.3) {
                return if rng.random_bool(0.5) {
                    Lambda::Constant("twice0")
                } else {
                    let name = ["part", "flip"][rng.random_range(0..2)];
                    Lambda::Constant(name).apply(vec![random_lambda(rng, &Type::Base, scope, depth.saturating_sub(1))])
                };
            }

            if *ty == ternary && rng.random_bool(0.5) {
                return Lambda::Constant(["if", "sel"][rng.random_range(0..2)]);
            }

            let mut names = ["x", "y", "z"].map(str::to_string).to_vec();
            names.rotate_left(rng.random_range(0..3));
            names.truncate(domain.len());
            scope.extend(names.iter().cloned().zip(domain.iter().cloned()));
            let body = random_lambda(rng, codomain, scope, depth.saturating_sub(1));
            scope.truncate(scope.len() - domain.len());
            Lambda::Abstract(names, Box::new(body))
        }
        Type::Base if depth == 0 => Lambda::Constant(["a", "b"][rng.random_range(0..2)]),
        Type::Base => {
            let (head, domain) = match rng.random_range(0..8) {
                6 => {
                    let curried = Type::Function(vec![Type::Base], Box::new(unary));
                    let first = random_lambda(rng, &Type::Base, scope, depth - 1);
                    let head = random_lambda(rng, &curried, scope, depth - 1);
                    (head.apply(vec![first]), vec![Type::Base])
                }
                0 => (Lambda::Constant("g"), vec![Type::Base; 2]),
                1 => (Lambda::Constant("twice"), vec![unary, Type::Base]),
                2 => (
                    Lambda::Constant(["if", "sel"][rng.random_range(0..2)]),
                    vec![Type::Base; 3],
                ),
                3 => (random_lambda(rng, &binary, scope, depth - 1), vec![Type::Base; 2]),
                5 => (random_lambda(rng, &ternary, scope, depth - 1), vec![Type::Base; 3]),
                4 => {
                    let ty = Type::Function(vec![unary.clone()], Box::new(Type::Base));
                    (random_lambda(rng, &ty, scope, depth - 1), vec![unary])
                }
                _ => (random_lambda(rng, &unary, scope, depth - 1), vec![Type::Base]),
            };
            let arguments = domain
                .iter()
                .map(|ty| random_lambda(rng, ty, scope, depth - 1))
                .collect();
            head.apply(arguments)
        }
    }
}

/// Rewriting a term under a substitution gives the normal form that substituting first gives, up to
/// the names of bound variables. That is a normal form, and does not depend on the context.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_random_applied_lambdas_have_the_normal_form_of_their_reduct() {
    let spec = functional_spec();
    let innermost = InnermostRewriter::new(&spec);
    let mut innermost_context = innermost.create_context();
    let jitty = JittyRewriter::new(&spec);
    let mut jitty_context = jitty.create_context();
    let naive = NaiveRewriter::new(&spec);
    let sabre = SabreRewriter::new(&spec);
    let mut sabre_context = sabre.create_context();

    random_test(2000, |rng| {
        let function = Type::Function(vec![Type::Base; [1, 3][rng.random_range(0..2)]], Box::new(Type::Base));
        let mut scope: Vec<(String, Type)> = vec![
            ("x".to_string(), Type::Base),
            ("y".to_string(), Type::Base),
            ("z".to_string(), function),
        ];
        let input = random_lambda(rng, &Type::Base, &mut scope, 4);

        // The images are normal forms over the variables that the substitution replaces.
        let mut next = 0;
        let mut images: HashMap<String, Lambda> = HashMap::new();
        for (name, ty) in scope.clone() {
            if rng.random_bool(0.7) {
                let image = random_lambda(rng, &ty, &mut scope, 2).normalise(&mut next);
                images.insert(name, image);
            }
        }
        let sigma: HashMap<DataVariable, DataExpression> = images
            .iter()
            .map(|(name, image)| (DataVariable::new(name.as_str()), image.to_data()))
            .collect();

        let expected = input.substitute(&images, &mut next).normalise(&mut next);
        let expected = expected.nameless(&mut Vec::new());

        let term = input.to_data();
        let result = innermost.rewrite_with(&mut innermost_context, &term, &sigma);
        assert_eq!(from_data(&result), expected, "innermost on {term} under {images:?}");
        assert_eq!(
            innermost.rewrite(&mut innermost_context, &result),
            result,
            "the normal form of {term}"
        );
        assert_eq!(
            innermost.rewrite_with(&mut innermost.create_context(), &term, &sigma),
            result,
            "a new context on {term}"
        );

        let result = jitty.rewrite_with(&mut jitty_context, &term, &sigma);
        assert_eq!(from_data(&result), expected, "jitty on {term} under {images:?}");
        assert_eq!(
            jitty.rewrite(&mut jitty_context, &result),
            result,
            "the normal form of {term}"
        );

        let result = naive.rewrite_with(&mut (), &term, &sigma);
        assert_eq!(from_data(&result), expected, "naive on {term} under {images:?}");
        assert_eq!(naive.rewrite(&mut (), &result), result, "the normal form of {term}");

        let result = sabre.rewrite_with(&mut sabre_context, &term, &sigma);
        assert_eq!(from_data(&result), expected, "sabre on {term} under {images:?}");
        assert_eq!(
            sabre.rewrite(&mut sabre_context, &result),
            result,
            "the normal form of {term}"
        );
    });
}

/// Goals over mCRL2 data specifications in which functions are values.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_functions_of_data_specifications_are_applied() {
    let functions = "
        map f: Pos -> Bool;
            g: Pos # Pos -> Bool;
            h: Pos # Pos # Pos -> Bool;
            j: Pos -> Pos # Pos -> Bool;
        eqn f = lambda x: Pos. x > 0;
            g = lambda x, y: Pos. if(x > y, true, false);
            h = lambda x, y, z: Pos. x > y && y > z;
            j = lambda x: Pos. lambda y, z: Pos. x == y;
    ";
    let composition = "
        map comp: (Nat -> Bool) # (Nat -> Nat) -> Nat -> Bool;
        var f: Nat -> Bool; g: Nat -> Nat;
        eqn comp(f, g) = lambda x: Nat. f(g(x));
    ";
    let curried = "
        map add: Nat -> Nat -> Nat;
        var m, n: Nat;
        eqn add(m)(n) = m + 2 * n;
    ";
    // Passing `add` to `use` widens its result, by a lambda for each of its arguments.
    let widened = "
        map add: Nat -> Nat -> Nat;
            use: (Nat -> Nat -> Int) -> Int;
        var m, n: Nat; h: Nat -> Nat -> Int;
        eqn add(m)(n) = m + 2 * n;
            use(h) = h(1)(2);
    ";

    let updated = "
        map k: Nat -> Nat;
        var n: Nat;
        eqn k(n) = 0;
    ";

    for (declarations, goal) in [
        (functions, "f(1) && !g(1, 2) && h(3, 2, 1) && j(3)(3, 1) && !j(3)(2, 1)"),
        (composition, "comp(lambda n: Nat. n < 3, lambda n: Nat. n + 1)(1)"),
        (composition, "!comp(lambda n: Nat. n < 3, lambda n: Nat. n + 1)(2)"),
        (curried, "add(1)(2) == 5"),
        (curried, "(lambda k: Nat -> Nat. k(3))(add(1)) == 7"),
        (widened, "use(add) == 5"),
        ("", "(lambda n: Nat. n + 1)(2) == 3"),
        // The `y` in the value of `h` is the outer one.
        (
            "",
            "!(lambda y: Bool. (lambda h: Bool -> Bool, y: Bool. h(true))(lambda z: Bool. z && y, true))(false)",
        ),
        ("", "(lambda m: Nat. lambda n: Nat. m + 2 * n)(1)(2) == 5"),
        ("", "(x + y whr x = 1, y = 2 end) == 3"),
        ("", "(x + (x whr x = y end) whr x = 1, y = 4 end) == 5"),
        // Functions with the same updates are the same term, in whichever order these are made.
        (updated, "k[0 -> 1][1 -> 2] == k[1 -> 2][0 -> 1]"),
        (updated, "k[0 -> 1][0 -> 2] == k[0 -> 2]"),
        (updated, "k[0 -> 0] == k && k[0 -> 1][0 -> 0] == k"),
        (updated, "k[1 -> 5][0 -> 3][2 -> 4][1 -> 0] == k[2 -> 4][0 -> 3]"),
        (
            updated,
            "(lambda n: Nat. n)[0 -> 1][1 -> 0] == (lambda n: Nat. n)[1 -> 0][0 -> 1]",
        ),
        ("", "(lambda n: Nat. n)[0 -> 2](0) == 2"),
        ("", "(lambda n: Nat. n)[0 -> 2](1) == 1"),
        ("", "(lambda n: Nat. n)[0 -> 2][1 -> 5][0 -> 3](0) == 3"),
        ("", "2 in { n: Nat | n < 3 } && !(3 in { n: Nat | n < 3 })"),
        ("", "2 in { n: Nat | n < 3 } * { n: Nat | n > 1 }"),
        ("", "!(2 in !{ n: Nat | n < 3 })"),
        ("", "1 in { n: Nat | n > 3 } + { 1 }"),
        ("", "count(2, { n: Nat | n * n }) == 4"),
        ("", "count(1, { 1: 2 } + { n: Nat | 1 }) == 3"),
    ] {
        for encoding in [NumberEncoding::Binary, NumberEncoding::MachineWord] {
            let text = format!("{declarations}\nmap goal: Bool;\neqn goal = {goal};");
            let untyped = UntypedDataSpecification::parse(&text).unwrap();
            let typed = DataSpecification::from_untyped_with(untyped, encoding, &mut SourceMap::new())
                .unwrap_or_else(|error| panic!("{goal} type checks: {error:?}"));
            let lowered = lower_data_specification(&typed);
            let query = lowered
                .equations()
                .iter()
                .find(|equation| equation.lhs().to_string() == "goal")
                .expect("the goal has an equation")
                .lhs()
                .protect();

            let spec = RewriteSpecification::from_data_specification(&lowered);
            let expected = DataExpression::bool_literal(true);
            let innermost = InnermostRewriter::new(&spec);
            let result = innermost.rewrite(&mut innermost.create_context(), &query);
            assert_eq!(result, expected, "innermost on {goal} under {encoding:?}");
            let jitty = JittyRewriter::new(&spec);
            let result = jitty.rewrite(&mut jitty.create_context(), &query);
            assert_eq!(result, expected, "jitty on {goal} under {encoding:?}");
            let sabre = SabreRewriter::new(&spec);
            let result = sabre.rewrite(&mut sabre.create_context(), &query);
            assert_eq!(result, expected, "sabre on {goal} under {encoding:?}");
            let result = NaiveRewriter::new(&spec).rewrite(&mut (), &query);
            assert_eq!(result, expected, "naive on {goal} under {encoding:?}");
        }
    }
}
