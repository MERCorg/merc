use std::collections::HashMap;
use std::fmt::Debug;
use std::fs::File;
use std::ops::ControlFlow;
use std::process::Command;

use merc_data::DataExpression;
use merc_data::DataVariable;
use merc_data::Mcrl2DataSpecification;
use merc_data::RepresentativeGenerator;
use merc_data::SortExpression;
use merc_data::free_variables;
use merc_io::mcrl2_path;
use merc_io::temp_dir;
use merc_io::traced_command;
use merc_pbes::Pbes;
use merc_pbes::PbesEquation;
use merc_pbes::PbesError;
use merc_pbes::PbesExpression;
use merc_pbes::PbesFold;
use merc_pbes::PbesKind;
use merc_pbes::PbesLocation;
use merc_pbes::PbesShadowingError;
use merc_pbes::PbesSpecification;
use merc_pbes::PbesWellTypedError;
use merc_pbes::PropositionalVariable;
use merc_pbes::PropositionalVariableInstantiation;
use merc_pbes::PropositionalVariableInstantiationRef;
use merc_pbes::fold_pbes_expr;
use merc_pbes::read_pbes;
use merc_pbes::write_pbes;
use merc_sabre::BoundRewriter;
use merc_sabre::InnerRewriter;
use merc_sabre::InnermostRewriter;
use merc_sabre::RewriteSpecification;
use merc_sabre::Rewriter;
use merc_sabre::utilities::VecSubstitution;
use merc_syntax::FinitePbesConfig;
use merc_syntax::UntypedPbes;
use merc_syntax::random_finite_data_specification;
use merc_syntax::random_finite_pbes;
use merc_syntax::random_pbes;
use merc_typecheck::NumberEncoding;
use merc_utilities::TermTraverse;
use merc_utilities::random_test;
use rand::RngExt;

/// Type checks `text`, asserting it is accepted.
#[track_caller]
fn check_ok(text: &str) {
    let spec = UntypedPbes::parse(text).expect("the specification should parse");
    if let Err(error) = PbesSpecification::from_untyped(spec) {
        panic!("expected the specification to type check:\n{text}\nerror: {error}");
    }
}

/// Type checks `text`, returning the error for the caller to match on the specific variant.
#[track_caller]
fn check_err(text: &str) -> PbesError {
    let spec = UntypedPbes::parse(text).expect("the specification should parse");
    match PbesSpecification::from_untyped(spec) {
        Err(error) => error,
        Ok(_) => panic!("expected the specification to be rejected:\n{text}"),
    }
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_true_and_false_are_accepted() {
    check_ok("pbes mu X = true; init X;");
    check_ok("pbes mu X = false; init X;");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_data_val_expr_against_bool_is_accepted() {
    check_ok("pbes mu X = val(1 == 1); init X;");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_multiple_equations_and_cross_reference_are_accepted() {
    check_ok("pbes mu X = Y; nu Y = X; init Y;");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_self_recursive_prop_var_inst_is_accepted() {
    // Mirrors examples/pbes/a.text.pbes's `nu Y(...) = ... || Y(...) ...` shape.
    check_ok("pbes nu X(n: Nat) = val(n == 0) || X(n); init X(0);");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_prop_var_inst_argument_upcasts_like_any_other_expression() {
    check_ok("pbes mu X(n: Nat) = val(n == n); init X(1);");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_undeclared_propositional_variable_is_rejected() {
    let error = check_err("pbes mu X = true; init Y;");
    assert!(
        matches!(error, PbesError::UndeclaredPropositionalVariable { .. }),
        "got {error:?}"
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_undeclared_propositional_variable_lists_declared_names_as_candidates() {
    let error = check_err("pbes mu X = true; init Y;");
    let PbesError::UndeclaredPropositionalVariable { candidates, .. } = &error else {
        panic!("expected PbesError::UndeclaredPropositionalVariable, got {error:?}");
    };
    assert_eq!(candidates, &["X".to_string()]);
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_undeclared_propositional_variable_inside_a_formula_is_rejected() {
    let error = check_err("pbes mu X = Y; init X;");
    assert!(
        matches!(error, PbesError::UndeclaredPropositionalVariable { .. }),
        "got {error:?}"
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_prop_var_inst_arity_mismatch_is_rejected() {
    let error = check_err("pbes mu X(n: Nat) = true; init X(1, 2);");
    assert!(matches!(error, PbesError::ArityMismatch { .. }), "got {error:?}");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_prop_var_inst_argument_sort_mismatch_is_rejected() {
    let error = check_err("pbes mu X(n: Nat) = true; init X(true);");
    assert!(matches!(error, PbesError::Inference(_)), "got {error:?}");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_quantifier_bound_variable_is_in_scope_for_its_body() {
    check_ok("pbes mu X = forall n: Nat . val(n == n); init X;");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_quantifier_bound_variable_is_out_of_scope_outside_it() {
    let error = check_err("pbes mu X = (forall n: Nat . val(n == n)) && val(n == n); init X;");
    assert!(matches!(error, PbesError::Inference(_)), "got {error:?}");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_equation_parameter_is_in_scope_for_its_own_formula() {
    check_ok("pbes mu X(n: Nat) = val(n == n); init X(1);");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_global_variable_is_in_scope_in_a_formula_and_init() {
    check_ok("glob n: Nat; pbes mu X = val(n == n); init X;");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_equation_parameter_shadows_a_global_of_the_same_name() {
    // `X`'s own `n: Bool` parameter shadows the global `n: Nat`.
    check_ok("glob n: Nat; pbes mu X(n: Bool) = val(n); init X(true);");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_duplicate_equation_parameter_is_rejected() {
    let error = check_err("pbes mu X(n: Nat, n: Bool) = true; init X(1, true);");
    assert!(
        matches!(error, PbesError::DuplicateEquationParameter { .. }),
        "got {error:?}"
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_duplicate_global_variable_is_rejected() {
    let error = check_err("glob n, n: Nat; pbes mu X = true; init X;");
    assert!(
        matches!(error, PbesError::DuplicateGlobalVariable { .. }),
        "got {error:?}"
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_duplicate_propositional_variable_is_rejected() {
    let error = check_err("pbes mu X = true; mu X = false; init X;");
    assert!(
        matches!(error, PbesError::DuplicatePropositionalVariable { .. }),
        "got {error:?}"
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_anonymous_struct_in_global_variable_is_rejected() {
    let error = check_err("glob g: struct x | y; pbes mu X = true; init X;");
    assert!(
        matches!(error, PbesError::AnonymousStructInDeclaration { .. }),
        "got {error:?}"
    );
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_global_variable_is_in_scope_as_a_prop_var_inst_argument() {
    // Distinct from test_global_variable_is_in_scope_in_a_formula_and_init:
    // here the global is passed as a `PropVarInst` argument (both in the
    // equation's formula and in `init`), not just compared against itself in
    // a `val(...)`.
    check_ok("glob dc: Bool; pbes nu X(b: Bool) = val(b) && X(dc); init X(dc);");
}

#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_anonymous_struct_in_equation_parameter_is_rejected() {
    let error = check_err("pbes mu X(g: struct x | y) = true; init X(x);");
    assert!(
        matches!(error, PbesError::AnonymousStructInDeclaration { .. }),
        "got {error:?}"
    );
}

/// Lowering keeps every connective, the shadowing quantifier and the literals `true` and `false`,
/// and widens the argument `1` of the `Nat` parameter of `Y` to `Nat`, which printing leaves out.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn test_lowered_pbes_is_the_image_of_the_text() {
    let pbes = Pbes::from_text(
        "glob g: Bool;
         pbes nu X(b: Bool, n: Nat) = (forall b: Bool . val(b && g) || Y(1)) && (!val(b) => X(false, n)) && true;
              mu Y(n: Nat) = exists m: Nat . val(m < n) && Y(m) || false;
         init X(true, 0);",
    )
    .unwrap();

    assert_eq!(
        pbes.to_string(),
        "glob g: Bool;
pbes
  nu X(b: Bool, n: Nat) = (forall b: Bool . (val(b && g) || Y(1))) && ((!val(b) => X(false, n)) && true);
  mu Y(n: Nat) = exists m: Nat . ((val(m < n) && Y(m)) || false);
init X(true, 0);
"
    );
    let mut arguments = Vec::new();
    pbes.equations[0].formula.copy().visit(|_, kind| {
        if let PbesKind::Instantiation(instantiation) = kind {
            arguments.extend(
                instantiation
                    .arguments()
                    .iter()
                    .map(|argument| argument.try_data_sort()),
            );
        }
        ControlFlow::<()>::Continue(())
    });
    assert_eq!(
        arguments,
        [SortExpression::nat(), SortExpression::bool(), SortExpression::nat()].map(Some)
    );
    assert!(pbes.check_well_typed().is_ok());
}

/// The declarations of the text are the user defined part of the data specification. A structured
/// sort is an alias there, and what it declares is system defined.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn test_lowered_data_specification_declares_the_text_as_user_defined() {
    let pbes = Pbes::from_text(
        "sort D = struct d1 | d2;
         map f: D -> Bool;
         var d: D;
         eqn f(d) = d == d1;
         pbes nu X(d: D) = val(f(d)); init X(d2);",
    )
    .unwrap();

    let user = pbes.data_specification.user_defined();
    let names = |symbols: &[merc_data::DataFunctionSymbol]| -> Vec<String> {
        symbols.iter().map(|symbol| symbol.name().value().to_string()).collect()
    };
    assert!(user.sorts().is_empty());
    assert_eq!(user.aliases().len(), 1);
    assert!(user.constructors().is_empty());
    assert_eq!(names(user.mappings()), ["f"]);
    assert_eq!(user.equations().len(), 1);
    assert!(
        pbes.data_specification.equations().len() > 1,
        "the equations of D and Bool are system defined"
    );
    assert!(names(pbes.data_specification.constructors()).starts_with(&["d1".to_string(), "d2".to_string()]));
}

/// A structured sort is printed as it was written, and a file keeps it, so a reader of either has
/// its constructors, recognisers, projections and equations.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn test_structured_sorts_survive_printing_and_files() {
    let pbes = Pbes::from_text(
        "sort D = struct leaf?is_leaf | node(left: D, Items);
              Items = List(Nat);
         cons unit: Unit;
         sort Unit;
         pbes nu X(d: D) = val(is_leaf(left(node(d, [])))) && val(node(leaf, [1]) < d); init X(node(leaf, []));",
    )
    .unwrap();
    let printed = pbes.to_string();
    assert!(
        printed.contains("D = struct leaf?is_leaf | node(left : D, List(Nat));"),
        "for\n{printed}"
    );
    assert!(
        !printed.contains("map") && !printed.contains("leaf: D"),
        "for\n{printed}"
    );

    let mut file = Vec::new();
    write_pbes(&pbes, &mut file).unwrap();
    let read = read_pbes(&file[..]).unwrap();
    assert_eq!(read.to_string(), printed);

    let expected = normal_form(&pbes, &pbes.data_specification);
    assert_eq!(expected.0[0].formula.to_string(), "true && false");
    for other in [read, Pbes::from_text(&printed).unwrap()] {
        assert_eq!(normal_form(&other, &pbes.data_specification), expected);
    }
}

/// The equations and initial instantiation of `pbes`, where every data expression is replaced by
/// its normal form when its free variables have the representative of their sort in
/// `representatives` as value. An open expression would have several normal forms.
fn normal_form(
    pbes: &Pbes,
    representatives: &Mcrl2DataSpecification,
) -> (Vec<PbesEquation>, PropositionalVariableInstantiation) {
    let inner = InnermostRewriter::new(&RewriteSpecification::from_data_specification(&pbes.data_specification));
    let mut context = inner.create_context();
    let mut rewriter = BoundRewriter::new(&inner, &mut context);
    let mut generator = RepresentativeGenerator::new(representatives);
    let mut evaluate = |expression: &DataExpression| -> DataExpression {
        let sigma: VecSubstitution = free_variables(expression)
            .into_iter()
            .filter_map(|variable| {
                let value = generator.representative(&variable.sort().protect())?;
                Some((variable, rewriter.rewrite(&value)))
            })
            .collect();
        rewriter.rewrite_with(expression, &sigma)
    };
    let instantiation = |evaluate: &mut dyn FnMut(&DataExpression) -> DataExpression,
                         instantiation: PropositionalVariableInstantiationRef<'_>| {
        let arguments: Vec<DataExpression> = instantiation
            .arguments()
            .iter()
            .map(|argument| evaluate(&argument))
            .collect();
        PropositionalVariableInstantiation::new(&instantiation.name().to_string(), &arguments)
    };
    let mut cache = HashMap::new();
    let equations = pbes
        .equations
        .iter()
        .map(|equation| {
            let formula = fold_pbes_expr(&equation.formula.copy(), &mut cache, |_, node| match node {
                PbesFold::True => PbesExpression::true_constant(),
                PbesFold::False => PbesExpression::false_constant(),
                PbesFold::Data(data) => evaluate(&data.protect()).into(),
                PbesFold::Instantiation(inst) => instantiation(&mut evaluate, inst).into(),
                PbesFold::Not(body) => PbesExpression::not(&body),
                PbesFold::And(lhs, rhs) => PbesExpression::and(&lhs, &rhs),
                PbesFold::Or(lhs, rhs) => PbesExpression::or(&lhs, &rhs),
                PbesFold::Imp(lhs, rhs) => PbesExpression::imp(&lhs, &rhs),
                PbesFold::Forall(variables, body) => PbesExpression::forall(&variables.to_vec(), &body),
                PbesFold::Exists(variables, body) => PbesExpression::exists(&variables.to_vec(), &body),
            });
            PbesEquation::new(equation.symbol, equation.variable.clone(), formula)
        })
        .collect();
    let init = instantiation(&mut evaluate, pbes.initial_state.copy());
    (equations, init)
}

/// The data specification of a lowered PBES has the operations of the sorts that occur only in the
/// PBES, written or inferred, and of the sorts these need, so its data expressions have a normal
/// form without `if`, `+` and `count`.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn test_sorts_of_the_equations_have_their_operations() {
    let bag = |text: &str| format!("pbes nu X(b: Bag(Pos)) = X({text}); init X({{:}});");
    let evaluate = |pbes: &Pbes| normal_form(pbes, &pbes.data_specification).0;
    let expected = evaluate(&Pbes::from_text(&bag("{ 2: 1, 3: 1 }")).unwrap());
    for text in [
        "{ 3: 1, 2: 1 }",
        "{ 2: 1 } + { 3: 1 }",
        "if(1 == 0, {:}, { 2: 1, 3: 1 })",
        "if(1 == 1, { 2: 1 }, {:}) + { 3: 1 }",
    ] {
        let pbes = Pbes::from_text(&bag(text)).unwrap();
        assert_eq!(evaluate(&pbes), expected, "for {text}");
    }

    let inferred = Pbes::from_text("pbes nu X = val(count(1, { 1: 2 } + { 1: 1 }) == 3); init X;").unwrap();
    assert_eq!(evaluate(&inferred)[0].formula, PbesExpression::true_constant());

    let update = Pbes::from_text(
        "pbes nu X(f: Nat -> Pos) = X(f[0 -> 2]);
         init X(lambda n: Nat. 1);",
    )
    .unwrap();
    assert!(
        update
            .data_specification
            .mappings()
            .iter()
            .any(|symbol| symbol.name() == "@func_update"),
        "the sort of f has a function update"
    );

    let applied = Pbes::from_text("pbes nu X = val((lambda n: Nat. n)[0 -> 2](0) == 2); init X;").unwrap();
    assert_eq!(evaluate(&applied)[0].formula, PbesExpression::true_constant());
}

/// Asserts that `actual` and `expected` have the same declarations and the same values. Two terms
/// can denote the same value, such as `Nat2Int(n + n)` and `Nat2Int(n) + Nat2Int(n)`, so the data
/// expressions are compared by their [normal_form] with the data specification of `expected`.
///
/// An equation or the initial instantiation is skipped if its normal form is not unique:
///
/// - It still inserts an element in a finite set or bag. The elements are kept in an order, which is
///   undecided for functions and for terms without a value, such as `Int2Nat(-2)`.
/// - It has a lambda, since equal functions can differ in the names of their variables.
fn assert_same_values(actual: &Pbes, expected: &Pbes, text: &str) {
    assert_eq!(actual.global_variables, expected.global_variables, "for\n{text}");
    assert_eq!(
        actual.initial_state.name(),
        expected.initial_state.name(),
        "for\n{text}"
    );
    assert_eq!(actual.equations.len(), expected.equations.len(), "for\n{text}");
    for (actual, expected) in actual.equations.iter().zip(&expected.equations) {
        assert_eq!(actual.symbol, expected.symbol, "for\n{text}");
        assert_eq!(actual.variable, expected.variable, "for\n{text}");
    }

    let (actual, actual_init) = normal_form(actual, &expected.data_specification);
    let (expected, expected_init) = normal_form(expected, &expected.data_specification);
    let is_unique = |normal_form: &dyn Debug| {
        let text = format!("{normal_form:?}");
        !["@fset_insert", "@fbag_insert", "Binder(Lambda"]
            .iter()
            .any(|part| text.contains(part))
    };
    for (actual, expected) in actual.iter().zip(&expected) {
        if is_unique(actual) && is_unique(expected) {
            assert_eq!(actual, expected, "for\n{text}");
        }
    }
    if is_unique(&actual_init) && is_unique(&expected_init) {
        assert_eq!(actual_init, expected_init, "for\n{text}");
    }
}

/// Printing a lowered random PBES gives text that lowers to a PBES with the same declarations and
/// the same values: raising keeps the value of a data expression, not its term.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn test_random_printed_lowered_pbes_lowers_to_itself() {
    random_test(10, |rng| {
        let untyped = if rng.random_bool(0.5) {
            let config = FinitePbesConfig {
                variables: &["a", "b", "c", "d"],
                equations: &["X0", "X1", "X2"],
                depth: 3,
                normalised: rng.random_bool(0.5),
            };
            let data = random_finite_data_specification(rng);
            random_finite_pbes(rng, &data, &config)
        } else {
            let use_quantifiers = rng.random_bool(0.5);
            let use_integers = rng.random_bool(0.5);
            random_pbes(rng, 2, 1, 3, 3, 2, use_quantifiers, use_integers)
        };
        let text = untyped.to_string();
        let spec = PbesSpecification::from_untyped(untyped)
            .unwrap_or_else(|error| panic!("the random PBES type checks:\n{text}\n{error}"));
        let pbes = Pbes::from_specification(&spec);
        let printed = format!("\n{pbes}");
        let reread = Pbes::from_text(&printed).unwrap_or_else(|error| panic!("{error}, for\n{printed}"));

        assert_same_values(&reread, &pbes, &printed);
    });
}

/// The PBES that `txt2pbes` makes of `text`, read back, or `None` if it rejects `text`.
fn txt2pbes(mcrl2: &std::path::Path, text: &str) -> Option<Pbes> {
    let work = temp_dir("test_pbes_lowering").expect("Failed to create a temporary directory");
    let input = work.path().join("input.txt");
    let output = work.path().join("output.pbes");
    std::fs::write(&input, text).expect("Failed to write the input");
    let status = traced_command(Command::new(mcrl2.join("txt2pbes")).arg(&input).arg(&output))
        .unwrap_or_else(|error| panic!("Failed to execute txt2pbes: {error}"));
    if !status.success() {
        return None;
    }
    Some(read_pbes(File::open(&output).expect("txt2pbes wrote its output")).expect("txt2pbes wrote a PBES"))
}

/// The lowering of a random PBES has the same declarations and the same values as the PBES that
/// `txt2pbes` gives, with the machine-word encoding of the toolset. The terms differ where the type
/// checkers convert a number or a function to a larger sort at a different place.
///
/// A PBES that `txt2pbes` rejects is skipped: it does not widen the lambda in `c(lambda x: Real. 0)`
/// for a constructor `c: (Real -> Int) -> S`, and merc does.
#[test]
#[cfg_attr(miri, ignore)] // Runs the toolset.
fn test_mcrl2_lowered_pbes_has_the_values_of_the_toolset_pbes() {
    let Some(mcrl2) = mcrl2_path() else {
        return;
    };
    let mut compared = 0;
    random_test(50, |rng| {
        let untyped = if rng.random_bool(0.5) {
            let config = FinitePbesConfig {
                variables: &["a", "b", "c", "d"],
                equations: &["X0", "X1", "X2"],
                depth: 3,
                normalised: rng.random_bool(0.5),
            };
            let data = random_finite_data_specification(rng);
            random_finite_pbes(rng, &data, &config)
        } else {
            let use_quantifiers = rng.random_bool(0.5);
            let use_integers = rng.random_bool(0.5);
            random_pbes(rng, 2, 1, 3, 3, 2, use_quantifiers, use_integers)
        };
        let text = untyped.to_string();
        let spec = PbesSpecification::from_untyped_with(untyped, NumberEncoding::MachineWord)
            .unwrap_or_else(|error| panic!("the random PBES type checks:\n{text}\n{error}"));
        let lowered = Pbes::from_specification(&spec);
        let Some(expected) = txt2pbes(&mcrl2, &text) else {
            return;
        };
        // Both are evaluated with the equations of merc, since the toolset does not write those of
        // the predefined sorts.
        let expected = Pbes {
            data_specification: lowered.data_specification.clone(),
            ..expected
        };

        assert_same_values(&lowered, &expected, &text);
        compared += 1;
    });
    assert!(compared >= 25, "txt2pbes rejected {} of the 50 PBESs", 50 - compared);
}

/// Sibling quantifiers may reuse a name, and the binders of data expressions bind their variables.
#[test]
#[cfg_attr(miri, ignore)] // Parsing and type checking are too slow under miri.
fn test_well_typed_pbes_is_accepted() {
    for formula in [
        "(forall b: Bool . Y(b)) && ((exists c: Bool . val(c)) || (exists c: Bool . val(g)))",
        "val(exists b: Bool . b) && val(c whr c = true end)",
    ] {
        let pbes = Pbes::from_text(&format!(
            "glob g: Bool; pbes mu X = {formula}; mu Y(b: Bool) = val(b); init X;"
        ))
        .unwrap();
        assert_eq!(pbes.check_well_typed(), Ok(()), "for {formula}");
        assert_eq!(pbes.check_no_shadowing(), Ok(()), "for {formula}");
    }
}

/// A change of a PBES.
type Change = fn(&mut Pbes);

/// Every violation of a condition of [Pbes::check_well_typed] is reported. The type checker rejects the
/// text of such a PBES, so a well typed one is changed.
#[test]
#[cfg_attr(miri, ignore)] // Parsing and type checking are too slow under miri.
fn test_ill_typed_pbes_is_rejected() {
    let equation = |name: &str| PbesLocation::Equation(name.to_string());
    let cases: [(&str, Change, PbesWellTypedError); 8] = [
        (
            "pbes mu X = true; init X;",
            |pbes| pbes.equations.push(pbes.equations[0].clone()),
            PbesWellTypedError::DuplicateEquation { name: "X".into() },
        ),
        (
            "glob b: Nat; pbes mu X(b: Bool) = true; init X(true);",
            |pbes| {
                let mut parameters: Vec<DataVariable> = pbes.equations[0].variable.parameters().iter().collect();
                parameters.append(&mut pbes.global_variables);
                pbes.equations[0].variable = PropositionalVariable::new("X", &parameters);
            },
            PbesWellTypedError::DuplicateParameter {
                location: equation("X"),
                parameter: "b".into(),
            },
        ),
        (
            "glob g: Bool; pbes mu X = true; init X;",
            |pbes| pbes.global_variables.push(pbes.global_variables[0].clone()),
            PbesWellTypedError::DuplicateGlobalVariable { name: "g".into() },
        ),
        (
            "glob b: Bool; pbes mu X = val(b); init X;",
            |pbes| pbes.global_variables.clear(),
            PbesWellTypedError::UndeclaredFreeVariable {
                location: equation("X"),
                variable: "b".into(),
            },
        ),
        (
            // A variable is bound by its name and its sort.
            "glob b: Bool; pbes mu X(b: Nat) = true; mu Y = val(b); init Y;",
            |pbes| {
                pbes.equations[0].formula = pbes.equations[1].formula.clone();
                pbes.global_variables.clear();
            },
            PbesWellTypedError::UndeclaredFreeVariable {
                location: equation("X"),
                variable: "b".into(),
            },
        ),
        (
            "pbes mu X = Y; mu Y = true; init X;",
            |pbes| pbes.equations.truncate(1),
            PbesWellTypedError::UndeclaredPropositionalVariable {
                location: equation("X"),
                name: "Y".into(),
            },
        ),
        (
            "pbes mu X(b: Bool) = true; init X(true);",
            |pbes| pbes.initial_state = PropositionalVariableInstantiation::new("X", &[]),
            PbesWellTypedError::InstantiationMismatch {
                location: PbesLocation::Init,
                instantiation: "X".into(),
                declaration: "X(b: Bool)".into(),
            },
        ),
        (
            "glob n: Nat, b: Bool; pbes mu X = Y(n); mu Y(m: Nat) = true; init X;",
            |pbes| pbes.equations[1].variable = PropositionalVariable::new("Y", &pbes.global_variables[1..]),
            PbesWellTypedError::InstantiationMismatch {
                location: equation("X"),
                instantiation: "Y(n)".into(),
                declaration: "Y(b: Bool)".into(),
            },
        ),
    ];
    for (text, change, expected) in cases {
        let mut pbes = Pbes::from_text(text).unwrap();
        assert_eq!(pbes.check_well_typed(), Ok(()), "for {text}");
        change(&mut pbes);
        assert_eq!(pbes.check_well_typed(), Err(expected), "for {text}");
    }
}

#[test]
#[cfg_attr(miri, ignore)] // Parsing and type checking are too slow under miri.
fn test_shadowing_is_reported() {
    let (location, variable) = (PbesLocation::Equation("X".to_string()), "b".to_string());
    for (text, expected) in [
        (
            "pbes mu X(b: Bool) = exists b: Nat . true; init X(true);",
            PbesShadowingError::Parameter {
                location: location.clone(),
                variable: variable.clone(),
            },
        ),
        (
            "pbes mu X = exists b: Bool . val(b) && (forall b: Bool . val(b)); init X;",
            PbesShadowingError::Quantifier {
                location: location.clone(),
                variable: variable.clone(),
            },
        ),
        (
            "glob b: Bool; pbes mu X = exists b: Bool . val(b); init X;",
            PbesShadowingError::Global { location, variable },
        ),
    ] {
        assert_eq!(
            Pbes::from_text(text).unwrap().check_no_shadowing(),
            Err(expected),
            "for {text}"
        );
    }
}

/// Constructed by hand, since the type checker rejects the same name twice in one quantifier.
#[test]
#[cfg_attr(miri, ignore)] // Parsing and type checking are too slow under miri.
fn test_duplicate_variable_of_a_quantifier_is_reported() {
    let mut pbes = Pbes::from_text("glob b: Bool; pbes mu X = val(b); init X;").unwrap();
    let b = pbes.global_variables.remove(0);
    pbes.equations[0].formula = PbesExpression::exists(&[b.clone(), b], &pbes.equations[0].formula);
    assert_eq!(
        pbes.check_no_shadowing(),
        Err(PbesShadowingError::Quantifier {
            location: PbesLocation::Equation("X".into()),
            variable: "b".into()
        })
    );
}

/// As in mCRL2, a quantifier does not declare the same variable twice, neither in a formula nor in a
/// data expression.
#[test]
#[cfg_attr(miri, ignore)] // Parsing and type checking are too slow under miri.
fn test_duplicate_quantifier_variable_does_not_type_check() {
    for formula in [
        "exists b: Bool, b: Bool . val(b)",
        "exists b: Bool, b: Nat . val(b == 1)",
        "val(exists b: Bool, b: Nat . b == 1)",
    ] {
        let spec = UntypedPbes::parse(&format!("pbes mu X = {formula}; init X;")).unwrap();
        assert!(PbesSpecification::from_untyped(spec).is_err(), "for {formula}");
    }
}
