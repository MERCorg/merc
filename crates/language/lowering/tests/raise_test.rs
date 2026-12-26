//! Raising lowered data expressions back to mCRL2 text, see `merc_lowering::Pretty`.

use merc_data::DataApplication;
use merc_data::DataExpression;
use merc_data::DataExpressionKind;
use merc_data::DataFunctionSymbol;
use merc_data::DataVariable;
use merc_data::Mcrl2DataSpecification;
use merc_data::SortArrow;
use merc_data::is_data_application;
use merc_lowering::Pretty;
use merc_lowering::RaiseContext;
use merc_lowering::lower_data_specification;
use merc_lowering::lower_expression;
use merc_lowering::raise_data_expression;
use merc_lowering::try_raise_data_expression;
use merc_sabre::InnerRewriter;
use merc_sabre::JittyRewriter;
use merc_sabre::RewriteSpecification;
use merc_syntax::ComplexSort;
use merc_syntax::DataExpr;
use merc_syntax::DataExprKind;
use merc_syntax::IdDecl;
use merc_syntax::Sort;
use merc_syntax::SortExpression;
use merc_syntax::SortExpressionKind;
use merc_syntax::SourceMap;
use merc_syntax::StandardExpressionConfig;
use merc_syntax::UntypedDataSpecification;
use merc_syntax::random_standard_expression;
use merc_typecheck::DataSpecification;
use merc_typecheck::NumberEncoding;
use merc_utilities::Span;
use merc_utilities::random_test;
use rand::Rng;
use rand::RngExt;
use rand::seq::IndexedRandom;
use test_case::test_case;

/// Type checks and lowers `expr_text` against `spec_text`, and pretty prints the result.
#[track_caller]
fn lower_and_raise(spec_text: &str, expr_text: &str, encoding: NumberEncoding) -> String {
    lower_and_raise_in(&mut typed_spec(spec_text, encoding), expr_text)
}

/// Type checks `spec_text` under `encoding`.
#[track_caller]
fn typed_spec(spec_text: &str, encoding: NumberEncoding) -> DataSpecification {
    let untyped = UntypedDataSpecification::parse(spec_text).expect("the specification should parse");
    DataSpecification::from_untyped_with(untyped, encoding, &mut SourceMap::new())
        .expect("the specification should type check")
}

/// See [lower_and_raise], for a specification that is already type checked.
#[track_caller]
fn lower_and_raise_in(spec: &mut DataSpecification, expr_text: &str) -> String {
    let expr = DataExpr::parse(expr_text).expect("the expression should parse");
    let typed = spec
        .typecheck_expression(&expr)
        .unwrap_or_else(|err| panic!("'{expr_text}' should type check: {err}"));
    Pretty::from(&lower_expression(spec, &typed)).to_string()
}

const SPEC: &str = "map f: Nat -> Nat; g: Int # Int -> Bool;";

/// Lowering and then raising an expression prints it as it was written.
#[test_case("1" ; "one")]
#[test_case("0" ; "zero")]
#[test_case("12345" ; "number")]
#[test_case("18446744073709551617" ; "beyond one machine word")]
#[test_case("123456789012345678901234567890" ; "beyond two machine words")]
#[test_case("-5 < 3" ; "negative")]
#[test_case("f(2) + 3 * f(4)" ; "precedence")]
#[test_case("(f(2) + 3) * f(4)" ; "parentheses kept")]
#[test_case("!(true && false) || g(1, -2)" ; "booleans")]
#[test_case("forall m: Nat. f(m) > 0" ; "quantifier")]
#[test_case("[1, 2] ++ [3]" ; "lists")]
#[test_case("{ 1, 2 } + { 3 }" ; "sets")]
#[test_case("{ 1: 2, 3: 1 }" ; "bag")]
#[test_case("x + 1 whr x = 2 end" ; "where clause")]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn test_raise(input: &str) {
    for encoding in [NumberEncoding::Binary, NumberEncoding::MachineWord] {
        assert_eq!(lower_and_raise(SPEC, input, encoding), input, "{encoding:?}");
    }
}

/// An application whose head is not a function symbol, which is printed as an application of that head.
#[test_case("(lambda b: Bool. [b])(true)", "lambda" ; "abstraction applied")]
#[test_case("forall h: Nat -> Nat. h(1) > 0", "h(1)" ; "variable applied")]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn test_raise_application_head(input: &str, expected: &str) {
    for encoding in [NumberEncoding::Binary, NumberEncoding::MachineWord] {
        let raised = lower_and_raise(SPEC, input, encoding);
        assert!(raised.contains(expected), "{encoding:?}: {raised}");
    }
}

/// The internal symbols without a rule in the raising table that rewriting can introduce.
const UNSUPPORTED: [&str; 6] = [
    "@fset_union",
    "@fset_inter",
    "@fbag2fset",
    "@fbag_join",
    "@fbag_inter",
    "@fbag_diff",
];

/// Both number encodings.
const ENCODINGS: [NumberEncoding; 2] = [NumberEncoding::Binary, NumberEncoding::MachineWord];

/// The free variables of the generated expressions.
const VARIABLES: [(&str, Sort); 5] = [
    ("p", Sort::Pos),
    ("n", Sort::Nat),
    ("i", Sort::Int),
    ("x", Sort::Real),
    ("b", Sort::Bool),
];

/// The basic sorts, whose normal forms are compared by value.
const BASIC_SORTS: [Sort; 5] = [Sort::Bool, Sort::Pos, Sort::Nat, Sort::Int, Sort::Real];

/// A random expression of sort `sort` over [VARIABLES].
fn random_expression<R: Rng>(rng: &mut R, sort: &SortExpression, encoding: NumberEncoding) -> DataExpr {
    let variables = VARIABLES.map(|(name, sort)| {
        IdDecl::new(
            name.to_string(),
            SortExpressionKind::Simple(sort).into(),
            Span::default(),
        )
    });
    let config = StandardExpressionConfig {
        depth: 3,
        large_numbers: encoding == NumberEncoding::MachineWord,
    };
    random_standard_expression(rng, sort, &variables, &config)
}

/// The names of [VARIABLES], as the arguments of a function over them.
fn variable_names() -> String {
    VARIABLES.map(|(name, _)| name).join(", ")
}

/// The sort of a function from [VARIABLES] to `sort`.
fn function_sort(sort: &SortExpression) -> String {
    format!("{} -> {sort}", VARIABLES.map(|(_, sort)| sort.name()).join(" # "))
}

/// Random constants for [VARIABLES], as the arguments of a function over them.
fn random_arguments<R: Rng>(rng: &mut R, encoding: NumberEncoding) -> String {
    let config = StandardExpressionConfig {
        depth: 0,
        large_numbers: encoding == NumberEncoding::MachineWord,
    };
    VARIABLES
        .map(|(_, sort)| {
            random_standard_expression(rng, &SortExpressionKind::Simple(sort).into(), &[], &config).to_string()
        })
        .join(", ")
}

/// The lowered specification of `equations` over [VARIABLES], with the
/// mappings `maps` (`name: sort` pairs), type checked under `encoding`.
#[track_caller]
fn lowered_spec(maps: &str, equations: &str, encoding: NumberEncoding) -> Mcrl2DataSpecification {
    let variables = VARIABLES.map(|(name, sort)| format!("{name}: {sort};")).join(" ");
    let text = format!("map {maps}\nvar {variables}\neqn {equations}");
    let untyped =
        UntypedDataSpecification::parse(&text).unwrap_or_else(|error| panic!("{text}\nshould parse: {error}"));
    let spec = DataSpecification::from_untyped_with(untyped, encoding, &mut SourceMap::new())
        .unwrap_or_else(|error| panic!("{text}\nshould type check under {encoding:?}: {error}"));
    lower_data_specification(&spec)
}

/// The right-hand side of the equation for `name` in `spec`.
#[track_caller]
fn rhs(spec: &Mcrl2DataSpecification, name: &str) -> DataExpression {
    spec.equations()
        .iter()
        .find(|equation| equation.lhs().data_head().to_string() == name)
        .unwrap_or_else(|| panic!("there is an equation for {name}"))
        .rhs()
        .protect()
}

/// The normal forms, under one rewriter of `spec`, of the right-hand sides of the equations for
/// `names`. Innermost rewriting would not terminate on `exp`, whose equations recurse in a branch
/// of an `if`. The rewriter ignores an equation with a binder, so rewriting its left-hand side would
/// not reach the right-hand side.
#[track_caller]
fn normal_forms_of(spec: &Mcrl2DataSpecification, names: &[String]) -> Vec<DataExpression> {
    let rules = RewriteSpecification::from_data_specification(spec);
    let rewriter = JittyRewriter::new(&rules);
    let mut context = rewriter.create_context();
    names
        .iter()
        .map(|name| rewriter.rewrite(&mut context, &rhs(spec, name)))
        .collect()
}

/// Returns true iff `normal_form` is an application of the mapping `name`, so iff the rewriter
/// ignores the equation for `name`. It does so for, among others, an equation with a binder or with
/// a function symbol that also occurs with another arity, such as `@zero_` in a bag literal.
fn is_ignored(name: &str, normal_form: &DataExpression) -> bool {
    is_data_application(normal_form) && normal_form.data_head().to_string() == name
}

/// Whether a raised expression is small enough to type check again. That takes time exponential in
/// the nesting of arithmetic and of conditionals, and the text of a normal form with shared subterms,
/// such as that of `n div p` in the binary encoding, can be exponentially larger than the term.
fn is_small(raised: &str) -> bool {
    raised.len() <= 70 && raised.matches("if(").count() <= 2
}

/// What [check_raise_properties] could check of its expressions.
#[derive(Default)]
struct Checked {
    /// The number of normal forms that were raised and type checked.
    raised: usize,
    /// The number of raised expressions that were compared by value.
    compared: usize,
}

/// Checks Q1, Q2 and Q3 of `raise_data_expression` for the normal forms of `cases` under
/// `encoding`. They share a specification and a rewriter, which take long to build.
///
/// - Q1: the raised normal form of an expression prints without `@`.
/// - Q2: it type checks over the same free variables, at the sort of the expression.
/// - Q3: for closed arguments, it has the same normal form as the expression. Sets and bags are
///   compared through `in` and `count` in the Boolean and natural-number expressions instead. An
///   expression whose equation the rewriter ignores is not compared, see [is_ignored].
///
/// Skips a normal form that violates P4 by one of the [UNSUPPORTED] symbols, and checks only Q1 for
/// one whose raised text does not satisfy `is_checked`, such as [is_small].
#[track_caller]
fn check_raise_properties<R: Rng>(
    rng: &mut R,
    cases: &[(SortExpression, DataExpr)],
    encoding: NumberEncoding,
    is_checked: fn(&str) -> bool,
    checked: &mut Checked,
) {
    let mut maps = String::new();
    let mut equations = String::new();
    let parameters = variable_names();
    for (index, (sort, expr)) in cases.iter().enumerate() {
        maps.push_str(&format!(" q1_{index}: {};", function_sort(sort)));
        equations.push_str(&format!("\n q1_{index}({parameters}) = {expr};"));
    }
    let names: Vec<String> = (0..cases.len()).map(|index| format!("q1_{index}")).collect();
    let normal_forms = normal_forms_of(&lowered_spec(&maps, &equations, encoding), &names);

    let mut raised_cases = Vec::new();
    for (index, ((sort, expr), normal_form)) in cases.iter().zip(normal_forms).enumerate() {
        let raised = match try_raise_data_expression(&normal_form, &RaiseContext::default()) {
            Ok(raised) => raised.pretty().to_string(),
            Err(error) => {
                let error = error.to_string();
                assert!(
                    UNSUPPORTED
                        .iter()
                        .any(|name| error.contains(&format!("{name} cannot be raised"))),
                    "{encoding:?}: {expr}\n{error}"
                );
                continue;
            }
        };
        assert!(
            !raised.contains('@'),
            "{encoding:?}: {expr}\nhas the normal form {normal_form}\nraised to {raised}"
        );
        if !is_checked(&raised) {
            continue;
        }

        maps.push_str(&format!(" q2_{index}: {};", function_sort(sort)));
        equations.push_str(&format!("\n q2_{index}({parameters}) = {raised};"));
        if matches!(sort.node, SortExpressionKind::Simple(_)) {
            for round in 0..3 {
                let arguments = random_arguments(rng, encoding);
                maps.push_str(&format!(" c1_{index}_{round}, c2_{index}_{round}: {sort};"));
                equations.push_str(&format!(
                    "\n c1_{index}_{round} = q1_{index}({arguments});\n c2_{index}_{round} = q2_{index}({arguments});"
                ));
            }
        }
        raised_cases.push((index, sort, expr, raised));
    }

    // Q2: this type checks the raised expressions.
    let spec = lowered_spec(&maps, &equations, encoding);
    checked.raised += raised_cases.len();

    raised_cases.retain(|(_, sort, _, _)| matches!(sort.node, SortExpressionKind::Simple(_)));
    let names: Vec<String> = raised_cases
        .iter()
        .flat_map(|(index, ..)| {
            (0..3).flat_map(move |round| [format!("c1_{index}_{round}"), format!("c2_{index}_{round}")])
        })
        .collect();
    let values = normal_forms_of(&spec, &names);
    for ((index, _, expr, raised), values) in raised_cases.iter().zip(values.chunks(6)) {
        if is_ignored(&format!("q1_{index}"), &values[0]) || is_ignored(&format!("q2_{index}"), &values[1]) {
            continue;
        }
        checked.compared += 1;
        for pair in values.chunks(2) {
            assert_eq!(pair[0], pair[1], "{encoding:?}: {expr}\nraised to {raised}");
        }
    }
}

/// Q1, Q2 and Q3: the raised normal form of a random expression has no `@`, type checks, and has
/// the value of the expression, in both encodings.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn test_random_raised_normal_forms_have_no_internal_symbols_and_the_same_value() {
    let nat: SortExpression = SortExpressionKind::Simple(Sort::Nat).into();
    let containers = [ComplexSort::FSet, ComplexSort::FBag, ComplexSort::Set, ComplexSort::Bag];
    let sorts: Vec<SortExpression> = BASIC_SORTS
        .into_iter()
        .map(SortExpressionKind::Simple)
        .chain(containers.map(|container| SortExpressionKind::Complex(container, Box::new(nat.clone()))))
        .map(SortExpression::from)
        .collect();

    let mut checked = Checked::default();
    random_test(3, |rng| {
        for encoding in ENCODINGS {
            let cases: Vec<(SortExpression, DataExpr)> = (0..25)
                .map(|_| {
                    let sort = sorts.choose(rng).expect("not empty").clone();
                    let expr = random_expression(rng, &sort, encoding);
                    (sort, expr)
                })
                .collect();
            check_raise_properties(rng, &cases, encoding, is_small, &mut checked);
        }
    });
    // Most of the 150 expressions can be raised, and most of those of a basic sort compared.
    assert!(
        checked.raised >= 100,
        "only {} normal forms were raised",
        checked.raised
    );
    assert!(checked.compared >= 40, "only {} were compared", checked.compared);
}

/// Q1, Q2 and Q3 for square roots that the equations of the binary encoding unfold, since their
/// argument has more than two known binary digits, as often as twice.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn test_unfolded_square_roots_raise_to_the_same_value() {
    let nat: SortExpression = SortExpressionKind::Simple(Sort::Nat).into();
    let boolean: SortExpression = SortExpressionKind::Simple(Sort::Bool).into();
    let cases = [
        (&nat, "sqrt(p)"),
        (&nat, "sqrt(4 * p)"),
        (&nat, "sqrt(4 * p + 3) + 1"),
        (&nat, "sqrt(16 * p + 5)"),
        (&nat, "sqrt(sqrt(4 * p))"),
        (&nat, "sqrt(4 * p) * n"),
        (&nat, "if(sqrt(4 * p) > 3, sqrt(p), n)"),
        (&boolean, "sqrt(4 * p) == n"),
    ]
    .map(|(sort, text)| (sort.clone(), DataExpr::parse(text).unwrap()));

    random_test(1, |rng| {
        for encoding in ENCODINGS {
            let mut checked = Checked::default();
            check_raise_properties(rng, &cases, encoding, |_| true, &mut checked);
            assert_eq!(
                (checked.raised, checked.compared),
                (cases.len(), cases.len()),
                "{encoding:?}"
            );
        }
    });
}

/// The specification of the round-trip tests: a function of each numeric sort.
const NUMBERS: &str = "map k: Pos -> Pos; f: Nat -> Nat; g: Int -> Int; h: Real -> Real;";

/// The values of the boundary tests: around one and two machine words, in decimal.
const BOUNDARY_VALUES: [&str; 8] = [
    "18446744073709551615",
    "18446744073709551616",
    "18446744073709551617",
    "36893488147419103232",
    "340282366920938463463374607431768211455",
    "340282366920938463463374607431768211456",
    "340282366920938463463374607449215955529",
    "340282366920938463481821351505477763072",
];

/// Q4: raising a lowered numeral gives the numeral back, at every numeric sort and in both
/// encodings, for `n` and, at `Int` and `Real`, for `-n`.
#[track_caller]
fn check_numeral_round_trip(specs: &mut [DataSpecification; 2], n: &str) {
    let mut inputs = vec![
        format!("f({n})"),
        format!("g({n})"),
        format!("h({n})"),
        format!("g(-{n})"),
        format!("h(-{n})"),
    ];
    if n != "0" {
        inputs.push(format!("k({n})"));
    }
    for input in &inputs {
        for (spec, encoding) in specs.iter_mut().zip(ENCODINGS) {
            assert_eq!(&lower_and_raise_in(spec, input), input, "{encoding:?}");
        }
    }
}

/// Q4 on the boundary values.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn test_raise_boundary_numerals() {
    let mut specs = ENCODINGS.map(|encoding| typed_spec(NUMBERS, encoding));
    for n in ["0", "1"].iter().chain(BOUNDARY_VALUES.iter()) {
        check_numeral_round_trip(&mut specs, n);
    }
}

/// Q4 on random numerals of up to five machine words.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn test_random_numerals_raise_to_themselves() {
    let mut specs = ENCODINGS.map(|encoding| typed_spec(NUMBERS, encoding));
    random_test(100, |rng| {
        let length = rng.random_range(1..=100usize);
        let mut n: String = (0..length)
            .map(|_| char::from(b'0' + rng.random_range(0..10u8)))
            .collect();
        n = n.trim_start_matches('0').to_string();
        if n.is_empty() {
            n.push('0');
        }
        check_numeral_round_trip(&mut specs, &n);
    });
}

/// Q4: a closed expression raises to the same text in both encodings once rewritten, a numeral
/// or a fraction at the numeric sorts.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn test_random_closed_normal_forms_raise_alike_in_both_encodings() {
    random_test(1, |rng| {
        // The binary encoding must evaluate the same expressions, so their numbers are small.
        let numbers = NumberEncoding::Binary;
        let parameters = variable_names();
        let mut sorts = Vec::new();
        let mut maps = String::new();
        let mut equations = String::new();
        for index in 0..40 {
            let sort = *BASIC_SORTS.choose(rng).expect("not empty");
            let sort_expression = SortExpressionKind::Simple(sort).into();
            let expr = random_expression(rng, &sort_expression, numbers);
            let arguments = random_arguments(rng, numbers);
            maps.push_str(&format!(
                " q_{index}: {}; c_{index}: {sort};",
                function_sort(&sort_expression)
            ));
            equations.push_str(&format!(
                "\n q_{index}({parameters}) = {expr};\n c_{index} = q_{index}({arguments});"
            ));
            sorts.push(sort);
        }

        let raised = ENCODINGS.map(|encoding| {
            let spec = lowered_spec(&maps, &equations, encoding);
            let names: Vec<String> = (0..sorts.len()).map(|index| format!("c_{index}")).collect();
            normal_forms_of(&spec, &names)
                .iter()
                .enumerate()
                .filter(|(index, normal_form)| !is_ignored(&format!("q_{index}"), normal_form))
                .map(|(index, normal_form)| (index, Pretty::from(normal_form).to_string()))
                .collect::<Vec<_>>()
        });
        assert_eq!(raised[0], raised[1], "{equations}");

        // The rewriter also ignores the equation of a bag literal, see [is_ignored], so an operation
        // on a bag such as `Bag2Set` can remain, and shows the literal.
        let values: Vec<_> = raised[0].iter().filter(|(_, value)| !value.contains('{')).collect();
        assert!(values.len() >= 20, "only {} were rewritten to a value", values.len());

        for (index, value) in values {
            if sorts[*index] == Sort::Bool {
                assert!(
                    value == "true" || value == "false",
                    "c_{index} is {value} in {equations}"
                );
                continue;
            }
            let numeral = value.trim_start_matches('-');
            let is_numeral = |text: &str| !text.is_empty() && text.bytes().all(|byte| byte.is_ascii_digit());
            let is_fraction = numeral
                .split_once(" / ")
                .is_some_and(|(a, b)| is_numeral(a) && is_numeral(b));
            assert!(
                is_numeral(numeral) || is_fraction,
                "c_{index} is {value} in {equations}"
            );
        }
    });
}

/// The function symbol `name` that lowering the standard sorts declares under `encoding`.
fn standard_symbol(name: &str, encoding: NumberEncoding) -> DataFunctionSymbol {
    let spec = lowered_spec("q: Nat;", "q = 0;", encoding);
    spec.constructors()
        .iter()
        .chain(spec.mappings())
        .find(|symbol| symbol.name().value() == name)
        .unwrap_or_else(|| panic!("{name} is declared"))
        .clone()
}

/// A variable of an internal sort violates P2.
#[test]
#[should_panic(expected = "internal sort")]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn test_raising_a_variable_of_an_internal_sort_panics() {
    let digit = standard_symbol("@most_significant_digit_pos", NumberEncoding::MachineWord);
    let sort = digit.sort().protect();
    let word = SortArrow::from(sort).domain().iter().next().expect("one argument");
    let variable: DataExpression = DataVariable::with_sort("w", word.copy()).into();
    raise_data_expression(
        &DataApplication::with_args(&digit, &[variable]).into(),
        &RaiseContext::default(),
    );
}

/// The term `@powerlog2(p)`, which cannot be raised: `@powerlog2` means something only inside the
/// pattern of the square root.
fn helper_outside_its_pattern() -> DataExpression {
    let powerlog2 = standard_symbol("@powerlog2", NumberEncoding::Binary);
    let sort = powerlog2.sort().protect();
    let pos = SortArrow::from(merc_aterm::ATerm::from(sort))
        .domain()
        .iter()
        .next()
        .expect("one argument");
    let variable: DataExpression = DataVariable::with_sort("p", pos.copy()).into();
    DataApplication::with_args(&powerlog2, &[variable]).into()
}

/// Displaying does not panic on a term that cannot be raised, but prints the term.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn test_displaying_an_expression_that_cannot_be_raised_prints_the_term() {
    let term = helper_outside_its_pattern();
    assert!(try_raise_data_expression(&term, &RaiseContext::default()).is_err());
    assert_eq!(Pretty::from(&term).to_string(), term.to_string());
}

/// Raising shares the suffixes of a literal, so a long one takes neither quadratic time and memory
/// nor a deep call stack.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn test_raising_a_long_list_gives_all_elements() {
    const LENGTH: usize = 50_000;
    let spec = lowered_spec("q: List(Bool);", "q = [true];", NumberEncoding::Binary);
    let singleton = normal_forms_of(&spec, &["q".to_string()]).remove(0);
    let DataExpressionKind::FunctionSymbol(cons) = singleton.data_head().kind() else {
        panic!("{singleton} is an application of |>");
    };
    let mut list = singleton.data_arg(1).protect();
    for _ in 0..LENGTH {
        list = DataApplication::with_args(&cons, &[singleton.data_arg(0).protect(), list]).into();
    }

    let raised = raise_data_expression(&list, &RaiseContext::default());
    let DataExprKind::List(elements) = &raised.node else {
        panic!("a chain of |> is raised to a list");
    };
    assert_eq!(elements.len(), LENGTH);
}
