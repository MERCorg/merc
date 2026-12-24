//! Raising lowered data expressions back to mCRL2 text, see `merc_lowering::Pretty`.

use merc_data::DataApplication;
use merc_data::DataExpression;
use merc_data::DataFunctionSymbol;
use merc_data::DataVariable;
use merc_data::Mcrl2DataSpecification;
use merc_data::SortArrow;
use merc_lowering::Pretty;
use merc_lowering::RaiseContext;
use merc_lowering::lower_data_specification;
use merc_lowering::lower_expression;
use merc_lowering::raise_data_expression;
use merc_sabre::InnerRewriter;
use merc_sabre::InnermostRewriter;
use merc_sabre::RewriteSpecification;
use merc_syntax::DataExpr;
use merc_syntax::SourceMap;
use merc_syntax::UntypedDataSpecification;
use merc_typecheck::DataSpecification;
use merc_typecheck::NumberEncoding;
use merc_utilities::random_test;
use rand::Rng;
use rand::RngExt;
use rand::seq::IndexedRandom;
use test_case::test_case;

/// Type checks and lowers `expr_text` against `spec_text`, and pretty prints the result.
#[track_caller]
fn lower_and_raise(spec_text: &str, expr_text: &str, encoding: NumberEncoding) -> String {
    let untyped = UntypedDataSpecification::parse(spec_text).expect("the specification should parse");
    let mut spec = DataSpecification::from_untyped_with(untyped, encoding, &mut SourceMap::new())
        .expect("the specification should type check");
    let expr = DataExpr::parse(expr_text).expect("the expression should parse");
    let typed = spec
        .typecheck_expression(&expr)
        .unwrap_or_else(|err| panic!("'{expr_text}' should type check: {err}"));
    Pretty::from(&lower_expression(&spec, &typed)).to_string()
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
#[test_case("x + 1 whr x = 2 end" ; "where clause")]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn test_raise(input: &str) {
    for encoding in [NumberEncoding::Binary, NumberEncoding::MachineWord] {
        assert_eq!(lower_and_raise(SPEC, input, encoding), input, "{encoding:?}");
    }
}

/// An application whose head is not a function symbol, which the printer once took for one.
#[test_case("(lambda b: Bool. [b])(true)", "lambda" ; "abstraction applied")]
#[test_case("forall h: Nat -> Nat. h(1) > 0", "h(1)" ; "variable applied")]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn test_raise_application_head(input: &str, expected: &str) {
    for encoding in [NumberEncoding::Binary, NumberEncoding::MachineWord] {
        let raised = lower_and_raise(SPEC, input, encoding);
        assert!(raised.contains(expected), "{encoding:?}: {raised}");
    }
}

/// Both number encodings.
const ENCODINGS: [NumberEncoding; 2] = [NumberEncoding::Binary, NumberEncoding::MachineWord];

/// The sorts of the generated expressions.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Kind {
    Bool,
    Pos,
    Nat,
    Int,
    Real,
    FSet,
    FBag,
    Set,
    Bag,
}

impl Kind {
    /// The sort as specification text; the containers hold natural numbers.
    fn sort(self) -> &'static str {
        match self {
            Kind::Bool => "Bool",
            Kind::Pos => "Pos",
            Kind::Nat => "Nat",
            Kind::Int => "Int",
            Kind::Real => "Real",
            Kind::FSet => "FSet(Nat)",
            Kind::FBag => "FBag(Nat)",
            Kind::Set => "Set(Nat)",
            Kind::Bag => "Bag(Nat)",
        }
    }
}

/// The free variables of the generated expressions: `p: Pos`, `n: Nat`, `i: Int`, `x: Real` and
/// `b: Bool`, in this order.
const PARAMETERS: &str = "Pos # Nat # Int # Real # Bool";

/// A generator of random well-typed expressions over the free variables of [PARAMETERS].
struct Generator {
    /// Whether numbers may be large, beyond one or two machine words. The binary encoding does
    /// arithmetic one bit at a time, so it gets small numbers only.
    large: bool,
    /// The variable of sort `Nat`: `n`, or `y` in the body of a comprehension that binds `y`.
    nat: &'static str,
}

impl Generator {
    /// A positive numeral: small, or near a power of `2^64` when large numbers are allowed.
    fn positive<R: Rng>(&self, rng: &mut R) -> String {
        if self.large && rng.random_bool(0.4) {
            let base = ["18446744073709551616", "340282366920938463463374607431768211456"]
                .choose(rng)
                .expect("not empty");
            let offset: i64 = rng.random_range(-2..=2);
            return num_text_add(base, offset);
        }
        rng.random_range(1..=20u32).to_string()
    }

    /// A random expression of sort `kind`, of at most `depth` levels of operators.
    fn expression<R: Rng>(&self, rng: &mut R, kind: Kind, depth: usize) -> String {
        if depth == 0 {
            return self.leaf(rng, kind);
        }
        let d = depth - 1;
        let mut e = |kind: Kind, rng: &mut R| self.expression(rng, kind, d);
        let choice = rng.random_range(0..12u32);
        match kind {
            Kind::Bool => match choice {
                0 => format!("!{}", e(Kind::Bool, rng)),
                1 => format!("({} && {})", e(Kind::Bool, rng), e(Kind::Bool, rng)),
                2 => format!("({} || {})", e(Kind::Bool, rng), e(Kind::Bool, rng)),
                3 => format!("({} < {})", e(Kind::Nat, rng), e(Kind::Nat, rng)),
                4 => format!("({} <= {})", e(Kind::Int, rng), e(Kind::Int, rng)),
                5 => format!("({} < {})", e(Kind::Real, rng), e(Kind::Real, rng)),
                6 => format!("({} == {})", e(Kind::Pos, rng), e(Kind::Pos, rng)),
                7 => format!("({} in {})", e(Kind::Nat, rng), e(Kind::Set, rng)),
                8 => format!("({} in {})", e(Kind::Nat, rng), e(Kind::FSet, rng)),
                9 => format!("({} in {})", e(Kind::Nat, rng), e(Kind::Bag, rng)),
                _ => self.leaf(rng, kind),
            },
            Kind::Pos => match choice {
                0 => format!("({} + {})", e(Kind::Pos, rng), e(Kind::Pos, rng)),
                1 => format!("({} * {})", e(Kind::Pos, rng), e(Kind::Pos, rng)),
                2 => format!("max({}, {})", e(Kind::Pos, rng), e(Kind::Pos, rng)),
                3 => format!("min({}, {})", e(Kind::Pos, rng), e(Kind::Pos, rng)),
                4 => format!("succ({})", e(Kind::Nat, rng)),
                5 => format!(
                    "if({}, {}, {})",
                    e(Kind::Bool, rng),
                    e(Kind::Pos, rng),
                    e(Kind::Pos, rng)
                ),
                6 => format!("({} + {})", e(Kind::Pos, rng), e(Kind::Nat, rng)),
                _ => self.leaf(rng, kind),
            },
            Kind::Nat => match choice {
                0 => format!("({} + {})", e(Kind::Nat, rng), e(Kind::Nat, rng)),
                1 => format!("({} * {})", e(Kind::Nat, rng), e(Kind::Nat, rng)),
                2 => format!("({} div {})", e(Kind::Nat, rng), e(Kind::Pos, rng)),
                3 => format!("({} mod {})", e(Kind::Nat, rng), e(Kind::Pos, rng)),
                4 => format!("max({}, {})", e(Kind::Nat, rng), e(Kind::Nat, rng)),
                5 => format!("pred({})", e(Kind::Pos, rng)),
                6 => format!("exp({}, {})", e(Kind::Nat, rng), rng.random_range(0..=3u32)),
                7 => format!("abs({})", e(Kind::Int, rng)),
                8 if self.large => format!("sqrt({})", e(Kind::Nat, rng)),
                8 => format!("min({}, {})", e(Kind::Nat, rng), e(Kind::Nat, rng)),
                9 => format!("count({}, {})", e(Kind::Nat, rng), e(Kind::Bag, rng)),
                10 => format!("#{}", e(Kind::FSet, rng)),
                _ => self.leaf(rng, kind),
            },
            Kind::Int => match choice {
                0 => format!("({} + {})", e(Kind::Int, rng), e(Kind::Int, rng)),
                1 => format!("({} - {})", e(Kind::Int, rng), e(Kind::Int, rng)),
                2 => format!("({} * {})", e(Kind::Int, rng), e(Kind::Int, rng)),
                3 => format!("({} div {})", e(Kind::Int, rng), e(Kind::Pos, rng)),
                4 => format!("({} mod {})", e(Kind::Int, rng), e(Kind::Pos, rng)),
                5 => format!("-{}", e(Kind::Nat, rng)),
                6 => format!("({} - {})", e(Kind::Nat, rng), e(Kind::Nat, rng)),
                7 => format!("pred({})", e(Kind::Int, rng)),
                8 => format!("floor({})", e(Kind::Real, rng)),
                9 => format!("round({})", e(Kind::Real, rng)),
                10 => format!("exp({}, {})", e(Kind::Int, rng), rng.random_range(0..=3u32)),
                _ => self.leaf(rng, kind),
            },
            Kind::Real => match choice {
                0 => format!("({} + {})", e(Kind::Real, rng), e(Kind::Real, rng)),
                1 => format!("({} - {})", e(Kind::Real, rng), e(Kind::Real, rng)),
                2 => format!("({} * {})", e(Kind::Real, rng), e(Kind::Real, rng)),
                3 => format!("({} / {})", e(Kind::Real, rng), e(Kind::Pos, rng)),
                4 => format!("-{}", e(Kind::Real, rng)),
                5 => format!("abs({})", e(Kind::Real, rng)),
                6 => format!("max({}, {})", e(Kind::Real, rng), e(Kind::Real, rng)),
                7 => format!("({} / {})", e(Kind::Int, rng), e(Kind::Pos, rng)),
                _ => self.leaf(rng, kind),
            },
            // Finite sets and bags with constant elements: their union, intersection and difference
            // of elements with free variables are not raised yet (UNSUPPORTED in the table).
            Kind::FSet => match choice {
                0..=2 => format!("({} + {})", self.leaf(rng, kind), self.leaf(rng, kind)),
                3..=4 => format!("({} * {})", self.leaf(rng, kind), self.leaf(rng, kind)),
                5..=6 => format!("({} - {})", self.leaf(rng, kind), self.leaf(rng, kind)),
                _ => self.leaf(rng, kind),
            },
            Kind::FBag => match choice {
                0..=2 => format!("({} + {})", self.leaf(rng, kind), self.leaf(rng, kind)),
                3..=4 => format!("({} * {})", self.leaf(rng, kind), self.leaf(rng, kind)),
                _ => self.leaf(rng, kind),
            },
            Kind::Set => match choice {
                0 => format!("{{ y: Nat | {} }}", self.binding_y().expression(rng, Kind::Bool, d)),
                1 => format!("!{}", e(Kind::Set, rng)),
                2 => format!("({} + {})", e(Kind::Set, rng), e(Kind::Set, rng)),
                3 => format!("({} * {})", e(Kind::Set, rng), e(Kind::Set, rng)),
                4 => format!("({} - {})", e(Kind::Set, rng), e(Kind::Set, rng)),
                5 => format!("Bag2Set({})", e(Kind::Bag, rng)),
                _ => self.leaf(rng, kind),
            },
            Kind::Bag => match choice {
                0 => format!("{{ y: Nat | {} }}", self.binding_y().expression(rng, Kind::Nat, d)),
                1 => format!("({} + {})", e(Kind::Bag, rng), e(Kind::Bag, rng)),
                2 => format!("({} * {})", e(Kind::Bag, rng), e(Kind::Bag, rng)),
                3 => format!("({} - {})", e(Kind::Bag, rng), e(Kind::Bag, rng)),
                4 => format!("Set2Bag({})", e(Kind::Set, rng)),
                _ => self.leaf(rng, kind),
            },
        }
    }

    /// The generator for the body of a comprehension that binds `y: Nat`, so that the body
    /// depends on the element.
    fn binding_y(&self) -> Generator {
        Generator {
            large: self.large,
            nat: "y",
        }
    }

    /// A variable or a constant of sort `kind`.
    fn leaf<R: Rng>(&self, rng: &mut R, kind: Kind) -> String {
        let small = |rng: &mut R| rng.random_range(0..=6u32).to_string();
        match kind {
            Kind::Bool => ["b", "true", "false"].choose(rng).expect("not empty").to_string(),
            Kind::Pos => {
                if rng.random_bool(0.4) {
                    "p".to_string()
                } else {
                    self.positive(rng)
                }
            }
            Kind::Nat => match rng.random_range(0..3u32) {
                0 => self.nat.to_string(),
                1 => "0".to_string(),
                _ => self.positive(rng),
            },
            Kind::Int => match rng.random_range(0..3u32) {
                0 => "i".to_string(),
                1 => format!("-{}", self.positive(rng)),
                _ => self.positive(rng),
            },
            Kind::Real => match rng.random_range(0..3u32) {
                0 => "x".to_string(),
                1 => format!("({} / {})", self.positive(rng), rng.random_range(1..=7u32)),
                _ => self.positive(rng),
            },
            Kind::FSet | Kind::Set => {
                let elements: Vec<String> = (0..rng.random_range(0..=3usize)).map(|_| small(rng)).collect();
                format!("{{{}}}", elements.join(", "))
            }
            Kind::FBag | Kind::Bag => {
                let elements: Vec<String> = (0..rng.random_range(1..=3usize))
                    .map(|_| format!("{}: {}", small(rng), rng.random_range(1..=3u32)))
                    .collect();
                format!("{{{}}}", elements.join(", "))
            }
        }
    }
}

/// `base + offset` for a decimal numeral `base` that is larger than `|offset|`.
fn num_text_add(base: &str, offset: i64) -> String {
    let mut digits: Vec<u8> = base.bytes().map(|digit| digit - b'0').collect();
    let mut carry = offset;
    for digit in digits.iter_mut().rev() {
        if carry == 0 {
            break;
        }
        let value = i64::from(*digit) + carry;
        *digit = value.rem_euclid(10) as u8;
        carry = value.div_euclid(10);
    }
    let text: String = digits.iter().map(|digit| char::from(b'0' + digit)).collect();
    text.trim_start_matches('0').to_string()
}

/// The lowered specification of `equations` over the free variables of [PARAMETERS], with the
/// mappings `maps` (`name: sort` pairs), type checked under `encoding`.
#[track_caller]
fn lowered_spec(maps: &str, equations: &str, encoding: NumberEncoding) -> Mcrl2DataSpecification {
    let text = format!("map {maps}\nvar p: Pos; n: Nat; i: Int; x: Real; b: Bool;\neqn {equations}");
    let untyped =
        UntypedDataSpecification::parse(&text).unwrap_or_else(|error| panic!("{text}\nshould parse: {error}"));
    let spec = DataSpecification::from_untyped_with(untyped, encoding, &mut SourceMap::new())
        .unwrap_or_else(|error| panic!("{text}\nshould type check under {encoding:?}: {error}"));
    lower_data_specification(&spec)
}

/// The normal forms, under one rewriter of `spec`, of the left-hand sides of the equations for
/// `names`.
fn normal_forms_of(spec: &Mcrl2DataSpecification, names: &[String]) -> Vec<DataExpression> {
    let rules = RewriteSpecification::from_data_specification(spec);
    let rewriter = InnermostRewriter::new(&rules);
    let mut context = rewriter.create_context();
    names
        .iter()
        .map(|name| {
            let lhs = spec
                .equations()
                .iter()
                .find(|equation| equation.lhs().data_head().to_string() == *name)
                .unwrap_or_else(|| panic!("there is an equation for {name}"))
                .lhs()
                .protect();
            rewriter.rewrite(&mut context, &lhs)
        })
        .collect()
}

/// A random closed argument list for the free variables of [PARAMETERS].
fn random_arguments<R: Rng>(rng: &mut R, generator: &Generator) -> String {
    format!(
        "{}, {}, {}, {} / {}, {}",
        generator.positive(rng),
        rng.random_range(0..=30u32),
        rng.random_range(-30..=30i32),
        rng.random_range(-30..=30i32),
        rng.random_range(1..=9u32),
        rng.random_bool(0.5)
    )
}

/// Checks Q1, Q2 and Q3 of `raise_data_expression` for `expr` of sort `kind` under `encoding`.
///
/// - Q1: the raised normal form of `expr` prints without `@`.
/// - Q2: it type checks over the same free variables, at the sort of `expr`.
/// - Q3: for closed arguments, it has the same normal form as `expr`. Sets and bags are compared
///   through `in` and `count` in the Boolean and natural-number expressions instead.
#[track_caller]
fn check_raise_properties<R: Rng>(
    rng: &mut R,
    expr: &str,
    kind: Kind,
    encoding: NumberEncoding,
    generator: &Generator,
) {
    let sort = kind.sort();
    let spec = lowered_spec(
        &format!("q1: {PARAMETERS} -> {sort};"),
        &format!("q1(p, n, i, x, b) = {expr};"),
        encoding,
    );
    let [normal_form] = <[DataExpression; 1]>::try_from(normal_forms_of(&spec, &["q1".to_string()]))
        .expect("one name gives one normal form");
    let raised = Pretty::from(&normal_form).to_string();
    assert!(
        !raised.contains('@'),
        "{encoding:?}: {expr}\nhas the normal form {normal_form}\nraised to {raised}"
    );

    if !matches!(kind, Kind::Bool | Kind::Pos | Kind::Nat | Kind::Int | Kind::Real) {
        // Q2 only: a function-valued container has no unique normal form to compare.
        lowered_spec(
            &format!("q2: {PARAMETERS} -> {sort};"),
            &format!("q2(p, n, i, x, b) = {raised};"),
            encoding,
        );
        return;
    }

    let arguments: Vec<String> = (0..3).map(|_| random_arguments(rng, generator)).collect();
    let mut maps = format!("q1, q2: {PARAMETERS} -> {sort};");
    let mut equations = format!("q1(p, n, i, x, b) = {expr};\n q2(p, n, i, x, b) = {raised};");
    for (index, arguments) in arguments.iter().enumerate() {
        maps.push_str(&format!(" c1_{index}, c2_{index}: {sort};"));
        equations.push_str(&format!(
            "\n c1_{index} = q1({arguments});\n c2_{index} = q2({arguments});"
        ));
    }
    let spec = lowered_spec(&maps, &equations, encoding);
    let names: Vec<String> = (0..arguments.len())
        .flat_map(|index| [format!("c1_{index}"), format!("c2_{index}")])
        .collect();
    let normal_forms = normal_forms_of(&spec, &names);
    for (arguments, pair) in arguments.iter().zip(normal_forms.chunks(2)) {
        assert_eq!(
            pair[0], pair[1],
            "{encoding:?}: {expr}\nraised to {raised}\ndiffers at ({arguments})"
        );
    }
}

/// Q1, Q2 and Q3: the raised normal form of a random expression has no `@`, type checks, and has
/// the value of the expression, in both encodings.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn test_random_raised_normal_forms_have_no_internal_symbols_and_the_same_value() {
    random_test(150, |rng| {
        let kind = *[
            Kind::Bool,
            Kind::Pos,
            Kind::Nat,
            Kind::Int,
            Kind::Real,
            Kind::FSet,
            Kind::FBag,
            Kind::Set,
            Kind::Bag,
        ]
        .choose(rng)
        .expect("not empty");
        for encoding in ENCODINGS {
            let generator = Generator {
                large: encoding == NumberEncoding::MachineWord,
                nat: "n",
            };
            let expr = generator.expression(rng, kind, 3);
            eprintln!("DEBUG {encoding:?} {kind:?} {expr}");
            check_raise_properties(rng, &expr, kind, encoding, &generator);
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
fn check_numeral_round_trip(n: &str) {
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
        for encoding in ENCODINGS {
            assert_eq!(&lower_and_raise(NUMBERS, input, encoding), input, "{encoding:?}");
        }
    }
}

/// Q4 on the boundary values.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn test_raise_boundary_numerals() {
    for n in ["0", "1"].iter().chain(BOUNDARY_VALUES.iter()) {
        check_numeral_round_trip(n);
    }
}

/// Q4 on random numerals of up to five machine words.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn test_random_numerals_raise_to_themselves() {
    random_test(100, |rng| {
        let length = rng.random_range(1..=100usize);
        let mut n: String = (0..length)
            .map(|_| char::from(b'0' + rng.random_range(0..10u8)))
            .collect();
        n = n.trim_start_matches('0').to_string();
        if n.is_empty() {
            n.push('0');
        }
        check_numeral_round_trip(&n);
    });
}

/// Q4: a closed expression raises to the same text in both encodings once rewritten, a numeral
/// or a fraction at the numeric sorts.
#[test]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn test_random_closed_normal_forms_raise_alike_in_both_encodings() {
    random_test(20, |rng| {
        let kind = *[Kind::Bool, Kind::Pos, Kind::Nat, Kind::Int, Kind::Real]
            .choose(rng)
            .expect("not empty");
        let generator = Generator { large: false, nat: "n" };
        let closed = format!(
            "q(p, n, i, x, b) whr p = {}, n = {}, i = {}, x = {}, b = {} end",
            generator.positive(rng),
            rng.random_range(0..=30u32),
            rng.random_range(-30..=30i32),
            rng.random_range(-30..=30i32),
            rng.random_bool(0.5),
        );
        let expr = generator.expression(rng, kind, 3);
        let sort = kind.sort();
        let raised: Vec<String> = ENCODINGS
            .iter()
            .map(|&encoding| {
                let spec = lowered_spec(
                    &format!("q: {PARAMETERS} -> {sort}; c: {sort};"),
                    &format!("q(p, n, i, x, b) = {expr};\n c = {closed};"),
                    encoding,
                );
                let [normal_form] = <[DataExpression; 1]>::try_from(normal_forms_of(&spec, &["c".to_string()]))
                    .expect("one name gives one normal form");
                Pretty::from(&normal_form).to_string()
            })
            .collect();
        assert_eq!(raised[0], raised[1], "{expr} with {closed}");
        if kind != Kind::Bool {
            let numeral = raised[0].trim_start_matches('-');
            let fraction = numeral.split_once(" / ");
            let is_numeral = |text: &str| !text.is_empty() && text.bytes().all(|byte| byte.is_ascii_digit());
            assert!(
                is_numeral(numeral) || fraction.is_some_and(|(a, b)| is_numeral(a) && is_numeral(b)),
                "{expr} with {closed} raised to {}",
                raised[0]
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
    let word = SortArrow::from(merc_aterm::ATerm::from(sort))
        .domain()
        .iter()
        .next()
        .expect("one argument");
    let variable: DataExpression = DataVariable::with_sort("w", word.copy()).into();
    raise_data_expression(
        &DataApplication::with_args(&digit, &[variable]).into(),
        &RaiseContext::default(),
    );
}

/// `@powerlog2` means something only inside the pattern of the square root, so outside it P3 is
/// violated.
#[test]
#[should_panic(expected = "@powerlog2")]
#[cfg_attr(miri, ignore)] // pest calls into psm, which miri does not support.
fn test_raising_a_helper_outside_its_pattern_panics() {
    let powerlog2 = standard_symbol("@powerlog2", NumberEncoding::Binary);
    let sort = powerlog2.sort().protect();
    let pos = SortArrow::from(merc_aterm::ATerm::from(sort))
        .domain()
        .iter()
        .next()
        .expect("one argument");
    let variable: DataExpression = DataVariable::with_sort("p", pos.copy()).into();
    raise_data_expression(
        &DataApplication::with_args(&powerlog2, &[variable]).into(),
        &RaiseContext::default(),
    );
}
