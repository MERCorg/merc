use merc_data::DataApplication;
use merc_data::DataExpression;
use merc_data::DataFunctionSymbol;
use merc_data::DataVariable;
use merc_data::Mcrl2DataSpecification;
use merc_data::SortExpression;
use merc_lowering::lower_data_specification;
use merc_pbes::FixpointSymbol;
use merc_pbes::Pbes;
use merc_pbes::PbesEquation;
use merc_pbes::PbesExpression;
use merc_pbes::PropositionalVariable;
use merc_pbes::PropositionalVariableInstantiation;
use merc_syntax::UntypedDataSpecification;
use merc_typecheck::DataSpecification as TypedDataSpecification;

/// Lowers a data specification that defines the data parts of [paper_example] as maps.
pub fn paper_data_specification() -> Mcrl2DataSpecification {
    let source = "
        map guard: Nat # Nat -> Bool;
            next: Nat # Nat -> Nat;
            is_three: Nat -> Bool;
            one, three: Nat;
        var s, n: Nat;
        eqn guard(s, n) = s == 1 && 0 < n && n < 3;
            next(s, n) = s + n;
            is_three(s) = s == 3;
            one = 1;
            three = 3;
    ";
    let untyped = UntypedDataSpecification::parse(source).unwrap();
    lower_data_specification(&TypedDataSpecification::from_untyped(untyped).unwrap())
}

/// The map of `data` with the given name.
pub fn mapping(data: &Mcrl2DataSpecification, name: &str) -> DataFunctionSymbol {
    data.mappings()
        .iter()
        .find(|symbol| symbol.name().value() == name)
        .unwrap_or_else(|| panic!("no map {name}"))
        .clone()
}

/// The application of the map `name` of `data` to `arguments`.
pub fn apply(data: &Mcrl2DataSpecification, name: &str, arguments: &[DataExpression]) -> DataExpression {
    DataApplication::with_args(&mapping(data, name), arguments).into()
}

/// The example of Stramaglia, Keiren, Laveaux and Willemse (TACAS 2025), with the data parts
/// defined by [paper_data_specification], `init X(one)`, and the fixpoint `sigma` for `Y`:
///
/// ```text
/// mu X(s: Nat) = (exists n: Nat . guard(s, n) && (X(next(s, n)) || Zneg_0_(s, next(s, n)))
///                  && Zpos_0_(s, next(s, n))) || Y(s);
/// sigma Y(s: Nat) = is_three(s) && (Y(s) || Zneg_1_(s, s)) && Zpos_1_(s, s);
/// ```
///
/// The paper uses `nu` for `Y`, which makes the PBES true.
pub fn paper_example(sigma: FixpointSymbol) -> Pbes {
    let data = paper_data_specification();
    let s = DataVariable::with_sort("s", SortExpression::nat().copy());
    let s1 = DataVariable::with_sort("s1", SortExpression::nat().copy());
    let n = DataVariable::with_sort("n", SortExpression::nat().copy());
    let s_: DataExpression = s.clone().into();
    let n_: DataExpression = n.clone().into();
    let instantiation = |name: &str, arguments: &[DataExpression]| -> PbesExpression {
        PropositionalVariableInstantiation::new(name, arguments).into()
    };

    let next = apply(&data, "next", &[s_.clone(), n_.clone()]);
    let body = merc_utilities::optimized_conjunction([
        apply(&data, "guard", &[s_.clone(), n_.clone()]).into(),
        PbesExpression::or(
            &instantiation("X", std::slice::from_ref(&next)),
            &instantiation("Zneg_0_", &[s_.clone(), next.clone()]),
        ),
        instantiation("Zpos_0_", &[s_.clone(), next.clone()]),
    ]);
    let x = PbesExpression::or(
        &PbesExpression::exists(std::slice::from_ref(&n), &body),
        &instantiation("Y", std::slice::from_ref(&s_)),
    );
    let y = merc_utilities::optimized_conjunction([
        apply(&data, "is_three", std::slice::from_ref(&s_)).into(),
        PbesExpression::or(
            &instantiation("Y", std::slice::from_ref(&s_)),
            &instantiation("Zneg_1_", &[s_.clone(), s_.clone()]),
        ),
        instantiation("Zpos_1_", &[s_.clone(), s_.clone()]),
    ]);

    let parameters = [s.clone(), s1];
    let equation = |symbol, name: &str, parameters: &[DataVariable], formula| {
        PbesEquation::new(symbol, PropositionalVariable::new(name, parameters), formula)
    };
    let initial = PropositionalVariableInstantiation::new("X", &[mapping(&data, "one").into()]);
    Pbes::new(
        data,
        Vec::new(),
        vec![
            equation(FixpointSymbol::Mu, "X", std::slice::from_ref(&s), x),
            equation(sigma, "Y", std::slice::from_ref(&s), y),
            equation(
                FixpointSymbol::Nu,
                "Zpos_0_",
                &parameters,
                PbesExpression::true_constant(),
            ),
            equation(
                FixpointSymbol::Nu,
                "Zpos_1_",
                &parameters,
                PbesExpression::true_constant(),
            ),
            equation(
                FixpointSymbol::Nu,
                "Zneg_0_",
                &parameters,
                PbesExpression::false_constant(),
            ),
            equation(
                FixpointSymbol::Nu,
                "Zneg_1_",
                &parameters,
                PbesExpression::false_constant(),
            ),
        ],
        initial,
    )
}
