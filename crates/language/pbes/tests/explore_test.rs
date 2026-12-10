use merc_data::DataApplication;
use merc_data::DataExpression;
use merc_data::DataFunctionSymbol;
use merc_data::DataVariable;
use merc_data::Mcrl2DataSpecification;
use merc_data::SortExpression;
use merc_explore::ExplorationStrategy;
use merc_lowering::lower_data_specification;
use merc_pbes::FixpointSymbol;
use merc_pbes::Pbes;
use merc_pbes::PbesEquation;
use merc_pbes::PbesExpression;
use merc_pbes::PbesGame;
use merc_pbes::PbesVertexLabel;
use merc_pbes::PropositionalVariable;
use merc_pbes::PropositionalVariableInstantiation;
use merc_pbes::explore_pbes;
use merc_syntax::UntypedDataSpecification;
use merc_typecheck::DataSpecification;
use merc_utilities::MercError;
use merc_utilities::Timing;
use merc_utilities::optimized_conjunction;
use merc_vpg::PG;
use merc_vpg::Player;
use merc_vpg::solve_zielonka;

fn explore(pbes: &Pbes) -> Result<PbesGame, MercError> {
    explore_pbes(pbes, None, ExplorationStrategy::Bfs, &Timing::new())
}

/// The winner of the initial vertex of `game`.
fn solve(game: &PbesGame) -> Player {
    let (solution, _) = solve_zielonka(game, false);
    if solution[Player::Even.to_index()][*game.initial_vertex()] {
        Player::Even
    } else {
        Player::Odd
    }
}

/// Lowers the data specification `source`.
fn data_specification(source: &str) -> Mcrl2DataSpecification {
    let untyped = UntypedDataSpecification::parse(source).unwrap();
    lower_data_specification(&DataSpecification::from_untyped(untyped).unwrap())
}

/// A data specification that defines the data parts of [example] as maps.
fn example_data_specification() -> Mcrl2DataSpecification {
    data_specification(
        "
        map guard: Nat # Nat -> Bool;
            next: Nat # Nat -> Nat;
            is_three: Nat -> Bool;
            one: Nat;
        var s, n: Nat;
        eqn guard(s, n) = s == 1 && 0 < n && n < 3;
            next(s, n) = s + n;
            is_three(s) = s == 3;
            one = 1;
    ",
    )
}

/// The map of `data` with the given name.
fn mapping(data: &Mcrl2DataSpecification, name: &str) -> DataFunctionSymbol {
    data.mappings()
        .iter()
        .find(|symbol| symbol.name().value() == name)
        .unwrap_or_else(|| panic!("no map {name}"))
        .clone()
}

/// The application of the map `name` of `data` to `arguments`.
fn apply(data: &Mcrl2DataSpecification, name: &str, arguments: &[DataExpression]) -> DataExpression {
    DataApplication::with_args(&mapping(data, name), arguments).into()
}

fn nat(name: &str) -> DataVariable {
    DataVariable::with_sort(name, SortExpression::nat().copy())
}

fn instantiation(name: &str, arguments: &[DataExpression]) -> PbesExpression {
    PropositionalVariableInstantiation::new(name, arguments).into()
}

/// `init X(one)` for
///
/// ```text
/// mu X(s: Nat) = (exists n: Nat . guard(s, n) && X(next(s, n))) || Y(s);
/// sigma Y(s: Nat) = is_three(s) && Y(s);
/// ```
///
/// From 1 the guard allows the steps to 2 and 3; from 3 the loop on `Y` decides the solution.
fn example(sigma: FixpointSymbol) -> Pbes {
    let data = example_data_specification();
    let s = nat("s");
    let n = nat("n");
    let s_: DataExpression = s.clone().into();
    let n_: DataExpression = n.clone().into();

    let body = optimized_conjunction([
        apply(&data, "guard", &[s_.clone(), n_.clone()]).into(),
        instantiation("X", &[apply(&data, "next", &[s_.clone(), n_])]),
    ]);
    let x = PbesExpression::or(
        &PbesExpression::exists(std::slice::from_ref(&n), &body),
        &instantiation("Y", std::slice::from_ref(&s_)),
    );
    let y = PbesExpression::and(
        &apply(&data, "is_three", std::slice::from_ref(&s_)).into(),
        &instantiation("Y", std::slice::from_ref(&s_)),
    );

    let initial = PropositionalVariableInstantiation::new("X", &[mapping(&data, "one").into()]);
    Pbes::new(
        data,
        Vec::new(),
        vec![
            PbesEquation::new(
                FixpointSymbol::Mu,
                PropositionalVariable::new("X", std::slice::from_ref(&s)),
                x,
            ),
            PbesEquation::new(sigma, PropositionalVariable::new("Y", std::slice::from_ref(&s)), y),
        ],
        initial,
    )
}

/// The instantiations of `game`, as text and sorted.
fn instantiations(game: &PbesGame) -> Vec<String> {
    let mut result: Vec<String> = game
        .vertex_labels()
        .iter()
        .filter_map(|label| match label {
            PbesVertexLabel::Instantiation(instantiation) => Some(instantiation.to_string()),
            _ => None,
        })
        .collect();
    result.sort();
    result
}

/// With `nu` for `Y` the loop on 3 holds, so `X(1)` is true; with `mu` it is false.
#[test]
#[cfg_attr(miri, ignore)] // Rewriting is too slow under miri
fn test_example() {
    for (sigma, expected) in [(FixpointSymbol::Nu, Player::Even), (FixpointSymbol::Mu, Player::Odd)] {
        let game = explore(&example(sigma)).unwrap();
        assert_eq!(solve(&game), expected, "for {sigma:?}");
        assert_eq!(instantiations(&game).len(), 6, "X and Y for 1, 2 and 3");
    }
}

/// `exists n, m: Nat . guard(one, n) && X`: `m` does not occur, so it is removed instead of being
/// enumerated over all of `Nat`, and `X` is moved out of the quantifier. The guard has the
/// solutions 1 and 2, so `X` holds.
#[test]
#[cfg_attr(miri, ignore)] // Rewriting is too slow under miri
fn test_unused_quantified_variable_is_removed() {
    let data = example_data_specification();
    let n = nat("n");
    let m = nat("m");
    let guard = apply(&data, "guard", &[mapping(&data, "one").into(), n.clone().into()]);
    let pbes = Pbes::new(
        data,
        Vec::new(),
        vec![PbesEquation::new(
            FixpointSymbol::Nu,
            PropositionalVariable::new("X", &[]),
            PbesExpression::exists(&[n, m], &PbesExpression::and(&guard.into(), &instantiation("X", &[]))),
        )],
        PropositionalVariableInstantiation::new("X", &[]),
    );

    assert_eq!(solve(&explore(&pbes).unwrap()), Player::Even);
}

/// Alternation: `nu X = Y; mu Y = X` is true and `mu X = Y; nu Y = X` false.
#[test]
fn test_alternation() {
    for (outer, inner, expected) in [
        (FixpointSymbol::Nu, FixpointSymbol::Mu, Player::Even),
        (FixpointSymbol::Mu, FixpointSymbol::Nu, Player::Odd),
    ] {
        let pbes = Pbes::new(
            Mcrl2DataSpecification::default(),
            Vec::new(),
            vec![
                PbesEquation::new(outer, PropositionalVariable::new("X", &[]), instantiation("Y", &[])),
                PbesEquation::new(inner, PropositionalVariable::new("Y", &[]), instantiation("X", &[])),
            ],
            PropositionalVariableInstantiation::new("X", &[]),
        );
        assert_eq!(solve(&explore(&pbes).unwrap()), expected);
    }
}
