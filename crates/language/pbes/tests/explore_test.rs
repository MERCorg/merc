use merc_data::BasicSort;
use merc_data::ContainerSortKind;
use merc_data::DataVariable;
use merc_data::Mcrl2DataSpecification;
use merc_data::SortAlias;
use merc_data::SortCons;
use merc_data::SortExpression;
use merc_explore::ExplorationStrategy;
use merc_pbes::AppliedPbesTransformation;
use merc_pbes::EXPLICIT_PBES_PREPROCESSING;
use merc_pbes::Pbes;
use merc_pbes::PbesExpression;
use merc_pbes::PbesGame;
use merc_pbes::PbesTransformation;
use merc_pbes::PbesVertexLabel;
use merc_pbes::PropositionalVariable;
use merc_pbes::PropositionalVariableInstantiation;
use merc_pbes::RhsTransform;
use merc_pbes::SYMBOLIC_PBES_PREPROCESSING;
use merc_pbes::SrfExplorer;
use merc_pbes::TransformedPbes;
use merc_pbes::explore_pbes;
use merc_pbes::explore_pbes_parallel;
use merc_pbes::explore_pbes_symbolic_game;
use merc_pbes::pbes_to_srf;
use merc_pbes::quantifiers_inside;
use merc_pbes::read_pbes;
use merc_pbes::unify_parameters;
use merc_pbes::write_pbes;
use merc_rewriter::InnerDataRewriter;
use merc_rewriter::RewriterKind;
use merc_symbolic::LddBackend;
use merc_symbolic::ReachabilityOptions;
use merc_symbolic::SymbolicLpsOptions;
use merc_utilities::Boolean;
use merc_utilities::MercError;
use merc_utilities::Timing;
use merc_vpg::ExtendedParityGame;
use merc_vpg::PG;
use merc_vpg::Player;
use merc_vpg::solve_symbolic_zielonka;
use merc_vpg::solve_zielonka;
use test_case::test_case;

/// Explores `pbes` after merging its nested quantifiers and moving them inwards.
fn explore(pbes: &Pbes) -> Result<PbesGame, MercError> {
    explore_with(&quantifiers_inside(pbes), true)
}

/// Explores `pbes`, which the explorer prepares with the usual transformations when `prepare` is
/// true, and with none otherwise.
fn explore_with(pbes: &Pbes, prepare: bool) -> Result<PbesGame, MercError> {
    explore_pbes(
        pbes,
        &rewriter(pbes),
        if prepare { EXPLICIT_PBES_PREPROCESSING } else { &[] },
        None,
        ExplorationStrategy::Bfs,
        &Timing::new(),
    )
}

/// A rewriter for the data expressions of `pbes`.
fn rewriter(pbes: &Pbes) -> InnerDataRewriter {
    InnerDataRewriter::new(RewriterKind::default(), &pbes.data_specification).unwrap()
}

/// The PBES that `text` describes.
#[track_caller]
fn pbes(text: &str) -> Pbes {
    Pbes::from_text(text).unwrap_or_else(|error| panic!("{text}\nis a valid PBES: {error}"))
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

/// From 1 the guard allows the steps to 2 and 3; from 3 the loop on `Y` decides the solution: with
/// `nu` for `Y` it holds, so `X(1)` is true, and with `mu` it is false. The fixpoint of `Y` is `sigma`.
fn example(sigma: &str) -> Pbes {
    pbes(&format!(
        "
        pbes mu X(s: Nat) = (exists n: Nat . val(s == 1 && 0 < n && n < 3) && X(s + n)) || Y(s);
             {sigma} Y(s: Nat) = val(s == 3) && Y(s);
        init X(1);
        "
    ))
}

#[test]
#[cfg_attr(miri, ignore)] // Rewriting is too slow under miri
fn test_example() {
    for (sigma, expected) in [("nu", Player::Even), ("mu", Player::Odd)] {
        let game = explore(&example(sigma)).unwrap();
        assert_eq!(solve(&game), expected, "for {sigma}");
        assert_eq!(instantiations(&game).len(), 6, "X and Y for 1, 2 and 3");
    }
}

/// The winner of the initial vertex of the symbolic game of `pbes`, and its number of vertices.
fn solve_symbolic(pbes: &Pbes, reset: bool) -> (Player, String) {
    solve_symbolic_with(pbes, SYMBOLIC_PBES_PREPROCESSING, reset)
}

/// As [solve_symbolic], after the given `transformations`.
fn solve_symbolic_with(pbes: &Pbes, transformations: &[PbesTransformation], reset: bool) -> (Player, String) {
    let rewriter = rewriter(pbes);
    let pbes = TransformedPbes::new(pbes, &rewriter, transformations)
        .unwrap()
        .to_pbes();
    let srf = unify_parameters(&pbes_to_srf(&pbes, true).unwrap(), reset).unwrap();
    let storage = oxidd::ldd::new_manager(1 << 16, 1 << 14, 1);
    let result = explore_pbes_symbolic_game(
        &storage,
        SrfExplorer::new(&srf, &rewriter).unwrap(),
        &SymbolicLpsOptions::default(),
        &ReachabilityOptions::default(),
        false,
        &Timing::new(),
    )
    .unwrap();
    let count = storage
        .len_cached(&result.vertices, &mut Default::default())
        .to_string();
    let game = ExtendedParityGame::new(result.game, result.initial_vertex, result.sinks);
    (solve_symbolic_zielonka(&game, true).unwrap().0, count)
}

/// As [test_example], explored symbolically.
#[test]
#[cfg_attr(miri, ignore)] // oxidd does not work with miri.
fn test_symbolic_example() {
    for (sigma, expected) in [("nu", Player::Even), ("mu", Player::Odd)] {
        for reset in [false, true] {
            assert_eq!(
                solve_symbolic(&example(sigma), reset),
                (expected, "6".to_string()),
                "for {sigma} and reset = {reset}, X and Y for 1, 2 and 3"
            );
        }
    }
}

/// A data expression with a binder around a parameter, where no variable has to be renamed.
#[test]
#[cfg_attr(miri, ignore)] // oxidd does not work with miri.
fn test_data_expression_with_a_binder_around_a_parameter() {
    let pbes = pbes("pbes nu X(n: Nat) = val(exists b: Bool . b == (n == 1)) && X(n); init X(1);");
    assert_eq!(solve(&explore(&pbes).unwrap()), Player::Even);
    assert_eq!(solve_symbolic(&pbes, false), (Player::Even, "1".to_string()));
}

/// The value of `n` is irrelevant for `Y`, so the vertices of `Y` are only equal when it is reset.
#[test]
#[cfg_attr(miri, ignore)] // oxidd does not work with miri.
fn test_symbolic_reset_of_irrelevant_parameters() {
    let pbes = pbes("pbes nu X(n: Nat) = Y && (val(n == 3) || X(n + 1)); nu Y = Y; init X(1);");

    // X(1), X(2) and X(3), each with a Y of its own, or a shared one.
    assert_eq!(solve_symbolic(&pbes, false), (Player::Even, "6".to_string()));
    assert_eq!(solve_symbolic(&pbes, true), (Player::Even, "4".to_string()));
}

/// The explorer of an SRF PBES needs the same parameters for all equations.
#[test]
#[cfg_attr(miri, ignore)] // Rewriting is too slow under miri
fn test_symbolic_exploration_requires_unified_parameters() {
    let pbes = pbes("pbes nu X(n: Nat) = Y; nu Y = Y; init X(1);");
    let srf = pbes_to_srf(&pbes, true).unwrap();
    let rewriter = rewriter(&pbes);
    let error = SrfExplorer::new(&srf, &rewriter).err().expect("Y has no parameters");
    assert!(error.to_string().contains("unified"), "{error}");
}

/// The counter-example variables are explored like all others, unless the preprocessing removes
/// them. The solution is the same.
#[test]
#[cfg_attr(miri, ignore)] // oxidd does not work with miri.
fn test_counter_example_information_is_removed() {
    let pbes = pbes(
        "
        pbes nu X(s: Nat) = val(s < 3) && (X((s + 1) mod 3) || Zneg_0_(s, s + 1)) && Zpos_0_(s, s + 1);
             nu Zpos_0_(s, s1: Nat) = true;
             mu Zneg_0_(s, s1: Nat) = false;
        init X(0);
        ",
    );
    let has_counter_example = |game: &PbesGame| {
        instantiations(game)
            .iter()
            .any(|instantiation| instantiation.starts_with('Z'))
    };

    let full = explore_with(&pbes, false).unwrap();
    assert!(has_counter_example(&full));
    assert_eq!(solve(&full), Player::Even);

    let core = explore_with(&pbes, true).unwrap();
    assert!(!has_counter_example(&core));
    assert_eq!(solve(&core), Player::Even);

    for reset in [false, true] {
        let (winner, count) = solve_symbolic(&pbes, reset);
        assert_eq!(winner, Player::Even);
        let without = |transformation: &&PbesTransformation| {
            **transformation != PbesTransformation::RemoveCounterExampleInformation
        };
        let transformations: Vec<_> = SYMBOLIC_PBES_PREPROCESSING.iter().filter(without).copied().collect();
        let (full_winner, full_count) = solve_symbolic_with(&pbes, &transformations, reset);
        assert_eq!(full_winner, Player::Even);
        assert!(
            count.parse::<usize>().unwrap() < full_count.parse::<usize>().unwrap(),
            "{count} vertices, and {full_count} with counter-example information"
        );
    }
}

/// `m` does not occur, so the explorer removes it instead of enumerating all of `Nat`. The guard has
/// the solutions 1 and 2, so `X` holds.
#[test]
#[cfg_attr(miri, ignore)] // Rewriting is too slow under miri
fn test_unused_quantified_variable_is_removed() {
    let pbes = pbes("pbes nu X = exists n, m: Nat . val(0 < n && n < 3) && X; init X;");
    assert_eq!(solve(&explore_with(&pbes, true).unwrap()), Player::Even);
}

/// The condition of an implication bounds a universal quantifier, however it is written, so only the
/// values below 3 are enumerated.
#[test]
#[cfg_attr(miri, ignore)] // Rewriting is too slow under miri
fn test_condition_of_an_implication_bounds_a_quantifier() {
    for body in [
        "val(n < 3) => X(n)",
        "(val(n < 5) && val(n < 3)) => X(n)",
        "!!val(n < 3) => X(n)",
        "val(!(n < 3)) || X(n)",
    ] {
        let pbes = pbes(&format!("pbes nu X(m: Nat) = forall n: Nat . {body}; init X(0);"));
        for prepare in [false, true] {
            let game = explore_with(&pbes, prepare).unwrap();
            assert_eq!(solve(&game), Player::Even, "for {body}");
            assert_eq!(instantiations(&game), ["X(0)", "X(1)", "X(2)"], "for {body}");
        }
    }
}

/// The outer fixpoint decides an infinite alternation.
#[test]
#[cfg_attr(miri, ignore)] // Building the rewriter is too slow under miri
fn test_alternation() {
    for (text, expected) in [
        ("pbes nu X = Y; mu Y = X; init X;", Player::Even),
        ("pbes mu X = Y; nu Y = X; init X;", Player::Odd),
    ] {
        assert_eq!(solve(&explore(&pbes(text)).unwrap()), expected, "for {text}");
    }
}

/// The sort `D` has no constructors, so its values cannot be enumerated: the one-point rule
/// eliminates `e` instead, since the guard fixes it to `d`. The explorer does that when it prepares
/// the PBES, and without it the exploration fails.
#[test]
#[cfg_attr(miri, ignore)] // Rewriting is too slow under miri
fn test_one_point_rule() {
    let pbes = pbes(
        "
        sort D;
        map d: D;
        pbes nu X = exists e: D . val(e == d) && Y(e);
             mu Y(e: D) = val(e == d);
        init X;
        ",
    );

    let game = explore(&pbes).unwrap();
    assert_eq!(solve(&game), Player::Even);
    assert_eq!(instantiations(&game), ["X", "Y(d)"]);

    let error = explore_with(&pbes, false).expect_err("e cannot be enumerated");
    assert!(
        error.to_string().contains("cannot enumerate the values of e"),
        "{error}"
    );

    // The error of a worker thread is returned as well.
    let error = explore_pbes_parallel(&pbes, &rewriter(&pbes), &[], None, 4, false, &Timing::new())
        .expect_err("e cannot be enumerated");
    assert!(
        error.to_string().contains("cannot enumerate the values of e"),
        "{error}"
    );
}

/// The constant `next(one, one)` is replaced by a variable with the value 2, and the guard has the
/// solutions 1 and 2, so `X` is instantiated for 1, 3 and 4.
#[test]
#[cfg_attr(miri, ignore)] // Rewriting is too slow under miri
fn test_constants_are_replaced_and_put_back() {
    let pbes = pbes(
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
        pbes mu X(s: Nat) = val(is_three(s)) || exists n: Nat . val(guard(one, n)) && X(next(next(one, one), n));
        init X(one);
        ",
    );

    let transformed = TransformedPbes::new(&pbes, &rewriter(&pbes), EXPLICIT_PBES_PREPROCESSING).unwrap();
    assert_eq!(transformed.sigma().len(), 1);
    transformed
        .pbes()
        .check_well_typed()
        .expect_err("the variable of the constant is free");
    let plain = transformed.to_pbes();
    plain.check_well_typed().unwrap();

    let expected = explore_with(&pbes, false).unwrap();
    assert_eq!(solve(&expected), Player::Even);
    assert_eq!(instantiations(&expected).len(), 3, "X for 1, 3 and 4");
    for (pbes, prepare) in [(&pbes, true), (&plain, false), (&plain, true)] {
        let game = explore_with(pbes, prepare).unwrap();
        assert_eq!(solve(&game), Player::Even);
        assert_eq!(instantiations(&game), instantiations(&expected));
    }
}

/// The transformations are recorded in the order in which they are applied, with the value of `g`,
/// and replacing the constant `!true` must come last.
#[test]
#[cfg_attr(miri, ignore)] // Rewriting is too slow under miri
fn test_transformations_are_recorded() {
    let pbes = pbes("glob g: Bool; pbes nu X(b: Bool) = val(b == g) && X(!true); init X(g);");

    let mut list = vec![
        PbesTransformation::InstantiateGlobalVariables,
        PbesTransformation::Simplify,
        PbesTransformation::QuantifiersInside,
        PbesTransformation::OnePointRuleRewrite,
        PbesTransformation::OrderQuantifiedVariables,
        PbesTransformation::ReplaceConstantsByVariables,
    ];
    let rewriter = rewriter(&pbes);
    let transformed = TransformedPbes::new(&pbes, &rewriter, &list).unwrap();
    let applied = transformed.transformations();
    assert_eq!(applied.iter().map(|applied| applied.kind()).collect::<Vec<_>>(), list);
    let AppliedPbesTransformation::InstantiateGlobalVariables { assignments } = &applied[0] else {
        panic!("the global variables are instantiated first");
    };
    assert_eq!(assignments.variables(), pbes.global_variables);
    assert!(!transformed.sigma().is_empty());

    list.push(PbesTransformation::Simplify);
    let error = TransformedPbes::new(&pbes, &rewriter, &list)
        .err()
        .expect("the order is wrong");
    assert!(
        error.to_string().contains("after the constants are replaced"),
        "{error}"
    );
}

/// `nu X(e: E) = exists g: E . val(g == e) && Y(g)` with `nu Y(l: List(Bool)) = val(is_empty(l))` and
/// `init X(none)`, where `E` is an alias of `List(Bool)`, `none: E` is the empty list, and
/// `is_empty` takes an `E`. The PBES mixes the alias with its definition, also between an
/// instantiation and its declaration. Once its sorts are normalised, which the reader does, it is well
/// typed and can be explored.
#[test]
#[cfg_attr(miri, ignore)] // Rewriting is too slow under miri
fn test_sort_alias_is_normalised() {
    // Type checking replaces an alias by its definition, so `E` is declared here without one.
    let mut pbes = pbes(
        "sort E;
         map none, nil: E;
             is_empty: E -> Bool;
         var v: E;
         eqn none = nil;
             is_empty(v) = v == nil;
         pbes nu X(e: E) = exists g: E . val(g == e) && Y(g);
              nu Y(l: E) = val(is_empty(l));
         init X(none);",
    );
    let list: SortExpression = SortCons::new(ContainerSortKind::List, SortExpression::bool()).into();
    let declared = pbes.data_specification.user_defined();
    pbes.data_specification = Mcrl2DataSpecification::new(
        Vec::new(),
        vec![SortAlias::new(BasicSort::new("E"), list.clone())],
        Vec::new(),
        declared.mappings().to_vec(),
        declared.equations().to_vec(),
    );
    let l = DataVariable::with_sort("l", list.copy());
    pbes.equations[1].variable = PropositionalVariable::new("Y", &[l]);
    pbes.check_well_typed()
        .expect_err("the argument of Y has sort E as a term");

    let mut bytes = Vec::new();
    write_pbes(&pbes, &mut bytes).unwrap();
    let read = read_pbes(&bytes[..]).expect("the PBES is well typed modulo aliases");
    for equation in &read.equations {
        for parameter in equation.variable.parameters().iter() {
            assert_eq!(parameter.sort().protect(), list);
        }
    }

    // Without the one-point rule, the lists that are equal to `e` would have to be enumerated.
    let game = explore_with(&read, true).unwrap();
    assert_eq!(solve(&game), Player::Even);
    assert_eq!(instantiations(&game).len(), 2, "X([]) and Y([])");

    // A reader completes the data specification again, so only the user defined part is written.
    let stored = read.data_specification.user_defined();
    assert_eq!(stored.mappings().len(), pbes.data_specification.mappings().len());
    assert_eq!(stored.equations().len(), pbes.data_specification.equations().len());
    assert!(read.data_specification.equations().len() > stored.equations().len());
    let mut again = Vec::new();
    write_pbes(&read, &mut again).unwrap();
    let again = read_pbes(&again[..]).unwrap();
    assert_eq!(again.to_string(), read.to_string());
    assert_eq!(
        again.data_specification.equations(),
        read.data_specification.equations()
    );
}

/// The quantifier shadows the parameter, which is well typed, so the PBES can be written to a file,
/// read back and explored.
#[test]
#[cfg_attr(miri, ignore)] // Rewriting is too slow under miri
fn test_shadowing_pbes_is_read_and_explored() {
    let pbes = pbes("pbes mu X(b: Bool) = exists b: Bool . val(b) && Y(b); nu Y(b: Bool) = val(b); init X(false);");
    pbes.check_no_shadowing()
        .expect_err("the quantifier shadows the parameter");

    let mut bytes = Vec::new();
    write_pbes(&pbes, &mut bytes).unwrap();
    let read = read_pbes(&bytes[..]).expect("shadowing is well typed");
    for prepare in [false, true] {
        assert_eq!(solve(&explore_with(&read, prepare).unwrap()), Player::Even);
    }
}

/// The order in which the quantifier lists its variables does not influence the order in which they
/// are enumerated, and so neither the order of the vertices.
#[test]
#[cfg_attr(miri, ignore)] // Rewriting is too slow under miri
fn test_order_of_quantified_variables_does_not_matter() {
    let labels = |variables: &str| {
        let pbes = pbes(&format!(
            "
            sort D;
            cons d1, d2, d3: D;
            pbes nu X = exists {variables} . Y(x, b);
                 nu Y(x: D, b: Bool) = true;
            init X;
            "
        ));
        explore_with(&pbes, true).unwrap().vertex_labels().to_vec()
    };

    let listed = labels("x: D, b: Bool");
    assert!(listed.len() > 6, "X, and Y for three elements and two Booleans");
    assert_eq!(listed, labels("b: Bool, x: D"));
}

/// The guard fixes one of the variables to the other, so the value of the variable that the
/// one-point rule eliminates mentions the one that is enumerated. Which one is eliminated depends
/// on the order of the equation, and must not influence the result: `Y(m)` is instantiated for 0, 1
/// and 2, and only holds for 2.
#[test]
#[cfg_attr(miri, ignore)] // Rewriting is too slow under miri
fn test_one_point_rule_with_dependent_value() {
    let explore_equation = |equation: &str, formula: &str| {
        let pbes = pbes(&format!(
            "
            map equal: Nat # Nat -> Bool;
            var n, m: Nat;
            eqn equal(n, m) = {equation};
            pbes mu X = {formula};
                 nu Y(m: Nat) = val(m == 2) && Y(m);
            init X;
            "
        ));
        explore(&pbes).unwrap_or_else(|error| panic!("for {equation} and {formula}: {error}"))
    };

    for (formula, expected) in [
        ("exists n, m: Nat . val(equal(n, m)) && Y(m)", Player::Even),
        ("forall n, m: Nat . val(!equal(n, m)) || Y(m)", Player::Odd),
    ] {
        let left = explore_equation("n == m && m < 3", formula);
        let right = explore_equation("m == n && n < 3", formula);
        assert_eq!(solve(&left), expected, "for {formula}");
        assert_eq!(solve(&right), expected, "for {formula}");
        assert_eq!(instantiations(&left).len(), 4, "X, and Y for 0, 1 and 2");
        assert_eq!(instantiations(&left), instantiations(&right), "for {formula}");
    }
}

/// Only the combination of both variables is bounded, so the quantifiers have to be merged to
/// enumerate them. `Y(n, m)` holds for `n = 2` and `m = 0`.
#[test]
#[cfg_attr(miri, ignore)] // Rewriting is too slow under miri
fn test_nested_quantifiers_are_enumerated_together() {
    let game = explore(&pbes(
        "
        pbes mu X = exists n: Nat . exists m: Nat . val(n + m < 3) && Y(n, m);
             nu Y(n, m: Nat) = val(n == 2);
        init X;
        ",
    ))
    .unwrap();
    assert_eq!(solve(&game), Player::Even);
    assert_eq!(
        instantiations(&game).len(),
        7,
        "X, and Y for the six pairs with a sum below 3"
    );
}

/// The quantifiers are not merged: the solutions of the inner guard are enumerated for every solution
/// of the outer one, and `n` keeps its value after the inner enumeration.
#[test]
#[cfg_attr(miri, ignore)] // Rewriting is too slow under miri
fn test_nested_quantifiers_are_enumerated_for_every_outer_solution() {
    let pbes = pbes(
        "
        pbes nu X = forall n: Nat . val(3 < n) || (exists m: Nat . val(m < n) && Y(n, m)) || Y(n, n);
             nu Y(n, m: Nat) = true;
        init X;
        ",
    );

    let game = explore_with(&pbes, false).unwrap();
    assert_eq!(solve(&game), Player::Even);
    assert_eq!(
        instantiations(&game).len(),
        11,
        "X, and Y for the ten pairs with m <= n < 4"
    );
}

/// The guards `1 < n` and `!(n < 2)` have infinitely many solutions, and the first one decides the
/// quantifier.
#[test]
#[cfg_attr(miri, ignore)] // Rewriting is too slow under miri
fn test_enumeration_stops_when_the_quantifier_is_decided() {
    for (formula, expected) in [
        ("exists n: Nat . val(1 < n)", Player::Even),
        ("forall n: Nat . val(n < 2)", Player::Odd),
    ] {
        let pbes = pbes(&format!("pbes nu X = {formula}; init X;"));
        assert_eq!(solve(&explore_with(&pbes, false).unwrap()), expected, "for {formula}");
    }
}

/// The instantiations of `game` with their owner, priority and winner, the instantiations among their
/// successors, the label of the initial vertex, and the numbers of vertices and edges. Games that only
/// differ in the numbering of their vertices have the same description.
fn describe(game: &PbesGame) -> (Vec<String>, String, usize, usize) {
    let (solution, _) = solve_zielonka(game, false);
    let labels = game.vertex_labels();
    let mut result: Vec<String> = game
        .iter_vertices()
        .filter_map(|vertex| {
            let PbesVertexLabel::Instantiation(instantiation) = &labels[*vertex] else {
                return None;
            };
            let mut successors: Vec<String> = game
                .outgoing_edges(vertex)
                .map(|edge| match &labels[*edge.to()] {
                    PbesVertexLabel::Instantiation(instantiation) => instantiation.to_string(),
                    other => format!("{other:?}"),
                })
                .collect();
            successors.sort();
            let is_true = solution[Player::Even.to_index()][*vertex];
            Some(format!(
                "{instantiation} {} {} {is_true} {successors:?}",
                game.owner(vertex),
                game.priority(vertex)
            ))
        })
        .collect();
    result.sort();
    let initial = format!("{:?}", labels[*game.initial_vertex()]);
    (result, initial, game.num_of_vertices(), game.num_of_edges())
}

/// Several threads that share the rewriter give the game of the sequential exploration. The same
/// holds when the threads also share a transformation, which makes the `Y` without successors true.
#[test_case(RewriterKind::Innermost ; "innermost")]
#[test_case(RewriterKind::Jitty ; "jitty")]
#[cfg_attr(miri, ignore)] // Rewriting is too slow under miri
fn test_parallel_exploration_gives_the_same_game(kind: RewriterKind) {
    const SIZE: usize = 12;
    let pbes = pbes(
        "
        pbes nu X(n, m: Nat) = (val(n < 11) => X(n + 1, m)) && (Y(n, m) || (val(m < 11) && X(n, m + 1)));
             mu Y(n, m: Nat) = (exists k: Nat . val(k < m) && Y(n, k)) || val(n == m);
        init X(0, 0);
        ",
    );

    let rewriter = InnerDataRewriter::new(kind, &pbes.data_specification).unwrap();
    let truth = PbesExpression::true_constant();
    let transform = |instantiation: &PropositionalVariableInstantiation, psi: PbesExpression| {
        if instantiation.name().value() == "Y" && psi.is_false() {
            truth.clone()
        } else {
            psi
        }
    };
    let transforms: [Option<RhsTransform<'_>>; 2] = [None, Some(&transform)];
    let mut descriptions = Vec::new();
    for transform in transforms {
        let timing = Timing::new();
        let preprocessing = EXPLICIT_PBES_PREPROCESSING;
        let bfs = ExplorationStrategy::Bfs;
        let expected = describe(&explore_pbes(&pbes, &rewriter, preprocessing, transform, bfs, &timing).unwrap());
        assert!(expected.0.len() > SIZE * SIZE, "X for every pair, and Y for some");
        for threads in [1, 2, 8] {
            let game = explore_pbes_parallel(&pbes, &rewriter, preprocessing, transform, threads, false, &timing);
            assert_eq!(describe(&game.unwrap()), expected, "with {threads} threads");
        }
        descriptions.push(expected);
    }
    assert_ne!(descriptions[0], descriptions[1], "the transformation changes the game");
}

/// The explorer rejects a PBES with global variables, with an instantiation that has no equation, or
/// with one that occurs negated.
#[test]
#[cfg_attr(miri, ignore)] // Building the rewriter is too slow under miri
fn test_unsupported_pbes_is_rejected() {
    // The type checker rejects an instantiation without an equation, so the equation is removed.
    let mut without_equation = pbes("pbes nu X = Y; nu Y = Y; init X;");
    without_equation.equations.pop();

    for (pbes, expected) in [
        (pbes("glob g: Nat; pbes nu X = X; init X;"), "global variable"),
        (without_equation, "no equation"),
        (pbes("pbes nu X = !X; init X;"), "odd number of negations"),
        (pbes("pbes nu X = X => val(true); init X;"), "odd number of negations"),
    ] {
        let error = explore_with(&pbes, false)
            .err()
            .unwrap_or_else(|| panic!("{pbes} is accepted"))
            .to_string();
        assert!(error.contains(expected), "{error:?} for {pbes}");
    }

    // X occurs under an even number of negations, so the greatest and the least fixpoint exist.
    for formula in [
        "!val(true) => X",
        "!!X",
        "(X => val(false)) => X",
        "!(val(n > 1) || !X)",
    ] {
        for (symbol, expected) in [("nu", Player::Even), ("mu", Player::Odd)] {
            let monotone = pbes(&format!(
                "pbes {symbol} X(n: Nat) = {}; init X(1);",
                formula.replace('X', "X(n)")
            ));
            let expected = if formula.starts_with("!val") {
                Player::Even
            } else {
                expected
            };
            assert_eq!(solve(&explore(&monotone).unwrap()), expected, "for {monotone}");
        }
    }
}
