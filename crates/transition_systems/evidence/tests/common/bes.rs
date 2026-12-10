use merc_data::DataExpression;
use merc_data::DataFunctionSymbol;
use merc_data::Mcrl2DataSpecification;
use merc_data::SortExpression;
use merc_evidence::EvidenceGuide;
use merc_explore::ExplorationStrategy;
use merc_pbes::CounterExampleKind;
use merc_pbes::FixpointSymbol;
use merc_pbes::Pbes;
use merc_pbes::PbesEquation;
use merc_pbes::PbesExpression;
use merc_pbes::PbesGame;
use merc_pbes::PropositionalVariable;
use merc_pbes::PropositionalVariableInstantiation;
use merc_pbes::explore_pbes;
use merc_utilities::MercError;
use merc_utilities::Timing;
use merc_vpg::PG;
use merc_vpg::Player;
use merc_vpg::solve_zielonka;

/// Explores with [explore_pbes], passing the guide as the transformation of the right-hand sides
/// in the second phase.
pub fn explore(pbes: &Pbes, guide: Option<&EvidenceGuide>) -> Result<PbesGame, MercError> {
    let timing = Timing::new();
    match guide {
        Some(guide) => {
            let transform =
                |source: &PropositionalVariableInstantiation, rhs: PbesExpression| guide.retained(source).apply(&rhs);
            explore_pbes(pbes, Some(&transform), ExplorationStrategy::Bfs, &timing)
        }
        None => explore_pbes(pbes, None, ExplorationStrategy::Bfs, &timing),
    }
}

/// The winner of the initial vertex of `game`.
pub fn solve(game: &PbesGame) -> Player {
    let (solution, _) = solve_zielonka(game, false);
    if solution[Player::Even.to_index()][*game.initial_vertex()] {
        Player::Even
    } else {
        Player::Odd
    }
}

/// Solves a BES directly, without evidence.
pub fn solve_bes(pbes: &Pbes) -> Player {
    solve(&explore(pbes, None).expect("a BES"))
}

pub fn instantiation(name: &str) -> PbesExpression {
    PropositionalVariableInstantiation::new(name, &[]).into()
}

/// The BES with the given equations, followed by the evidence equations of `evidence`, each a
/// `Zpos`/`Zneg` name.
pub fn bes(equations: Vec<(FixpointSymbol, &str, PbesExpression)>, evidence: &[&str]) -> Pbes {
    let mut equations: Vec<PbesEquation> = equations
        .into_iter()
        .map(|(symbol, name, formula)| PbesEquation::new(symbol, PropositionalVariable::new(name, &[]), formula))
        .collect();
    for name in evidence {
        let formula = match CounterExampleKind::from_name(name).expect("an evidence name") {
            CounterExampleKind::Positive => PbesExpression::true_constant(),
            CounterExampleKind::Negative => PbesExpression::false_constant(),
        };
        equations.push(PbesEquation::new(
            FixpointSymbol::Nu,
            PropositionalVariable::new(name, &[]),
            formula,
        ));
    }

    let initial = PropositionalVariableInstantiation::new(equations[0].variable.name().value(), &[]);
    Pbes::new(Mcrl2DataSpecification::default(), Vec::new(), equations, initial)
}

/// The box modality over a transition with evidence variables `pos` and `neg`:
/// `(target && pos) || neg`.
pub fn must(target: PbesExpression, pos: &str, neg: &str) -> PbesExpression {
    PbesExpression::or(&PbesExpression::and(&target, &instantiation(pos)), &instantiation(neg))
}

/// The diamond modality over a transition: `(target || neg) && pos`.
pub fn may(target: PbesExpression, pos: &str, neg: &str) -> PbesExpression {
    PbesExpression::and(&PbesExpression::or(&target, &instantiation(neg)), &instantiation(pos))
}

pub fn names(instantiations: &[PropositionalVariableInstantiation]) -> Vec<String> {
    instantiations
        .iter()
        .map(|instantiation| instantiation.name().value().to_string())
        .collect()
}

pub fn nat(value: &str) -> DataExpression {
    DataFunctionSymbol::with_sort(value, SortExpression::nat().copy()).into()
}
