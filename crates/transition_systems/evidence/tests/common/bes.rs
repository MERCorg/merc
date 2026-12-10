use merc_data::DataExpression;
use merc_data::DataFunctionSymbol;
use merc_data::Mcrl2DataSpecification;
use merc_data::SortExpression;
use merc_evidence::EvidenceGuide;
use merc_explore::ExplorationStrategy;
use merc_pbes::CounterExampleKind;
use merc_pbes::EXPLICIT_PBES_PREPROCESSING;
use merc_pbes::FixpointSymbol;
use merc_pbes::Pbes;
use merc_pbes::PbesEquation;
use merc_pbes::PbesExpression;
use merc_pbes::PbesGame;
use merc_pbes::PropositionalVariable;
use merc_pbes::PropositionalVariableInstantiation;
use merc_pbes::RhsTransform;
use merc_pbes::explore_pbes;
use merc_rewriter::InnerDataRewriter;
use merc_rewriter::RewriterKind;
use merc_utilities::MercError;
use merc_utilities::Timing;
use merc_vpg::PG;
use merc_vpg::Player;
use merc_vpg::solve_zielonka;

/// The rewriter that [explore] uses for the data expressions of `pbes`.
pub fn rewriter(pbes: &Pbes) -> Result<InnerDataRewriter, MercError> {
    InnerDataRewriter::new(RewriterKind::default(), &pbes.data_specification)
}

/// Explores with [explore_pbes], passing the guide as the transformation of the right-hand sides
/// in the second phase.
pub fn explore(pbes: &Pbes, guide: Option<&EvidenceGuide>) -> Result<PbesGame, MercError> {
    let rewriter = rewriter(pbes)?;
    let explore = |transform: Option<RhsTransform<'_>>| {
        explore_pbes(
            pbes,
            &rewriter,
            EXPLICIT_PBES_PREPROCESSING,
            transform,
            ExplorationStrategy::Bfs,
            &Timing::new(),
        )
    };
    match guide {
        Some(guide) => {
            let transform =
                |source: &PropositionalVariableInstantiation, rhs: PbesExpression| guide.retained(source).apply(&rhs);
            explore(Some(&transform))
        }
        None => explore(None),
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
