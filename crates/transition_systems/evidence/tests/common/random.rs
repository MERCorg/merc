use std::collections::HashMap;
use std::collections::HashSet;

use merc_data::Mcrl2DataSpecification;
use merc_evidence::EvidenceGuide;
use merc_evidence::solve_with_evidence;
use merc_pbes::CounterExampleKind;
use merc_pbes::FixpointSymbol;
use merc_pbes::Pbes;
use merc_pbes::PbesEquation;
use merc_pbes::PbesExpression;
use merc_pbes::PbesGame;
use merc_pbes::remove_counter_example_info;
use merc_pbes::replace_instantiations;
use merc_utilities::MercError;
use merc_vpg::Player;
use rand::Rng;
use rand::RngExt;

use super::bes::bes;
use super::bes::instantiation;
use super::bes::may;
use super::bes::must;
use super::bes::names;
use super::bes::solve_bes;

/// A random BES with counter-example information: every modality `[a]phi`
/// is `(phi && Zpos) || Zneg` and `<a>phi` is `(phi || Zneg) && Zpos`, with fresh or shared pairs
/// of evidence variables, over alternating fixpoints.
pub fn random_bes(rng: &mut impl Rng) -> Pbes {
    fn expr(rng: &mut impl Rng, depth: usize, num_equations: usize, evidence: &mut Vec<String>) -> PbesExpression {
        let choice = if depth == 0 {
            rng.random_range(0..3)
        } else {
            rng.random_range(0..7)
        };
        match choice {
            0 | 1 => instantiation(&format!("X{}", rng.random_range(0..num_equations))),
            2 => {
                if rng.random_bool(0.5) {
                    PbesExpression::true_constant()
                } else {
                    PbesExpression::false_constant()
                }
            }
            3 => PbesExpression::and(
                &expr(rng, depth - 1, num_equations, evidence),
                &expr(rng, depth - 1, num_equations, evidence),
            ),
            4 => PbesExpression::or(
                &expr(rng, depth - 1, num_equations, evidence),
                &expr(rng, depth - 1, num_equations, evidence),
            ),
            _ => {
                // Sometimes reuse an evidence pair, as for equal multi-actions.
                let index = if !evidence.is_empty() && rng.random_bool(0.3) {
                    rng.random_range(0..evidence.len() / 2)
                } else {
                    evidence.len() / 2
                };
                let pos = format!("Zpos_{index}_a");
                let neg = format!("Zneg_{index}_a");
                if !evidence.contains(&pos) {
                    evidence.push(pos.clone());
                    evidence.push(neg.clone());
                }
                let target = expr(rng, depth - 1, num_equations, evidence);
                if choice == 5 {
                    must(target, &pos, &neg)
                } else {
                    may(target, &pos, &neg)
                }
            }
        }
    }

    let num_equations = rng.random_range(1..5usize);
    let mut evidence: Vec<String> = Vec::new();
    let equations: Vec<(FixpointSymbol, String, PbesExpression)> = (0..num_equations)
        .map(|index| {
            let symbol = if rng.random_bool(0.5) {
                FixpointSymbol::Mu
            } else {
                FixpointSymbol::Nu
            };
            (symbol, format!("X{index}"), expr(rng, 3, num_equations, &mut evidence))
        })
        .collect();
    if evidence.is_empty() {
        // Without any evidence equation the PBES has no counter-example information.
        evidence.push("Zpos_99_a".into());
    }

    let evidence: Vec<&str> = evidence.iter().map(String::as_str).collect();
    bes(
        equations
            .iter()
            .map(|(symbol, name, formula)| (*symbol, name.as_str(), formula.clone()))
            .collect(),
        &evidence,
    )
}

/// Solves the random BES `pbes` with evidence using `explore`, and checks the result:
///
/// - the winner is that of the core, solved directly;
/// - the evidence is sound: fixing every evidence variable that is not part of the evidence to the
///   value that hurts the winner (and the other kind to the value that helps the opponent) keeps
///   the solution. For a witness every `Zpos` outside the evidence becomes `false` and every `Zneg`
///   `false`; for a counterexample every `Zneg` outside the evidence becomes `true` and every
///   `Zpos` `true`.
pub fn check_random_evidence<E>(pbes: &Pbes, explore: E)
where
    E: FnMut(&Pbes, Option<&EvidenceGuide>) -> Result<PbesGame, MercError>,
{
    let expected = solve_bes(&remove_counter_example_info(pbes, None));
    let evidence = solve_with_evidence(pbes, explore).unwrap_or_else(|error| panic!("{error} for\n{pbes}"));
    assert_eq!(evidence.winner, expected, "wrong winner for\n{pbes}");

    let kept: HashSet<String> = names(&evidence.instantiations).into_iter().collect();
    let fixed = |kind: CounterExampleKind, name: &str| -> PbesExpression {
        let value = match (kind, expected) {
            (CounterExampleKind::Positive, Player::Even) => kept.contains(name),
            (CounterExampleKind::Positive, Player::Odd) => true,
            (CounterExampleKind::Negative, Player::Odd) => !kept.contains(name),
            (CounterExampleKind::Negative, Player::Even) => false,
        };
        if value {
            PbesExpression::true_constant()
        } else {
            PbesExpression::false_constant()
        }
    };

    let equations = pbes
        .equations
        .iter()
        .filter(|equation| CounterExampleKind::from_name(equation.variable.name().value()).is_none())
        .map(|equation| {
            let formula = replace_instantiations(&equation.formula.copy(), &mut HashMap::new(), |instantiation| {
                let name = instantiation.name().value().to_string();
                CounterExampleKind::from_name(&name).map(|kind| fixed(kind, &name))
            });
            PbesEquation::new(equation.symbol, equation.variable.clone(), formula)
        })
        .collect();
    let restricted = Pbes::new(
        Mcrl2DataSpecification::default(),
        Vec::new(),
        equations,
        pbes.initial_state.clone(),
    );
    assert_eq!(
        solve_bes(&restricted),
        expected,
        "the evidence {kept:?} is not sound for\n{pbes}"
    );
}
