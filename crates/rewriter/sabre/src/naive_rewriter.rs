#![forbid(unsafe_code)]

use merc_aterm::Term;
use merc_data::DataApplication;
use merc_data::DataExpression;
use merc_data::DataExpressionKind;
use merc_data::DataExpressionRef;
use merc_data::is_data_function_symbol;
use merc_utilities::debug_trace;

use crate::AnnouncementInnermost;
use crate::InnerRewriter;
use crate::RewriteSpecification;
use crate::Rewriter;
use crate::higher_order::BinderRewriter;
use crate::higher_order::HigherOrder;
use crate::higher_order::RedexRewriter;
use crate::higher_order::rewrite_value;
use crate::set_automaton::MatchResult;
use crate::set_automaton::SetAutomaton;
use crate::utilities::DataPositionIndexed;
use crate::utilities::EmptySubstitution;
use crate::utilities::RewriteSubstitution;

/// Naive Adaptive Pattern Matching Automaton (APMA) rewrite engine
/// implementation for testing purposes.
pub struct NaiveRewriter {
    apma: SetAutomaton<AnnouncementInnermost>,
    higher_order: HigherOrder,
}

impl InnerRewriter for NaiveRewriter {
    type Context = ();

    fn create_context(&self) {}

    fn rewrite(&self, _context: &mut (), t: &DataExpression) -> DataExpression {
        self.rewrite_aux(t, &EmptySubstitution)
    }

    fn rewrite_with<S: RewriteSubstitution>(&self, _context: &mut (), t: &DataExpression, sigma: &S) -> DataExpression {
        self.rewrite_aux(t, sigma)
    }
}

impl NaiveRewriter {
    pub fn new(spec: &RewriteSpecification) -> NaiveRewriter {
        // Arguments are normalised before the term is matched, so only root matches are needed.
        // The set automaton for all positions has a destination per subterm to explore, which
        // [NaiveRewriter::find_match] cannot follow: it walks a single chain of states and would
        // cycle through them forever.
        let (spec, higher_order) = HigherOrder::prepare(spec);
        NaiveRewriter {
            apma: SetAutomaton::new(&spec, AnnouncementInnermost::new, true),
            higher_order,
        }
    }

    /// Rewrites `t` under `sigma` to normal form by first normalising every subterm, then matching the
    /// result at the root: naive because it never observes a symbol below the root before its
    /// subterms are already fully rewritten.
    fn rewrite_aux<S: RewriteSubstitution>(&self, t: &DataExpression, sigma: &S) -> DataExpression {
        if self.higher_order.is_value(&t.copy()) {
            return rewrite_value(&mut NaiveRun(self), &self.higher_order, t, sigma);
        }

        match t.kind() {
            DataExpressionKind::Variable(variable) => {
                sigma.get(&variable).map_or_else(|| t.clone(), |image| image.protect())
            }
            DataExpressionKind::Application(_) => {
                let arguments: Vec<DataExpression> = t
                    .data_arguments()
                    .map(|argument| self.rewrite_aux(&argument.protect(), sigma))
                    .collect();
                self.rewrite_redex(&DataApplication::with_args(&t.data_head(), &arguments).into())
            }
            DataExpressionKind::FunctionSymbol(_) => self.rewrite_redex(t),
            DataExpressionKind::MachineNumber(_)
            | DataExpressionKind::Abstraction(_)
            | DataExpressionKind::WhereClause(_) => t.clone(),
        }
    }

    /// Rewrites `redex`, whose arguments are normal forms, to normal form.
    fn rewrite_redex(&self, redex: &DataExpression) -> DataExpression {
        match self.find_match(redex) {
            None => redex.clone(),
            Some(MatchResult::Native(result)) => {
                debug_trace!("native rewrote {} to {}", redex, result);
                result
            }
            Some(MatchResult::Rule(_announcement, ema)) => {
                let result = ema.rhs_stack.evaluate(redex);
                debug_trace!("rewrote {} to {} using rule {}", redex, result, _announcement.rule);
                self.rewrite_aux(&result, &EmptySubstitution)
            }
        }
    }

    /// Use the APMA to find a match for the given term: either a rewrite
    /// rule, or — when the term's head symbol is a native operation —
    /// the natively-evaluated result.
    fn find_match(&self, t: &DataExpression) -> Option<MatchResult<'_, AnnouncementInnermost>> {
        let automaton = &self.apma;

        // Start at the initial state
        let mut state_index = 0;
        loop {
            let state = &automaton.states()[state_index];

            // Get the symbol at the position state.label.
            let u = t.get_data_position(state.label());
            let (operation_id, arity) = match u.kind() {
                DataExpressionKind::Application(application) => (
                    is_data_function_symbol(&application.arg(0))
                        .then(|| application.data_function_symbol().operation_id()),
                    application.data_arguments().len(),
                ),
                DataExpressionKind::FunctionSymbol(symbol) => (Some(symbol.operation_id()), 0),
                _ => (None, 0),
            };
            let transition = operation_id
                .and_then(|operation_id| automaton.get_transition_with_arity(state_index, operation_id, arity));

            // Get the transition for the label and check if there is a pattern match
            {
                let Some(transition) = transition else {
                    // No rule has this symbol here, or the label holds a variable: only the match
                    // goals that do not inspect the label remain.
                    state_index = automaton.fallback_destinations(state_index).first()?.1;
                    continue;
                };

                // See InnermostRewriter::find_match: only the very first transition
                // observes the term's own head symbol at position ε.
                if state_index == 0
                    && let Some(op) = transition.native
                {
                    return op.evaluate(t.data_arguments()).map(MatchResult::Native);
                }

                for (announcement, ema) in &transition.announcements {
                    let mut conditions_hold = true;

                    // Check conditions if there are any
                    if !ema.conditions.is_empty() {
                        conditions_hold = self.check_conditions(&t.copy(), ema);
                    }

                    // Check equivalence of subterms for non-linear patterns
                    'ec_check: for ec in &ema.equivalence_classes {
                        if let Some((first_pos, other_positions)) = ec.positions.split_first() {
                            let first_term = t.get_data_position(first_pos);

                            for other_pos in other_positions {
                                let other_term = t.get_data_position(other_pos);
                                if first_term != other_term {
                                    conditions_hold = false;
                                    break 'ec_check;
                                }
                            }
                        }
                    }

                    if conditions_hold {
                        // We found a matching pattern
                        return Some(MatchResult::Rule(announcement, ema));
                    }
                }

                // If there is no pattern match we check if the transition has a destination state
                let Some((_, destination)) = transition.destinations.first() else {
                    // If there is no destination state there is no pattern match
                    return None;
                };

                state_index = *destination;
            }
        }
    }

    /// Checks whether every condition of `ema` holds for the (already normalised) subterms of `t`.
    fn check_conditions(&self, t: &DataExpressionRef<'_>, ema: &AnnouncementInnermost) -> bool {
        for c in &ema.conditions {
            let lhs = c.lhs_term_stack.evaluate(t);
            let rhs = c.rhs_term_stack.evaluate(t);

            let rhs_normal = self.rewrite_aux(&rhs, &EmptySubstitution);
            let lhs_normal = self.rewrite_aux(&lhs, &EmptySubstitution);

            let holds = (lhs_normal == rhs_normal && c.equality) || (lhs_normal != rhs_normal && !c.equality);
            if !holds {
                return false;
            }
        }

        true
    }
}

/// The [Rewriter] through which the scopes of a term are rewritten.
struct NaiveRun<'a>(&'a NaiveRewriter);

impl Rewriter for NaiveRun<'_> {
    fn rewrite(&mut self, term: &DataExpression) -> DataExpression {
        self.0.rewrite_aux(term, &EmptySubstitution)
    }

    fn rewrite_with<S: RewriteSubstitution>(&mut self, term: &DataExpression, sigma: &S) -> DataExpression {
        self.0.rewrite_aux(term, sigma)
    }
}

impl BinderRewriter for NaiveRun<'_> {}

impl RedexRewriter for NaiveRun<'_> {
    fn rewrite_redex(&mut self, redex: &DataExpression) -> DataExpression {
        self.0.rewrite_redex(redex)
    }
}
