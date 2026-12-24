use std::cell::Cell;
use std::cell::OnceCell;
use std::cell::RefCell;

use ahash::HashMap;
use merc_collections::IndexedSet;
use merc_data::DataFunctionSymbolRef;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::RewriteSpecification;
use crate::Rule;
use crate::utilities::DataPosition;

use super::GoalsOrInitial;
use super::MatchAnnouncement;
use super::MatchGoal;
use super::MatchObligation;
use super::derive_transition;
use super::is_supported_rule;
use super::state_label;
use super::unknown_symbol;

/// The set automaton of [SetAutomaton::new](super::SetAutomaton::new) with `apma` false, of which a
/// state or transition is only derived when it is asked for.
///
/// The number of states can be exponential in the size of the rules: a state is a combination of
/// what has been seen of the arguments. The few hundred equations of the standard sorts already give
/// more than can be derived in practice, while rewriting a term reaches a small part.
///
/// A transition is only given for a symbol that a match goal of the state requires at its label. For
/// every other symbol the [LazyAutomaton::fallback] applies, as in
/// [SetAutomaton::fallback_destinations](super::SetAutomaton::fallback_destinations).
///
/// The references it returns stay valid while it grows. It can only be used by one thread.
pub(crate) struct LazyAutomaton<T> {
    states: StateArena<LazyState<T>>,
    /// The state for every sorted list of match goals, given by their index in `goals`.
    state_index: RefCell<HashMap<Box<[usize]>, usize>>,
    /// All match goals that occur in a state. States share most of their goals, which are therefore
    /// stored only once.
    goals: RefCell<IndexedSet<MatchGoal>>,
}

/// The rules that a [LazyAutomaton] matches, and how it annotates their announcements.
pub(crate) struct LazyRules<T> {
    rules: Vec<Rule>,
    annotate: fn(&Rule) -> T,
}

/// A transition of a [LazyAutomaton], see [Transition](super::Transition).
pub(crate) struct LazyTransition<T> {
    pub announcements: SmallVec<[(MatchAnnouncement, T); 1]>,
    pub destinations: SmallVec<[(DataPosition, usize); 1]>,
}

/// A state of a [LazyAutomaton].
pub(crate) struct LazyState<T> {
    label: DataPosition,
    /// The indices of the match goals, sorted.
    goals: Box<[usize]>,
    /// The transition for every operation id and arity that a match goal requires at the label.
    transitions: FxHashMap<(usize, usize), OnceCell<Box<LazyTransition<T>>>>,
    fallback: OnceCell<SmallVec<[(DataPosition, usize); 1]>>,
}

impl<T> LazyRules<T> {
    /// Takes the rules of `spec` that a set automaton supports, see [is_supported_rule].
    pub fn new(spec: &RewriteSpecification, annotate: fn(&Rule) -> T) -> Self {
        LazyRules {
            rules: spec
                .rewrite_rules()
                .iter()
                .filter(|rule| is_supported_rule(rule))
                .cloned()
                .collect(),
            annotate,
        }
    }
}

impl<T> LazyState<T> {
    /// Returns the position that this state inspects.
    pub fn label(&self) -> &DataPosition {
        &self.label
    }
}

impl<T> LazyAutomaton<T> {
    /// Returns the automaton for `rules` with only its initial state, which is state 0. The same
    /// rules must be given to every method.
    pub fn new(rules: &LazyRules<T>) -> Self {
        let result = LazyAutomaton {
            states: StateArena::new(),
            state_index: RefCell::default(),
            goals: RefCell::default(),
        };

        let goals = rules
            .rules
            .iter()
            .map(|rule| {
                let announcement = MatchAnnouncement {
                    rule: rule.clone(),
                    position: DataPosition::empty(),
                    symbols_seen: 0,
                };
                let obligation = MatchObligation::new(rule.lhs.clone(), DataPosition::empty());
                MatchGoal::new(announcement, vec![obligation])
            })
            .collect();
        let initial = result.add_state(goals);
        debug_assert_eq!(initial, 0, "the initial state is added first");
        result
    }

    /// Returns the state with the given index, which is 0 for the initial state and is given by the
    /// destinations of a transition for the others.
    pub fn state(&self, index: usize) -> &LazyState<T> {
        self.states.get(index)
    }

    /// Returns the transition of `state` for `symbol` applied to `arity` arguments at its label, or
    /// `None` when no match goal requires it, in which case [LazyAutomaton::fallback] applies.
    pub fn transition<'a>(
        &self,
        rules: &LazyRules<T>,
        state: &'a LazyState<T>,
        symbol: &DataFunctionSymbolRef<'_>,
        arity: usize,
    ) -> Option<&'a LazyTransition<T>> {
        let transition = state.transitions.get(&(symbol.operation_id(), arity))?;
        Some(transition.get_or_init(|| {
            let (announcements, destinations) = self.derive(rules, state, symbol, arity);
            Box::new(LazyTransition {
                announcements: announcements
                    .into_iter()
                    .map(|announcement| {
                        let annotation = (rules.annotate)(&announcement.rule);
                        (announcement, annotation)
                    })
                    .collect(),
                destinations,
            })
        }))
    }

    /// Returns the destinations of `state` when its label holds a term without a transition. They do
    /// not cover the arguments of that term, see
    /// [SetAutomaton::fallback_destinations](super::SetAutomaton::fallback_destinations).
    pub fn fallback<'a>(&self, rules: &LazyRules<T>, state: &'a LazyState<T>) -> &'a [(DataPosition, usize)] {
        state.fallback.get_or_init(|| {
            let (announcements, destinations) = self.derive(rules, state, &unknown_symbol().copy(), 0);
            debug_assert!(announcements.is_empty(), "an unknown symbol completes no match goal");
            destinations
        })
    }

    /// Derives the announcements and destinations of `state` for `symbol` with `arity` arguments.
    fn derive(
        &self,
        rules: &LazyRules<T>,
        state: &LazyState<T>,
        symbol: &DataFunctionSymbolRef<'_>,
        arity: usize,
    ) -> (Vec<MatchAnnouncement>, SmallVec<[(DataPosition, usize); 1]>) {
        let (mut announcements, destinations) = {
            let table = self.goals.borrow();
            let goals = state
                .goals
                .iter()
                .map(|&goal| table.get_by_index(goal).expect("goals are not removed"));
            derive_transition(goals, &state.label, &symbol.protect(), arity, &rules.rules, false)
        };
        announcements.sort_by(|left, right| left.position.cmp(&right.position));

        let destinations = destinations
            .into_iter()
            .filter_map(|(position, goals)| match goals {
                GoalsOrInitial::InitialState => Some((position, 0)),
                GoalsOrInitial::Goals(goals) if goals.is_empty() => None,
                GoalsOrInitial::Goals(goals) => Some((position, self.add_state(goals))),
            })
            .collect();
        (announcements, destinations)
    }

    /// Returns the state with the given match goals, which is added when it is new.
    fn add_state(&self, goals: Vec<MatchGoal>) -> usize {
        let goals: Box<[usize]> = {
            let mut table = self.goals.borrow_mut();
            let mut goals: Vec<usize> = goals.into_iter().map(|goal| *table.insert(goal).0).collect();
            goals.sort_unstable();
            goals.dedup();
            goals.into()
        };
        if let Some(&state) = self.state_index.borrow().get(&goals) {
            return state;
        }

        let table = self.goals.borrow();
        let values = || {
            goals
                .iter()
                .map(|&goal| table.get_by_index(goal).expect("goals are not removed"))
        };
        // Only a specification without rules has a state without goals.
        let label = if goals.is_empty() {
            DataPosition::empty()
        } else {
            state_label(values())
        };
        let mut transitions = FxHashMap::default();
        for goal in values() {
            for obligation in goal
                .obligations
                .iter()
                .filter(|obligation| obligation.position == label)
            {
                let symbol = obligation.pattern.data_function_symbol().operation_id();
                transitions
                    .entry((symbol, obligation.pattern.data_arguments().len()))
                    .or_default();
            }
        }

        let state = self.states.push(LazyState {
            label,
            goals: goals.clone(),
            transitions,
            fallback: OnceCell::new(),
        });
        self.state_index.borrow_mut().insert(goals, state);
        state
    }
}

/// The number of elements in the first chunk of a [StateArena], which is a power of two.
const FIRST_CHUNK: usize = 64;

/// A vector that can grow while there are references to its elements: every chunk has twice the size
/// of the one before it and is never moved.
struct StateArena<T> {
    chunks: [OnceCell<Box<[OnceCell<T>]>>; 32],
    len: Cell<usize>,
}

impl<T> StateArena<T> {
    fn new() -> Self {
        StateArena {
            chunks: [const { OnceCell::new() }; 32],
            len: Cell::new(0),
        }
    }

    #[cfg(test)]
    fn len(&self) -> usize {
        self.len.get()
    }

    /// Returns the chunk of element `index`, and its place there.
    fn locate(index: usize) -> (usize, usize) {
        let chunk = ((index + FIRST_CHUNK) / FIRST_CHUNK).ilog2() as usize;
        (chunk, index + FIRST_CHUNK - (FIRST_CHUNK << chunk))
    }

    /// Adds `value` and returns its index.
    fn push(&self, value: T) -> usize {
        let index = self.len.get();
        let (chunk, offset) = Self::locate(index);
        let elements = self.chunks[chunk].get_or_init(|| (0..FIRST_CHUNK << chunk).map(|_| OnceCell::new()).collect());
        let is_new = elements[offset].set(value).is_ok();
        assert!(is_new, "every index is used once");
        self.len.set(index + 1);
        index
    }

    /// Returns the element at `index`, which must have been added.
    fn get(&self, index: usize) -> &T {
        let (chunk, offset) = Self::locate(index);
        self.chunks[chunk]
            .get()
            .and_then(|elements| elements[offset].get())
            .expect("the index was returned by push")
    }
}

#[cfg(test)]
mod tests {
    use merc_utilities::random_test;
    use rand::RngExt;

    use crate::RewriteSpecification;
    use crate::Rule;
    use crate::set_automaton::SetAutomaton;
    use crate::test_utility::create_rewrite_rule;

    use super::LazyAutomaton;
    use super::LazyRules;
    use super::StateArena;

    /// Follows random paths through both automata: these inspect the same labels, announce the same
    /// rules, and have the same destinations. The states can be numbered differently.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_random_paths_agree_with_the_eager_automaton() {
        let rule = |lhs: &str, rhs: &str, variables: &[&str]| create_rewrite_rule(lhs, rhs, variables).unwrap();
        let spec = RewriteSpecification::new(vec![
            rule("plus(x, 0)", "x", &["x"]),
            rule("plus(x, S(y))", "S(plus(x, y))", &["x", "y"]),
            rule("times(S(x), y)", "plus(y, times(x, y))", &["x", "y"]),
            rule("f(S(0), S(S(x)), plus(y, 0))", "f(x, x, y)", &["x", "y"]),
            rule("eq(x, x)", "true", &["x"]),
        ]);
        let annotate = |rule: &Rule| rule.rhs.clone();
        let eager = SetAutomaton::new(&spec, annotate, false);
        let rules = LazyRules::new(&spec, annotate);
        let lazy = LazyAutomaton::new(&rules);
        assert_eq!(lazy.states.len(), 1, "only the initial state is constructed");

        let symbols: Vec<_> = eager
            .iter_transitions()
            .map(|(_, _, transition)| (transition.symbol.clone(), transition.arity))
            .collect();
        random_test(100, |rng| {
            let (mut left, mut right) = (0, 0);
            for _ in 0..10 {
                let state = lazy.state(left);
                assert_eq!(state.label(), eager.states()[right].label());

                let (symbol, arity) = &symbols[rng.random_range(0..symbols.len())];
                let expected = eager.get_transition_with_arity(right, symbol.operation_id(), *arity);
                let (destinations, expected) = match lazy.transition(&rules, state, &symbol.copy(), *arity) {
                    Some(transition) => {
                        let expected = expected.expect("a match goal requires the symbol");
                        let mut announced: Vec<_> = transition.announcements.iter().map(|(x, _)| x).collect();
                        let mut announced_eagerly: Vec<_> = expected.announcements.iter().map(|(x, _)| x).collect();
                        announced.sort();
                        announced_eagerly.sort();
                        assert!(announced == announced_eagerly);
                        (transition.destinations.as_slice(), expected.destinations.as_slice())
                    }
                    None => {
                        assert!(expected.is_none_or(|transition| transition.announcements.is_empty()));
                        (lazy.fallback(&rules, state), eager.fallback_destinations(right))
                    }
                };

                let positions = |destinations: &[_]| -> Vec<_> {
                    destinations
                        .iter()
                        .map(|(position, _): &(crate::utilities::DataPosition, usize)| position.clone())
                        .collect()
                };
                assert_eq!(positions(destinations), positions(expected));
                if destinations.is_empty() {
                    break;
                }
                let next = rng.random_range(0..destinations.len());
                (left, right) = (destinations[next].1, expected[next].1);
            }
        });
        assert!(lazy.states.len() <= eager.num_of_states());
    }

    #[test]
    fn test_state_arena_keeps_its_elements_in_place() {
        let arena = StateArena::new();
        assert_eq!(arena.push(0), 0);
        let first: &usize = arena.get(0);
        for index in 1..1000 {
            assert_eq!(arena.push(index), index);
        }
        assert_eq!(*first, 0);
        assert!((0..1000).all(|index| *arena.get(index) == index));
        assert_eq!(arena.len(), 1000);
    }
}
