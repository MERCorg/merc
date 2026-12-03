#![forbid(unsafe_code)]

//! The labelled transition system (LTS) trait and associated types.

use std::fmt;
use std::hash::Hash;

use merc_collections::Graph;
use merc_utilities::TagIndex;

#[cfg(not(feature = "lean"))]
use crate::LabelledTransitionSystem;

/// A unique type for the labels.
pub struct LabelTag;

/// A unique type for the states.
pub struct StateTag;

/// The index type for a label.
pub type LabelIndex = TagIndex<usize, LabelTag>;

/// The index for a state.
pub type StateIndex = TagIndex<usize, StateTag>;

/// The trait for labelled transition systems.
///
/// Uses (strong) indices to refer to states and labels. The state indices are
/// represented as `StateIndex`, and the label indices as `LabelIndex`. The
/// labels themselves are given by type `Label`.
pub trait LTS
where
    Self: Sized,
{
    /// The associated type for transition labels.
    type Label: TransitionLabel;

    /// The associated type for state labels, borrowed from the LTS.
    ///
    /// Not part of the trait under `lean`: Charon cannot lift a generic associated type.
    #[cfg(not(feature = "lean"))]
    type StateLabel<'a>
    where
        Self: 'a;

    /// Returns the index of the initial state
    fn initial_state_index(&self) -> StateIndex;

    /// Returns the set of outgoing transitions for the given state.
    ///
    /// # Panics
    ///
    /// Implementations may panic if `state_index` is not less than [`LTS::num_of_states`].
    #[cfg(feature = "lean")]
    fn outgoing_transitions(&self, state_index: StateIndex) -> Vec<Transition>;
    /// Returns an iterator over the outgoing transitions for the given state.
    #[cfg(not(feature = "lean"))]
    fn outgoing_transitions(&self, state_index: StateIndex) -> impl Iterator<Item = Transition> + '_;

    /// Iterate over all state_index in the labelled transition system
    #[cfg(feature = "lean")]
    fn iter_states(&self) -> Vec<StateIndex>;
    /// Iterate over all state_index in the labelled transition system
    #[cfg(not(feature = "lean"))]
    fn iter_states(&self) -> impl Iterator<Item = StateIndex> + '_;

    /// Returns the number of states.
    fn num_of_states(&self) -> usize;

    /// Returns the number of labels.
    fn num_of_labels(&self) -> usize;

    /// Returns the number of transitions.
    fn num_of_transitions(&self) -> usize;

    /// Returns the list of labels.
    fn labels(&self) -> &[Self::Label];

    /// Returns true iff the given label index is a hidden label.
    fn is_hidden_label(&self, label_index: LabelIndex) -> bool;

    /// Returns the label of the given state, or `None` if the LTS has no state labels.
    #[cfg(not(feature = "lean"))]
    fn state_label(&self, state_index: StateIndex) -> Option<Self::StateLabel<'_>>;

    /// Returns the labels of all states in order, which is empty if the LTS has no state labels.
    #[cfg(not(feature = "lean"))]
    fn state_labels(&self) -> impl Iterator<Item = Self::StateLabel<'_>> + '_ {
        self.iter_states()
            .into_iter()
            .map_while(|state_index| self.state_label(state_index))
    }

    /// Consumes the current LTS and merges it with another one, returning the
    /// disjoint merged LTS and the initial state of the other LTS in the merged
    /// LTS.
    ///
    /// Not part of the trait under `lean`: Aeneas cannot translate the body of
    /// [`LabelledTransitionSystem::merge_disjoint`]; use `merc_lts::merge_disjoint_generic` there.
    ///
    /// TODO: Can this be generalised to returning `Self`?
    #[cfg(not(feature = "lean"))]
    fn merge_disjoint<L: LTS<Label = Self::Label>>(
        self,
        other: &L,
    ) -> (LabelledTransitionSystem<Self::Label>, StateIndex);
}

/// A wrapper struct to treat an LTS as a graph.
pub struct AsGraph<'a, L: LTS>(pub &'a L);

/// A labelled transition system is also a graph.
impl<L: LTS> Graph for AsGraph<'_, L> {
    type VertexIndex = StateIndex;
    type LabelIndex = LabelIndex;

    fn num_of_vertices(&self) -> usize {
        self.0.num_of_states()
    }

    fn iter_vertices(&self) -> impl Iterator<Item = Self::VertexIndex> {
        self.0.iter_states().into_iter()
    }

    fn outgoing_edges(&self, vertex: Self::VertexIndex) -> impl Iterator<Item = (Self::LabelIndex, Self::VertexIndex)> {
        self.0.outgoing_transitions(vertex).into_iter().map(|t| (t.label, t.to))
    }
}

/// A common trait for all transition labels. For various algorithms on LTSs we
/// require that they are orderable, comparable, and hashable. So we require that here
/// instead of specifying these bounds on usage.
pub trait TransitionLabel: Ord + Hash + Eq + Clone + fmt::Display + fmt::Debug {
    /// Returns the tau label for this transition label type.
    fn tau_label() -> Self;

    /// Returns true iff this label is the tau label.
    ///
    /// This default implementation compares with the tau label returned by [Self::tau_label].
    fn is_tau_label(&self) -> bool {
        self == &Self::tau_label()
    }

    /// Returns true iff this label is exactly the action named `label`.
    ///
    /// A multi-action such as `a|b` matches neither `a` nor `b`; use [Self::hide]
    /// to remove actions from a multi-action.
    fn matches_label(&self, label: &str) -> bool;

    /// Applies the hide operator $\tau_I$ for the action names $I$ in `hidden`.
    ///
    /// Removes every action whose name is in `hidden`, and returns the tau
    /// label when no action remains. So hiding `{a}` turns `a|b` into `b`, and
    /// `a` into tau. The default implementation treats the label as a single
    /// action.
    fn hide(&self, hidden: &[String]) -> Self {
        if hidden.iter().any(|name| self.matches_label(name)) {
            Self::tau_label()
        } else {
            self.clone()
        }
    }

    /// Used for generating labels for the random LTSs
    fn from_index(i: usize) -> Self;
}

/// Stores the state labels of a [LabelledTransitionSystem], either one label
/// for every state or none at all. The unit type stores no state labels.
pub trait StateLabels {
    /// The label of a single state, borrowed from the storage.
    ///
    /// Not part of the trait under `lean`: Aeneas cannot translate a generic associated type.
    #[cfg(not(feature = "lean"))]
    type Label<'a>
    where
        Self: 'a;

    /// Returns the label of the given state, or `None` if there are no state labels.
    #[cfg(not(feature = "lean"))]
    fn get(&self, state_index: StateIndex) -> Option<Self::Label<'_>>;

    /// Returns the number of stored state labels.
    fn len(&self) -> usize;

    /// Returns true iff no state labels are stored.
    fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

impl StateLabels for () {
    #[cfg(not(feature = "lean"))]
    type Label<'a> = ();

    #[cfg(not(feature = "lean"))]
    fn get(&self, _state_index: StateIndex) -> Option<()> {
        None
    }

    fn len(&self) -> usize {
        0
    }
}

/// Represents a transition in the LTS originating from some known state.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Transition {
    pub label: LabelIndex,
    pub to: StateIndex,
}

impl Transition {
    /// Constructs a new transition.
    pub fn new(label: LabelIndex, to: StateIndex) -> Self {
        Self { label, to }
    }
}
