#![forbid(unsafe_code)]

use std::borrow::Borrow;
use std::cell::RefCell;
use std::fmt;
use std::hash::Hash;
use std::sync::Mutex;

use merc_collections::ByteCompressedVec;
use merc_collections::CompressedEntry;
use merc_utilities::MercError;
use rustc_hash::FxHashMap;

use crate::LabelIndex;
use crate::LabelledTransitionSystem;
use crate::StateIndex;
use crate::TransitionLabel;

/// A trait for building labelled transition systems incrementally.
///
/// # Details
///
/// Depending on the implementation this can be done in a memory efficient way,
/// or in a way that is optimized for speed. Alternatively, the resulting LTS is
/// immediately written to disk. The builder accumulates transitions using
/// `add_transition`, and once all transitions have been added, the labelled
/// transition system can be constructed with `finish`. An initial state can
/// also be specified during finalization.
pub trait LtsBuilder<L: TransitionLabel> {
    /// The result type of the builder once finalized.
    type LTS;

    /// Adds a transition to the builder. For efficiency reasons, we can use
    /// another type `Q` for the label.
    fn add_transition<Q>(&mut self, from: StateIndex, label: &Q, to: StateIndex) -> Result<(), MercError>
    where
        L: Borrow<Q>,
        Q: ?Sized + ToOwned<Owned = L> + Eq + Hash;

    /// Finalizes the builder and returns the constructed labelled transition system.
    fn finish(&mut self, initial_state: StateIndex) -> Result<Self::LTS, MercError>;

    /// Returns the number of transitions added to the builder.
    fn num_of_transitions(&self) -> usize;

    /// Returns the number of states added to the builder.
    fn num_of_states(&self) -> usize;

    /// Ensures the builder accounts for at least `num_states` states, so that
    /// states without incident transitions (such as an isolated initial state)
    /// are still reflected in the result.
    fn require_num_of_states(&mut self, num_states: usize);
}

/// Delegates to `B`'s own implementation, so a `&mut B` can stand in wherever an owned builder is
/// expected, without having to take ownership of it.
impl<L: TransitionLabel, B: LtsBuilder<L> + ?Sized> LtsBuilder<L> for &mut B {
    type LTS = B::LTS;

    fn add_transition<Q>(&mut self, from: StateIndex, label: &Q, to: StateIndex) -> Result<(), MercError>
    where
        L: Borrow<Q>,
        Q: ?Sized + ToOwned<Owned = L> + Eq + Hash,
    {
        (**self).add_transition(from, label, to)
    }

    fn finish(&mut self, initial_state: StateIndex) -> Result<Self::LTS, MercError> {
        (**self).finish(initial_state)
    }

    fn num_of_transitions(&self) -> usize {
        (**self).num_of_transitions()
    }

    fn num_of_states(&self) -> usize {
        (**self).num_of_states()
    }

    fn require_num_of_states(&mut self, num_states: usize) {
        (**self).require_num_of_states(num_states)
    }
}

/// A builder that discards all transitions, producing no output. This is useful
/// when an LTS only needs to be explored but the result is not required.
impl<L: TransitionLabel> LtsBuilder<L> for () {
    type LTS = ();

    fn add_transition<Q>(&mut self, _from: StateIndex, _label: &Q, _to: StateIndex) -> Result<(), MercError>
    where
        L: Borrow<Q>,
        Q: ?Sized + ToOwned<Owned = L> + Eq + Hash,
    {
        Ok(())
    }

    fn finish(&mut self, _initial_state: StateIndex) -> Result<Self::LTS, MercError> {
        Ok(())
    }

    fn num_of_transitions(&self) -> usize {
        0
    }

    fn num_of_states(&self) -> usize {
        0
    }

    fn require_num_of_states(&mut self, _num_states: usize) {}
}

/// A builder that additionally accepts transitions through a shared `&self`
/// reference, synchronising internally.
///
/// # Details
///
/// This is used by the parallel explorer, where several worker threads stream
/// transitions into a single builder at once. Implementors take care of their
/// own synchronisation, so callers need no external lock. The builder is
/// finalised through the [`LtsBuilder`] supertrait once exploration completes.
pub trait ConcurrentLtsBuilder<L: TransitionLabel>: LtsBuilder<L> + Sync {
    /// Adds a transition through a shared reference. See
    /// [`LtsBuilder::add_transition`].
    fn add_transition_shared<Q>(&self, from: StateIndex, label: &Q, to: StateIndex) -> Result<(), MercError>
    where
        L: Borrow<Q>,
        Q: ?Sized + ToOwned<Owned = L> + Eq + Hash;

    /// Adds the outgoing `(label, to)` transitions of `from` through a shared reference.
    /// Implementors that lock (such as [`MutexLtsBuilder`]) take the lock once for all of them,
    /// rather than once per transition.
    fn add_transitions_shared<'a, I>(&self, from: StateIndex, transitions: I) -> Result<(), MercError>
    where
        L: 'a,
        I: IntoIterator<Item = (&'a L, StateIndex)>,
    {
        for (label, to) in transitions {
            self.add_transition_shared(from, label, to)?;
        }
        Ok(())
    }
}

/// The discarding builder also discards concurrent transitions.
impl<L: TransitionLabel> ConcurrentLtsBuilder<L> for () {
    fn add_transition_shared<Q>(&self, _from: StateIndex, _label: &Q, _to: StateIndex) -> Result<(), MercError>
    where
        L: Borrow<Q>,
        Q: ?Sized + ToOwned<Owned = L> + Eq + Hash,
    {
        Ok(())
    }
}

/// Adapts any [`LtsBuilder`] into a [`ConcurrentLtsBuilder`] by guarding it with
/// a `Mutex`.
///
/// Concurrent (`&self`) transitions simply lock the mutex and delegate to the
/// inner builder's [`LtsBuilder::add_transition`]; the single-threaded
/// (`&mut self`) operations access the builder without locking. This serialises
/// all writes, which is enough for builders that are cheap to write to (such as
/// [`crate::AutStream`]) while the expensive exploration happens outside the
/// lock.
pub struct MutexLtsBuilder<B> {
    inner: Mutex<B>,
}

impl<B> MutexLtsBuilder<B> {
    /// Wraps `builder` so it can be shared across worker threads.
    pub fn new(builder: B) -> MutexLtsBuilder<B> {
        MutexLtsBuilder {
            inner: Mutex::new(builder),
        }
    }

    /// Unwraps and returns the inner builder.
    pub fn into_inner(self) -> B {
        self.inner.into_inner().expect("MutexLtsBuilder mutex poisoned")
    }
}

impl<L: TransitionLabel, B: LtsBuilder<L>> LtsBuilder<L> for MutexLtsBuilder<B> {
    type LTS = B::LTS;

    fn add_transition<Q>(&mut self, from: StateIndex, label: &Q, to: StateIndex) -> Result<(), MercError>
    where
        L: Borrow<Q>,
        Q: ?Sized + ToOwned<Owned = L> + Eq + Hash,
    {
        // We hold `&mut self`, so the builder is exclusively ours and needs no lock.
        self.inner
            .get_mut()
            .expect("MutexLtsBuilder mutex poisoned")
            .add_transition(from, label, to)
    }

    fn finish(&mut self, initial_state: StateIndex) -> Result<Self::LTS, MercError> {
        self.inner
            .get_mut()
            .expect("MutexLtsBuilder mutex poisoned")
            .finish(initial_state)
    }

    fn num_of_transitions(&self) -> usize {
        self.inner
            .lock()
            .expect("MutexLtsBuilder mutex poisoned")
            .num_of_transitions()
    }

    fn num_of_states(&self) -> usize {
        self.inner
            .lock()
            .expect("MutexLtsBuilder mutex poisoned")
            .num_of_states()
    }

    fn require_num_of_states(&mut self, num_states: usize) {
        self.inner
            .get_mut()
            .expect("MutexLtsBuilder mutex poisoned")
            .require_num_of_states(num_states)
    }
}

impl<L: TransitionLabel, B: LtsBuilder<L> + Send> ConcurrentLtsBuilder<L> for MutexLtsBuilder<B> {
    fn add_transition_shared<Q>(&self, from: StateIndex, label: &Q, to: StateIndex) -> Result<(), MercError>
    where
        L: Borrow<Q>,
        Q: ?Sized + ToOwned<Owned = L> + Eq + Hash,
    {
        self.inner
            .lock()
            .expect("MutexLtsBuilder mutex poisoned")
            .add_transition(from, label, to)
    }

    fn add_transitions_shared<'a, I>(&self, from: StateIndex, transitions: I) -> Result<(), MercError>
    where
        L: 'a,
        I: IntoIterator<Item = (&'a L, StateIndex)>,
    {
        let mut builder = self.inner.lock().expect("MutexLtsBuilder mutex poisoned");
        for (label, to) in transitions {
            builder.add_transition(from, label, to)?;
        }
        Ok(())
    }
}

/// A label as numbered by an [`LtsBuilderMem`], which only that builder hands out.
///
/// The builder numbers labels itself, since the hidden action is always label zero and hidden
/// labels map onto it, so indices into the caller's own labels would be wrong.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BuilderIndex(LabelIndex);

/// This struct helps in building a labelled transition system by accumulating
/// transitions in a memory efficient way.
///
/// # Details
///
/// Transitions can be added with `add_transition`, and once all transitions
/// have been added, the labelled transition system can be constructed with
/// `finish`. An initial state can also be specified during finalization.
pub struct LtsBuilderMem<L> {
    transition_from: ByteCompressedVec<StateIndex>,
    transition_labels: ByteCompressedVec<LabelIndex>,
    transition_to: ByteCompressedVec<StateIndex>,

    // This is used to keep track of the label to index mapping.
    labels_index: FxHashMap<L, LabelIndex>,
    labels: Vec<L>,

    /// The hidden labels that should be mapped to the hidden action.
    hidden_labels: Vec<String>,

    /// The number of states (derived from the transitions).
    num_of_states: usize,
}

impl<L: TransitionLabel> LtsBuilderMem<L> {
    /// Returns the label of this builder for `label`, which is added if it is new. The hidden
    /// actions are removed from the label first, see [TransitionLabel::hide].
    pub fn label_index<Q>(&mut self, label: &Q) -> BuilderIndex
    where
        L: Borrow<Q>,
        Q: ?Sized + ToOwned<Owned = L> + Eq + Hash,
    {
        if let Some(&index) = self.labels_index.get(label) {
            return BuilderIndex(index);
        }

        let label = label.to_owned();
        let hidden = label.hide(&self.hidden_labels);
        let index = Self::insert_label(&mut self.labels, &mut self.labels_index, hidden);
        self.labels_index.insert(label, index);
        BuilderIndex(index)
    }

    /// Returns the index of `label`, which is added to `labels` if it is new. Does not hide.
    fn insert_label(labels: &mut Vec<L>, labels_index: &mut FxHashMap<L, LabelIndex>, label: L) -> LabelIndex {
        *labels_index.entry(label).or_insert_with_key(|label| {
            labels.push(label.clone());
            LabelIndex::new(labels.len() - 1)
        })
    }

    /// Returns the labels of this builder for `labels`, in the same order, so that the transitions
    /// of an existing LTS can be added by their label index without looking up the label each time.
    pub fn label_indices(&mut self, labels: &[L]) -> Vec<BuilderIndex> {
        labels.iter().map(|label| self.label_index(label)).collect()
    }

    /// Adds a transition with a label that [`Self::label_index`] returned, which avoids looking up
    /// the label for every transition.
    pub fn add_transition_index(&mut self, from: StateIndex, label: BuilderIndex, to: StateIndex) {
        debug_assert!(
            label.0.value() < self.labels.len(),
            "The label belongs to another builder"
        );

        self.transition_from.push(from);
        self.transition_labels.push(label.0);
        self.transition_to.push(to);

        self.num_of_states = self.num_of_states.max(from.value() + 1).max(to.value() + 1);
    }

    /// Initializes a new empty builder.
    pub fn new(labels: Vec<L>, hidden_labels: Vec<String>) -> Self {
        Self::with_capacity(labels, hidden_labels, 0, 0, 0)
    }

    /// Initializes the builder with pre-allocated capacity for states and transitions. The number of labels
    /// can be used when labels are added dynamically.
    pub fn with_capacity(
        mut labels: Vec<L>,
        hidden_labels: Vec<String>,
        num_of_labels: usize,
        num_of_states: usize,
        num_of_transitions: usize,
    ) -> Self {
        // Remove duplicates from the labels.
        labels.sort();
        labels.dedup();

        // Introduce the fixed 0-indexed tau label.
        if let Some(tau_pos) = labels.iter().position(|l| l.is_tau_label()) {
            labels.swap(0, tau_pos);
        } else {
            labels.insert(0, L::tau_label());
        }

        let mut labels_index = FxHashMap::default();
        for (index, label) in labels.iter().enumerate() {
            labels_index.insert(label.clone(), LabelIndex::new(index));
        }

        // Map every label with hidden actions to the label without them, for example `a|b` to `b`
        // when `a` is hidden. The original label stays in `labels`, but is no longer used.
        if !hidden_labels.is_empty() {
            for index in 0..labels.len() {
                let hidden = labels[index].hide(&hidden_labels);
                if hidden != labels[index] {
                    let label = labels[index].clone();
                    let hidden_index = Self::insert_label(&mut labels, &mut labels_index, hidden);
                    labels_index.insert(label, hidden_index);
                }
            }
        }

        Self {
            transition_from: ByteCompressedVec::with_capacity(num_of_transitions, num_of_states.bytes_required()),
            transition_labels: ByteCompressedVec::with_capacity(
                num_of_transitions,
                num_of_labels.max(labels.len()).bytes_required(),
            ),
            transition_to: ByteCompressedVec::with_capacity(num_of_transitions, num_of_states.bytes_required()),
            labels_index,
            labels,
            hidden_labels,
            num_of_states: 0,
        }
    }

    /// Returns an iterator over all transitions as (from, label, to) tuples.
    fn iter(&self) -> impl Iterator<Item = (StateIndex, LabelIndex, StateIndex)> {
        self.transition_from
            .iter()
            .zip(self.transition_labels.iter())
            .zip(self.transition_to.iter())
            .map(|((from, label), to)| (from, label, to))
    }

    /// Returns the approximate number of bytes used to store the accumulated
    /// transitions.
    pub fn memory_usage(&self) -> usize {
        self.transition_from.metrics().actual_memory
            + self.transition_labels.metrics().actual_memory
            + self.transition_to.metrics().actual_memory
    }

    /// Finalizes the builder and returns the constructed labelled transition system.
    ///
    /// If `remove_duplicates` is true, duplicate `(from, label, to)` transitions are
    /// removed first.
    pub fn finish(&mut self, initial_state: StateIndex, remove_duplicates: bool) -> LabelledTransitionSystem<L> {
        if remove_duplicates {
            self.remove_duplicates();
        }

        LabelledTransitionSystem::new(
            initial_state,
            Some(self.num_of_states),
            || self.iter(),
            self.labels.clone(),
        )
    }

    /// Removes duplicate `(from, label, to)` transitions in place, deduplicating via a
    /// bucket (counting) sort on `from` followed by [`merc_collections::dedup_grouped`]
    /// (see its docs for the within-bucket algorithm).
    ///
    /// The counting sort itself goes through [`merc_collections::scatter_into_buckets`],
    /// which scatters `(label, to)` directly into the (byte-compressed) grouped columns via
    /// a write callback, rather than building an explicit `position -> original_index`
    /// permutation for the caller to gather through: for a large LTS, a full-width `usize`
    /// permutation (8 bytes per transition, regardless of how few bits
    /// `StateIndex`/`LabelIndex` actually need) would be the dominant term in this
    /// function's peak memory footprint, on top of the old and new transition columns it
    /// would sit alongside; scattering directly needs only the returned `bucket_ends`, of
    /// length `num_states` -- typically far smaller than `num_transitions`.
    fn remove_duplicates(&mut self) {
        let num_states = self.num_of_states;
        let num_transitions = self.transition_from.len();

        if num_transitions == 0 {
            return;
        }

        // Sized for their final byte width up front.
        let mut grouped_labels = ByteCompressedVec::with_capacity(num_transitions, self.labels.len().bytes_required());
        grouped_labels.resize_zeroed(num_transitions, self.labels.len().bytes_required());
        let mut grouped_to = ByteCompressedVec::with_capacity(num_transitions, num_states.bytes_required());
        grouped_to.resize_zeroed(num_transitions, num_states.bytes_required());
        let bucket_ends = merc_collections::scatter_into_buckets(
            num_states,
            num_transitions,
            |i| self.transition_from.index(i).value(),
            |position, i| {
                grouped_labels.set(position, self.transition_labels.index(i));
                grouped_to.set(position, self.transition_to.index(i));
            },
        );

        // Free the old columns now that they're copied into `grouped_labels`/`grouped_to`,
        // rather than holding both alive at once during the compaction below.
        self.transition_from = ByteCompressedVec::new();
        self.transition_labels = ByteCompressedVec::new();
        self.transition_to = ByteCompressedVec::new();

        // `key_of` (reading) and the `Keep` arm (writing, to compact in place) both
        // need access to `grouped_labels`/`grouped_to`, so they're wrapped in a
        // `RefCell`: the two never actually borrow at the same time, just at a point
        // the borrow checker can't see through two separate closures.
        let mut new_transition_from = ByteCompressedVec::with_capacity(num_transitions, num_states.bytes_required());
        let mut write = 0usize;
        let grouped_labels = RefCell::new(grouped_labels);
        let grouped_to = RefCell::new(grouped_to);

        merc_collections::dedup_grouped(
            &bucket_ends,
            |position| {
                (
                    grouped_labels.borrow().index(position),
                    grouped_to.borrow().index(position),
                )
            },
            |position, state, outcome| {
                if let merc_collections::DedupOutcome::Keep { .. } = outcome {
                    if write != position {
                        let label = grouped_labels.borrow().index(position);
                        let to = grouped_to.borrow().index(position);
                        grouped_labels.borrow_mut().set(write, label);
                        grouped_to.borrow_mut().set(write, to);
                    }
                    new_transition_from.push(StateIndex::new(state));
                    write += 1;
                }
            },
        );

        let mut grouped_labels = grouped_labels.into_inner();
        let mut grouped_to = grouped_to.into_inner();

        grouped_labels.resize_with(write, || unreachable!("compaction never grows the vector"));
        grouped_to.resize_with(write, || unreachable!("compaction never grows the vector"));

        // `resize_with` doesn't release excess capacity on its own, so shrink
        // explicitly to actually give the memory back.
        new_transition_from.shrink_to_fit();
        grouped_labels.shrink_to_fit();
        grouped_to.shrink_to_fit();

        self.transition_from = new_transition_from;
        self.transition_labels = grouped_labels;
        self.transition_to = grouped_to;
    }
}

impl<L: TransitionLabel> LtsBuilder<L> for LtsBuilderMem<L> {
    type LTS = LabelledTransitionSystem<L>;

    fn add_transition<Q>(&mut self, from: StateIndex, label: &Q, to: StateIndex) -> Result<(), MercError>
    where
        L: Borrow<Q>,
        Q: ?Sized + ToOwned<Owned = L> + Eq + Hash,
    {
        let label_index = self.label_index(label);
        self.add_transition_index(from, label_index, to);
        Ok(())
    }

    fn finish(&mut self, initial_state: StateIndex) -> Result<Self::LTS, MercError> {
        Ok(self.finish(initial_state, false))
    }

    fn num_of_transitions(&self) -> usize {
        self.transition_from.len()
    }

    fn num_of_states(&self) -> usize {
        self.num_of_states
    }

    fn require_num_of_states(&mut self, num_of_states: usize) {
        if num_of_states > self.num_of_states {
            self.num_of_states = num_of_states;
        }
    }
}

impl<Label: TransitionLabel> fmt::Debug for LtsBuilderMem<Label> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "Transitions:")?;
        for (from, label, to) in self.iter() {
            writeln!(f, "    {:?} --[{:?}]-> {:?}", from, label, to)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use rand::RngExt;

    use merc_utilities::random_test;

    use crate::LTS;
    use crate::LtsAction;
    use crate::LtsBuilder;
    use crate::LtsBuilderMem;
    use crate::LtsMultiAction;
    use crate::SimpleAction;
    use crate::StateIndex;
    use crate::TransitionLabel;

    #[test]
    fn test_hiding_removes_hidden_actions_from_multi_actions() {
        let action = |labels: &[&str]| {
            LtsMultiAction::new(
                labels
                    .iter()
                    .map(|label| LtsAction::new(label.to_string(), vec![], vec![]))
                    .collect(),
            )
        };

        // Both when the labels are given up front, and when they are added with the transitions.
        for initial_labels in [vec![action(&["a", "b"]), action(&["a"])], Vec::new()] {
            let mut builder = LtsBuilderMem::new(initial_labels, vec!["a".to_string()]);
            builder
                .add_transition(StateIndex::new(0), &action(&["a", "b"]), StateIndex::new(1))
                .unwrap();
            builder
                .add_transition(StateIndex::new(1), &action(&["a"]), StateIndex::new(2))
                .unwrap();
            builder
                .add_transition(StateIndex::new(2), &action(&["b", "c"]), StateIndex::new(0))
                .unwrap();
            let lts = builder.finish(StateIndex::new(0), false);

            let lts = &lts;
            let transitions = lts
                .iter_states()
                .flat_map(|state| {
                    lts.outgoing_transitions(state)
                        .map(move |t| (state, lts.labels()[t.label].clone(), t.to))
                })
                .collect::<Vec<_>>();
            assert_eq!(
                transitions,
                vec![
                    (StateIndex::new(0), action(&["b"]), StateIndex::new(1)),
                    (StateIndex::new(1), LtsMultiAction::tau_label(), StateIndex::new(2)),
                    (StateIndex::new(2), action(&["b", "c"]), StateIndex::new(0)),
                ]
            );
        }
    }

    /// A `String` label is a single action, so it is hidden entirely or not at all.
    #[test]
    fn test_hiding_string_labels() {
        let hidden = ["a".to_string()];
        assert_eq!("a".to_string().hide(&hidden), String::tau_label());
        assert_eq!("b".to_string().hide(&hidden), "b".to_string());
        assert_eq!("ab".to_string().hide(&hidden), "ab".to_string());
    }

    /// Transitions whose labels become equal by hiding share one label index.
    #[test]
    fn test_hiding_merges_labels_that_become_equal() {
        let labels = ["a|b", "b", "a", "a|a", "c|a|b", "b|d"]
            .map(|label| LtsMultiAction::<SimpleAction>::from_string(label).unwrap());

        // Both when the labels are given up front, and when they are added with the transitions.
        for initial_labels in [labels.to_vec(), Vec::new()] {
            let mut builder = LtsBuilderMem::new(initial_labels, vec!["a".to_string(), "c".to_string()]);
            for (index, label) in labels.iter().enumerate() {
                builder
                    .add_transition(StateIndex::new(index), label, StateIndex::new(index + 1))
                    .unwrap();
            }
            let lts = builder.finish(StateIndex::new(0), false);

            let indices: Vec<usize> = lts
                .iter_states()
                .flat_map(|state| {
                    lts.outgoing_transitions(state)
                        .map(|t| t.label.value())
                        .collect::<Vec<_>>()
                })
                .collect();
            // The labels become b, b, tau, tau, b and b|d, where tau is the first label of the LTS.
            let (b, b_d) = (indices[0], indices[5]);
            assert_eq!(indices, [b, b, 0, 0, b, b_d]);
            assert!(b != 0 && b_d != 0 && b != b_d);
        }
    }

    // The underlying dedup algorithm (matching a naive `HashSet`-based reference,
    // its high-out-degree "hub" hash-map path, and the in-place compaction this
    // builder specifically relies on) is covered once, generically, by
    // `merc_collections::remove_duplicates`'s own tests. This test only checks
    // that `LtsBuilderMem` wires its own columns into it correctly.
    #[test]
    fn test_random_remove_duplicates() {
        random_test(100, |rng| {
            let labels = vec!["a".to_string(), "b".to_string(), "c".to_string()];
            let mut builder = LtsBuilderMem::new(labels.clone(), Vec::new());
            let mut expected = BTreeSet::new();

            for _ in 0..rng.random_range(0..30) {
                let from = StateIndex::new(rng.random_range(0..5));
                let label = &labels[rng.random_range(0..labels.len())];
                let to = StateIndex::new(rng.random_range(0..5));
                builder.add_transition(from, label, to).unwrap();
                expected.insert((from, label, to));
            }

            builder.require_num_of_states(5);

            let lts = &builder.finish(StateIndex::new(0), true);
            let transitions: Vec<_> = lts
                .iter_states()
                .flat_map(|state| {
                    lts.outgoing_transitions(state)
                        .map(move |t| (state, &lts.labels()[t.label], t.to))
                })
                .collect();
            assert_eq!(lts.num_of_states(), 5);
            assert_eq!(transitions.len(), expected.len(), "no transition may remain duplicated");
            assert_eq!(BTreeSet::from_iter(transitions), expected);
        });
    }
}
