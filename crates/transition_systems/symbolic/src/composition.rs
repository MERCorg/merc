//! Symbolic parallel composition of symbolic LTSs, see `docs/symbolic-composition-plan.md`.
//!
//! The composition `hide(H, allow(A, comm(C, P_0 || ... || P_n)))` is computed on the transition groups of the
//! components, without enumerating composed states. The state vector of the composition is the concatenation of the
//! component vectors, so a group of a component is a group of the composition after shifting its indices. A group in
//! which several components move together is built by [`LDDFunction::sync_concat`], which concatenates the relation
//! vectors of the participating groups and combines their labels through a synchronisation table.

use std::collections::BTreeMap;

use hashbrown::HashMap;
use log::debug;
use log::info;
use log::warn;
use merc_aterm::ATermString;
use merc_data::DataExpression;
use merc_data::DataVariable;
use merc_explore::CombinedLabels;
use merc_lts::LabelIndex;
use merc_lts::LtsAction;
use merc_lts::LtsMultiAction;
use merc_syntax::CommExpr;
use merc_syntax::MultiActionLabel;
use merc_utilities::MercError;
use oxidd::Function;
use oxidd::LevelNo;
use oxidd::Manager;
use oxidd::ManagerRef;
use oxidd::ldd::LDDFunction;
use oxidd::ldd::LDDManagerRef;
use oxidd::ldd::Value;
use streaming_iterator::StreamingIterator;

use crate::SummandGroup;
use crate::SymbolicLPS;
use crate::SymbolicLTS;
use crate::SymbolicLts;
use crate::TransitionGroup;
use crate::iter;

type Label = LtsMultiAction<LtsAction>;

/// A transition group of one component, with the label values that occur in its relation.
struct ComponentGroup<'a> {
    component: usize,
    group: &'a SummandGroup,
    labels: Vec<Value>,
}

/// Statistics of a composition, reported by [`compose_symbolic_lts`].
#[derive(Debug, Default)]
pub struct CompositionStatistics {
    /// Time spent computing labels and synchronisation tables.
    pub table_time: std::time::Duration,
    /// Time spent in [`LDDFunction::sync_concat`].
    pub concat_time: std::time::Duration,
    /// Time spent merging groups.
    pub merge_time: std::time::Duration,
    /// The number of candidate combinations of component groups that were tried.
    pub candidates: usize,
    /// The number of non-empty composed groups, before groups with the same read and write parameters are merged.
    pub groups: usize,
    /// The number of groups of the result.
    pub merged_groups: usize,
    /// The number of distinct labels of the result.
    pub labels: usize,
}

/// Computes the parallel composition `hide(hide, allow(allow, comm(comm, components[0] || ... || components[n])))`
/// as a symbolic LTS whose transition relations are fixed.
///
/// The process parameters of the result are the parameters of the components in order, and parameters that occur in
/// several components are renamed. The data specification is the one of the first component. The state set of the
/// result is its initial state, use [`crate::reachability`] to compute the reachable states.
///
/// The label semantics is the one of [`merc_explore::combine_lts`]. Every non-empty set of components can move
/// together, provided that the combination of their labels is allowed.
pub fn compose_symbolic_lts(
    storage: &LDDManagerRef,
    components: &[SymbolicLts<Label>],
    hide: &[String],
    allow: &[MultiActionLabel],
    comm: &[CommExpr],
    merge_by_top: bool,
) -> Result<(SymbolicLts<Label>, CompositionStatistics), MercError> {
    let phase = std::time::Instant::now();
    let mut labels = CombinedLabels::try_new(
        components.iter().map(|lts| lts.action_labels()).collect(),
        hide,
        allow,
        comm,
    )?;

    let offsets: Vec<usize> = components
        .iter()
        .scan(0, |offset, lts| {
            let current = *offset;
            *offset += lts.process_parameters().len();
            Some(current)
        })
        .collect();
    let num_of_parameters: usize = components.iter().map(|lts| lts.process_parameters().len()).sum();

    // The relations of the composition can be twice as long as the state vectors, plus the label.
    storage.with_manager_exclusive(|m| {
        m.add_vars((2 * num_of_parameters as LevelNo + 1).saturating_sub(m.num_levels()));
    });

    debug!("phase labels: {:?}", phase.elapsed());
    let parameters = composed_parameters(components);

    // The groups of every component, with the labels that occur in them. Groups without usable labels never
    // contribute a transition.
    let mut component_groups: Vec<Vec<ComponentGroup>> = Vec::with_capacity(components.len());
    for (component, lts) in components.iter().enumerate() {
        let mut groups = Vec::new();
        for group in lts.transition_groups() {
            let width = group.read_indices().len() + group.write_indices().len();
            let label_values: Vec<Value> = project_labels(storage, group.relation(), width)?
                .into_iter()
                .filter(|&label| labels.is_usable(component, LabelIndex::new(label as usize)))
                .collect();
            if !label_values.is_empty() {
                groups.push(ComponentGroup {
                    component,
                    group,
                    labels: label_values,
                });
            }
        }
        debug!(
            "Component {component} has {} of {} groups with usable labels",
            groups.len(),
            lts.transition_groups().len()
        );
        component_groups.push(groups);
    }

    debug!("phase groups: {:?}", phase.elapsed());
    let unit = storage.with_manager_shared(|m| LDDFunction::singleton(m, &[0]))?;

    let mut result_labels: Vec<Label> = Vec::new();
    let mut result_label_index: HashMap<Label, Value> = HashMap::new();
    let mut statistics = CompositionStatistics::default();

    // The composed groups, keyed by their read and write parameter indices so that groups with the same pattern are
    // merged.
    let mut merged: BTreeMap<(Vec<u32>, Vec<u32>), LDDFunction> = BTreeMap::new();

    let mut search = Search {
        storage,
        labels: &mut labels,
        component_groups: &component_groups,
        offsets: &offsets,
        unit: &unit,
        result_labels: &mut result_labels,
        result_label_index: &mut result_label_index,
        merged: &mut merged,
        statistics: &mut statistics,
    };
    search.extend(0, None)?;

    debug!("phase search: {:?}", phase.elapsed());
    statistics.merged_groups = merged.len();
    statistics.labels = result_labels.len();
    info!(
        "Composition has {} groups ({} before merging, {} candidates) and {} labels",
        statistics.merged_groups, statistics.groups, statistics.candidates, statistics.labels
    );
    debug!(
        "Time in tables {:?}, sync_concat {:?}, merging {:?}",
        statistics.table_time, statistics.concat_time, statistics.merge_time
    );

    let parameter_values: Vec<Vec<DataExpression>> = components
        .iter()
        .flat_map(|lts| lts.parameter_values().iter().cloned())
        .collect();

    let merged = if merge_by_top {
        let domains: Vec<usize> = parameter_values.iter().map(|values| values.len()).collect();
        let merged = merge_groups_by_top(storage, merged, &domains)?;
        info!("Merged the groups by top into {} groups", merged.len());
        merged
    } else {
        merged
    };
    statistics.merged_groups = merged.len();

    let mut summand_groups = Vec::with_capacity(merged.len());
    for ((read, write), relation) in merged {
        summand_groups.push(SummandGroup::new(
            storage,
            &parameters,
            read.iter().map(|&i| parameters[i as usize].clone()).collect(),
            write.iter().map(|&i| parameters[i as usize].clone()).collect(),
            relation,
        )?);
    }

    debug!("phase summand groups: {:?}", phase.elapsed());
    let initial_state = concatenate_sets(storage, components.iter().map(|lts| lts.initial_state()))?;

    debug!("phase initial: {:?}", phase.elapsed());
    if components.len() > 1 {
        warn!("Using the data specification of the first component for the composition");
    }

    Ok((
        SymbolicLts::new(
            components[0].data_specification().clone(),
            parameters,
            initial_state.clone(),
            initial_state,
            summand_groups,
            result_labels,
            parameter_values,
        ),
        statistics,
    ))
}

/// The state of the backtracking search of [`compose_symbolic_lts`].
struct Search<'a, 'b> {
    storage: &'a LDDManagerRef,
    labels: &'a mut CombinedLabels<'b, Label>,
    component_groups: &'a [Vec<ComponentGroup<'b>>],
    offsets: &'a [usize],
    unit: &'a LDDFunction,
    result_labels: &'a mut Vec<Label>,
    result_label_index: &'a mut HashMap<Label, Value>,
    merged: &'a mut BTreeMap<(Vec<u32>, Vec<u32>), LDDFunction>,
    statistics: &'a mut CompositionStatistics,
}

/// A partial combination of groups: its relation, the width of its relation, the (component, label) tuples that its
/// label values index, and the groups it combines.
struct Partial<'a, 'b> {
    relation: LDDFunction,
    width: usize,
    tuples: Vec<Vec<(usize, LabelIndex)>>,
    groups: Vec<&'a ComponentGroup<'b>>,
}

/// Returns the width of the relation of `group`, the number of its positions before the label.
fn width(group: &ComponentGroup) -> usize {
    group.group.read_indices().len() + group.group.write_indices().len()
}

impl<'a, 'b> Search<'a, 'b> {
    /// Enumerates the combinations that extend `partial` with groups of the components from `first` on, in increasing
    /// order of component. Every combination is added as a composed group when one of its transitions survives.
    fn extend(&mut self, first: usize, partial: Option<&Partial<'a, 'b>>) -> Result<(), MercError> {
        let component_groups: &'a [Vec<ComponentGroup<'b>>] = self.component_groups;
        for (component, groups) in component_groups.iter().enumerate().skip(first) {
            let later = component_groups[component + 1..]
                .iter()
                .any(|groups| !groups.is_empty());
            for group in groups {
                self.statistics.candidates += 1;

                // The group is the last participant.
                self.finish(partial, component, group)?;

                // More components participate.
                if later && let Some(next) = self.product(partial, component, group)? {
                    self.extend(component + 1, Some(&next))?;
                }
            }
        }

        Ok(())
    }

    /// Returns `partial` extended with `group` of `component`, with labels that index all combined tuples, or `None`
    /// if the combination has no transitions.
    fn product(
        &mut self,
        partial: Option<&Partial<'a, 'b>>,
        component: usize,
        group: &'a ComponentGroup<'b>,
    ) -> Result<Option<Partial<'a, 'b>>, MercError> {
        let Some(partial) = partial else {
            // The first group keeps its own label values, so they index the tuples directly.
            let max = group.labels.iter().copied().max().unwrap_or(0) as usize;
            let mut tuples = vec![Vec::new(); max + 1];
            for &label in &group.labels {
                tuples[label as usize] = vec![(component, LabelIndex::new(label as usize))];
            }
            return Ok(Some(Partial {
                relation: group.group.relation().clone(),
                width: width(group),
                tuples,
                groups: vec![group],
            }));
        };

        let mut table = Vec::new();
        let mut tuples = Vec::new();
        for (x, tuple) in partial.tuples.iter().enumerate() {
            if tuple.is_empty() {
                continue;
            }
            for &label in &group.labels {
                let mut extended = tuple.clone();
                extended.push((component, LabelIndex::new(label as usize)));
                table.push(vec![x as Value, label, tuples.len() as Value]);
                tuples.push(extended);
            }
        }

        let table = ldd_from_vectors(self.storage, table)?;
        let relation = partial.relation.sync_concat(
            partial.width as LevelNo,
            group.group.relation(),
            width(group) as LevelNo,
            &table,
        )?;
        if relation.node().is_none() {
            return Ok(None);
        }

        let mut groups = partial.groups.clone();
        groups.push(group);
        Ok(Some(Partial {
            relation,
            width: partial.width + width(group),
            tuples,
            groups,
        }))
    }

    /// Adds the combination of `partial` and its last participant `group` of `component` as a composed group, with the
    /// labels of the composition, when one of its transitions survives.
    fn finish(
        &mut self,
        partial: Option<&Partial<'a, 'b>>,
        component: usize,
        group: &'a ComponentGroup<'b>,
    ) -> Result<(), MercError> {
        let start = std::time::Instant::now();
        // The synchronisation table maps every allowed combination of a tuple of `partial` and a label of `group` to
        // its label in the composition.
        let single = [Vec::new()];
        let tuples: &[Vec<(usize, LabelIndex)>] = partial.map_or(&single, |partial| &partial.tuples);

        let mut table = Vec::new();
        let mut key = Vec::new();
        for (x, tuple) in tuples.iter().enumerate() {
            if partial.is_some() && tuple.is_empty() {
                continue;
            }
            for &label in &group.labels {
                key.clear();
                key.extend_from_slice(tuple);
                key.push((component, LabelIndex::new(label as usize)));
                let Some(composed) = self.labels.label(&key) else {
                    continue;
                };
                let index = match self.result_label_index.get(composed) {
                    Some(&index) => index,
                    None => {
                        let index = self.result_labels.len() as Value;
                        self.result_labels.push(composed.clone());
                        self.result_label_index.insert(composed.clone(), index);
                        index
                    }
                };
                match partial {
                    Some(_) => table.push(vec![x as Value, label, index]),
                    None => table.push(vec![label, 0, index]),
                }
            }
        }
        if table.is_empty() {
            return Ok(());
        }

        let table = ldd_from_vectors(self.storage, table)?;
        self.statistics.table_time += start.elapsed();
        let start = std::time::Instant::now();
        let relation = match partial {
            Some(partial) => partial.relation.sync_concat(
                partial.width as LevelNo,
                group.group.relation(),
                width(group) as LevelNo,
                &table,
            )?,
            None => group
                .group
                .relation()
                .sync_concat(width(group) as LevelNo, self.unit, 0, &table)?,
        };
        self.statistics.concat_time += start.elapsed();
        if relation.node().is_none() {
            return Ok(());
        }
        let start = std::time::Instant::now();

        let mut read = Vec::new();
        let mut write = Vec::new();
        for participant in partial.iter().flat_map(|partial| partial.groups.iter()).chain([&group]) {
            let offset = self.offsets[participant.component] as u32;
            read.extend(participant.group.read_indices().iter().map(|i| i + offset));
            write.extend(participant.group.write_indices().iter().map(|i| i + offset));
        }

        self.statistics.groups += 1;
        match self.merged.entry((read, write)) {
            std::collections::btree_map::Entry::Vacant(entry) => {
                entry.insert(relation);
            }
            std::collections::btree_map::Entry::Occupied(mut entry) => {
                let union = entry.get().union(&relation)?;
                entry.insert(union);
            }
        }
        self.statistics.merge_time += start.elapsed();
        Ok(())
    }
}

/// Returns the LDD of the given vectors, which must all have the same length.
///
/// The LDD is built bottom-up from the sorted vectors, so that no intermediate sets are created, in contrast to
/// [`crate::from_iter`], which unites singletons.
fn ldd_from_vectors(storage: &LDDManagerRef, mut vectors: Vec<Vec<Value>>) -> Result<LDDFunction, MercError> {
    vectors.sort_unstable();
    vectors.dedup();

    fn build(
        manager: &<LDDFunction as Function>::Manager<'_>,
        level: LevelNo,
        vectors: &[Vec<Value>],
    ) -> oxidd::util::AllocResult<LDDFunction> {
        let Some(first) = vectors.first() else {
            return Ok(LDDFunction::empty_set(manager));
        };
        if first.len() == level as usize {
            return Ok(LDDFunction::empty_vector(manager));
        }

        // The vectors are sorted, so the vectors with the same value at `level` are consecutive.
        let mut result = LDDFunction::empty_set(manager);
        let mut end = vectors.len();
        while end > 0 {
            let value = vectors[end - 1][level as usize];
            let start = vectors[..end].partition_point(|vector| vector[level as usize] < value);
            let down = build(manager, level + 1, &vectors[start..end])?;
            result = LDDFunction::make_node(manager, level, value, &down, &result)?;
            end = start;
        }
        Ok(result)
    }

    Ok(storage.with_manager_shared(|manager| build(manager, 0, &vectors))?)
}

/// How a relation treats a position of the state vector, see [`LDDFunction::relation_meta`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Access {
    Read,
    Write,
    ReadWrite,
}

/// The slots of a relation vector for the given accesses, in order: a read value, a write value, or both.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Slot {
    /// Copy the value of the original relation.
    Copy,
    /// Insert the values of the domain, and continue with the same node of the original relation.
    Any(usize),
    /// Copy a read value of the original relation, and then insert the same value as the write value.
    CopyThenRepeat,
    /// Insert both a read and the same write value for every value of the domain.
    Identity(usize),
}

/// Returns the accesses of a group with the given sorted read and write positions, per position.
fn accesses(read: &[u32], write: &[u32]) -> BTreeMap<u32, Access> {
    let mut result = BTreeMap::new();
    for &p in read {
        result.insert(p, Access::Read);
    }
    for &p in write {
        let access = if result.contains_key(&p) {
            Access::ReadWrite
        } else {
            Access::Write
        };
        result.insert(p, access);
    }
    result
}

/// Merges the groups whose first read or written position (their top) is the same into a single group,
/// so that saturation fires one relation per top instead of one per group.
///
/// The relations are extended to the union of the accesses of the merged groups: a position that a
/// group does not access becomes an identity (a read and the same write value) over the domain of that
/// position, or a read of any value when the merged group only reads it. A position that some group
/// writes but another reads or leaves unchanged is read and written by the merged group.
fn merge_groups_by_top(
    storage: &LDDManagerRef,
    groups: BTreeMap<(Vec<u32>, Vec<u32>), LDDFunction>,
    domains: &[usize],
) -> Result<BTreeMap<(Vec<u32>, Vec<u32>), LDDFunction>, MercError> {
    let mut by_top: BTreeMap<u32, Vec<((Vec<u32>, Vec<u32>), LDDFunction)>> = BTreeMap::new();
    for ((read, write), relation) in groups {
        let top = read.iter().chain(&write).copied().min().unwrap_or(0);
        by_top.entry(top).or_default().push(((read, write), relation));
    }

    let mut result = BTreeMap::new();
    for (top, members) in by_top {
        // The accesses of the merged group.
        let all: Vec<BTreeMap<u32, Access>> = members.iter().map(|((r, w), _)| accesses(r, w)).collect();
        let positions: std::collections::BTreeSet<u32> = all.iter().flat_map(|a| a.keys().copied()).collect();
        let mut merged_access = BTreeMap::new();
        for &p in &positions {
            let kinds: Vec<Option<Access>> = all.iter().map(|a| a.get(&p).copied()).collect();
            let access = if kinds.iter().all(|k| *k == Some(Access::Write)) {
                Access::Write
            } else if kinds.iter().all(|k| matches!(k, Some(Access::Read) | None)) {
                Access::Read
            } else {
                Access::ReadWrite
            };
            merged_access.insert(p, access);
        }

        let read: Vec<u32> = merged_access
            .iter()
            .filter(|(_, a)| matches!(a, Access::Read | Access::ReadWrite))
            .map(|(p, _)| *p)
            .collect();
        let write: Vec<u32> = merged_access
            .iter()
            .filter(|(_, a)| matches!(a, Access::Write | Access::ReadWrite))
            .map(|(p, _)| *p)
            .collect();

        let mut union = storage.with_manager_shared(LDDFunction::empty_set);
        for (((_, _), relation), access) in members.iter().zip(&all) {
            let mut slots = Vec::new();
            for (&p, &target) in &merged_access {
                let domain = domains[p as usize];
                match (access.get(&p).copied(), target) {
                    (Some(Access::ReadWrite), Access::ReadWrite) => slots.extend([Slot::Copy, Slot::Copy]),
                    (Some(a), b) if a == b => slots.push(Slot::Copy),
                    (Some(Access::Read), Access::ReadWrite) => slots.push(Slot::CopyThenRepeat),
                    (Some(Access::Write), Access::ReadWrite) => slots.extend([Slot::Any(domain), Slot::Copy]),
                    (None, Access::Read) => slots.push(Slot::Any(domain)),
                    (None, Access::ReadWrite) => slots.push(Slot::Identity(domain)),
                    (from, to) => unreachable!("cannot extend access {from:?} to {to:?}"),
                }
            }
            // The label is copied.
            slots.push(Slot::Copy);

            let extended = extend_relation(storage, relation, &slots)?;
            assert!(
                extended.node().is_none() || crate::height(storage, &extended) == read.len() + write.len() + 1,
                "extended relation has height {} instead of {}",
                crate::height(storage, &extended),
                read.len() + write.len() + 1
            );
            union = union.union(&extended)?;
        }
        debug!(
            "Merged {} groups with top {top} into one of {} reads and {} writes ({} nodes)",
            members.len(),
            read.len(),
            write.len(),
            union.node_count()
        );
        result.insert((read, write), union);
    }
    Ok(result)
}

/// Returns `relation` extended according to `slots`, see [`Slot`].
fn extend_relation(storage: &LDDManagerRef, relation: &LDDFunction, slots: &[Slot]) -> Result<LDDFunction, MercError> {
    let mut memo: HashMap<(LDDFunction, usize, usize), LDDFunction> = HashMap::new();
    extend(storage, relation, slots, 0, 0, &mut memo)
}

/// Extends `node`, which describes the values from slot `slot` on, with its result at `level`.
fn extend(
    storage: &LDDManagerRef,
    node: &LDDFunction,
    slots: &[Slot],
    slot: usize,
    level: usize,
    memo: &mut HashMap<(LDDFunction, usize, usize), LDDFunction>,
) -> Result<LDDFunction, MercError> {
    if slot == slots.len() {
        return Ok(node.clone());
    }
    if node.node().is_none() && !node.is_empty_vector() {
        return Ok(node.clone());
    }
    if let Some(result) = memo.get(&(node.clone(), slot, level)) {
        return Ok(result.clone());
    }

    // The (value, down) entries of the result at `level`, in increasing order of value.
    let mut entries: Vec<(Value, LDDFunction)> = Vec::new();
    match slots[slot] {
        Slot::Copy => {
            let mut current = node.clone();
            while let Some((value, down, right)) = current.node() {
                entries.push((value, extend(storage, &down, slots, slot + 1, level + 1, memo)?));
                current = right;
            }
        }
        Slot::Any(domain) => {
            let down = extend(storage, node, slots, slot + 1, level + 1, memo)?;
            entries.extend((0..domain as Value).map(|value| (value, down.clone())));
        }
        Slot::CopyThenRepeat => {
            let mut current = node.clone();
            while let Some((value, down, right)) = current.node() {
                let rest = extend(storage, &down, slots, slot + 1, level + 2, memo)?;
                let write = singleton_node(storage, level + 1, value, &rest)?;
                entries.push((value, write));
                current = right;
            }
        }
        Slot::Identity(domain) => {
            let rest = extend(storage, node, slots, slot + 1, level + 2, memo)?;
            for value in 0..domain as Value {
                entries.push((value, singleton_node(storage, level + 1, value, &rest)?));
            }
        }
    }

    let mut result = storage.with_manager_shared(LDDFunction::empty_set);
    for (value, down) in entries.into_iter().rev() {
        if down.node().is_none() && !down.is_empty_vector() {
            continue;
        }
        result = storage.with_manager_shared(|m| LDDFunction::make_node(m, level as LevelNo, value, &down, &result))?;
    }
    memo.insert((node.clone(), slot, level), result.clone());
    Ok(result)
}

/// Returns the node at `level` with the single value `value` above `down`.
fn singleton_node(
    storage: &LDDManagerRef,
    level: usize,
    value: Value,
    down: &LDDFunction,
) -> Result<LDDFunction, MercError> {
    let empty = storage.with_manager_shared(LDDFunction::empty_set);
    Ok(storage.with_manager_shared(|m| LDDFunction::make_node(m, level as LevelNo, value, down, &empty))?)
}

/// Returns the label values that occur at position `width` of the vectors of `relation`.
fn project_labels(storage: &LDDManagerRef, relation: &LDDFunction, width: usize) -> Result<Vec<Value>, MercError> {
    let meta = storage.with_manager_shared(|m| LDDFunction::projection_meta(m, &[width as LevelNo]))?;
    let projected = relation.project(&meta)?;
    let mut labels = Vec::new();
    let mut vectors = iter(&projected);
    while let Some(vector) = vectors.next() {
        labels.push(vector[0]);
    }
    Ok(labels)
}

/// Returns the concatenation of the process parameters of the components, renaming a parameter that already occurs
/// in an earlier component by appending the index of its component.
fn composed_parameters(components: &[SymbolicLts<Label>]) -> Vec<DataVariable> {
    let mut parameters: Vec<DataVariable> = Vec::new();
    for (component, lts) in components.iter().enumerate() {
        for parameter in lts.process_parameters() {
            if parameters.iter().any(|p| p.name() == parameter.name()) {
                let renamed = DataVariable::with_sort(
                    ATermString::new(format!("{}_{component}", parameter.name())),
                    parameter.sort(),
                );
                warn!(
                    "Renaming parameter {} of component {component} to {}",
                    parameter, renamed
                );
                parameters.push(renamed);
            } else {
                parameters.push(parameter.clone());
            }
        }
    }
    parameters
}

/// Returns the set of concatenations `x_0 · ... · x_n` with `x_i ∈ sets[i]`.
///
/// The sets are enumerated, which is intended for small sets such as initial states.
fn concatenate_sets<'a>(
    storage: &LDDManagerRef,
    sets: impl Iterator<Item = &'a LDDFunction>,
) -> Result<LDDFunction, MercError> {
    let mut vectors: Vec<Vec<Value>> = vec![Vec::new()];
    for set in sets {
        let mut elements: Vec<Vec<Value>> = Vec::new();
        let mut set_vectors = iter(set);
        while let Some(vector) = set_vectors.next() {
            elements.push(vector.clone());
        }
        vectors = vectors
            .iter()
            .flat_map(|prefix| {
                elements.iter().map(move |suffix| {
                    let mut vector = prefix.clone();
                    vector.extend_from_slice(suffix);
                    vector
                })
            })
            .collect();
    }
    ldd_from_vectors(storage, vectors)
}

#[cfg(test)]
mod tests {
    use merc_collections::VecBag;
    use merc_explore::combine_lts;
    use merc_lts::LTS;
    use merc_lts::LtsBuilderMem;
    use merc_lts::TransitionLabel;
    use merc_reduction::Equivalence;
    use merc_reduction::compare_lts;
    use merc_syntax::parse_action_names;
    use merc_syntax::parse_allow_action_names;
    use merc_syntax::parse_comm_expr_set;
    use merc_utilities::Timing;
    use merc_utilities::random_test;
    use rand::seq::SliceRandom;

    use crate::ExplorationStrategy;
    use crate::LDD_CACHE_CAPACITY;
    use crate::LDD_NODE_CAPACITY;
    use crate::ReachabilityOptions;
    use crate::convert_symbolic_lts;
    use crate::random_symbolic_lts;
    use crate::reachability_with_options;

    use super::*;

    /// The composition of random symbolic LTSs is strongly bisimilar to the explicit composition of their explicit
    /// state spaces.
    #[test]
    #[cfg_attr(miri, ignore)]
    fn random_composition_matches_explicit() {
        random_test(10, |rng| {
            let storage = oxidd::ldd::new_manager(LDD_NODE_CAPACITY, LDD_CACHE_CAPACITY, 1);
            let timing = Timing::new();

            let mut components = Vec::new();
            let mut explicit = Vec::new();
            for _ in 0..2 {
                let mut lts = random_symbolic_lts(rng, &storage, 3, 3).unwrap();
                // Name the labels so that communication, allow and hiding all apply, and include tau.
                let names = ["a", "b", "c", "d"];
                let mut choices: Vec<usize> = (0..5).collect();
                choices.shuffle(rng);
                lts.set_action_labels(
                    choices[..3]
                        .iter()
                        .map(|&i| match i {
                            4 => LtsMultiAction::tau_label(),
                            i => LtsMultiAction::new(VecBag::singleton(LtsAction::new(
                                names[i].to_string(),
                                Vec::new(),
                                Vec::new(),
                            ))),
                        })
                        .collect(),
                );
                let options = ReachabilityOptions {
                    strategy: ExplorationStrategy::BreadthFirst,
                    ..ReachabilityOptions::default()
                };
                let states = reachability_with_options(&storage, &lts, &options, &timing)
                    .unwrap()
                    .states;
                lts.set_states(states);
                explicit.push(
                    convert_symbolic_lts(&storage, &mut LtsBuilderMem::new(Vec::new(), Vec::new()), &lts).unwrap(),
                );
                components.push(lts);
            }

            let comm = parse_comm_expr_set("{a|b -> c}").unwrap();
            let allow = parse_allow_action_names("{a, b, c, a|a, a|c, b|c, c|c}").unwrap();
            let hide = parse_action_names("{b}").unwrap();

            let mut builder = LtsBuilderMem::new(Vec::new(), Vec::new());
            let explicit_result = combine_lts(&mut builder, explicit, &hide, &allow, &comm, &timing).unwrap();

            let (mut composed, _) = compose_symbolic_lts(&storage, &components, &hide, &allow, &comm, false).unwrap();
            let states = reachability_with_options(&storage, &composed, &ReachabilityOptions::default(), &timing)
                .unwrap()
                .states;
            composed.set_states(states.clone());
            let symbolic_result =
                convert_symbolic_lts(&storage, &mut LtsBuilderMem::new(Vec::new(), Vec::new()), &composed).unwrap();

            assert!(
                compare_lts(
                    Equivalence::StrongBisim,
                    symbolic_result.clone(),
                    explicit_result.clone(),
                    false,
                    false,
                    &timing
                )
                .0,
                "symbolic: {} states {} transitions, explicit: {} states {} transitions",
                symbolic_result.num_of_states(),
                symbolic_result.num_of_transitions(),
                explicit_result.num_of_states(),
                explicit_result.num_of_transitions()
            );

            // Merging the groups by top does not change the reachable states. The conversion of the merged
            // relations to an explicit LTS is slow, since they read any value of the extended positions.
            let (merged, _) = compose_symbolic_lts(&storage, &components, &hide, &allow, &comm, true).unwrap();
            let merged_states = reachability_with_options(&storage, &merged, &ReachabilityOptions::default(), &timing)
                .unwrap()
                .states;
            assert!(merged_states == states, "merging the groups by top changes the reachable states");
        });
    }
}
