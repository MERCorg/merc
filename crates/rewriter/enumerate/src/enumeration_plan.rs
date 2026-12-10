#![forbid(unsafe_code)]

use std::cmp::Reverse;

use ahash::HashMap;
use ahash::HashMapExt;
use merc_aterm::Term;
use merc_data::DataFunctionSymbol;
use merc_data::DataVariable;
use merc_data::Mcrl2DataSpecification;
use merc_data::SortArrowRef;
use merc_data::SortExpression;
use merc_data::SortExpressionRef;
use merc_data::is_function_sort;
use merc_utilities::TagIndex;

/// Distinguishes a [`EnumerationPlanId`].
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct EnumerationPlanTag;

/// Indexes a [`EnumerationPlan`] inside a [`EnumerationPlans`].
pub type EnumerationPlanId = TagIndex<usize, EnumerationPlanTag>;

/// Why a sort cannot be enumerated at all.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NotEnumerableReason {
    /// The sort has no constructors at all (an abstract sort, or one used only
    /// as a function/mapping argument).
    NoConstructors,
    /// The sort has constructors, but every one of them (transitively) needs an
    /// argument sort that is itself not enumerable, so no closed term of this
    /// sort can ever be built. Equivalent to the sort being empty from the
    /// enumerator's point of view.
    EmptySort,
    /// The sort is a function (`SortArrow`) sort. See
    /// `docs/enumeration-crate-plan.md` §4.7 for why this is not ported yet.
    FunctionSort,
    /// The sort was never seen while building the [`EnumerationPlans`] (not among the
    /// data specification's declared sorts or any constructor's domain/target),
    /// so nothing is known about it.
    UnknownSort,
}

/// The three-way classification of a sort's enumerability.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SortEnumerability {
    /// Finitely many closed terms.
    Finite,
    /// Infinitely many closed terms, but every one of them is reachable by
    /// finitely many constructor applications (`Nat`, `List(D)`, mutually
    /// recursive datatypes).
    InfiniteEnumerable,
    /// Cannot be enumerated.
    NotEnumerable(NotEnumerableReason),
}

/// One constructor of a [`EnumerationPlan`], with its argument sorts pre-resolved to
/// [`EnumerationPlanId`]s so expanding it needs no sort lookup.
#[derive(Debug)]
pub struct ConstructorPlan {
    symbol: DataFunctionSymbol,
    arguments: Vec<EnumerationPlanId>,
}

impl ConstructorPlan {
    /// Returns the constructor's function symbol.
    pub fn symbol(&self) -> &DataFunctionSymbol {
        &self.symbol
    }

    /// Returns the sorts of the constructor's arguments, in declaration order.
    pub fn arguments(&self) -> &[EnumerationPlanId] {
        &self.arguments
    }

    /// Returns the constructor's arity.
    pub fn arity(&self) -> usize {
        self.arguments.len()
    }
}

/// The precomputed enumeration plan for a single sort: its constructors,
/// ordered so that a bounded search visits small terms first, and its
/// enumerability classification.
///
/// See `docs/enumeration-crate-plan.md` §6.1.
#[derive(Debug)]
pub struct EnumerationPlan {
    sort: SortExpression,
    /// Constructors targeting this sort, ordered by ascending minimal closed
    /// term size, so the base cases (if any) come first.
    constructors: Vec<ConstructorPlan>,
    enumerability: SortEnumerability,
    /// Size (constructor application count) of the smallest closed term of
    /// this sort, or `u32::MAX` if the sort is not enumerable at all.
    min_size: u32,
}

impl EnumerationPlan {
    /// Returns the sort this plan describes.
    pub fn sort(&self) -> &SortExpression {
        &self.sort
    }

    /// Returns the constructors targeting this sort, ordered by ascending
    /// minimal term size (§4.5).
    pub fn constructors(&self) -> &[ConstructorPlan] {
        &self.constructors
    }

    /// Returns this sort's enumerability classification.
    pub fn enumerability(&self) -> SortEnumerability {
        self.enumerability
    }

    /// Returns the size of the smallest closed term of this sort, or `None` if
    /// the sort is not enumerable.
    pub fn min_size(&self) -> Option<u32> {
        match self.min_size {
            u32::MAX => None,
            size => Some(size),
        }
    }
}

/// The precomputed enumeration plans for every sort reachable from a data
/// specification (its declared sorts, plus every constructor's domain and
/// target sorts), built once up front.
#[derive(Debug)]
pub struct EnumerationPlans {
    plans: Vec<EnumerationPlan>,
    index: HashMap<SortExpression, EnumerationPlanId>,
}

impl EnumerationPlans {
    /// Builds the enumeration plans for every sort reachable from `spec`.
    pub fn build(spec: &Mcrl2DataSpecification) -> EnumerationPlans {
        let (sorts, index) = collect_sorts(spec);
        let mut grouped = group_constructors(spec, &index, sorts.len());
        let base_reason = trivial_not_enumerable_reasons(&sorts, &grouped);
        let (min_size, constructor_size) = compute_min_sizes(&grouped, &base_reason);
        let is_finite = compute_finiteness(&grouped, &base_reason);

        // Assemble the plans, ordering each sort's constructors by ascending
        // minimal term size.
        let plans = sorts
            .into_iter()
            .enumerate()
            .map(|(sort_id, sort)| {
                let mut constructors: Vec<(u32, ConstructorPlan)> = grouped[sort_id]
                    .drain(..)
                    .enumerate()
                    .map(|(constructor_id, constructor)| (constructor_size[sort_id][constructor_id], constructor))
                    .collect();
                constructors.sort_by_key(|(size, _)| *size);

                let enumerability = if let Some(reason) = base_reason[sort_id] {
                    SortEnumerability::NotEnumerable(reason)
                } else if min_size[sort_id] == u32::MAX {
                    SortEnumerability::NotEnumerable(NotEnumerableReason::EmptySort)
                } else if is_finite[sort_id] {
                    SortEnumerability::Finite
                } else {
                    SortEnumerability::InfiniteEnumerable
                };

                EnumerationPlan {
                    sort,
                    constructors: constructors.into_iter().map(|(_, c)| c).collect(),
                    enumerability,
                    min_size: min_size[sort_id],
                }
            })
            .collect();

        EnumerationPlans { plans, index }
    }

    /// Looks up the plan id for `sort`, or `None` if `sort` does not have a
    /// plan.
    pub fn get(&self, sort: &SortExpressionRef<'_>) -> Option<EnumerationPlanId> {
        self.index.get(&sort.protect()).copied()
    }

    /// Returns the plan for `id`.
    pub fn plan(&self, id: EnumerationPlanId) -> &EnumerationPlan {
        &self.plans[id]
    }

    /// Returns the number of distinct sorts.
    pub fn len(&self) -> usize {
        self.plans.len()
    }

    /// Returns `true` iff the plan is empty.
    pub fn is_empty(&self) -> bool {
        self.plans.is_empty()
    }

    /// Sorts `variables` into the order in which they are best enumerated: the variables of sorts
    /// whose elements are all constants first, those with the most elements before the others,
    /// then those of other finite sorts, then the rest. The sort is stable.
    pub fn order_for_enumeration(&self, variables: &mut [DataVariable]) {
        variables.sort_by_key(|variable| self.enumeration_priority(variable));
    }

    /// Where `variable` goes in the order of [Self::order_for_enumeration].
    fn enumeration_priority(&self, variable: &DataVariable) -> EnumerationPriority {
        let Some(plan) = self.get(&variable.sort()).map(|id| self.plan(id)) else {
            return EnumerationPriority::Unbounded;
        };
        if !matches!(plan.enumerability(), SortEnumerability::Finite) {
            EnumerationPriority::Unbounded
        } else if plan.constructors().iter().all(|constructor| constructor.arity() == 0) {
            EnumerationPriority::Enumerated {
                elements: Reverse(plan.constructors().len()),
            }
        } else {
            EnumerationPriority::Finite
        }
    }
}

/// Where a variable goes in the order of [EnumerationPlans::order_for_enumeration], from first to
/// last.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum EnumerationPriority {
    /// A sort whose elements are all constants, where the sorts with the most elements come first.
    Enumerated { elements: Reverse<usize> },
    /// Another finite sort, whose constructors have arguments.
    Finite,
    /// A sort that is not known to be finite.
    Unbounded,
}

/// Collects the sort universe in first-seen order: the specification's
/// declared sorts, then every constructor's target and argument sorts.
fn collect_sorts(spec: &Mcrl2DataSpecification) -> (Vec<SortExpression>, HashMap<SortExpression, EnumerationPlanId>) {
    let mut sorts: Vec<SortExpression> = Vec::new();
    let mut index: HashMap<SortExpression, EnumerationPlanId> = HashMap::new();

    let mut intern = |sort: SortExpression| {
        if !index.contains_key(&sort) {
            index.insert(sort.clone(), EnumerationPlanId::new(sorts.len()));
            sorts.push(sort);
        }
    };

    for basic in spec.sorts() {
        intern(SortExpression::from(basic.clone()));
    }
    for symbol in spec.constructors() {
        let (domain, target) = constructor_signature(symbol);
        intern(target);
        for argument in domain {
            intern(argument);
        }
    }

    (sorts, index)
}

/// Groups the specification's constructors by target sort, indexed by sort id.
fn group_constructors(
    spec: &Mcrl2DataSpecification,
    index: &HashMap<SortExpression, EnumerationPlanId>,
    num_sorts: usize,
) -> Vec<Vec<ConstructorPlan>> {
    let mut grouped: Vec<Vec<ConstructorPlan>> = (0..num_sorts).map(|_| Vec::new()).collect();
    for symbol in spec.constructors() {
        let (domain, target) = constructor_signature(symbol);
        let arguments = domain.into_iter().map(|sort| index[&sort]).collect();
        grouped[index[&target].value()].push(ConstructorPlan {
            symbol: symbol.clone(),
            arguments,
        });
    }
    grouped
}

/// Classifies the sorts that are trivially not enumerable, so that the
/// fixpoints never look at their constructors.
fn trivial_not_enumerable_reasons(
    sorts: &[SortExpression],
    grouped: &[Vec<ConstructorPlan>],
) -> Vec<Option<NotEnumerableReason>> {
    sorts
        .iter()
        .zip(grouped)
        .map(|(sort, constructors)| {
            if is_function_sort(sort) {
                Some(NotEnumerableReason::FunctionSort)
            } else if constructors.is_empty() {
                Some(NotEnumerableReason::NoConstructors)
            } else {
                None
            }
        })
        .collect()
}

/// Computes the least fixpoint of the minimal closed term size, per sort and
/// per constructor; `u32::MAX` means no closed term exists.
fn compute_min_sizes(
    grouped: &[Vec<ConstructorPlan>],
    base_reason: &[Option<NotEnumerableReason>],
) -> (Vec<u32>, Vec<Vec<u32>>) {
    let mut min_size: Vec<u32> = vec![u32::MAX; grouped.len()];
    let mut constructor_size: Vec<Vec<u32>> = grouped.iter().map(|cs| vec![u32::MAX; cs.len()]).collect();

    loop {
        let mut changed = false;
        for (sort_id, constructors) in grouped.iter().enumerate() {
            if base_reason[sort_id].is_some() {
                continue;
            }

            for (constructor_id, constructor) in constructors.iter().enumerate() {
                let mut size: Option<u32> = Some(1);
                for &argument in &constructor.arguments {
                    match min_size[argument.value()] {
                        u32::MAX => {
                            size = None;
                            break;
                        }
                        argument_size => size = size.map(|s| s.saturating_add(argument_size)),
                    }
                }

                if let Some(size) = size
                    && size < constructor_size[sort_id][constructor_id]
                {
                    constructor_size[sort_id][constructor_id] = size;
                    changed = true;
                }
            }

            if let Some(&best) = constructor_size[sort_id].iter().min()
                && best < min_size[sort_id]
            {
                min_size[sort_id] = best;
                changed = true;
            }
        }

        if !changed {
            return (min_size, constructor_size);
        }
    }
}

/// Computes the least fixpoint of finiteness. A sort starts finite unless it
/// is not enumerable or recursive, and is knocked down to infinite as soon as
/// any of its constructors uses a non-finite argument sort. This only ever
/// flips `true` to `false`, so it converges monotonically.
fn compute_finiteness(grouped: &[Vec<ConstructorPlan>], base_reason: &[Option<NotEnumerableReason>]) -> Vec<bool> {
    let recursive = detect_recursive_sorts(grouped);
    let mut is_finite: Vec<bool> = base_reason
        .iter()
        .zip(&recursive)
        .map(|(reason, &recursive)| reason.is_none() && !recursive)
        .collect();

    loop {
        let mut changed = false;
        for (sort_id, constructors) in grouped.iter().enumerate() {
            if is_finite[sort_id]
                && constructors
                    .iter()
                    .any(|c| c.arguments.iter().any(|&argument| !is_finite[argument.value()]))
            {
                is_finite[sort_id] = false;
                changed = true;
            }
        }

        if !changed {
            return is_finite;
        }
    }
}

/// Returns `symbol`'s argument sorts (empty for a constant constructor) and
/// its target sort.
fn constructor_signature(symbol: &DataFunctionSymbol) -> (Vec<SortExpression>, SortExpression) {
    let sort = symbol.sort();
    if is_function_sort(&sort) {
        let arrow = SortArrowRef::from(Term::copy(&sort));
        (arrow.domain().to_vec(), arrow.codomain().protect())
    } else {
        (Vec::new(), sort.protect())
    }
}

/// Returns, for each sort id, whether it is reachable from itself through
/// constructor argument sorts.
fn detect_recursive_sorts(grouped: &[Vec<ConstructorPlan>]) -> Vec<bool> {
    let n = grouped.len();
    let edges: Vec<Vec<usize>> = grouped
        .iter()
        .map(|constructors| {
            constructors
                .iter()
                .flat_map(|c| c.arguments.iter().map(|a| a.value()))
                .collect()
        })
        .collect();

    let mut recursive = vec![false; n];
    for start in 0..n {
        let mut visited = vec![false; n];
        let mut stack = edges[start].clone();
        while let Some(node) = stack.pop() {
            if node == start {
                recursive[start] = true;
                break;
            }

            if visited[node] {
                continue;
            }

            visited[node] = true;
            stack.extend(edges[node].iter().copied());
        }
    }

    recursive
}

#[cfg(test)]
mod tests {
    use merc_aterm::Term;
    use merc_data::BasicSort;
    use merc_data::DataFunctionSymbol;
    use merc_data::Mcrl2DataSpecification;
    use merc_data::SortArrow;
    use merc_data::SortArrowRef;
    use merc_data::SortExpression;
    use merc_data::is_function_sort;
    use merc_lowering::lower_data_specification;
    use merc_syntax::UntypedDataSpecification;
    use merc_typecheck::DataSpecification;

    use super::EnumerationPlans;
    use super::NotEnumerableReason;
    use super::SortEnumerability;
    use crate::EnumerationPlan;

    /// Parses and type-checks the given mCRL2 data specification text.
    fn lower(source: &str) -> Mcrl2DataSpecification {
        let untyped = UntypedDataSpecification::parse(source).unwrap();
        let data_spec = DataSpecification::from_untyped(untyped).unwrap();
        lower_data_specification(&data_spec)
    }

    /// The plan of the sort called `name`, which is a declared sort or the target sort of a
    /// constructor (the built-in sorts are only reachable that way).
    fn plan_for<'a>(plans: &'a EnumerationPlans, spec: &Mcrl2DataSpecification, name: &str) -> &'a EnumerationPlan {
        let sort = spec
            .sorts()
            .iter()
            .find(|s| s.name() == name)
            .map(|s| SortExpression::from(s.clone()))
            .or_else(|| {
                spec.constructors().iter().find_map(|c| {
                    let sort = c.sort();
                    let sort = if is_function_sort(&sort) {
                        SortArrowRef::from(Term::copy(&sort)).codomain().protect()
                    } else {
                        sort.protect()
                    };
                    (sort.name() == name).then_some(sort)
                })
            })
            .unwrap_or_else(|| panic!("sort {name} not found in specification"));

        let id = plans
            .get(&sort.copy())
            .unwrap_or_else(|| panic!("sort {name} not in plans"));
        let plan = plans.plan(id);
        assert_eq!(*plan.sort(), sort);
        plan
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_bool_is_finite() {
        let spec = lower("sort D;\ncons c: D;");
        let plans = EnumerationPlans::build(&spec);

        let bool_plan = plan_for(&plans, &spec, "Bool");
        assert_eq!(bool_plan.enumerability(), SortEnumerability::Finite);
        let mut names = constructor_names(bool_plan);
        names.sort();
        assert_eq!(names, ["false", "true"]);
        assert!(bool_plan.constructors().iter().all(|c| c.arity() == 0));
        assert_eq!(bool_plan.min_size(), Some(1));

        let d_plan = plan_for(&plans, &spec, "D");
        assert_eq!(d_plan.enumerability(), SortEnumerability::Finite);
        assert_eq!(constructor_names(d_plan), ["c"]);
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_nat_is_infinite_enumerable() {
        let spec = lower("sort D;\ncons c: D;");
        let plans = EnumerationPlans::build(&spec);

        let nat_plan = plan_for(&plans, &spec, "Nat");
        assert_eq!(nat_plan.enumerability(), SortEnumerability::InfiniteEnumerable);
        // @c0 (size 1) before @cNat(@c1) (size 2): base case first.
        assert_eq!(constructor_names(nat_plan), ["@c0", "@cNat"]);
        assert_eq!(nat_plan.constructors()[0].arity(), 0);
        assert_eq!(nat_plan.constructors()[1].arity(), 1);
        assert_eq!(nat_plan.min_size(), Some(1));
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_empty_sort_is_not_enumerable() {
        // `D`'s only constructor recurses into itself, so it has no closed terms at all. The type
        // checker rejects such a specification, so it is built by hand.
        let d: SortExpression = BasicSort::new("D").into();
        let arrow: SortExpression = SortArrow::new(std::slice::from_ref(&d), &d).into();
        let f = DataFunctionSymbol::with_sort("f", arrow.copy());
        let spec = Mcrl2DataSpecification::new(vec![BasicSort::new("D")], Vec::new(), vec![f], Vec::new(), Vec::new());

        let plans = EnumerationPlans::build(&spec);
        let id = plans.get(&d.copy()).unwrap();
        assert_eq!(
            plans.plan(id).enumerability(),
            SortEnumerability::NotEnumerable(NotEnumerableReason::EmptySort)
        );
        assert_eq!(plans.plan(id).min_size(), None);
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_typecheck_rejects_empty_sort() {
        // Documents the invariant the previous test's comment relies on.
        let untyped = UntypedDataSpecification::parse("sort D;\ncons f: D -> D;").unwrap();
        assert!(DataSpecification::from_untyped(untyped).is_err());
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_abstract_sort_has_no_constructors() {
        let spec = lower("sort D;\n     E;\ncons c: D -> E;");
        let plans = EnumerationPlans::build(&spec);

        let plan = plan_for(&plans, &spec, "D");
        assert_eq!(
            plan.enumerability(),
            SortEnumerability::NotEnumerable(NotEnumerableReason::NoConstructors)
        );
        assert!(plan.constructors().is_empty());
        assert_eq!(plan.min_size(), None);

        // `E` only has a constructor that needs a `D`, so it is empty too.
        let plan = plan_for(&plans, &spec, "E");
        assert_eq!(
            plan.enumerability(),
            SortEnumerability::NotEnumerable(NotEnumerableReason::EmptySort)
        );
        assert_eq!(plan.min_size(), None);
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_function_sort_is_not_enumerable() {
        // Only constructors contribute sorts, so the function sort is the argument of a constructor.
        let spec = lower(
            "sort D;
             cons c: (Bool -> Bool) -> D;",
        );
        let plans = EnumerationPlans::build(&spec);
        let sort = spec.constructors()[0].sort();
        let arrow = SortArrowRef::from(Term::copy(&sort));
        let function_sort = arrow.domain().to_vec().into_iter().next().unwrap();

        let id = plans.get(&function_sort.copy()).unwrap();
        assert_eq!(
            plans.plan(id).enumerability(),
            SortEnumerability::NotEnumerable(NotEnumerableReason::FunctionSort)
        );
        assert_eq!(
            plan_for(&plans, &spec, "D").enumerability(),
            SortEnumerability::NotEnumerable(NotEnumerableReason::EmptySort)
        );
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_mutually_recursive_sorts_are_infinite_enumerable() {
        let spec = lower(
            "sort A;
                  B;
             cons a0: A;
                  a1: B -> A;
                  b1: A -> B;",
        );
        let plans = EnumerationPlans::build(&spec);

        let a_plan = plan_for(&plans, &spec, "A");
        let b_plan = plan_for(&plans, &spec, "B");
        assert_eq!(a_plan.enumerability(), SortEnumerability::InfiniteEnumerable);
        assert_eq!(b_plan.enumerability(), SortEnumerability::InfiniteEnumerable);
        assert_eq!(constructor_names(a_plan), ["a0", "a1"]);
        assert_eq!(a_plan.min_size(), Some(1)); // a0
        assert_eq!(b_plan.min_size(), Some(2)); // b1(a0)
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_bag_is_empty_via_function_argument() {
        // `@bag: (S -> Nat) # FBag(S) -> Bag(S)` needs a function-sorted argument.
        let spec = lower("sort D = Bag(Bool);");
        let plans = EnumerationPlans::build(&spec);

        let sort = spec.aliases()[0].reference().protect();
        let id = plans.get(&sort.copy()).unwrap();
        assert_eq!(
            plans.plan(id).enumerability(),
            SortEnumerability::NotEnumerable(NotEnumerableReason::EmptySort)
        );
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_fbag_is_infinite_enumerable() {
        let spec = lower("sort D = FBag(Bool);");
        let plans = EnumerationPlans::build(&spec);

        let sort = spec.aliases()[0].reference().protect();
        let id = plans.get(&sort.copy()).unwrap();
        assert_eq!(plans.plan(id).enumerability(), SortEnumerability::InfiniteEnumerable);
        assert_eq!(plans.plan(id).min_size(), Some(1));
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_constructors_are_ordered_by_minimal_size_with_resolved_arguments() {
        let spec = lower(
            "sort T;
             cons node: T # T -> T;
                  wrap: T -> T;
                  leaf: T;",
        );
        let plans = EnumerationPlans::build(&spec);

        let plan = plan_for(&plans, &spec, "T");
        assert_eq!(plan.enumerability(), SortEnumerability::InfiniteEnumerable);
        // leaf has size 1, wrap(leaf) size 2 and node(leaf, leaf) size 3.
        assert_eq!(constructor_names(plan), ["leaf", "wrap", "node"]);
        assert_eq!(plan.min_size(), Some(1));

        let t = plans.get(&plan.sort().copy()).unwrap();
        assert_eq!(plan.constructors()[1].arguments(), [t]);
        assert_eq!(plan.constructors()[2].arguments(), [t, t]);
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_unknown_sort_has_no_plan() {
        let spec = lower("sort D;\ncons c: D;");
        let plans = EnumerationPlans::build(&spec);

        let unknown: SortExpression = BasicSort::new("NotDeclared").into();
        assert!(plans.get(&unknown.copy()).is_none());
        assert!(!plans.is_empty());
    }

    /// The constructor names of `plan`, in plan order.
    fn constructor_names(plan: &EnumerationPlan) -> Vec<String> {
        plan.constructors()
            .iter()
            .map(|constructor| constructor.symbol().name().value().to_string())
            .collect()
    }
}
