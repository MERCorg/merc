use std::cell::RefCell;
use std::collections::HashMap;
use std::collections::HashSet;

use merc_aterm::ATerm;
use merc_aterm::ApplyContext;
use merc_aterm::apply;
use merc_aterm::apply_with;
use merc_aterm::storage::THREAD_TERM_POOL;

use crate::Mcrl2DataSpecification;
use crate::SortAlias;
use crate::SortExpression;
use crate::is_basic_sort;
use crate::is_structured_sort;

/// Rewrites sorts to their normal form with respect to a list of aliases: every reference to an
/// alias of a non-structured sort is replaced by the normal form of its right-hand side, and a
/// reference to an alias of a structured sort keeps its name.
pub struct SortNormaliser {
    expansions: HashMap<SortExpression, SortExpression>,
    /// Shared by all terms, since they are normalised with the same function.
    context: RefCell<ApplyContext>,
}

impl SortNormaliser {
    /// Creates the normaliser for `aliases`, the aliases of a data specification.
    pub fn new(aliases: &[SortAlias]) -> Self {
        SortNormaliser {
            expansions: alias_expansions(aliases),
            context: RefCell::new(ApplyContext::new()),
        }
    }

    /// Returns `term`, such as a sort, a data expression or a term that contains these, with every
    /// sort in it replaced by its normal form.
    pub fn apply<T: Clone + From<ATerm> + Into<ATerm>>(&self, term: &T) -> T {
        let expansions = &self.expansions;
        if expansions.is_empty() {
            return term.clone();
        }

        let mut context = self.context.borrow_mut();
        T::from(THREAD_TERM_POOL.with(|tp| {
            apply_with(&mut context, tp, &term.clone().into(), &|_, subterm| {
                if is_basic_sort(subterm) {
                    Some(
                        expansions
                            .get(&SortExpression::from(subterm.clone()))
                            .map_or_else(|| subterm.clone(), |expansion| expansion.clone().into()),
                    )
                } else {
                    None
                }
            })
        }))
    }

    /// Returns `data` with its sorts normalised. Every alias is still declared, with the normal form
    /// of its right-hand side, and the same elements are user defined.
    pub fn apply_data_specification(&self, data: &Mcrl2DataSpecification) -> Mcrl2DataSpecification {
        Mcrl2DataSpecification {
            sorts: data.sorts().to_vec(),
            aliases: data
                .aliases()
                .iter()
                .map(|alias| SortAlias::new(alias.name().protect(), self.apply(&alias.reference().protect())))
                .collect(),
            constructors: data.constructors().iter().map(|symbol| self.apply(symbol)).collect(),
            mappings: data.mappings().iter().map(|symbol| self.apply(symbol)).collect(),
            equations: data.equations().iter().map(|equation| self.apply(equation)).collect(),
            user_defined: data.user_defined,
        }
    }
}

/// Maps the name of every alias that has to be expanded to its fully expanded definition.
///
/// Within the expansion of an alias, an alias that is reached again while it is being expanded is
/// kept as a name, so that recursion through an inline `struct` terminates. An alias that does not
/// depend on such a recursion expands to the same sort wherever it is reached, so these are
/// expanded once each, after the aliases that they refer to.
fn alias_expansions(aliases: &[SortAlias]) -> HashMap<SortExpression, SortExpression> {
    let definitions: HashMap<SortExpression, SortExpression> = aliases
        .iter()
        .filter(|alias| !is_structured_sort(&alias.reference()))
        .map(|alias| (alias.name().protect().into(), alias.reference().protect()))
        .collect();

    // The aliases that every definition refers to, and conversely.
    let mut pending: HashMap<&SortExpression, usize> = HashMap::new();
    let mut referrers: HashMap<&SortExpression, Vec<&SortExpression>> = HashMap::new();
    let mut context = ApplyContext::new();
    for (name, definition) in &definitions {
        // The references are collected as a side effect, which a remembered result would skip.
        context.clear();
        let references = RefCell::new(HashSet::new());
        THREAD_TERM_POOL.with(|tp| {
            apply_with(&mut context, tp, &definition.clone().into(), &|_, subterm| {
                if !is_basic_sort(subterm) {
                    return None;
                }
                if let Some((reference, _)) = definitions.get_key_value(&SortExpression::from(subterm.clone())) {
                    references.borrow_mut().insert(reference);
                }
                Some(subterm.clone())
            })
        });
        let references = references.into_inner();
        pending.insert(name, references.len());
        for reference in references {
            referrers.entry(reference).or_default().push(name);
        }
    }

    let mut expansions: HashMap<SortExpression, SortExpression> = HashMap::new();
    let mut ready: Vec<&SortExpression> = pending
        .iter()
        .filter(|(_, count)| **count == 0)
        .map(|(name, _)| *name)
        .collect();
    while let Some(name) = ready.pop() {
        let expansion = expand(
            &definitions[name],
            &definitions,
            &expansions,
            std::slice::from_ref(name),
        );
        expansions.insert(name.clone(), expansion);
        for referrer in referrers.get(name).into_iter().flatten() {
            let count = pending.get_mut(referrer).expect("every alias has a count");
            *count -= 1;
            if *count == 0 {
                ready.push(referrer);
            }
        }
    }

    // The remaining aliases depend on a recursion, so their expansion depends on where it is
    // reached and they are expanded separately.
    let recursive: Vec<(SortExpression, SortExpression)> = definitions
        .iter()
        .filter(|(name, _)| !expansions.contains_key(*name))
        .map(|(name, definition)| {
            (
                name.clone(),
                expand(definition, &definitions, &expansions, std::slice::from_ref(name)),
            )
        })
        .collect();
    expansions.extend(recursive);
    expansions
}

/// Expands the aliases in `sort`, where `path` holds the aliases that are being expanded. An alias
/// in `expanded` is replaced by its expansion, and an alias on `path` is kept as a name.
fn expand(
    sort: &SortExpression,
    definitions: &HashMap<SortExpression, SortExpression>,
    expanded: &HashMap<SortExpression, SortExpression>,
    path: &[SortExpression],
) -> SortExpression {
    THREAD_TERM_POOL
        .with(|tp| {
            apply(tp, &sort.clone().into(), &|_, subterm| {
                if !is_basic_sort(subterm) {
                    return None;
                }
                let name = SortExpression::from(subterm.clone());
                if let Some(expansion) = expanded.get(&name) {
                    return Some(expansion.clone().into());
                }
                match definitions.get(&name) {
                    Some(definition) if !path.contains(&name) => {
                        let path = [path, std::slice::from_ref(&name)].concat();
                        Some(expand(definition, definitions, expanded, &path).into())
                    }
                    _ => Some(subterm.clone()),
                }
            })
        })
        .into()
}
