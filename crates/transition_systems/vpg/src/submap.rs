use std::fmt;
use std::ops::Index;

use merc_symbolic::BddBackend;
use merc_symbolic::BddOps;
use merc_symbolic::FormatConfigSet;
use merc_symbolic::OxiddBddBackend;
use merc_symbolic::support;
use merc_utilities::MercError;

use crate::VertexIndex;

/// A mapping from vertices to configurations.
///
/// # Details
///
/// The operations that apply many BDD operations take the operations of the backend, see
/// [`BddBackend::with_bdd_ops`], so that callers acquire what they need once for all vertices. The others run on
/// the backend that the submap keeps a handle to.
#[derive(Clone)]
pub struct Submap<B: BddBackend = OxiddBddBackend> {
    /// The backend of the configurations.
    backend: B,

    /// The mapping from vertex indices to BDD functions.
    mapping: Vec<B::Bdd>,

    /// Invariant: counts the number of non-empty positions in the mapping.
    non_empty_count: usize,
}

impl<B: BddBackend> Submap<B> {
    /// Creates a new Submap that maps every one of `num_of_vertices` vertices to `initial`.
    pub fn new(backend: &B, initial: B::Bdd, num_of_vertices: usize) -> Self {
        Self {
            non_empty_count: if backend.is_false(&initial) {
                0
            } else {
                num_of_vertices // If the initial function is satisfiable, all entries are non-empty.
            },
            mapping: vec![initial; num_of_vertices],
            backend: backend.clone(),
        }
    }

    /// Returns an iterator over the vertices in the submap whose configuration is satisfiable.
    pub fn iter_vertices<'a, O: BddOps<Bdd = B::Bdd> + ?Sized>(
        &'a self,
        ops: &'a O,
    ) -> impl Iterator<Item = VertexIndex> + 'a {
        self.mapping
            .iter()
            .enumerate()
            .filter(|(_, func)| !ops.is_false(func))
            .map(|(i, _)| VertexIndex::new(i))
    }

    /// Returns the number of non-empty entries in the submap.
    pub fn number_of_non_empty(&self) -> usize {
        self.non_empty_count
    }

    /// Sets the function for the given vertex index.
    pub fn set<O: BddOps<Bdd = B::Bdd> + ?Sized>(&mut self, ops: &O, index: VertexIndex, func: B::Bdd) {
        let was_empty = ops.is_false(&self.mapping[*index]);
        let is_empty = ops.is_false(&func);

        self.mapping[*index] = func;

        // Update the non-empty count invariant.
        if was_empty && !is_empty {
            self.non_empty_count += 1;
        } else if !was_empty && is_empty {
            self.non_empty_count -= 1;
        }
    }

    /// Returns true iff every vertex maps to the empty configuration.
    pub fn is_all_empty_set(&self) -> bool {
        self.non_empty_count == 0
    }

    /// Returns the number of entries in the submap, i.e. the number of vertices.
    pub fn len(&self) -> usize {
        self.mapping.len()
    }

    /// Returns true iff the submap has no entries.
    pub fn is_empty(&self) -> bool {
        self.mapping.is_empty()
    }

    /// Clears the submap, setting all entries to the empty function.
    pub fn clear(&mut self) {
        self.mapping.fill(self.backend.f());
        self.non_empty_count = 0;
    }

    /// Computes the difference between this submap and another submap.
    pub fn minus(self, other: &Submap<B>) -> Result<Submap<B>, MercError> {
        self.apply(|ops, i, func| ops.diff(func, &other.mapping[i]))
    }

    /// Computes the union between this submap and another submap.
    pub fn or(self, other: &Submap<B>) -> Result<Submap<B>, MercError> {
        self.apply(|ops, i, func| ops.or(func, &other.mapping[i]))
    }

    /// Computes the intersection between this submap and the configurations `configuration`.
    pub fn and_function(self, configuration: &B::Bdd) -> Result<Submap<B>, MercError> {
        self.apply(|ops, _, func| ops.and(func, configuration))
    }

    /// Computes the difference between this submap and the configurations `configuration`.
    pub fn minus_function(self, configuration: &B::Bdd) -> Result<Submap<B>, MercError> {
        self.apply(|ops, _, func| ops.diff(func, configuration))
    }

    /// Replaces every entry `func` at index `i` by `f(ops, i, func)`, maintaining the non-empty count.
    fn apply<F>(mut self, f: F) -> Result<Submap<B>, MercError>
    where
        F: Fn(&dyn BddOps<Bdd = B::Bdd>, usize, &B::Bdd) -> Result<B::Bdd, MercError> + Sync,
    {
        let backend = self.backend.clone();
        backend.with_bdd_ops(|ops| -> Result<(), MercError> {
            let mut non_empty_count = 0;
            for (i, func) in self.mapping.iter_mut().enumerate() {
                *func = f(ops, i, func)?;
                if !ops.is_false(func) {
                    non_empty_count += 1;
                }
            }
            self.non_empty_count = non_empty_count;
            Ok(())
        })?;

        Ok(self)
    }

    /// Returns an iterator over all entries.
    pub fn iter(&self) -> impl Iterator<Item = (VertexIndex, &B::Bdd)> {
        self.mapping
            .iter()
            .enumerate()
            .map(|(i, func)| (VertexIndex::new(i), func))
    }
}

impl<B: BddBackend> PartialEq for Submap<B> {
    fn eq(&self, other: &Self) -> bool {
        self.mapping == other.mapping
    }
}

impl<B: BddBackend> Eq for Submap<B> {}

impl<B: BddBackend> Index<VertexIndex> for Submap<B> {
    type Output = B::Bdd;

    fn index(&self, index: VertexIndex) -> &Self::Output {
        &self.mapping[*index]
    }
}

impl<B: BddBackend> fmt::Debug for Submap<B> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, func) in self.mapping.iter().enumerate() {
            if !self.backend.is_false(func) {
                write!(
                    f,
                    " {} ({})",
                    i,
                    FormatConfigSet::new(&self.backend, func, &support(&self.backend, func))
                )?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use merc_symbolic::BddBackend;

    use crate::Submap;
    use crate::VertexIndex;
    use merc_symbolic::bdd_backend_tests;

    bdd_backend_tests!(test_submap => check_submap);

    fn check_submap<B: BddBackend>(new_bdd_backend: fn() -> B) {
        let backend = &new_bdd_backend();
        let vars = backend.add_vars(vec!["a".into(), "b".into(), "c".into()]).unwrap();
        let a = backend.var(vars.start).unwrap();

        let mut submap = Submap::new(backend, backend.f(), 3);

        assert_eq!(submap.len(), 3);
        assert_eq!(submap.number_of_non_empty(), 0);

        submap.set(backend, VertexIndex::new(0), a.clone());
        assert_eq!(submap.number_of_non_empty(), 1);

        let full = Submap::new(backend, backend.t(), 3);
        let rest = full.clone().minus(&submap).unwrap();
        assert_eq!(rest.number_of_non_empty(), 3);
        assert!(rest[VertexIndex::new(0)] == backend.not(&a).unwrap());

        let union = rest.or(&submap).unwrap();
        assert!(union == full);
        assert_eq!(full.minus_function(&backend.t()).unwrap().number_of_non_empty(), 0);

        // The count of non-empty entries follows the other operations as well.
        let mut restricted = union.and_function(&a).unwrap();
        assert_eq!(restricted.number_of_non_empty(), 3);
        restricted.set(backend, VertexIndex::new(1), backend.f());
        assert_eq!(restricted.number_of_non_empty(), 2);
        assert_eq!(
            restricted.iter_vertices(backend).collect::<Vec<_>>(),
            [VertexIndex::new(0), VertexIndex::new(2)]
        );
        restricted.clear();
        assert!(restricted.is_all_empty_set());
    }
}
