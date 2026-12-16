use crate::TagIndex;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ScopeTag;

/// The index of a scope in a [Scopes].
pub type ScopeIndex = TagIndex<usize, ScopeTag>;

/// The scopes that a traversal enters, each of which refers to the scope that encloses it and
/// stores a `T`, such as the variables that a binder binds.
///
/// An `Option<ScopeIndex>` is the context of a [TermTraverse](crate::TermTraverse), where `None` is
/// outside of every scope. It is `Copy`, and a scope is never changed or removed, so the context of
/// a node remains valid while its siblings enter scopes of their own.
#[derive(Clone, Debug)]
pub struct Scopes<T> {
    scopes: Vec<(Option<ScopeIndex>, T)>,
}

impl<T> Scopes<T> {
    pub fn new() -> Self {
        Scopes { scopes: Vec::new() }
    }

    /// Adds a scope with `value` directly inside `parent`.
    pub fn push(&mut self, parent: Option<ScopeIndex>, value: T) -> ScopeIndex {
        self.scopes.push((parent, value));
        ScopeIndex::new(self.scopes.len() - 1)
    }

    /// The values of `scope` and of the scopes that enclose it, innermost first.
    pub fn chain(&self, scope: Option<ScopeIndex>) -> impl Iterator<Item = &T> {
        std::iter::successors(scope, |scope| self.scopes[*scope].0).map(|scope| &self.scopes[scope].1)
    }
}

impl<T> Default for Scopes<T> {
    fn default() -> Self {
        Self::new()
    }
}
