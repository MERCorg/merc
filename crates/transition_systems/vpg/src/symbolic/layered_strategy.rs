use merc_symbolic::LddBackend;
use merc_symbolic::OxiddBackend;
use merc_utilities::MercError;

/// The layers of an attractor computation, forming one piece of a [`LayeredStrategy`].
///
/// The first layer (`as_slice()[0]`) is the seed set, and every subsequent layer `i ≥ 1` holds
/// vertices that can move into the union of the layers before it (`0..i`).
pub struct AttractorLayers<B: LddBackend = OxiddBackend> {
    layers: Vec<B::Ldd>,
}

impl<B: LddBackend> AttractorLayers<B> {
    /// Starts a new layer sequence with `seed` as its first layer (`L₀`).
    pub fn new(seed: B::Ldd) -> Self {
        Self { layers: vec![seed] }
    }

    /// Appends a non-seed layer (`L_i`, `i ≥ 1`) to this sequence.
    pub fn push_layer(&mut self, layer: B::Ldd) {
        self.layers.push(layer);
    }

    /// Removes the vertices of `excluded` from every source layer (`L_1, …`), keeping the seed
    /// layer (`L₀`) intact as a target.
    pub fn without_sources(mut self, manager: &B, excluded: &B::Ldd) -> Result<Self, MercError> {
        for layer in &mut self.layers[1..] {
            *layer = manager.difference(layer, excluded)?;
        }
        Ok(self)
    }

    /// Returns the layers `[L₀, L₁, …, L_k]` in order.
    pub fn as_slice(&self) -> &[B::Ldd] {
        &self.layers
    }

    /// Returns the number of layers in this sequence (including the seed layer).
    pub fn len(&self) -> usize {
        self.layers.len()
    }

    /// Returns whether this sequence contains no layers.
    pub fn is_empty(&self) -> bool {
        self.layers.is_empty()
    }
}

impl<B: LddBackend> Clone for AttractorLayers<B> {
    fn clone(&self) -> Self {
        Self {
            layers: self.layers.clone(),
        }
    }
}

/// A positional strategy of one player in a [`crate::SymbolicParityGame`], stored as sequences of
/// vertex sets instead of as an edge relation.
///
/// Every piece `[L₀, L₁, …, L_k]` allows a vertex of the player in `L_i`, `i ≥ 1`, to move along
/// any edge into `L₀ ∪ … ∪ L_{i-1}`; a vertex in several layers of a piece takes the edges of
/// each. Attractor layers from [`crate::SymbolicParityGame::attractor`] are added with
/// [`Self::push_attractor`], and direct source-to-target moves with [`Self::allow_moves`].
///
/// The edges a vertex may take are never materialized as a doubled relation:
/// [`crate::SymbolicParityGame::apply_strategy`] builds a balanced tree index over each piece and
/// evaluates restricted predecessor and successor queries on the fly.
pub struct LayeredStrategy<B: LddBackend = OxiddBackend> {
    pieces: Vec<AttractorLayers<B>>,
}

/// The pieces of a [`LayeredStrategy`] prepared for one player as balanced binary trees over their
/// layers, used internally by [`crate::SymbolicParityGame::apply_strategy`].
pub(crate) struct StrategyMoves<B: LddBackend = OxiddBackend> {
    pieces: Vec<LayerTree<B>>,
}

/// A balanced binary tree over the layers `L₀, …, L_k` of a piece. The node over the layers
/// `[lo, hi)` stores `targets = L_lo ∪ … ∪ L_{hi-1}` and `sources = targets ∩ owned`, where `L₀`
/// counts for `targets` only.
///
/// A move from layer `i` into layer `j < i` is separated at exactly one inner node: `i` lies in its
/// right child and `j` in its left child. The moves of the piece are therefore the union over the
/// inner nodes of the sources of the right child times the targets of the left child.
struct LayerTree<B: LddBackend> {
    nodes: Vec<LayerNode<B>>,
}

/// A node of a [`LayerTree`]; `children` are indices into its nodes.
struct LayerNode<B: LddBackend> {
    targets: B::Ldd,
    sources: B::Ldd,
    children: Option<(usize, usize)>,
}

impl<B: LddBackend> LayerTree<B> {
    /// Builds the tree over `layers`; the root is the last node.
    fn new(manager: &B, layers: &[B::Ldd], owned: &B::Ldd) -> Result<Self, MercError> {
        let mut tree = Self { nodes: Vec::new() };
        tree.build(manager, layers, 0, owned)?;
        Ok(tree)
    }

    /// Adds the nodes over `layers`, whose first layer has index `offset` in the piece, and returns
    /// the index of their root. The recursion depth is logarithmic in the number of layers.
    fn build(&mut self, manager: &B, layers: &[B::Ldd], offset: usize, owned: &B::Ldd) -> Result<usize, MercError> {
        let node = if layers.len() == 1 {
            let sources = if offset == 0 {
                manager.empty_set()
            } else {
                manager.intersection(&layers[0], owned)?
            };
            LayerNode {
                targets: layers[0].clone(),
                sources,
                children: None,
            }
        } else {
            let middle = layers.len() / 2;
            let left = self.build(manager, &layers[..middle], offset, owned)?;
            let right = self.build(manager, &layers[middle..], offset + middle, owned)?;
            LayerNode {
                targets: manager.union(&self.nodes[left].targets, &self.nodes[right].targets)?,
                sources: manager.union(&self.nodes[left].sources, &self.nodes[right].sources)?,
                children: Some((left, right)),
            }
        };
        self.nodes.push(node);
        Ok(self.nodes.len() - 1)
    }

    fn root(&self) -> &LayerNode<B> {
        self.nodes.last().expect("a tree has at least one layer")
    }

    /// Calls `f` for the inner nodes below `index` that relate a vertex of `u` to a vertex of `v`, see
    /// [`StrategyMoves::for_each`].
    fn visit(
        &self,
        manager: &B,
        index: usize,
        u: &B::Ldd,
        v: Option<&B::Ldd>,
        f: &mut impl FnMut(&B::Ldd, &B::Ldd) -> Result<(), MercError>,
    ) -> Result<(), MercError> {
        let Some((left, right)) = self.nodes[index].children else {
            return Ok(());
        };
        if manager.is_empty(&manager.intersection(u, &self.nodes[index].sources)?) {
            return Ok(());
        }
        if let Some(v) = v
            && manager.is_empty(&manager.intersection(v, &self.nodes[index].targets)?)
        {
            return Ok(());
        }

        let sources = manager.intersection(u, &self.nodes[right].sources)?;
        if !manager.is_empty(&sources) {
            let targets = match v {
                Some(v) => manager.intersection(v, &self.nodes[left].targets)?,
                None => self.nodes[left].targets.clone(),
            };
            if !manager.is_empty(&targets) {
                f(&sources, &targets)?;
            }
        }
        self.visit(manager, left, u, v, f)?;
        self.visit(manager, right, u, v, f)
    }
}

impl<B: LddBackend> LayeredStrategy<B> {
    /// Returns the strategy without pieces, which gives the player no moves.
    pub fn new() -> Self {
        Self { pieces: Vec::new() }
    }

    /// Returns `[Some(empty), Some(empty)]` when `compute_strategy` is set, and `[None, None]`
    /// otherwise.
    pub fn empty_pair(compute_strategy: bool) -> [Option<Self>; 2] {
        if compute_strategy {
            [Some(Self::new()), Some(Self::new())]
        } else {
            [None, None]
        }
    }

    /// Appends the pieces of `addition` to `target`, player by player; a no-op for players whose
    /// strategy is not tracked.
    pub fn append_pair(target: &mut [Option<Self>; 2], addition: [Option<Self>; 2]) {
        for (existing, addition) in target.iter_mut().zip(addition) {
            if let (Some(existing), Some(addition)) = (existing.as_mut(), addition) {
                existing.append(addition);
            }
        }
    }

    /// Adds an attractor's layers as a piece. A sequence with fewer than two layers has no
    /// sources, so it is dropped.
    pub fn push_attractor(&mut self, layers: AttractorLayers<B>) {
        if layers.len() >= 2 {
            self.pieces.push(layers);
        }
    }

    /// Allows every vertex of the player in `sources` to take any edge into `targets`.
    pub fn allow_moves(&mut self, sources: B::Ldd, targets: B::Ldd) {
        let mut piece = AttractorLayers::new(targets);
        piece.push_layer(sources);
        self.pieces.push(piece);
    }

    /// Adds all pieces of `other`.
    pub fn append(&mut self, other: LayeredStrategy<B>) {
        self.pieces.extend(other.pieces);
    }

    /// Returns the number of pieces stored in this strategy.
    pub fn num_pieces(&self) -> usize {
        self.pieces.len()
    }

    /// Returns the total number of layers across all pieces of this strategy.
    pub fn num_layers(&self) -> usize {
        self.pieces.iter().map(AttractorLayers::len).sum()
    }

    /// Returns the union of all source vertices of `owned` that have moves in this strategy.
    pub fn sources(&self, manager: &B, owned: &B::Ldd) -> Result<B::Ldd, MercError> {
        let mut covered = manager.empty_set();
        for piece in &self.pieces {
            for layer in &piece.as_slice()[1..] {
                let sources = manager.intersection(layer, owned)?;
                covered = manager.union(&covered, &sources)?;
            }
        }
        Ok(covered)
    }

    /// Returns whether the source layers of `owned` across all pieces are pairwise disjoint.
    pub fn has_disjoint_sources(&self, manager: &B, owned: &B::Ldd) -> Result<bool, MercError> {
        let mut covered = manager.empty_set();
        for piece in &self.pieces {
            for layer in &piece.as_slice()[1..] {
                let sources = manager.intersection(layer, owned)?;
                if !manager.is_empty(&manager.intersection(&covered, &sources)?) {
                    return Ok(false);
                }
                covered = manager.union(&covered, &sources)?;
            }
        }
        Ok(true)
    }

    /// Prepares the pieces for [`StrategyMoves::for_each`]; `owned` are the vertices of the player
    /// this strategy is for. Pieces with no vertex of the player in a layer after `L₀` are left out.
    pub(crate) fn prepare(&self, manager: &B, owned: &B::Ldd) -> Result<StrategyMoves<B>, MercError> {
        let mut pieces = Vec::new();
        for piece in &self.pieces {
            let tree = LayerTree::new(manager, piece.as_slice(), owned)?;
            if !manager.is_empty(&tree.root().sources) {
                pieces.push(tree);
            }
        }
        Ok(StrategyMoves { pieces })
    }
}

impl<B: LddBackend> StrategyMoves<B> {
    /// Calls `f(sources, targets)` for pairs of sets such that the vertices of `u` that are sources
    /// of a piece, related to the vertices of `v` they may move to in that piece, is the union of
    /// `sources × targets` over the calls. Without `v` every target counts.
    ///
    /// In a piece `[L₀, …, L_k]` a vertex of `L_i ∩ owned ∩ u`, `i ≥ 1`, may move into
    /// `L₀ ∪ … ∪ L_{i-1}`. A query whose `u` or `v` meets few layers makes calls only for the
    /// O(log k) tree nodes above those layers.
    pub(crate) fn for_each(
        &self,
        manager: &B,
        u: &B::Ldd,
        v: Option<&B::Ldd>,
        mut f: impl FnMut(&B::Ldd, &B::Ldd) -> Result<(), MercError>,
    ) -> Result<(), MercError> {
        for tree in &self.pieces {
            tree.visit(manager, tree.nodes.len() - 1, u, v, &mut f)?;
        }
        Ok(())
    }
}

impl<B: LddBackend> Default for LayeredStrategy<B> {
    fn default() -> Self {
        Self::new()
    }
}

impl<B: LddBackend> Clone for LayeredStrategy<B> {
    fn clone(&self) -> Self {
        Self {
            pieces: self.pieces.clone(),
        }
    }
}
