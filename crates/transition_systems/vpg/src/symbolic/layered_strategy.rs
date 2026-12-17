use merc_symbolic::LddBackend;
use merc_symbolic::OxiddBackend;
use merc_utilities::MercError;

/// The layers of an attractor computation, forming one piece of a [`LayeredStrategy`].
///
/// A piece consists of the attractor's target `L₀` ([`Self::target`]) and its layers `L₁, …, L_k`
/// ([`Self::layers`]): every layer `L_i` holds vertices that can move into `L₀ ∪ … ∪ L_{i-1}`. The
/// target is kept apart because it only receives moves, it is never a source.
pub struct AttractorLayers<B: LddBackend = OxiddBackend> {
    target: B::Ldd,
    layers: Vec<B::Ldd>,
}

impl<B: LddBackend> AttractorLayers<B> {
    /// Starts a new piece with target `L₀ = target` and no layers.
    pub fn new(target: B::Ldd) -> Self {
        Self {
            target,
            layers: Vec::new(),
        }
    }

    /// Appends the next layer `L_i`, `i ≥ 1`.
    pub fn push_layer(&mut self, layer: B::Ldd) {
        self.layers.push(layer);
    }

    /// Removes the vertices of `excluded` from every layer `L₁, …, L_k`, keeping the target `L₀`
    /// intact.
    pub fn without_sources(mut self, manager: &B, excluded: &B::Ldd) -> Result<Self, MercError> {
        for layer in &mut self.layers {
            *layer = manager.difference(layer, excluded)?;
        }
        Ok(self)
    }

    /// Returns the target `L₀` of the piece.
    pub fn target(&self) -> &B::Ldd {
        &self.target
    }

    /// Returns the layers `[L₁, …, L_k]` in order, without the target.
    pub fn layers(&self) -> &[B::Ldd] {
        &self.layers
    }

    /// Returns the number of layers `k`, not counting the target.
    pub fn len(&self) -> usize {
        self.layers.len()
    }

    /// Returns whether the piece has no layers besides its target, and so allows no moves.
    pub fn is_empty(&self) -> bool {
        self.layers.is_empty()
    }
}

impl<B: LddBackend> Clone for AttractorLayers<B> {
    fn clone(&self) -> Self {
        Self {
            target: self.target.clone(),
            layers: self.layers.clone(),
        }
    }
}

/// A positional strategy of one player in a [`crate::SymbolicParityGame`], stored as sequences of
/// vertex sets instead of as an edge relation.
///
/// Every piece with target `L₀` and layers `L₁, …, L_k` (see [`AttractorLayers`]) allows a vertex
/// of the player in `L_i`, `i ≥ 1`, to move along any edge into `L₀ ∪ … ∪ L_{i-1}`; a vertex in
/// several layers of a piece takes the edges of each. Attractor layers from
/// [`crate::SymbolicParityGame::attractor`] are added with [`Self::push_attractor`], and direct
/// source-to-target moves with [`Self::allow_moves`].
///
/// Formally, for the player `α` with vertices `V_α`, the moves of the strategy are
///
/// ```text
/// σ = ⋃ over pieces (L₀; L₁, …, L_k) of ⋃_{1 ≤ i ≤ k} (L_i ∩ V_α) × (L₀ ∪ … ∪ L_{i-1}),
/// ```
///
/// and a vertex `s` of `α` may take an edge `s → t` exactly when `(s, t) ∈ σ`. In an attractor
/// piece every such move decreases the layer index, and so does every edge of an opponent vertex
/// in a layer `i ≥ 1` that stays in the attractor's subgame, so a play within the subgame that
/// follows `σ` reaches the target `L₀`.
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

/// The moves of one piece, with target `L₀` and layers `L₁, …, L_k`, `k ≥ 1`, split into `k`
/// rectangles `S × T` (a set of sources times a set of targets) that are indexed by a balanced
/// binary tree over the layers.
///
/// # The moves as rectangles
///
/// The moves of the piece are the pairs `(s, t)` with `s ∈ L_i ∩ owned`, `i ≥ 1`, and `t ∈ L_j`,
/// `j < i` (intersected with the edges when they are used). As a matrix with a row per source layer
/// and a column per target layer they form the triangle below the diagonal, which is split into
/// rectangles as follows.
///
/// - The column of the target is one rectangle, `sources(L₁ … L_k) × L₀`: every layer may move
///   into the target.
/// - The rest of the triangle has rows and columns `L₁ … L_k` only. The tree over these layers has
///   a node per range `[lo, hi)` of layers, whose `targets` are `(L_lo ∪ … ∪ L_{hi-1}) \ L₀` and
///   whose `sources` are `(L_lo ∪ … ∪ L_{hi-1}) ∩ owned`. A vertex of a layer that is also in the
///   target is left out of the `targets`, as every move into it is already in the target
///   rectangle below; this happens for the layers of [`crate::SymbolicParityGame::monotone_attractor`]. Every inner node splits its layers half way, at `mid`, and
///   covers one rectangle: the sources of its right half times the targets of its left half,
///
///   ```text
///   sources(L_mid … L_{hi-1}) × targets(L_lo … L_{mid-1}).
///   ```
///
///   A move from `L_i` into `L_j`, `1 ≤ j < i`, lies in exactly one rectangle: the one of the
///   deepest node whose layers contain both, where `i` lies in the right half and `j` in the left
///   half.
///
/// So the target rectangle and the `k - 1` inner nodes cover the triangle exactly, without overlap.
/// For the layers `L₁ … L₇`, with a letter per rectangle (one relational product each):
///
/// ```text
///                   target layer j
///                   0   1   2   3   4   5   6
///   source   1      R
///   layer i  2      R   B
///            3      R   B   D
///            4      R   A   A   A
///            5      R   A   A   A   E
///            6      R   A   A   A   F   F
///            7      R   A   A   A   F   F   G
///
///   R = target:          L₁…L₇ × L₀
///   A = root [1, 8):     L₄…L₇ × L₁…L₃      B = [1, 4): L₂ L₃ × L₁      F = [4, 8): L₆ L₇ × L₄ L₅
///   D = [2, 4): L₃ × L₂   E = [4, 6): L₅ × L₄   G = [6, 8): L₇ × L₆
/// ```
///
/// Keeping the target apart makes moves into it a single rectangle. Were it the first leaf of the
/// tree instead, its column would be split over the rectangles on the left spine of the tree, one
/// per level: about `log k` relational products for a query into the target.
///
/// # Queries
///
/// A query asks for the moves from the vertices of `u` into the vertices of `v`: a rectangle
/// `S × T` contributes `(S ∩ u) × (T ∩ v)`. Writing `pre`/`post` for the predecessors and
/// successors along the edges, the restricted predecessors are the union of `pre(S ∩ u, T ∩ v)`
/// over the rectangles, and the restricted successors the union of `post(S ∩ u) ∩ T` (see
/// [`crate::SymbolicParityGame::predecessors`]). A rectangle with `S ∩ u` or `T ∩ v` empty
/// contributes nothing, and when a node's `sources` miss `u` or its `targets` miss `v`, every
/// rectangle below it does too, so [`Self::visit`] skips the subtree.
///
/// For example, when [`crate::SymbolicParityGame::apply_strategy`] solves the game again, an
/// attractor starts from its target, so its first frontier `v` is the target `L₀` of a piece: only
/// `R` contributes, one relational product. A later frontier `v` often lies in a single layer, say
/// `L₅`. Then only the column of `L₅` matters: `R` does not contribute, the root's targets meet `v`
/// but its rectangle `A` does not (its targets are `L₁ … L₃`), the subtree `[1, 4)` is skipped, and
/// in the subtree `[4, 8)` only `F` contributes (`E` has targets `L₄` only, and `[6, 8)` is
/// skipped). That is one relational product instead of seven. In general, when `u` meets the
/// sources of the layers `I` and `v` the layers `J`, only the nodes whose layers contain one of `I`
/// and one of `J` are expanded, which are at most `min(|I|, |J|)` per level of the tree: `visit`
/// does O(min(|I|, |J|) · log k) intersection tests, and at most that many relational products (and
/// never more than `k`). All `k` rectangles can be needed already when `u` and `v` meet only some of
/// the layers, for example sources in `L₃, L₅, L₇` and targets in `L₀, L₁, L₂, L₄, L₆`.
struct LayerTree<B: LddBackend> {
    /// The target `L₀` of the piece.
    target: B::Ldd,
    /// The nodes over the layers `L₁, …, L_k`; the root is the last node.
    nodes: Vec<LayerNode<B>>,
}

/// A node of a [`LayerTree`] over the layers `[lo, hi)`; `children` are indices into its nodes.
struct LayerNode<B: LddBackend> {
    /// `(L_lo ∪ … ∪ L_{hi-1}) \ L₀`.
    targets: B::Ldd,
    /// `(L_lo ∪ … ∪ L_{hi-1}) ∩ owned`.
    sources: B::Ldd,
    children: Option<(usize, usize)>,
}

impl<B: LddBackend> LayerTree<B> {
    /// Builds the tree for the piece `layers`, which must have at least one layer besides its
    /// target.
    fn new(manager: &B, layers: &AttractorLayers<B>, owned: &B::Ldd) -> Result<Self, MercError> {
        debug_assert!(!layers.is_empty(), "a piece without layers has no moves");
        let mut tree = Self {
            target: layers.target().clone(),
            nodes: Vec::new(),
        };
        tree.build(manager, layers.layers(), layers.target(), owned)?;
        Ok(tree)
    }

    /// Adds the nodes over the non-empty `layers` of a piece with target `target` and returns the
    /// index of their root. The recursion depth is logarithmic in the number of layers.
    fn build(&mut self, manager: &B, layers: &[B::Ldd], target: &B::Ldd, owned: &B::Ldd) -> Result<usize, MercError> {
        let node = if layers.len() == 1 {
            LayerNode {
                targets: manager.difference(&layers[0], target)?,
                sources: manager.intersection(&layers[0], owned)?,
                children: None,
            }
        } else {
            let middle = layers.len() / 2;
            let left = self.build(manager, &layers[..middle], target, owned)?;
            let right = self.build(manager, &layers[middle..], target, owned)?;
            LayerNode {
                targets: manager.union(&self.nodes[left].targets, &self.nodes[right].targets)?,
                sources: manager.union(&self.nodes[left].sources, &self.nodes[right].sources)?,
                children: Some((left, right)),
            }
        };
        self.nodes.push(node);
        Ok(self.nodes.len() - 1)
    }

    fn root_index(&self) -> usize {
        self.nodes.len() - 1
    }

    fn root(&self) -> &LayerNode<B> {
        self.nodes.last().expect("a tree has at least one layer")
    }

    /// Calls `f` for the rectangles of this piece that relate a vertex of `u` to a vertex of `v`:
    /// first the target rectangle, then those of the tree, see [`StrategyMoves::for_each`].
    fn for_each(
        &self,
        manager: &B,
        u: &B::Ldd,
        v: Option<&B::Ldd>,
        f: &mut impl FnMut(&B::Ldd, &B::Ldd) -> Result<(), MercError>,
    ) -> Result<(), MercError> {
        let sources = manager.intersection(u, &self.root().sources)?;
        if manager.is_empty(&sources) {
            return Ok(());
        }
        let target = match v {
            Some(v) => manager.intersection(v, &self.target)?,
            None => self.target.clone(),
        };
        if !manager.is_empty(&target) {
            f(&sources, &target)?;
        }
        self.visit(manager, self.root_index(), u, v, f)
    }

    /// Calls `f` for the inner nodes below `index` that relate a vertex of `u` to a vertex of `v`.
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

    /// Adds an attractor's layers as a piece. A piece without layers besides its target has no
    /// sources, so it is dropped.
    pub fn push_attractor(&mut self, layers: AttractorLayers<B>) {
        if !layers.is_empty() {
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

    /// Returns the total number of layers across all pieces of this strategy, not counting their
    /// targets.
    pub fn num_layers(&self) -> usize {
        self.pieces.iter().map(AttractorLayers::len).sum()
    }

    /// Returns the union of all source vertices of `owned` that have moves in this strategy.
    pub fn sources(&self, manager: &B, owned: &B::Ldd) -> Result<B::Ldd, MercError> {
        let mut covered = manager.empty_set();
        for piece in &self.pieces {
            for layer in piece.layers() {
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
            for layer in piece.layers() {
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
    /// this strategy is for. Pieces with no vertex of the player in a layer `L₁, …, L_k` are left
    /// out.
    pub(crate) fn prepare(&self, manager: &B, owned: &B::Ldd) -> Result<StrategyMoves<B>, MercError> {
        let mut pieces = Vec::new();
        for piece in self.pieces.iter().filter(|piece| !piece.is_empty()) {
            let tree = LayerTree::new(manager, piece, owned)?;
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
    /// In a piece with target `L₀` and layers `L₁, …, L_k` a vertex of `L_i ∩ owned ∩ u`, `i ≥ 1`,
    /// may move into `L₀ ∪ … ∪ L_{i-1}`. A query whose `v` meets only the target makes one call per
    /// piece, and one whose `u` or `v` meets few layers makes calls only for the O(log k) tree
    /// nodes above those layers.
    pub(crate) fn for_each(
        &self,
        manager: &B,
        u: &B::Ldd,
        v: Option<&B::Ldd>,
        mut f: impl FnMut(&B::Ldd, &B::Ldd) -> Result<(), MercError>,
    ) -> Result<(), MercError> {
        for tree in &self.pieces {
            tree.for_each(manager, u, v, &mut f)?;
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

#[cfg(test)]
mod tests {
    use merc_symbolic::LddBackend;
    use merc_symbolic::backend_tests;

    use super::AttractorLayers;
    use super::LayeredStrategy;

    /// Returns the pairs `(s, t)` of the rectangles that [`super::StrategyMoves::for_each`] reports
    /// for `u` and `v`, one list per call, for vertices that are vectors of length one.
    fn rectangles<B: LddBackend>(
        manager: &B,
        strategy: &LayeredStrategy<B>,
        owned: &B::Ldd,
        u: &B::Ldd,
        v: Option<&B::Ldd>,
    ) -> Vec<Vec<(u32, u32)>> {
        let moves = strategy.prepare(manager, owned).unwrap();
        let mut calls = Vec::new();
        moves
            .for_each(manager, u, v, |sources, targets| {
                let mut pairs = Vec::new();
                for s in manager.vectors(sources) {
                    for t in manager.vectors(targets) {
                        pairs.push((s[0], t[0]));
                    }
                }
                calls.push(pairs);
                Ok(())
            })
            .unwrap();
        calls
    }

    /// The piece with target `{0}` and layers `{1}, …, {7}` from the drawing of [`super::LayerTree`]:
    /// its 7 rectangles cover the moves `i → j`, `j < i`, exactly once each; a query into the target
    /// is one rectangle, and so is a query into `L₅`.
    fn check_layer_tree_rectangles<B: LddBackend>(manager: &B) {
        let vertex = |i: u32| manager.singleton(&[i]).unwrap();
        let mut all = manager.empty_set();
        for i in 0..8 {
            all = manager.union(&all, &vertex(i)).unwrap();
        }

        let mut layers = AttractorLayers::new(vertex(0));
        for i in 1..8 {
            layers.push_layer(vertex(i));
        }
        let mut strategy = LayeredStrategy::new();
        strategy.push_attractor(layers);

        let calls = rectangles(manager, &strategy, &all, &all, None);
        assert_eq!(calls.len(), 7, "seven layers besides the target give seven rectangles");
        let mut pairs: Vec<(u32, u32)> = calls.into_iter().flatten().collect();
        pairs.sort();
        let expected: Vec<(u32, u32)> = (1..8).flat_map(|i| (0..i).map(move |j| (i, j))).collect();
        assert_eq!(pairs, expected, "the rectangles cover every move exactly once");

        let into_target = rectangles(manager, &strategy, &all, &all, Some(&vertex(0)));
        assert_eq!(
            into_target,
            vec![(1..8).map(|i| (i, 0)).collect::<Vec<_>>()],
            "moves into the target form a single rectangle"
        );

        let into_five = rectangles(manager, &strategy, &all, &all, Some(&vertex(5)));
        assert_eq!(
            into_five,
            vec![vec![(6, 5), (7, 5)]],
            "moves into L₅ only use the rectangle L₆ L₇ × L₄ L₅"
        );

        let union = |vertices: &[u32]| {
            let mut set = manager.empty_set();
            for &i in vertices {
                set = manager.union(&set, &vertex(i)).unwrap();
            }
            set
        };
        let some = rectangles(
            manager,
            &strategy,
            &all,
            &union(&[3, 5, 7]),
            Some(&union(&[0, 1, 2, 4, 6])),
        );
        assert_eq!(
            some.len(),
            7,
            "sources in L₃, L₅, L₇ and targets in L₀, L₁, L₂, L₄, L₆ need every rectangle"
        );
    }

    /// When a layer overlaps the target, as for the layers of a monotone attractor, a query into the
    /// target still takes the target rectangle only.
    fn check_layer_overlapping_target<B: LddBackend>(manager: &B) {
        let vertex = |i: u32| manager.singleton(&[i]).unwrap();
        let target = manager.union(&vertex(0), &vertex(1)).unwrap();
        let all = manager.union(&target, &vertex(2)).unwrap();

        let mut layers = AttractorLayers::new(target.clone());
        layers.push_layer(vertex(1));
        layers.push_layer(vertex(2));
        let mut strategy = LayeredStrategy::new();
        strategy.push_attractor(layers);

        assert_eq!(
            rectangles(manager, &strategy, &all, &all, Some(&vertex(1))),
            vec![vec![(1, 1), (2, 1)]],
            "moves into a vertex of the target are only in the target rectangle"
        );
        let mut pairs: Vec<(u32, u32)> = rectangles(manager, &strategy, &all, &all, None)
            .into_iter()
            .flatten()
            .collect();
        pairs.sort();
        assert_eq!(
            pairs,
            vec![(1, 0), (1, 1), (2, 0), (2, 1)],
            "every move is covered exactly once"
        );
    }

    /// A piece without layers besides its target allows no moves and is dropped.
    fn check_piece_without_layers_is_dropped<B: LddBackend>(manager: &B) {
        let target = manager.singleton(&[0]).unwrap();
        let mut strategy = LayeredStrategy::new();
        strategy.push_attractor(AttractorLayers::new(target.clone()));
        assert_eq!(strategy.num_pieces(), 0);
        assert!(rectangles(manager, &strategy, &target, &target, None).is_empty());
    }

    backend_tests!(
        test_layer_tree_rectangles => check_layer_tree_rectangles,
        test_piece_without_layers_is_dropped => check_piece_without_layers_is_dropped,
        test_layer_overlapping_target => check_layer_overlapping_target,
    );
}
