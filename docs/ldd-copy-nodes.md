# Copy nodes in LDDs

Status: the `.sym` reader and writer follow mCRL2's binary LDD format version `0x8307`, which stores
a copy bit for every node (mCRL2 commit 61e8858, "Keep copy nodes when writing and reading symbolic
LTSs"). Oxidd has no copy nodes, so `BinaryLddWriter` always writes the bit as 0 and
`BinaryLddReader` returns an error when it reads a copy node. The reader also accepts version
`0x8306` (no copy bit), which the mCRL2 version pinned by `mcrl2-sys` still writes. The Sylvan `.ldd`
reader (`io_sylvan.rs`) rejects copy nodes in the same way.

This plan describes how to support them.

## Semantics in Sylvan

A copy node has no value. It is always the first node of a `right` chain, and its `down` child is
the rest of the relation for that case (`lddmc_make_copynode(ifeq, ifneq)`). Its meaning depends on
the meta value of its level in the relation (`lddmc_relprod` in `sylvan_ldd.c`):

| Meta | Level | Copy node means |
|---|---|---|
| 1 | read (followed by a write) | match any value of the set |
| 2 | write (after a read) | write the value that the state has at this position, i.e. the value just read |
| 3 | only-read | match any value, and keep it |
| 4 | only-write | write the current value, i.e. identity |

So a copy read followed by a copy write is "any value, unchanged", and a copy read followed by a
normal write `c` is "any value becomes `c`". The `right` sibling of the copy node still holds the
explicit cases, and the result is the union of both. Copy nodes only make sense in relations. A copy
node in a set of states (the initial state, the reachable states) is an error.

`relation_meta` computes the same meta values for our groups, from the read and write parameter
indices, so the meta of every level of a group's relation is known when the group is read.

## Options

### A. Expand copy nodes when reading (recommended first step)

No oxidd change. In a `.sym` file every position has a finite domain: the values of parameter `i`
are the indices `0..parameter_values[i].len()`, and every state in the file only uses those. A copy
node can therefore be replaced by explicit nodes, exactly for every state over those values:

- **Copy read** (meta 1 or 3) at position `i`: one node per value `v` in the domain of `i`, each with
  the copy node's `down` child, united with the copy node's `right` sibling. The read value `v` must
  be passed down to the next level.
- **Copy write** (meta 2) at position `i`: a node with the value `v` that was read at the level above.
- **Copy only-write** (meta 4) at position `i`: there is no read level, so expand to one read/write
  pair per value, or reject it if mCRL2 never writes such relations (check with Sylvan's author).

Changes:

1. `RawLddTable` stores an optional value per node (`None` for a copy node) instead of failing in
   `BinaryLddReader::read_ldd` and in the Sylvan reader.
2. `RawLddTable::build` takes an optional meta (`&[u32]` per level) and the domain sizes. A copy node
   at a write level depends on the value read above it, so the memo cache for nodes below a copy read
   is keyed by `(index, level, read value)` instead of `(index, level)`. A copy node reached without
   meta (a state set) is an error.
3. `read_symbolic_lts` passes the meta and domains when it reads a group's relation. Both are known
   at that point: the stream stores the parameter values before the groups, and each group's read
   and write parameters before its relation. The initial state and the states come first and are
   built without meta, so a copy node in them is rejected.
4. Tests: hand-written streams with every copy case, compared against the explicit relation. Also
   compare `relational_product` on the expanded relation with Sylvan's result on the original file,
   if the `.sym` files of `lpsreach` contain copy nodes once `mcrl2-sys` is updated.

Cost: a copy read multiplies the relation by the domain size of that position, which removes the
compression that copy nodes give. The result is still canonical in oxidd and works with every
existing operation (relational product, saturation, BDD conversion, cube iteration).

Writing never produces copy nodes, so a read and write round trip turns copy nodes into explicit
nodes. mCRL2 reads such files without problems.

### B. Native copy nodes in oxidd

Add a copy flag to LDD nodes in the oxidd fork (`mlaveaux/oxidd`), with the same ordering as Sylvan
(copy node first in a `right` chain). Every LDD operation would need copy cases:

- the relational operations (`relational_product`, the predecessor operation, `saturate`), as in
  `lddmc_relprod`, `lddmc_relprev` and `lddmc_relprod_union`;
- the set operations (`union`, `minus`, `intersect`, `project`), and `make_node`;
- cube iteration (`iter`, `iter_par`), counting, `ldd_to_bdd`, and the `.sym` and Sylvan writers.

Copy nodes make relations non-canonical: "any value, unchanged" and the explicit identity over the
domain are the same relation with different diagrams, so equality of relations would no longer mean
equality of their LDDs. Tests that compare relations (`a.relation() == b.relation()`) would have to
compare their behaviour instead.

This is only worth it if copy nodes give a large reduction on real models. Our learned relations
never produce them, so the benefit would be limited to files from mCRL2/Sylvan and to relations we
would deliberately compress.

### C. Writing copy nodes

Independent of A and B: the writer could compress a group's identity writes into copy nodes, so files
for mCRL2 get smaller. This requires B (or a separate conversion when writing) and has no benefit for
merc itself. Low priority.

## Recommendation

Implement A when the first file with copy nodes shows up, most likely after updating `mcrl2-sys` to
an mCRL2 version that writes `0x8307`. The `lpsreach` comparison tests in
`tools/mcrl2/crates/merc_lps/src/explore_symbolic.rs` will then fail with the copy node error if
`lpsreach` emits them. Consider B only after measuring how much copy nodes reduce the relations of
the bundled examples in Sylvan.
