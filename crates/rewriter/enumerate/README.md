# Overview

Enumerates ground constructor instances of a (possibly infinite) data sort.

Neither `merc_sabre` nor `merc_explore` can close an open data expression: pick
concrete constructor instances for a set of free variables of a sort. This
crate owns that single mechanism, which is needed both to eliminate `exists`/
`forall` quantifiers during rewriting and to instantiate `sum d:D` variables
while generating LPS successors.

Enumeration always proceeds over a sort's *constructors*, normalising each
candidate with a `merc_sabre::Rewriter` rather than ever descending into
a native machine-word representation.

An `Enumerator` does not change while searching, so threads can share it. The
elements of the finite sorts that were computed and the names of fresh variables
are in an `EnumeratorContext`, of which every thread creates its own. Every
search that runs at the same time, such as the one of a nested quantifier, needs
its own `EnumeratorFrame`.
