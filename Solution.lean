module

public import Imbalance

/-!
# Proved solution

The declarations compared against `Challenge.lean` live in the `Imbalance`
library: the definitions in `Imbalance.Basic` and the theorem
`ImbalanceConjecture.line_graph_of_tree` in `Imbalance.Realizer`.
Comparator checks that they have exactly the same names and types as their
counterparts in `Challenge.lean` and use only the permitted axioms.

The proof is complete and uses only the permitted axioms `propext`,
`Classical.choice`, and `Quot.sound`.
-/
