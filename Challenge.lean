module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Data.Nat.Dist

/-!
# Imbalance graphic line graphs of trees

The imbalance of an edge `uv` of a graph `G` is `|deg u - deg v|`. The
imbalance sequence `M_G` is the multiset of the imbalances of all edges of
`G`, counted with multiplicity. A multiset of natural numbers is graphic if
it is the multiset of vertex degrees of some finite simple graph; in
particular, zero entries are retained as isolated vertices of the realizer.
A graph is imbalance graphic if its imbalance sequence is graphic.

Kozerenko and Serdiuk conjectured that the line graph of every tree is
imbalance graphic [KS23, Conjecture 5.2]. Raoui's *Regular Blocks and
Imbalance Graphicness*, Corollary 5, proves this statement. This project
formalizes that proof, specialized to line graphs of trees.

*References:*
- [KS23] Kozerenko, S. and Serdiuk, A., *New results on imbalance graphic
  graphs*. Opuscula Math. 43 (2023), 81-100.
- Raoui, A. A., *Regular Blocks and Imbalance Graphicness*, Corollary 5.
  https://www.researchgate.net/publication/412313632_Regular_Blocks_and_Imbalance_Graphicness
-/

@[expose] public section

open SimpleGraph

namespace ImbalanceConjecture

variable {V : Type*} [Fintype V]

/-- The imbalance sequence of `G`: the multiset of `|deg u - deg v|` over all
edges `uv`, with multiplicity. -/
def imbalanceMultiset (G : SimpleGraph V) [DecidableRel G.Adj] : Multiset ℕ :=
  G.edgeFinset.val.map
    (Sym2.lift ⟨fun u v ↦ Nat.dist (G.degree u) (G.degree v), fun _ _ ↦ Nat.dist_comm _ _⟩)

/-- A multiset of natural numbers is graphic if it is the multiset of vertex
degrees of some finite simple graph. Zero entries correspond to isolated
vertices and are not dropped. -/
def IsGraphic (M : Multiset ℕ) : Prop :=
  ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
    Finset.univ.val.map (fun v ↦ H.degree v) = M

/-- `G` is imbalance graphic if its imbalance sequence is graphic. -/
def IsImbalanceGraphic (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsGraphic (imbalanceMultiset G)

open scoped Classical in
/-- The line graph of every finite tree is imbalance graphic
[KS23, Conjecture 5.2], proved by Raoui, Corollary 5. -/
theorem line_graph_of_tree (G : SimpleGraph V) (hG : G.IsTree) :
    IsImbalanceGraphic G.lineGraph := by
  sorry

end ImbalanceConjecture
