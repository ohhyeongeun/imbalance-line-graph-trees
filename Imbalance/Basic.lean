module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Data.Nat.Dist
public import Mathlib.Tactic

/-!
# Basic definitions and corner arithmetic

This module carries the same definitions as `Challenge.lean`, together with
the first layer of the proof development: corners of a tree (length-two
paths, i.e. edges of the line graph), the degree formula for the line
graph, and the simplification of a corner's imbalance to `|deg u - deg w|`.

Contents so far:
- `degree_lineGraph_edge`: the degree of an edge `uv` in `G.lineGraph` is
  `G.degree u + G.degree v - 2`;
- the ordered corner type `Corner G` (length-two paths `left - center -
  right`), its flip involution, and its imbalance
  `Nat.dist (G.degree left) (G.degree right)`;
- `Corner.imbalance_eq`: the imbalance of a corner equals the imbalance of
  the corresponding edge of `G.lineGraph`.

Still planned: reindexing `imbalanceMultiset G.lineGraph` over corners.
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

/-- Sanity check: a graph without edges is imbalance graphic. -/
theorem isImbalanceGraphic_bot : IsImbalanceGraphic (⊥ : SimpleGraph V) :=
  ⟨0, ⊥, inferInstance, by simp [imbalanceMultiset]⟩

variable {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]

open scoped Classical in
/-- The degree in the line graph of the vertex corresponding to an edge
`uv` of `G` is `G.degree u + G.degree v - 2`: the neighbours of `uv` in
`G.lineGraph` are the other edges incident with `u` together with the other
edges incident with `v`, and no edge other than `uv` itself is incident
with both. -/
theorem degree_lineGraph_edge {u v : V} (h : G.Adj u v) :
    G.lineGraph.degree ⟨s(u, v), G.mem_edgeSet.mpr h⟩ =
      G.degree u + G.degree v - 2 := by
  classical
  have hne : u ≠ v := h.ne
  -- The neighbours of `s(u, v)` in the line graph, seen as edges of `G`,
  -- are the edges incident with `u` or `v`, other than `s(u, v)` itself.
  have himg : (G.lineGraph.neighborFinset ⟨s(u, v), G.mem_edgeSet.mpr h⟩).image
        Subtype.val =
      (G.incidenceFinset u ∪ G.incidenceFinset v) \ {s(u, v)} := by
    ext f
    simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_sdiff,
      Finset.mem_union, Finset.mem_singleton, mem_incidenceFinset]
    constructor
    · rintro ⟨⟨f, hf⟩, hadj, rfl⟩
      rw [lineGraph_adj_iff_exists] at hadj
      obtain ⟨hne', x, hx1, hx2⟩ := hadj
      refine ⟨?_, fun hEq ↦ hne' (Subtype.ext hEq.symm)⟩
      -- `x ∈ s(u, v)`, so `x = u` or `x = v`, and `f` is incident with `x`.
      simp only [Sym2.mem_iff] at hx1
      rcases hx1 with rfl | rfl
      · exact Or.inl ⟨hf, hx2⟩
      · exact Or.inr ⟨hf, hx2⟩
    · rintro ⟨hinc, hne'⟩
      have hf : f ∈ G.edgeSet := by
        rcases hinc with ⟨hf, -⟩ | ⟨hf, -⟩ <;> exact hf
      refine ⟨⟨f, hf⟩, ?_, rfl⟩
      rw [lineGraph_adj_iff_exists]
      refine ⟨fun hEq ↦ hne' (Subtype.mk.inj hEq).symm, ?_⟩
      rcases hinc with ⟨-, hu⟩ | ⟨-, hv⟩
      · exact ⟨u, by simp, hu⟩
      · exact ⟨v, by simp, hv⟩
  -- The only edge incident with both `u` and `v` is `s(u, v)` itself.
  have hinter : G.incidenceFinset u ∩ G.incidenceFinset v = {s(u, v)} := by
    ext f
    simp only [Finset.mem_inter, Finset.mem_singleton, mem_incidenceFinset]
    constructor
    · rintro ⟨⟨hf, hu⟩, -, hv⟩
      -- An edge containing both `u` and `v` equals `s(u, v)`.
      induction f using Sym2.inductionOn with
      | _ a b =>
        simp only [Sym2.mem_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl hne
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hne
    · rintro rfl
      exact ⟨⟨G.mem_edgeSet.mpr h, by simp⟩, G.mem_edgeSet.mpr h, by simp⟩
  have hmem : s(u, v) ∈ G.incidenceFinset u ∪ G.incidenceFinset v := by
    simp [mem_incidenceFinset, h]
  have hpos_u : 0 < G.degree u := by
    rw [← card_incidenceFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨s(u, v), by simp [mem_incidenceFinset, h]⟩
  have hpos_v : 0 < G.degree v := by
    rw [← card_incidenceFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨s(u, v), by simp [mem_incidenceFinset, mk'_mem_incidenceSet_right_iff, h]⟩
  rw [← card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective _ Subtype.val_injective, himg,
    Finset.card_sdiff, Finset.singleton_inter_of_mem hmem,
    Finset.card_singleton]
  have hunion := Finset.card_union_add_card_inter (G.incidenceFinset u)
    (G.incidenceFinset v)
  rw [hinter, Finset.card_singleton, card_incidenceFinset_eq_degree,
    card_incidenceFinset_eq_degree] at hunion
  omega

/-- An ordered corner of `G`: a length-two path `left - center - right` with
`left ≠ right`. Ordered corners double-cover the edges of `G.lineGraph`:
the corner and its flip give the same line-graph edge. -/
structure Corner (G : SimpleGraph V) where
  /-- The middle vertex of the length-two path. -/
  center : V
  /-- One endpoint of the length-two path. -/
  left : V
  /-- The other endpoint of the length-two path. -/
  right : V
  /-- The edge `center - left` exists. -/
  adj_left : G.Adj center left
  /-- The edge `center - right` exists. -/
  adj_right : G.Adj center right
  /-- The two endpoints are distinct. -/
  left_ne_right : left ≠ right

namespace Corner

/-- The flip of a corner, exchanging its two endpoints. -/
def flip (c : Corner G) : Corner G where
  center := c.center
  left := c.right
  right := c.left
  adj_left := c.adj_right
  adj_right := c.adj_left
  left_ne_right := c.left_ne_right.symm

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
@[simp] theorem flip_flip (c : Corner G) : c.flip.flip = c := rfl

/-- The imbalance of a corner: `|deg left - deg right|`. -/
def imbalance (c : Corner G) : ℕ :=
  Nat.dist (G.degree c.left) (G.degree c.right)

omit [DecidableEq V] in
@[simp] theorem imbalance_flip (c : Corner G) : c.flip.imbalance = c.imbalance :=
  Nat.dist_comm _ _

omit [DecidableEq V] in
/-- The centre of a corner has degree at least two, since `left` and
`right` are two distinct neighbours. -/
theorem two_le_degree_center (c : Corner G) : 2 ≤ G.degree c.center := by
  classical
  rw [← card_neighborFinset_eq_degree]
  exact Finset.one_lt_card.mpr
    ⟨c.left, (G.mem_neighborFinset _ _).mpr c.adj_left,
     c.right, (G.mem_neighborFinset _ _).mpr c.adj_right, c.left_ne_right⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The two edges of a corner are distinct edges of `G`. -/
theorem edge_left_ne_edge_right (c : Corner G) :
    s(c.center, c.left) ≠ s(c.center, c.right) :=
  fun hEq ↦ c.left_ne_right (Sym2.congr_right.mp hEq)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The edge of `G.lineGraph` corresponding to a corner: its two edges
share the centre, so they are adjacent in the line graph. -/
theorem lineGraph_adj (c : Corner G) :
    G.lineGraph.Adj ⟨s(c.center, c.left), G.mem_edgeSet.mpr c.adj_left⟩
      ⟨s(c.center, c.right), G.mem_edgeSet.mpr c.adj_right⟩ := by
  rw [lineGraph_adj_iff_exists]
  exact ⟨fun hEq ↦ c.edge_left_ne_edge_right (Subtype.mk.inj hEq),
    c.center, by simp, by simp⟩

open scoped Classical in
/-- The imbalance of a corner equals the imbalance of the corresponding
edge of `G.lineGraph`: by `degree_lineGraph_edge` the two endpoint degrees
in the line graph are `deg center + deg left - 2` and
`deg center + deg right - 2`, whose distance is `|deg left - deg right|`
since `deg center ≥ 2`. -/
theorem imbalance_eq (c : Corner G) :
    Nat.dist
        (G.lineGraph.degree ⟨s(c.center, c.left), G.mem_edgeSet.mpr c.adj_left⟩)
        (G.lineGraph.degree ⟨s(c.center, c.right), G.mem_edgeSet.mpr c.adj_right⟩) =
      c.imbalance := by
  rw [degree_lineGraph_edge c.adj_left, degree_lineGraph_edge c.adj_right]
  have h2 := c.two_le_degree_center
  simp only [imbalance, Nat.dist]
  omega

end Corner

end ImbalanceConjecture
