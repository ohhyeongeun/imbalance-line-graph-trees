module

public import Imbalance.Basic

/-!
# Stubs and the pairing

A stub is a nonbacktracking walk of length three, `v₀ - v₁ - v₂ - v₃` with
`v₀ ≠ v₂` and `v₁ ≠ v₃`. It encodes a half-edge of Raoui's auxiliary graph
`Q`: the stub sits at the ordered corner `(v₂; v₁, v₃)`, on the `v₁`-side,
and `v₀` is the extra neighbour indexing the half-edge. The number of stubs
at an ordered corner `c` is `G.degree c.left - 1`.

Two involutions/matchings act on stubs:

- `Stub.reverse` exchanges the two ends of a `Q`-edge: the reverse of
  `v₀ - v₁ - v₂ - v₃` is `v₃ - v₂ - v₁ - v₀`, the stub at the corner
  `(v₁; v₂, v₀)` on the `v₂`-side. This is Raoui's `σ`.
- The pairing matches stubs at a corner `c` with stubs at `c.flip`,
  maximally. It is obtained as a maximal matching in the `pairingGraph`,
  whose edges join stubs at opposite orientations of the same corner.
  Maximality implies that at each corner, at least one side is fully
  matched, so the number of unmatched stubs at the two orientations of `c`
  together is `|deg c.left - deg c.right|`, the imbalance of `c`. The
  counting itself is done where it is used; this module provides the
  matching and the stub counts.

The pairing is exposed only through its properties, so that the arbitrary
choices made in its construction do not leak into later arguments.
-/

@[expose] public section

open SimpleGraph

namespace ImbalanceConjecture

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V]
  [DecidableRel G.Adj]

/-- A stub of `G`: a nonbacktracking walk `v₀ - v₁ - v₂ - v₃` of length
three. -/
structure Stub (G : SimpleGraph V) where
  /-- The first vertex of the walk. -/
  v₀ : V
  /-- The second vertex of the walk. -/
  v₁ : V
  /-- The third vertex of the walk; the centre of the stub's corner. -/
  v₂ : V
  /-- The fourth vertex of the walk. -/
  v₃ : V
  /-- The edge `v₀ - v₁` exists. -/
  adj₀₁ : G.Adj v₀ v₁
  /-- The edge `v₁ - v₂` exists. -/
  adj₁₂ : G.Adj v₁ v₂
  /-- The edge `v₂ - v₃` exists. -/
  adj₂₃ : G.Adj v₂ v₃
  /-- The walk does not backtrack at `v₁`. -/
  ne₀₂ : v₀ ≠ v₂
  /-- The walk does not backtrack at `v₂`. -/
  ne₁₃ : v₁ ≠ v₃

namespace Stub

/-- The ordered corner at which a stub sits: centre `v₂`, left endpoint
`v₁` (the side of the stub), right endpoint `v₃`. -/
def corner (s : Stub G) : Corner G where
  center := s.v₂
  left := s.v₁
  right := s.v₃
  adj_left := s.adj₁₂.symm
  adj_right := s.adj₂₃
  left_ne_right := s.ne₁₃

/-- The reverse stub, exchanging the two ends of the corresponding
`Q`-edge. -/
def reverse (s : Stub G) : Stub G where
  v₀ := s.v₃
  v₁ := s.v₂
  v₂ := s.v₁
  v₃ := s.v₀
  adj₀₁ := s.adj₂₃.symm
  adj₁₂ := s.adj₁₂.symm
  adj₂₃ := s.adj₀₁.symm
  ne₀₂ := s.ne₁₃.symm
  ne₁₃ := s.ne₀₂.symm

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
@[simp] theorem reverse_reverse (s : Stub G) : s.reverse.reverse = s := rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Reversal has no fixed points: `s.reverse = s` would force `v₁ = v₂`,
contradicting adjacency. -/
theorem reverse_ne_self (s : Stub G) : s.reverse ≠ s := by
  intro h
  have h₁ : s.v₂ = s.v₁ := congrArg Stub.v₁ h
  exact s.adj₁₂.ne h₁.symm

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The corner of the reverse stub is the corner across the edge
`v₁ - v₂`: centre `v₁`, left endpoint `v₂`, right endpoint `v₀`. -/
theorem corner_reverse (s : Stub G) :
    s.reverse.corner.center = s.v₁ ∧ s.reverse.corner.left = s.v₂ ∧
      s.reverse.corner.right = s.v₀ :=
  ⟨rfl, rfl, rfl⟩

/-- Stubs form a finite type, embedding into `V × V × V × V`. -/
instance : Finite (Stub G) :=
  Finite.of_injective (fun s ↦ (s.v₀, s.v₁, s.v₂, s.v₃)) (by
    intro s t h
    simp only [Prod.mk.injEq] at h
    cases s; cases t
    simp_all)

noncomputable instance : DecidableEq (Corner G) := Classical.decEq _
noncomputable instance : DecidableEq (Stub G) := Classical.decEq _
noncomputable instance : Fintype (Stub G) := Fintype.ofFinite _

/-- The stubs at an ordered corner `c` are indexed by the neighbours of
`c.left` other than `c.center`, so there are `G.degree c.left - 1` of
them. -/
theorem card_stubs_at_corner (c : Corner G) :
    Fintype.card {s : Stub G // s.corner = c} = G.degree c.left - 1 := by
  classical
  -- Bijection with the neighbours of `c.left` other than `c.center`,
  -- sending a stub to its first vertex `v₀`.
  have e : {s : Stub G // s.corner = c} ≃
      {x : V // x ∈ G.neighborFinset c.left \ {c.center}} :=
  { toFun s := ⟨s.1.v₀, by
      have h := s.2
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rw [G.mem_neighborFinset]
        -- `corner s = c` gives `s.v₁ = c.left`, and `s.adj₀₁` is the edge.
        have h₁ : s.1.v₁ = c.left := congrArg Corner.left h
        rw [← h₁]
        exact s.1.adj₀₁.symm
      · have h₂ : s.1.v₂ = c.center := congrArg Corner.center h
        rw [← h₂]
        exact s.1.ne₀₂⟩
    invFun x := ⟨⟨x.1, c.left, c.center, c.right,
      ((G.mem_neighborFinset _ _).mp
        (Finset.mem_sdiff.mp x.2).1).symm,
      c.adj_left.symm, c.adj_right,
      (fun hEq ↦ (Finset.mem_sdiff.mp x.2).2 (Finset.mem_singleton.mpr hEq)), c.left_ne_right⟩, rfl⟩
    left_inv s := by
      obtain ⟨⟨v₀, v₁, v₂, v₃, -, -, -, -, -⟩, h⟩ := s
      simp only [corner] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
    right_inv x := rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_sdiff,
    Finset.singleton_inter_of_mem, Finset.card_singleton,
    card_neighborFinset_eq_degree]
  rw [G.mem_neighborFinset]
  exact c.adj_left.symm

end Stub

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A corner differs from its flip, since its endpoints are distinct. -/
theorem Corner.flip_ne_self (c : Corner G) : c.flip ≠ c := by
  intro h
  exact c.left_ne_right (congrArg Corner.left h).symm

/-- The pairing graph on stubs: two stubs are adjacent when they sit at
opposite orientations of the same corner. Each component is a complete
bipartite graph between the stubs at `c` and the stubs at `c.flip`. -/
def pairingGraph (G : SimpleGraph V) : SimpleGraph (Stub G) where
  Adj s t := t.corner = s.corner.flip
  symm.symm s t h := by rw [h, Corner.flip_flip]
  loopless.irrefl s h := Corner.flip_ne_self s.corner h.symm

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem pairingGraph_adj_iff {s t : Stub G} :
    (pairingGraph G).Adj s t ↔ t.corner = s.corner.flip :=
  Iff.rfl

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- There is a maximal pairing of stubs: a matching in the pairing graph
such that every pairing-graph edge has at least one matched endpoint.
Consequently, at each corner at least one of the two sides is fully
matched. -/
theorem exists_maximal_pairing :
    ∃ M : SimpleGraph (Stub G), M ≤ pairingGraph G ∧
      (∀ s t₁ t₂, M.Adj s t₁ → M.Adj s t₂ → t₁ = t₂) ∧
      ∀ s t, (pairingGraph G).Adj s t →
        (∃ t', M.Adj s t') ∨ (∃ s', M.Adj t s') := by
  classical
  -- Take a maximal matching, as a graph below the pairing graph in which
  -- every vertex has at most one neighbour.
  set p : SimpleGraph (Stub G) → Prop := fun M ↦
    M ≤ pairingGraph G ∧ ∀ s t₁ t₂, M.Adj s t₁ → M.Adj s t₂ → t₁ = t₂ with hp
  have hbot : p ⊥ := ⟨bot_le, fun s t₁ t₂ h ↦ absurd h (by simp)⟩
  obtain ⟨M, -, hMmax⟩ := Finite.exists_le_maximal hbot
  obtain ⟨hMle, hMmatch⟩ := hMmax.prop
  refine ⟨M, hMle, hMmatch, ?_⟩
  intro s t hst
  by_contra hcon
  push Not at hcon
  obtain ⟨hs, ht⟩ := hcon
  -- Both endpoints are unmatched, so the edge `s - t` can be added,
  -- contradicting maximality.
  have hne : s ≠ t := (pairingGraph G).ne_of_adj hst
  -- The graph obtained by adding the single edge `s - t` to `M`.
  set M' : SimpleGraph (Stub G) :=
  { Adj := fun a b ↦ M.Adj a b ∨ (a = s ∧ b = t) ∨ (a = t ∧ b = s)
    symm := ⟨fun a b h ↦ by
      rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
    loopless := ⟨fun a h ↦ by
      rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact M.loopless.irrefl a h
      · exact hne (h1.symm.trans h2)
      · exact hne (h2.symm.trans h1)⟩ }
  have hM'p : p M' := by
    constructor
    · intro a b hab
      rcases hab with hab | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hMle hab
      · rw [h1, h2]; exact hst
      · rw [h1, h2]; exact hst.symm
    · intro a b₁ b₂ hb₁ hb₂
      rcases hb₁ with hb₁ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hb₂ with hb₂ | ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hMmatch a b₁ b₂ hb₁ hb₂
      all_goals simp_all
  have hlt : M < M' := by
    refine lt_of_le_of_ne (fun a b hab ↦ Or.inl hab) (fun hEq ↦ ?_)
    have hadj : M'.Adj s t := Or.inr (Or.inl ⟨rfl, rfl⟩)
    rw [← hEq] at hadj
    exact hs t hadj
  exact hMmax.not_prop_of_gt hlt hM'p

end ImbalanceConjecture