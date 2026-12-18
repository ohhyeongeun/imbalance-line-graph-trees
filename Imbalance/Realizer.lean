module

public import Imbalance.Alternating

/-!
# The realizer and assembly

The vertices of the realizer `H` are the edges of `G.lineGraph`, i.e. the
unordered corners of `G`: a corner `c = (v; l, r)` maps to the line-graph
edge `Corner.lineEdge c` joining the edges `vl` and `vr`, and `c` and
`c.flip` give the same edge. Two corners give the same line-graph edge
only if they are equal or flips of each other
(`Corner.eq_or_eq_flip_of_lineEdge_eq`), and every line-graph edge arises
this way (`exists_corner_lineEdge`).

Fix a maximal pairing `P`. The realizer joins `e` to `f` when some
unmatched stub at `e` has its alternating-path endpoint at `f`. The
endpoint pairing is an involution, so `H` is symmetric; the endpoint has
a different centre, so `H` has no loops. Parallel edges are excluded by
uniqueness of paths in the tree: the projected centre walks of two
alternating paths between the same pair of unordered corners are both
the unique tree path between the centres, and a stub is recovered from
its corner, the first two centres, and (for paths of length one) the
endpoint corner. Hence neighbours of `e` in `H` correspond bijectively
to unmatched stubs at `e`, whose number is the imbalance of `e` by
maximality of the pairing. Relabelling by `Fin n` gives `IsGraphic`.
-/

@[expose] public section

open SimpleGraph

namespace ImbalanceConjecture

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V]
  [DecidableRel G.Adj]

/-- The edge of `G.lineGraph` corresponding to a corner: it joins the two
edges of the corner, which share the centre. -/
def Corner.lineEdge (c : Corner G) : G.lineGraph.edgeSet :=
  ⟨s(⟨s(c.center, c.left), G.mem_edgeSet.mpr c.adj_left⟩,
      ⟨s(c.center, c.right), G.mem_edgeSet.mpr c.adj_right⟩),
    G.lineGraph.mem_edgeSet.mpr c.lineGraph_adj⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
@[simp] theorem Corner.lineEdge_flip (c : Corner G) :
    c.flip.lineEdge = c.lineEdge := by
  apply Subtype.ext
  simp [Corner.lineEdge, Corner.flip]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Two corners with the same two edges, in order, are equal. -/
theorem Corner.eq_of_edges_eq {c d : Corner G}
    (hleft : s(d.center, d.left) = s(c.center, c.left))
    (hright : s(d.center, d.right) = s(c.center, c.right)) :
    d = c := by
  rw [Sym2.eq_iff] at hleft hright
  rcases hleft with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hright with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · cases d; cases c; simp_all
  · exact absurd (h1.symm.trans h3) c.adj_right.ne
  · exact absurd (h1.symm.trans h3) c.adj_left.ne.symm
  · exact absurd (h2.trans h4.symm) d.left_ne_right

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Corners giving the same line-graph edge are equal or flips. -/
theorem Corner.eq_or_eq_flip_of_lineEdge_eq {c d : Corner G}
    (h : d.lineEdge = c.lineEdge) : d = c ∨ d = c.flip := by
  have h2 := congrArg Subtype.val h
  simp only [Corner.lineEdge] at h2
  rw [Sym2.eq_iff] at h2
  rcases h2 with ⟨hleft, hright⟩ | ⟨hleft, hright⟩
  · exact Or.inl (Corner.eq_of_edges_eq
      (congrArg Subtype.val hleft) (congrArg Subtype.val hright))
  · exact Or.inr (Corner.eq_of_edges_eq (c := c.flip)
      (congrArg Subtype.val hleft) (congrArg Subtype.val hright))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Every edge of the line graph comes from a corner: its two edges share
a vertex, which is the centre, and the other endpoints are distinct since
the edges are. -/
theorem exists_corner_lineEdge (e : G.lineGraph.edgeSet) :
    ∃ c : Corner G, c.lineEdge = e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hadj : G.lineGraph.Adj a b := G.lineGraph.mem_edgeSet.mp he
    rw [lineGraph_adj_iff_exists] at hadj
    obtain ⟨hne, u, hu1, hu2⟩ := hadj
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    induction a using Sym2.inductionOn with
    | _ x y =>
      induction b using Sym2.inductionOn with
      | _ z w =>
        rw [G.mem_edgeSet] at ha hb
        simp only [Sym2.mem_iff] at hu1 hu2
        -- In each case the corner is centred at `u` with the two other
        -- endpoints; they differ, else the two edges would be equal.
        rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
        · refine ⟨⟨u, y, w, ha, hb, fun h ↦ hne ?_⟩, ?_⟩
          · apply Subtype.ext; show s(u, y) = s(u, w); rw [h]
          · rfl
        · refine ⟨⟨u, y, z, ha, hb.symm, fun h ↦ hne ?_⟩, ?_⟩
          · apply Subtype.ext; show s(u, y) = s(z, u); rw [h]; exact Sym2.eq_swap
          · apply Subtype.ext
            apply Sym2.congr_right.mpr
            apply Subtype.ext
            exact Sym2.eq_swap
        · refine ⟨⟨u, x, w, ha.symm, hb, fun h ↦ hne ?_⟩, ?_⟩
          · apply Subtype.ext; show s(x, u) = s(u, w); rw [h]; exact Sym2.eq_swap
          · apply Subtype.ext
            apply Sym2.congr_left.mpr
            apply Subtype.ext
            exact Sym2.eq_swap
        · refine ⟨⟨u, x, z, ha.symm, hb.symm, fun h ↦ hne ?_⟩, ?_⟩
          · apply Subtype.ext; show s(x, u) = s(z, u); rw [h]
          · apply Subtype.ext
            apply Sym2.eq_iff.mpr
            exact Or.inl ⟨Subtype.ext Sym2.eq_swap, Subtype.ext Sym2.eq_swap⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Parallel-edge exclusion: two unmatched stubs at the same unordered
corner whose endpoints lie at the same unordered corner are equal. The
projected centre walks are both the unique path in the tree between the
two centres, so the walks, hence the first centres, agree; a stub is
then recovered from its corner and the next centre, with the endpoint
corner recovering `v₀` when the alternating path has length one. -/
theorem stub_eq_of_lineEdge_eq (hT : G.IsTree) (P : Pairing G)
    {s t : Stub G} (hs : P.IsUnmatched s) (ht : P.IsUnmatched t)
    (hcorner : s.corner.lineEdge = t.corner.lineEdge)
    (hendpoint : (P.endpoint hT s).corner.lineEdge =
      (P.endpoint hT t).corner.lineEdge) :
    s = t := by
  classical
  -- The centres at both ends agree, since flips preserve centres.
  have hcenter : s.v₂ = t.v₂ := by
    rcases Corner.eq_or_eq_flip_of_lineEdge_eq hcorner with h | h
    · exact congrArg Corner.center h
    · have := congrArg Corner.center h
      simpa [Stub.corner, Corner.flip] using this
  have hendcenter : (P.endpoint hT s).v₂ = (P.endpoint hT t).v₂ := by
    rcases Corner.eq_or_eq_flip_of_lineEdge_eq hendpoint with h | h
    · exact congrArg Corner.center h
    · have := congrArg Corner.center h
      simpa [Stub.corner, Corner.flip] using this
  obtain ⟨m, hm, heq_s, hunmatched_s, hmin_s⟩ := P.endpoint_spec hT s
  obtain ⟨n, hn, heq_t, hunmatched_t, hmin_t⟩ := P.endpoint_spec hT t
  obtain ⟨p, hlen_p, hget_p, hpath_p⟩ := P.walk_centers_isPath hT
    (P.reverse_matched_of_lt_endpoint hT hm hunmatched_s hmin_s)
  obtain ⟨q, hlen_q, hget_q, hpath_q⟩ := P.walk_centers_isPath hT
    (P.reverse_matched_of_lt_endpoint hT hn hunmatched_t hmin_t)
  -- Transport `q` to the endpoints of `p`; path uniqueness in the tree
  -- identifies the two walks.
  have hq : ∃ q' : G.Walk s.v₂ ((P.step^[m] s).v₂), q'.length = n ∧
      (∀ i ≤ n, q'.getVert i = (P.step^[i] t).v₂) ∧ q'.IsPath := by
    have hend : (P.step^[m] s).v₂ = (P.step^[n] t).v₂ := by
      rw [← heq_s, ← heq_t]; exact hendcenter
    rw [hcenter, hend]
    exact ⟨q, hlen_q, hget_q, hpath_q⟩
  obtain ⟨q', hlen_q', hget_q', hpath_q'⟩ := hq
  have hpq : p = q' := by
    have h := hT.isAcyclic.subsingleton_path s.v₂ ((P.step^[m] s).v₂)
    exact congrArg Subtype.val (h.elim ⟨p, hpath_p⟩ ⟨q', hpath_q'⟩)
  have hmn : m = n := by rw [← hlen_p, ← hlen_q', hpq]
  have hcenters : ∀ i ≤ m, (P.step^[i] s).v₂ = (P.step^[i] t).v₂ := by
    intro i hi
    rw [← hget_p i hi, ← hget_q' i (hmn ▸ hi), hpq]
  -- Recover the four vertices of the stub.
  have hv₂ : s.v₂ = t.v₂ := hcenter
  have hv₁ : s.v₁ = t.v₁ := by
    have h1 := hcenters 1 hm
    rw [Function.iterate_one, P.center_step s,
      P.center_step t] at h1
    exact h1
  have hv₃ : s.v₃ = t.v₃ := by
    rcases Corner.eq_or_eq_flip_of_lineEdge_eq hcorner with h | h
    · exact congrArg Corner.right h
    · have hright := congrArg Corner.right h
      simp only [Stub.corner, Corner.flip] at hright
      exact absurd (hright.trans hv₁.symm).symm s.ne₁₃
  have hv₀ : s.v₀ = t.v₀ := by
    by_cases hm1 : m = 1
    · -- Length one: the endpoint corner determines `v₀`.
      have hstep_s : P.endpoint hT s = P.step s := by
        rw [heq_s, hm1, Function.iterate_one]
      have hstep_t : P.endpoint hT t = P.step t := by
        rw [heq_t, ← hmn, hm1, Function.iterate_one]
      have hends_s := P.step_endpoints s
      have hends_t := P.step_endpoints t
      rw [← hstep_s] at hends_s
      rw [← hstep_t] at hends_t
      rcases Corner.eq_or_eq_flip_of_lineEdge_eq hendpoint with h | h
      · have hleft := congrArg Corner.left h
        have hright := congrArg Corner.right h
        simp only [Stub.corner] at hleft hright
        rcases hends_s with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases hends_t with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rw [← h1, hleft, h3]
        · exact absurd (h1.symm.trans (hleft.trans h3)).symm
            (by rw [← hv₂]; exact s.ne₀₂.symm)
        · exact absurd (h2.symm.trans (hright.trans h4)).symm
            (by rw [← hv₂]; exact s.ne₀₂.symm)
        · rw [← h2, hright, h4]
      · have hleft := congrArg Corner.left h
        have hright := congrArg Corner.right h
        simp only [Stub.corner, Corner.flip] at hleft hright
        rcases hends_s with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases hends_t with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact absurd (h2.symm.trans (hright.trans h3)).symm
            (by rw [hv₂]; exact t.ne₀₂)
        · rw [← h1, hleft, h4]
        · rw [← h2, hright, h3]
        · exact absurd (h1.symm.trans (hleft.trans h4)).symm
            (by rw [hv₂]; exact t.ne₀₂)
    · -- Length at least two: `v₀` is the centre two steps on.
      have hm2 : 2 ≤ m := by omega
      have hrev_s : ∃ u, P.M.Adj s.reverse u :=
        P.reverse_matched_of_lt_endpoint hT hm hunmatched_s hmin_s 0 (by omega)
      have hrev_t : ∃ u, P.M.Adj t.reverse u :=
        P.reverse_matched_of_lt_endpoint hT hn hunmatched_t hmin_t 0 (by
          rw [← hmn]; omega)
      have h2 := hcenters 2 hm2
      have hstep2_s : (P.step^[2] s).v₂ = s.v₀ := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply',
          Function.iterate_one, P.center_step, P.left_step_of_matched hrev_s]
      have hstep2_t : (P.step^[2] t).v₂ = t.v₀ := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply',
          Function.iterate_one, P.center_step, P.left_step_of_matched hrev_t]
      rw [hstep2_s, hstep2_t] at h2
      exact h2
  cases s; cases t; simp_all


/-- The number of unmatched stubs at an unordered corner is its
imbalance. The partner map bijects matched stubs at `c` with matched
stubs at `c.flip`, and maximality of the pairing leaves unmatched stubs
on at most one side; the two sides have `deg c.left - 1` and
`deg c.right - 1` stubs. -/
theorem card_unmatched_at_corner (P : Pairing G) (c : Corner G) :
    Nat.card {s : Stub G // P.IsUnmatched s ∧
        (s.corner = c ∨ s.corner = c.flip)} =
      Nat.dist (G.degree c.left) (G.degree c.right) := by
  classical
  rw [Nat.card_eq_fintype_card]
  -- Stubs at the two orientations, split into unmatched and matched.
  set A : Finset (Stub G) := Finset.univ.filter (fun s ↦ s.corner = c) with hA
  set B : Finset (Stub G) :=
    Finset.univ.filter (fun s ↦ s.corner = c.flip) with hB
  set Au := A.filter P.IsUnmatched with hAu
  set Bu := B.filter P.IsUnmatched with hBu
  set Am := A.filter (fun s ↦ ¬P.IsUnmatched s) with hAm
  set Bm := B.filter (fun s ↦ ¬P.IsUnmatched s) with hBm
  have hAcard : A.card = G.degree c.left - 1 := by
    rw [hA, ← Fintype.card_subtype]
    exact Stub.card_stubs_at_corner c
  have hBcard : B.card = G.degree c.right - 1 := by
    rw [hB, ← Fintype.card_subtype]
    exact Stub.card_stubs_at_corner c.flip
  -- The partner map bijects matched stubs at `c` with those at `c.flip`.
  have hpartner_mem : ∀ s ∈ Am, P.partner s ∈ Bm := by
    intro s hs
    simp only [hAm, Finset.mem_filter, hA] at hs
    obtain ⟨⟨-, hcorner⟩, hmatched⟩ := hs
    have hex : ∃ t, P.M.Adj s t := by
      by_contra h
      exact hmatched (fun t hadj ↦ h ⟨t, hadj⟩)
    simp only [hBm, Finset.mem_filter, hB, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rw [P.corner_partner_of_matched hex, hcorner]
    · intro hunmatched
      exact hunmatched s (P.adj_partner hex).symm
  have hpartner_mem' : ∀ s ∈ Bm, P.partner s ∈ Am := by
    intro s hs
    simp only [hBm, Finset.mem_filter, hB] at hs
    obtain ⟨⟨-, hcorner⟩, hmatched⟩ := hs
    have hex : ∃ t, P.M.Adj s t := by
      by_contra h
      exact hmatched (fun t hadj ↦ h ⟨t, hadj⟩)
    simp only [hAm, Finset.mem_filter, hA, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rw [P.corner_partner_of_matched hex, hcorner, Corner.flip_flip]
    · intro hunmatched
      exact hunmatched s (P.adj_partner hex).symm
  have hmatched_card : Am.card = Bm.card :=
    Finset.card_bij' (fun s _ ↦ P.partner s) (fun s _ ↦ P.partner s)
      hpartner_mem hpartner_mem'
      (fun s _ ↦ P.partner_involutive s) (fun s _ ↦ P.partner_involutive s)
  -- Maximality: unmatched stubs occur on at most one side.
  have hside : Au.card = 0 ∨ Bu.card = 0 := by
    by_contra h
    push Not at h
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h.1)
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h.2)
    simp only [hAu, Finset.mem_filter, hA] at hs
    simp only [hBu, Finset.mem_filter, hB] at ht
    obtain ⟨⟨-, hscorner⟩, hsunmatched⟩ := hs
    obtain ⟨⟨-, htcorner⟩, htunmatched⟩ := ht
    have hadj : (pairingGraph G).Adj s t := by
      rw [pairingGraph_adj_iff, htcorner, hscorner]
    rcases P.maximal s t hadj with ⟨t', ht'⟩ | ⟨s', hs'⟩
    · exact hsunmatched t' ht'
    · exact htunmatched s' hs'
  -- Assemble the count.
  have htotal : Fintype.card {s : Stub G // P.IsUnmatched s ∧
        (s.corner = c ∨ s.corner = c.flip)} = Au.card + Bu.card := by
    rw [Fintype.card_subtype]
    have hunion : Finset.univ.filter (fun s ↦ P.IsUnmatched s ∧
          (s.corner = c ∨ s.corner = c.flip)) = Au ∪ Bu := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        hAu, hBu, hA, hB]
      tauto
    rw [hunion, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro s hs ht
    simp only [hAu, Finset.mem_filter, hA, Finset.mem_univ, true_and] at hs
    simp only [hBu, Finset.mem_filter, hB, Finset.mem_univ, true_and] at ht
    exact Corner.flip_ne_self c (hs.1.symm.trans ht.1).symm
  have hsplitA : Au.card + Am.card = A.card :=
    Finset.card_filter_add_card_filter_not (s := A) P.IsUnmatched
  have hsplitB : Bu.card + Bm.card = B.card :=
    Finset.card_filter_add_card_filter_not (s := B) P.IsUnmatched
  have hpos_left : 0 < G.degree c.left := c.adj_left.degree_pos_right
  have hpos_right : 0 < G.degree c.right := c.adj_right.degree_pos_right
  rw [htotal]
  rcases le_total (G.degree c.left) (G.degree c.right) with h | h
  · rw [Nat.dist_eq_sub_of_le h]; omega
  · rw [Nat.dist_eq_sub_of_le_right h]; omega

/-- The realizer graph: vertices are the edges of `G.lineGraph`
(unordered corners), and `e` is joined to `f` when an unmatched stub at
`e` has its alternating-path endpoint at `f`. -/
noncomputable def realizer (hT : G.IsTree) (P : Pairing G) :
    SimpleGraph G.lineGraph.edgeSet where
  Adj e f := ∃ s, P.IsUnmatched s ∧ s.corner.lineEdge = e ∧
    (P.endpoint hT s).corner.lineEdge = f
  symm.symm e f h := by
    obtain ⟨s, hs, he, hf⟩ := h
    refine ⟨P.endpoint hT s, P.endpoint_unmatched hT s, hf, ?_⟩
    rw [P.endpoint_endpoint hT hs]
    exact he
  loopless.irrefl e h := by
    obtain ⟨s, -, he, hf⟩ := h
    have hEq : (P.endpoint hT s).corner.lineEdge = s.corner.lineEdge :=
      hf.trans he.symm
    apply P.endpoint_center_ne hT s
    rcases Corner.eq_or_eq_flip_of_lineEdge_eq hEq with h' | h'
    · exact congrArg Corner.center h'
    · have := congrArg Corner.center h'
      simpa [Stub.corner, Corner.flip] using this

open scoped Classical in
/-- The degree of a vertex of the realizer is the imbalance of the
corresponding line-graph edge: neighbours correspond bijectively to
unmatched stubs at the corner (parallel-edge exclusion gives
injectivity), and those are counted by `card_unmatched_at_corner`. -/
theorem realizer_degree (hT : G.IsTree) (P : Pairing G)
    [DecidableRel (realizer hT P).Adj] (e : G.lineGraph.edgeSet) :
    (realizer hT P).degree e =
      Sym2.lift ⟨fun u v ↦ Nat.dist (G.lineGraph.degree u)
        (G.lineGraph.degree v), fun _ _ ↦ Nat.dist_comm _ _⟩ e.1 := by
  classical
  obtain ⟨c, hc⟩ := exists_corner_lineEdge e
  subst hc
  -- The right-hand side is the corner imbalance, by `Corner.imbalance_eq`.
  have hrhs : Sym2.lift ⟨fun u v ↦ Nat.dist (G.lineGraph.degree u)
        (G.lineGraph.degree v), fun _ _ ↦ Nat.dist_comm _ _⟩
        c.lineEdge.1 =
      Nat.dist (G.degree c.left) (G.degree c.right) := by
    show Nat.dist _ _ = _
    exact c.imbalance_eq
  rw [hrhs, ← card_unmatched_at_corner P c,
    ← ncard_neighborSet, ← Nat.card_coe_set_eq]
  -- Neighbours of `c.lineEdge` biject with unmatched stubs at `c`.
  have hchoice : ∀ f : {f // (realizer hT P).Adj c.lineEdge f},
      ∃ s, P.IsUnmatched s ∧ s.corner.lineEdge = c.lineEdge ∧
        (P.endpoint hT s).corner.lineEdge = f.1 :=
    fun f ↦ f.2
  choose s hs_unmatched hs_corner hs_endpoint using hchoice
  apply Nat.card_congr
  refine
  { toFun := fun f ↦ ⟨s f, hs_unmatched f, ?_⟩
    invFun := fun s ↦ ⟨(P.endpoint hT s.1).corner.lineEdge, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · rcases Corner.eq_or_eq_flip_of_lineEdge_eq (hs_corner f) with h | h
    · exact Or.inl h
    · exact Or.inr h
  · obtain ⟨s, hs, hcorner⟩ := s
    refine ⟨s, hs, ?_, rfl⟩
    rcases hcorner with h | h
    · rw [h]
    · rw [h, Corner.lineEdge_flip]
  · intro f
    apply Subtype.ext
    exact hs_endpoint f
  · intro s
    apply Subtype.ext
    obtain ⟨s, hs, hcorner⟩ := s
    have hs_lineEdge : s.corner.lineEdge = c.lineEdge := by
      rcases hcorner with h | h
      · rw [h]
      · rw [h, Corner.lineEdge_flip]
    exact stub_eq_of_lineEdge_eq hT P (hs_unmatched _) hs
      ((hs_corner _).trans hs_lineEdge.symm) (hs_endpoint _)

omit [DecidableEq V] [DecidableRel G.Adj] in
open scoped Classical in
/-- The line graph of every finite tree is imbalance graphic
[KS23, Conjecture 5.2], proved by Raoui, Corollary 5. The realizer is
the graph `realizer` on the edges of the line graph, relabelled by
`Fin n`; its degree sequence is the imbalance sequence by
`realizer_degree`. -/
theorem line_graph_of_tree (G : SimpleGraph V) (hG : G.IsTree) :
    IsImbalanceGraphic G.lineGraph := by
  classical
  obtain ⟨P⟩ := exists_pairing (G := G)
  -- Relabel the realizer's vertices (line-graph edges) by `Fin n`.
  set n := Fintype.card G.lineGraph.edgeSet with hn
  set e : Fin n ≃ G.lineGraph.edgeSet := (Fintype.equivFin _).symm with he
  set H : SimpleGraph (Fin n) := (realizer hG P).comap e with hH
  refine ⟨n, H, fun a b ↦ Classical.propDecidable _, ?_⟩
  -- Degrees in the relabelled realizer are the imbalances.
  have hdeg : ∀ i, H.degree i =
      Sym2.lift ⟨fun u v ↦ Nat.dist (G.lineGraph.degree u)
        (G.lineGraph.degree v), fun _ _ ↦ Nat.dist_comm _ _⟩ (e i).1 := by
    intro i
    have hcomap : H.degree i = (realizer hG P).degree (e i) := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      apply Finset.card_bij (fun j _ ↦ e j)
      · intro j hj
        simp only [mem_neighborFinset, hH, comap_adj] at hj ⊢
        exact hj
      · intro j₁ _ j₂ _ hEq
        exact e.injective hEq
      · intro f hf
        simp only [mem_neighborFinset] at hf
        refine ⟨e.symm f, ?_, e.apply_symm_apply f⟩
        simp only [mem_neighborFinset, hH, comap_adj, e.apply_symm_apply]
        exact hf
    rw [hcomap]
    exact realizer_degree hG P (e i)
  -- The degree multiset is the imbalance multiset.
  have hmap : Finset.univ.val.map (fun i ↦ H.degree i) =
      Finset.univ.val.map (fun x : G.lineGraph.edgeSet ↦
        Sym2.lift ⟨fun u v ↦ Nat.dist (G.lineGraph.degree u)
          (G.lineGraph.degree v), fun _ _ ↦ Nat.dist_comm _ _⟩ x.1) := by
    rw [← Multiset.map_univ_val_equiv e, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro i _
    exact hdeg i
  refine hmap.trans ?_
  show _ = imbalanceMultiset G.lineGraph
  rw [imbalanceMultiset]
  change Multiset.map (_ ∘ Subtype.val) Finset.univ.val = _
  rw [← Multiset.map_map]
  congr 1

end ImbalanceConjecture
