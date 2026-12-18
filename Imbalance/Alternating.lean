module

public import Imbalance.Stub

/-!
# Alternating paths

Fix a maximal pairing `P` of stubs. Two involutions act on stubs: reversal
`σ` (`Stub.reverse`, the `Q`-edges) and the partner involution `τ`
(`Pairing.partner`, the pairing edges, fixing unmatched stubs). Alternating
paths are the orbits of the composition `step = τ ∘ σ`.

This module develops the dynamics of `step` and its projection to the tree:

- `Pairing.partner` is an involution whose fixed points are the unmatched
  stubs, and it preserves the centre of a stub's corner.
- One `step` moves the centre of the corner to the stub's left endpoint:
  the centres of `s, step s, step^[2] s, …` form a walk in `G`, which is
  nonbacktracking as long as the relevant stubs are matched.
- In a tree this walk cannot close up, so every `step`-orbit contains an
  unmatched stub (`exists_unmatched_iterate`): there are no alternating
  cycles.

- The endpoint pairing: `Pairing.endpoint` sends an unmatched stub to
  the first unmatched iterate of `step`, which is the other endpoint of
  its alternating path. It is an involution on unmatched stubs
  (`Pairing.endpoint_endpoint`, by pure involution combinatorics: two
  partner-fixed points in a `step`-orbit are at half the period), and its
  centre differs from the starting centre (`Pairing.endpoint_center_ne`),
  so the realizer will have no loops.

The projected centre walk from `s` to its endpoint is a path
(`Pairing.endpoint_walk_isPath`), and one step either continues the stub
across the pairing (`(step s).v₁ = s.v₀`, `(step s).v₃ = s.v₂`) or is the
plain reverse (`Pairing.step_endpoints`). Together with uniqueness of
paths in a tree these give the exclusion of parallel edges in the
realizer module.
-/

@[expose] public section

open SimpleGraph

namespace ImbalanceConjecture

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- A maximal pairing of stubs, bundled with its defining properties. -/
structure Pairing (G : SimpleGraph V) where
  /-- The matching graph on stubs. -/
  M : SimpleGraph (Stub G)
  /-- The matching only pairs stubs at opposite orientations of a corner. -/
  le_pairing : M ≤ pairingGraph G
  /-- Every stub has at most one partner. -/
  matching : ∀ s t₁ t₂, M.Adj s t₁ → M.Adj s t₂ → t₁ = t₂
  /-- Every pairing-graph edge has a matched endpoint. -/
  maximal : ∀ s t, (pairingGraph G).Adj s t →
    (∃ t', M.Adj s t') ∨ (∃ s', M.Adj t s')

/-- A maximal pairing exists, by `exists_maximal_pairing`. -/
theorem exists_pairing : Nonempty (Pairing G) := by
  obtain ⟨M, hle, hmatch, hmax⟩ := exists_maximal_pairing (G := G)
  exact ⟨⟨M, hle, hmatch, hmax⟩⟩

namespace Pairing

variable (P : Pairing G)

/-- A stub is unmatched if it has no partner in the pairing. -/
def IsUnmatched (s : Stub G) : Prop :=
  ∀ t, ¬ P.M.Adj s t

/-- The partner of a stub, or the stub itself if it is unmatched. -/
noncomputable def partner (s : Stub G) : Stub G := by
  classical
  exact if h : ∃ t, P.M.Adj s t then h.choose else s

theorem adj_partner {s : Stub G} (h : ∃ t, P.M.Adj s t) :
    P.M.Adj s (P.partner s) := by
  unfold partner
  split_ifs
  exact h.choose_spec

theorem partner_eq_self_of_unmatched {s : Stub G} (h : P.IsUnmatched s) :
    P.partner s = s := by
  unfold partner
  split_ifs
  · rename_i h'
    obtain ⟨t, hadj⟩ := h'
    exact absurd hadj (h t)
  · rfl

theorem partner_eq_self_iff {s : Stub G} :
    P.partner s = s ↔ P.IsUnmatched s := by
  constructor
  · intro h t hadj
    have hadj' := P.adj_partner ⟨t, hadj⟩
    rw [h] at hadj'
    exact P.M.loopless.irrefl s hadj'
  · exact P.partner_eq_self_of_unmatched

/-- The partner map is an involution. -/
theorem partner_involutive : Function.Involutive P.partner := by
  intro s
  by_cases h : ∃ t, P.M.Adj s t
  · have hadj := P.adj_partner h
    have hadj' := P.adj_partner ⟨s, hadj.symm⟩
    exact P.matching _ _ _ hadj' hadj.symm
  · have hs : P.partner s = s := by
      unfold partner
      split_ifs
      rfl
    rw [hs, hs]

/-- The partner of a matched stub sits at the flipped corner. -/
theorem corner_partner_of_matched {s : Stub G} (h : ∃ t, P.M.Adj s t) :
    (P.partner s).corner = s.corner.flip :=
  P.le_pairing (P.adj_partner h)

/-- The partner map preserves the centre of a stub's corner. -/
theorem center_partner (s : Stub G) : (P.partner s).v₂ = s.v₂ := by
  by_cases h : ∃ t, P.M.Adj s t
  · have hcorner := P.corner_partner_of_matched h
    have := congrArg Corner.center hcorner
    simpa [Stub.corner, Corner.flip] using this
  · unfold partner
    split_ifs
    rfl

/-- The left endpoint of the partner of a matched stub is the stub's right
endpoint: the partner sits at the flipped corner. -/
theorem left_partner_of_matched {s : Stub G} (h : ∃ t, P.M.Adj s t) :
    (P.partner s).v₁ = s.v₃ := by
  have hcorner := P.corner_partner_of_matched h
  have := congrArg Corner.left hcorner
  simpa [Stub.corner, Corner.flip] using this

/-- One alternating step: reverse the stub, then take its partner. -/
noncomputable def step (s : Stub G) : Stub G :=
  P.partner s.reverse

/-- One step moves the centre to the stub's left endpoint. -/
theorem center_step (s : Stub G) : (P.step s).v₂ = s.v₁ := by
  rw [step, P.center_partner]
  rfl

/-- If the reverse of `s` is matched, the left endpoint after one step is
the first vertex of `s`: the projected walk continues without
backtracking. -/
theorem left_step_of_matched {s : Stub G}
    (h : ∃ t, P.M.Adj s.reverse t) : (P.step s).v₁ = s.v₀ := by
  rw [step, P.left_partner_of_matched h]
  rfl

theorem step_bijective : Function.Bijective P.step :=
  (Function.Involutive.bijective P.partner_involutive).comp
    (Function.Involutive.bijective Stub.reverse_reverse)

/-- Iterating `step` eventually returns: `step` is a permutation of a
finite type. -/
theorem exists_periodic_step (s : Stub G) :
    ∃ n, 0 < n ∧ P.step^[n] s = s := by
  classical
  let e : Equiv.Perm (Stub G) := Equiv.ofBijective P.step P.step_bijective
  refine ⟨orderOf e, orderOf_pos e, ?_⟩
  have h : (e ^ orderOf e) s = s := by
    rw [pow_orderOf_eq_one]
    rfl
  rw [Equiv.Perm.coe_pow] at h
  exact h

/-- The centres of `s, step s, …, step^[n] s` form a walk in `G` of length
`n`. -/
theorem exists_walk_centers (n : ℕ) (s : Stub G) :
    ∃ p : G.Walk s.v₂ ((P.step^[n] s).v₂), p.length = n ∧
      ∀ i ≤ n, p.getVert i = (P.step^[i] s).v₂ := by
  induction n generalizing s with
  | zero => exact ⟨Walk.nil, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨p, hlen, hget⟩ := ih (P.step s)
    have hadj : G.Adj s.v₂ (P.step s).v₂ := by
      rw [P.center_step]
      exact s.adj₁₂.symm
    refine ⟨Walk.cons hadj p, by simp [hlen], ?_⟩
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      change p.getVert i = (P.step^[i + 1] s).v₂
      rw [hget i (by omega), Function.iterate_succ_apply P.step i s]

end Pairing

omit [Fintype V] in
/-- The `i`-th edge of a walk joins its `i`-th and `(i+1)`-st vertices. -/
theorem Walk.edges_getElem {u v : V} (p : G.Walk u v) (i : ℕ)
    (h : i < p.length) :
    p.edges[i]'(by rwa [Walk.length_edges]) =
      s(p.getVert i, p.getVert (i + 1)) := by
  induction p generalizing i with
  | nil => simp at h
  | cons hadj p ih =>
    cases i with
    | zero => simp [Walk.edges_cons]
    | succ i =>
      simp only [Walk.length_cons, Nat.succ_lt_succ_iff] at h
      exact ih i h

/-- The projected centre walk is a path in the tree, as long as the
reverse of each iterate before the last is matched (so the walk does not
backtrack). -/
theorem Pairing.walk_centers_isPath (hT : G.IsTree) (P : Pairing G)
    {n : ℕ} {s : Stub G}
    (hmatched : ∀ i, i + 1 < n → ∃ t, P.M.Adj (P.step^[i] s).reverse t) :
    ∃ p : G.Walk s.v₂ ((P.step^[n] s).v₂), p.length = n ∧
      (∀ i ≤ n, p.getVert i = (P.step^[i] s).v₂) ∧ p.IsPath := by
  obtain ⟨p, hlen, hget⟩ := P.exists_walk_centers n s
  refine ⟨p, hlen, hget, ?_⟩
  rw [hT.isAcyclic.isPath_iff_isChain]
  rw [List.isChain_iff_getElem]
  intro i hi
  rw [Walk.length_edges, hlen] at hi
  rw [Walk.edges_getElem p i (by omega), Walk.edges_getElem p (i + 1) (by omega),
    hget i (by omega), hget (i + 1) (by omega), hget (i + 2) (by omega)]
  -- Consecutive edges differ: the centre two steps on is the first
  -- vertex of the current stub, which differs from its centre.
  have hcenter : (P.step^[i + 2] s).v₂ = (P.step^[i] s).v₀ := by
    have h1 : (P.step^[i + 2] s).v₂ = (P.step^[i + 1] s).v₁ := by
      rw [show i + 2 = (i + 1) + 1 from rfl, Function.iterate_succ_apply',
        P.center_step]
    have h2 : (P.step^[i + 1] s).v₁ = (P.step^[i] s).v₀ := by
      rw [Function.iterate_succ_apply']
      exact P.left_step_of_matched (hmatched i hi)
    rw [h1, h2]
  intro hedge
  rw [Sym2.eq_iff] at hedge
  rcases hedge with ⟨h1, -⟩ | ⟨h1, -⟩
  · -- First vertices agree, but consecutive centres are adjacent, hence
    -- distinct.
    have hadj : G.Adj (P.step^[i] s).v₂ (P.step^[i + 1] s).v₂ := by
      rw [Function.iterate_succ_apply', P.center_step]
      exact (P.step^[i] s).adj₁₂.symm
    exact hadj.ne h1
  · exact (P.step^[i] s).ne₀₂ (hcenter.symm.trans h1.symm)

/-- Every `step`-orbit in a tree contains an unmatched stub: there are no
alternating cycles. Otherwise the centres along the orbit would form a
closed nonbacktracking walk in the tree. -/
theorem Pairing.exists_unmatched_iterate (hT : G.IsTree) (P : Pairing G)
    (s : Stub G) : ∃ i, P.IsUnmatched (P.step^[i] s) := by
  classical
  by_contra hcon
  push Not at hcon
  -- Every iterate is matched, and so is its reverse: if the reverse of an
  -- iterate were unmatched, the next iterate would equal it.
  have hmatched : ∀ i, ∃ t, P.M.Adj (P.step^[i] s).reverse t := by
    intro i
    by_contra hrev
    apply hcon (i + 1)
    have hstep : P.step^[i + 1] s = (P.step^[i] s).reverse := by
      rw [Function.iterate_succ_apply', Pairing.step,
        P.partner_eq_self_of_unmatched (fun t hadj ↦ hrev ⟨t, hadj⟩)]
    rw [hstep]
    exact fun t hadj ↦ hrev ⟨t, hadj⟩
  obtain ⟨n, hn, hperiod⟩ := P.exists_periodic_step s
  obtain ⟨p, hlen, hget, hpath⟩ :=
    P.walk_centers_isPath hT (fun i _ ↦ hmatched i)
  -- But the walk starts and ends at the same centre, with positive length.
  have hstart : p.getVert 0 = s.v₂ := hget 0 (by omega)
  have hend : p.getVert n = s.v₂ := by
    rw [hget n le_rfl, hperiod]
  have hinj := hpath.getVert_injOn (p := p)
  have h0n : (0 : ℕ) = n := by
    apply hinj (by simp [hlen]) (by simp [hlen])
    rw [hstart, hend]
  omega

/-- The endpoint of the alternating path starting at `s`: the first
unmatched stub reached by iterating `step` from `step s`. For unmatched
`s` this is the other endpoint of its alternating path. -/
noncomputable def Pairing.endpoint (hT : G.IsTree) (P : Pairing G)
    (s : Stub G) : Stub G :=
  P.step^[@Nat.find _ (Classical.decPred _)
    (P.exists_unmatched_iterate hT (P.step s)) + 1] s

/-- The endpoint is reached at the least positive iterate that is
unmatched. -/
theorem Pairing.endpoint_spec (hT : G.IsTree) (P : Pairing G) (s : Stub G) :
    ∃ m, 0 < m ∧ P.endpoint hT s = P.step^[m] s ∧
      P.IsUnmatched (P.step^[m] s) ∧
      ∀ i, 0 < i → i < m → ¬P.IsUnmatched (P.step^[i] s) := by
  classical
  set k := @Nat.find _ (Classical.decPred _) (P.exists_unmatched_iterate hT (P.step s)) with hk
  refine ⟨k + 1, Nat.succ_pos k, rfl, ?_, ?_⟩
  · have hspec := @Nat.find_spec _ (Classical.decPred _) (P.exists_unmatched_iterate hT (P.step s))
    rw [← hk] at hspec
    rwa [Function.iterate_succ_apply P.step k s]
  · intro i hi him hunmatched
    have hmin := @Nat.find_min _ (Classical.decPred _)
      (P.exists_unmatched_iterate hT (P.step s)) (i - 1) (by omega)
    apply hmin
    have hthis : P.step^[i - 1] (P.step s) = P.step^[i] s := by
      rw [← Function.iterate_succ_apply P.step (i - 1) s]
      congr 2
      omega
    rw [hthis]
    exact hunmatched

theorem Pairing.endpoint_unmatched (hT : G.IsTree) (P : Pairing G)
    (s : Stub G) : P.IsUnmatched (P.endpoint hT s) := by
  obtain ⟨m, -, hEq, hunmatched, -⟩ := P.endpoint_spec hT s
  rwa [hEq]

/-- The endpoint is characterised by minimality: if some positive iterate
is unmatched and all earlier positive iterates are matched, it is the
endpoint. -/
theorem Pairing.endpoint_eq_of_iterate (hT : G.IsTree) (P : Pairing G)
    {s : Stub G} {k : ℕ} (hk : 0 < k)
    (hunmatched : P.IsUnmatched (P.step^[k] s))
    (hmin : ∀ i, 0 < i → i < k → ¬P.IsUnmatched (P.step^[i] s)) :
    P.endpoint hT s = P.step^[k] s := by
  obtain ⟨m, hm, hEq, hunmatched', hmin'⟩ := P.endpoint_spec hT s
  rw [hEq]
  by_contra hne
  have hmk : m ≠ k := fun h ↦ hne (by rw [h])
  rcases lt_or_gt_of_ne hmk with h | h
  · exact hmin m hm h hunmatched'
  · exact hmin' k hk h hunmatched

/-- The centre of the endpoint differs from the centre of `s`: the
projected centre walk is a path of positive length. In particular the
endpoint does not sit at the same corner as `s` or its flip, so the
realizer will have no loops. -/
theorem Pairing.endpoint_center_ne (hT : G.IsTree) (P : Pairing G)
    (s : Stub G) : (P.endpoint hT s).v₂ ≠ s.v₂ := by
  classical
  obtain ⟨m, hm, hEq, hunmatched, hmin⟩ := P.endpoint_spec hT s
  -- The reverse of each iterate before the last is matched, else the next
  -- iterate would be an earlier unmatched iterate.
  have hmatched : ∀ i, i + 1 < m → ∃ t, P.M.Adj (P.step^[i] s).reverse t := by
    intro i hi
    by_contra hrev
    apply hmin (i + 1) (by omega) hi
    have hstep : P.step^[i + 1] s = (P.step^[i] s).reverse := by
      rw [Function.iterate_succ_apply', Pairing.step,
        P.partner_eq_self_of_unmatched (fun t hadj ↦ hrev ⟨t, hadj⟩)]
    rw [hstep]
    exact fun t hadj ↦ hrev ⟨t, hadj⟩
  obtain ⟨p, hlen, hget, hpath⟩ := P.walk_centers_isPath hT hmatched
  intro hcenter
  have hinj := hpath.getVert_injOn (p := p)
  have h0m : (0 : ℕ) = m := by
    apply hinj (by simp [hlen]) (by simp [hlen])
    rw [hget 0 (by omega), hget m le_rfl, ← hEq, hcenter]
    rfl
  omega

/-- The inverse alternating step: partner, then reverse. -/
noncomputable def Pairing.stepInv (P : Pairing G) (s : Stub G) : Stub G :=
  (P.partner s).reverse

theorem Pairing.stepInv_step (P : Pairing G) (s : Stub G) :
    P.stepInv (P.step s) = s := by
  rw [stepInv, step, P.partner_involutive, Stub.reverse_reverse]

theorem Pairing.step_stepInv (P : Pairing G) (s : Stub G) :
    P.step (P.stepInv s) = s := by
  rw [step, stepInv, Stub.reverse_reverse, P.partner_involutive]

/-- Conjugating the partner involution by `step` gives its inverse:
`partner (step^[i] s) = stepInv^[i] (partner s)`. -/
theorem Pairing.partner_step_iterate (P : Pairing G) (i : ℕ) (s : Stub G) :
    P.partner (P.step^[i] s) = P.stepInv^[i] (P.partner s) := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step,
      P.partner_involutive, ← ih, stepInv, P.partner_involutive]

theorem Pairing.step_iterate_stepInv_iterate (P : Pairing G) (k : ℕ)
    (s : Stub G) : P.step^[k] (P.stepInv^[k] s) = s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply P.step k,
      Function.iterate_succ_apply' P.stepInv k, P.step_stepInv]
    exact ih

/-- The endpoint pairing is an involution on unmatched stubs. The key
point is pure involution combinatorics: if `s` and `step^[m] s` are both
fixed by the partner involution, then `step^[2m] s = s`, and minimality
forces the return distance from the endpoint to also be `m`. -/
theorem Pairing.endpoint_endpoint (hT : G.IsTree) (P : Pairing G)
    {s : Stub G} (hs : P.IsUnmatched s) :
    P.endpoint hT (P.endpoint hT s) = s := by
  classical
  obtain ⟨m, hm, hEq, hunmatched, hmin⟩ := P.endpoint_spec hT s
  set t := P.step^[m] s with ht
  -- Both `s` and `t` are fixed by `partner`, so `step^[2m] s = s`.
  have hfix_s : P.partner s = s := P.partner_eq_self_of_unmatched hs
  have hfix_t : P.partner t = t := P.partner_eq_self_of_unmatched hunmatched
  have h2m : P.step^[2 * m] s = s := by
    have h1 : P.stepInv^[m] s = t := by
      have := P.partner_step_iterate m s
      rw [hfix_s, ← ht, hfix_t] at this
      exact this.symm
    have h2 : P.step^[m] (P.stepInv^[m] s) = s :=
      P.step_iterate_stepInv_iterate m s
    rw [h1] at h2
    have : P.step^[2 * m] s = P.step^[m] t := by
      rw [ht, ← Function.iterate_add_apply]
      congr 1
      omega
    rw [this, h2]
  -- The endpoint of `t` is reached within `m` steps, at `s` itself, and
  -- no earlier iterate from `t` is unmatched: an unmatched iterate
  -- `step^[m+j] s` with `0 < j < m` would likewise force
  -- `step^[2(m+j)] s = s`, hence `step^[2j] s = s`, hence
  -- `step^[m+j] s = step^[m-j] s`, contradicting minimality of `m`.
  have hstep : P.step^[m] t = s := by
    rw [ht, ← Function.iterate_add_apply]
    have h : m + m = 2 * m := by omega
    rw [h, h2m]
  rw [hEq, ← hstep]
  apply P.endpoint_eq_of_iterate hT hm _ _
  · rw [hstep]
    exact hs
  · intro j hj hjm hunmatched_j
    -- `step^[j] t = step^[m+j] s` is unmatched, hence fixed by `partner`.
    have hfix : P.partner (P.step^[m + j] s) = P.step^[m + j] s := by
      apply P.partner_eq_self_of_unmatched
      have hEq' : P.step^[j] t = P.step^[m + j] s := by
        rw [ht, ← Function.iterate_add_apply]
        congr 1
        omega
      rwa [hEq'] at hunmatched_j
    -- So `step^[2(m+j)] s = s`, as in the computation of `h2m`.
    have h2mj : P.step^[2 * (m + j)] s = s := by
      have h1 : P.stepInv^[m + j] s = P.step^[m + j] s := by
        have := P.partner_step_iterate (m + j) s
        rw [hfix_s, hfix] at this
        exact this.symm
      have h2 : P.step^[m + j] (P.stepInv^[m + j] s) = s :=
        P.step_iterate_stepInv_iterate (m + j) s
      rw [h1] at h2
      have : P.step^[2 * (m + j)] s = P.step^[m + j] (P.step^[m + j] s) := by
        rw [← Function.iterate_add_apply]
        congr 1
        omega
      rw [this, h2]
    -- Hence `step^[2j] s = s`: apply `stepInv^[2m]` to both sides, using
    -- `step^[2(m+j)] = step^[2j] ∘ step^[2m]` up to commutation of
    -- iterates.
    have h2j : P.step^[2 * j] s = s := by
      have hcomm : P.step^[2 * (m + j)] s = P.step^[2 * j] (P.step^[2 * m] s) := by
        rw [← Function.iterate_add_apply]
        congr 1
        omega
      rw [hcomm, h2m] at h2mj
      exact h2mj
    -- Then `step^[m+j] s = step^[m-j] s`, by applying `stepInv^[2j]`.
    have hEq'' : P.step^[m + j] s = P.step^[m - j] s := by
      have h1 : P.step^[m + j] s = P.step^[m - j] (P.step^[2 * j] s) := by
        rw [← Function.iterate_add_apply]
        congr 1
        omega
      rw [h2j] at h1
      exact h1
    -- But `step^[m-j] s` is unmatched at distance `0 < m - j < m`.
    apply hmin (m - j) (by omega) (by omega)
    have hEq' : P.step^[j] t = P.step^[m + j] s := by
      rw [ht, ← Function.iterate_add_apply]
      congr 1
      omega
    rw [← hEq'', ← hEq']
    exact hunmatched_j

/-- One step either crosses the pairing at the reverse stub, continuing
the walk (`v₁` becomes the old `v₀` and `v₃` becomes the old centre), or
the reverse stub is unmatched and the step is the plain reverse. In both
cases the unordered pair of endpoints of `step s` is `{s.v₀, s.v₂}`. -/
theorem Pairing.step_endpoints (P : Pairing G) (s : Stub G) :
    ((P.step s).v₁ = s.v₀ ∧ (P.step s).v₃ = s.v₂) ∨
      ((P.step s).v₁ = s.v₂ ∧ (P.step s).v₃ = s.v₀) := by
  by_cases h : ∃ t, P.M.Adj s.reverse t
  · refine Or.inl ⟨P.left_step_of_matched h, ?_⟩
    have hcorner := P.corner_partner_of_matched h
    have := congrArg Corner.right hcorner
    simpa [step, Stub.corner, Corner.flip, Stub.reverse] using this
  · refine Or.inr ⟨?_, ?_⟩
    · rw [step, P.partner_eq_self_of_unmatched (fun t hadj ↦ h ⟨t, hadj⟩)]
      rfl
    · rw [step, P.partner_eq_self_of_unmatched (fun t hadj ↦ h ⟨t, hadj⟩)]
      rfl

/-- Along the alternating path from `s` to its endpoint, at distance `m`,
the reverse of every iterate before the last is matched: otherwise the
next iterate would be an earlier unmatched iterate. -/
theorem Pairing.reverse_matched_of_lt_endpoint (_hT : G.IsTree) (P : Pairing G)
    {s : Stub G} {m : ℕ} (_hm : 0 < m)
    (_hunmatched : P.IsUnmatched (P.step^[m] s))
    (hmin : ∀ i, 0 < i → i < m → ¬P.IsUnmatched (P.step^[i] s)) :
    ∀ i, i + 1 < m → ∃ t, P.M.Adj (P.step^[i] s).reverse t := by
  intro i hi
  by_contra hrev
  apply hmin (i + 1) (by omega) hi
  have hstep : P.step^[i + 1] s = (P.step^[i] s).reverse := by
    rw [Function.iterate_succ_apply', Pairing.step,
      P.partner_eq_self_of_unmatched (fun t hadj ↦ hrev ⟨t, hadj⟩)]
  rw [hstep]
  exact fun t hadj ↦ hrev ⟨t, hadj⟩

/-- The projected centre walk from `s` to its endpoint is a path in the
tree, of length the endpoint distance `m`, with vertices the centres of
the iterates. -/
theorem Pairing.endpoint_walk_isPath (hT : G.IsTree) (P : Pairing G)
    (s : Stub G) :
    ∃ m, 0 < m ∧ P.endpoint hT s = P.step^[m] s ∧
      ∃ p : G.Walk s.v₂ ((P.endpoint hT s).v₂), p.length = m ∧
        (∀ i ≤ m, p.getVert i = (P.step^[i] s).v₂) ∧ p.IsPath := by
  obtain ⟨m, hm, hEq, hunmatched, hmin⟩ := P.endpoint_spec hT s
  obtain ⟨p, hlen, hget, hpath⟩ := P.walk_centers_isPath hT
    (P.reverse_matched_of_lt_endpoint hT hm hunmatched hmin)
  refine ⟨m, hm, hEq, ?_⟩
  rw [hEq]
  exact ⟨p, hlen, hget, hpath⟩

end ImbalanceConjecture