[한국어](DESIGN.md) · [English](DESIGN.en.md) · [简体中文](DESIGN.zh.md)

# Palomar Migration Design — Minimal Scope (Line Graph Only)

Date: 2026-12-11
Target: `line_graph_of_tree` from formal-conjectures PR #9689 (KS23 Conjecture 5.2)
Scope decision: Register only this one theorem. Do not register the general block graph theorem (Conjecture 5.1) or the general form of Raoui's Theorem 1, and do not introduce general block theory inside the proof either.

## 1. Goal and Completion Criteria

Register a completed Lean proof of the following statement in the Palomar Registry.

```lean
theorem line_graph_of_tree (G : SimpleGraph V) (hG : G.IsTree) :
    IsImbalanceGraphic G.lineGraph
```

Completion criteria:

- A pinned commit (40-character SHA) in a public GitHub repository contains `Challenge.lean`, `Solution.lean`, `comparator.json`, and `formalization.yaml`.
- `lake build` and `lake comparator` pass.
- The axioms of the Solution are only `propext`, `Classical.choice`, and `Quot.sound` (`sorry` and `native_decide` are forbidden).
- Pass Palomar preflight before submission, and register only on the author's explicit instruction.

## 2. Why the Minimal Scope Is Possible

Raoui's proof proceeds from Theorem 1 (an edge-indexed realizer for a blockwise regular graph) → Corollary 3 (block graph) → Corollary 5 (L(T)). In the minimal scope, we specialize this chain to L(T) and reproduce the transition construction using only the tree structure, without a general notion of block.

Two key observations:

1. **Simplification of imbalance.** An edge of L(T) corresponds to a path of length 2, u–v–w (where u and w are distinct neighbors of v), and its imbalance is
   |deg_L(vu) − deg_L(vw)| = |(deg v + deg u − 2) − (deg v + deg w − 2)| = |deg u − deg w|.
   That is, the target degree of a "corner" c = (v; {u, w}), which is a vertex of the realizer H, is |deg u − deg w|.
2. **The blocks are explicit.** The blocks of L(T) are exactly the cliques K_v (of internal degree deg v − 1), one for each vertex v with deg v ≥ 2. The block–cut forest is the same as a subdivision of T, so Raoui's projection argument translates into a "nonbacktracking walk in T."

## 3. Proof Design (Transition Construction Specialized to L(T))

### 3.1 Objects

- **Corner**: c = (v; {u, w}), with u ≠ w and vu, vw ∈ E(T). Identified with E(L(T)). This is the vertex set of H.
- **Stub**: a half-edge attached to one side of a corner c. For c = (v; {u, w}), the u-side stubs are indexed by neighbors x ≠ v of u, and their number is deg u − 1. The w-side has deg w − 1 stubs. (A specialization of Raoui's formula |S_u(e)| = deg(u) − ρ(B): deg_L(vu) − (deg v − 1) = deg u − 1.)
- **Q-edge**: A stub (c, u-side, x) is paired with the v-side stub of the corner c′ = (u; {v, x}). This is a fixed-point-free involution σ on the set of stubs.
- **Pairing**: At each corner c, arbitrarily pair min(deg u − 1, deg w − 1) pairs of u-side stubs with w-side stubs. Let τ be the involution on the paired stubs. The number of unpaired stubs at each corner is |deg u − deg w|, which equals the target degree.

### 3.2 Alternating Paths and the Realizer

Consider the graph A whose vertices are the stubs and whose edges are the Q-edges (σ) and the pairing edges (τ). Every vertex has degree 1 or 2, and the vertices of degree 1 are exactly the unpaired stubs.

- **Acyclicity**: A cycle in A would give a closed walk in which σ and τ alternate; projecting it to T would give a nonbacktracking closed walk, which is impossible in a tree. Therefore every component of A is a path, and its two endpoints are unpaired stubs.
- **Definition of H**: If unpaired stubs s and t are the two endpoints of the same path component of A, place an edge of H between the corner to which s is attached and the corner to which t is attached.
- **No loops or parallel edges**: A path starting and ending at the same corner, or two paths joining the same pair of corners, would conflict with the uniqueness of the nonbacktracking projection to T (a specialization of Raoui's projection lemma).
- **Degree computation**: The H-edges incident to a corner c are in one-to-one correspondence with the unpaired stubs of c, so deg_H(c) = |deg u − deg w|. An imbalance of 0 remains as an isolated vertex.

### 3.3 Assembly into IsGraphic

Relabeling the vertices (corners) of H as `Fin |E(L(T))|` makes the degree multiset equal to imbalanceMultiset (L(T)), satisfying the existence condition for `IsGraphic`. The small case (|E(T)| ≤ 1), in which L(T) has no edges and the multiset is empty, is handled separately.

## 4. Lean Module Structure

Start from the Palomar starter template (Lean v4.35.0-rc2 or later, a version where `lake comparator` is available).

| File | Contents |
|---|---|
| `Challenge.lean` | Only the three definitions and the theorem statement, extracted from the PR #9689 file. Remove formal-conjectures-specific attributes (`@[category]`, AMS). Import Mathlib only. `sorry` allowed. |
| `Solution.lean` | The same declarations as the Challenge, with the completed proof. |
| `Imbalance/Basic.lean` | The corner type, the deg_L formula, imbalance = \|deg u − deg w\|, and reindexing imbalanceMultiset by corners. |
| `Imbalance/Stub.lean` | The stub type, the involution σ, the pairing existence lemma (an abstract partial-matching involution), and the count of unpaired stubs. |
| `Imbalance/Alternating.lean` | The definition of A, the nonbacktracking projection, exclusion of cycles, characterization of path endpoints, and exclusion of loops and parallel edges. **The hardest part.** |
| `Imbalance/Realizer.lean` | Construction of H, degree computation, `Fin n` relabeling, and the final assembly. |
| `comparator.json` | The declarations to compare: the theorem and the three definitions. |
| `formalization.yaml` | Sources (KS23, Raoui), AI-use disclosure, MSC 05C07/05C75, math.CO, etc. |

Design principles:

- Abstract the pairing not as an explicit function but as "the existence of an involution satisfying certain properties," so that the details of the arbitrary choice do not leak into the later proof.
- Build the component analysis of A directly on top of the Mathlib Walk API. Mathlib has no general theory saying that components of a graph of degree ≤ 2 are paths, so prove only as much of it as this project needs, within the project.
- As an alternative, also consider defining the endpoint correspondence via the orbits of σ∘τ (the composition of two involutions), but prioritize the path-based definition because its correspondence with Raoui's original text is clear.

## 5. Step-by-Step Plan and Stopping Criteria

1. **Skeleton (half a day)**: Create the repository from the template, port the Challenge, and check that the comparator runs in the `sorry` state. — Exit criterion: the mechanical requirements of preflight are met.
2. **Basic + Stub (1–3 days)**: Corner and stub definitions, degree formulas, and the pairing lemma. Numerically verify, by simulating the construction in Python on small trees (star, path, double star), that the choice of pairing may be arbitrary. — Exit criterion: formalized up to "number of unpaired stubs = target degree."
3. **Alternating (core, 3–10 days)**: The projection argument and exclusion of loops and parallel edges. — **Go/no-go point**: if stuck here, switch to going through general block theory (using the TauCeti `IsBlock` API as a Solution dependency) or stop.
4. **Assembly and packaging (1–2 days)**: Realizer degrees, relabeling, formalization.yaml, checking `#print axioms`, preflight, and submission.

The durations are rough estimates assuming AI assistance, and step 3 dominates the overall schedule.

## 6. Risks

- **Source stability**: Only the ResearchGate version of Raoui's manuscript has been checked. State in formalization.yaml that it is a non-arXiv preprint, and if possible re-check for a more stable source (whether it has been posted to arXiv) before submission.
- **Prior registration**: Someone else could register first during the formalization period. Search the registry again immediately before submission.
- **Permanence of registration**: A Palomar registration is an append-only record. Finalize the metadata (author attribution, scope of AI disclosure) before submission.
- **Handling #9689**: In parallel with this design, it would be good to close the PR with the prepared reply, noting that it is under review for Palomar. Avoid wording that promises registration, however.

## 7. Next Actions

1. Decide the repository name and whether it is public (e.g., `ohhyeongeun/imbalance-line-graph-trees`).
2. Create the template skeleton and port the Challenge.
3. Decide whether to post the reply to #9689.
