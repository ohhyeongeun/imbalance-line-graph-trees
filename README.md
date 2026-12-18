# Imbalance graphic line graphs of trees

A Lean formalization, intended for the [Palomar
Registry](https://palomar-registry.org/), of the theorem that the line graph
of every finite tree is imbalance graphic.

The imbalance of an edge `uv` of a graph `G` is `|deg u - deg v|`. A graph is
imbalance graphic if the multiset of its edge imbalances, counted with
multiplicity and including zeros, is the degree multiset of some finite
simple graph. Kozerenko and Serdiuk conjectured that line graphs of trees
have this property (Conjecture 5.2 of *New results on imbalance graphic
graphs*, Opuscula Math. 43 (2023), 81–100); Raoui's *Regular Blocks and
Imbalance Graphicness*, Corollary 5, proves it.

## Status

Work in progress. The statement is formalized in `Challenge.lean`; the
proof is under development in the `Imbalance` library and the main theorem
still contains a placeholder `sorry`. This repository is not yet ready for
Palomar submission.

## Proof plan

The proof adapts Raoui's transition construction to line graphs of trees,
without formalizing the general blockwise-regular theorem:

- A corner `c = (v; {u, w})` of the tree (a length-two path, i.e. an edge of
  the line graph) has imbalance `|deg u - deg w|`.
- Stubs at a corner split into a `u`-side (`deg u - 1` stubs) and a `w`-side
  (`deg w - 1` stubs). Pairing the two sides maximally leaves exactly
  `|deg u - deg w|` unpaired stubs.
- Alternating paths between unpaired stubs become the edges of the realizer
  graph on corners; projecting to the tree shows there are no cycles, loops,
  or parallel edges, and the degree of a corner in the realizer is its
  imbalance.

## Repository map

- `Challenge.lean` — the small statement surface a reader audits.
- `Solution.lean` — connects the same declarations to the proof library.
- `Imbalance/` — the proof development (`Basic`, `Stub`, `Alternating`,
  `Realizer`).
- `comparator.json` — declarations `lake comparator` must match.
- `formalization.yaml` — provenance, authorship, automation, and review
  metadata.
- `LICENSE` — Apache License 2.0, matching `project.license`.
- `docbuild/` — nested doc-gen4 project.
- `scripts/verify-comparator.sh` — runs the toolchain's `lake comparator`
  over `comparator.json` as Palomar does.

## Checks

```text
lake exe cache get
lake build
(cd docbuild && lake build Imbalance:docs)
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Comparator is expected to fail until the placeholder `sorry` in
`Imbalance/Realizer.lean` is replaced by the completed proof.

When the proof is complete, submission goes through the [Palomar submission
form](https://submit.palomar-registry.org/) with the full 40-character
commit SHA of the final public snapshot.
