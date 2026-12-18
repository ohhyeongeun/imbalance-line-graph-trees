# Contributing

This project formalizes Raoui's proof that the line graph of every finite
tree is imbalance graphic, specialized to line graphs of trees. The design
is summarized in the README and in the module documentation of
`Imbalance/Basic.lean`, `Imbalance/Stub.lean`, `Imbalance/Alternating.lean`,
and `Imbalance/Realizer.lean`.

Ground rules:

- `Challenge.lean` is the audited statement surface. Do not change its
  definitions or theorem statement without updating `formalization.yaml`
  and re-auditing the correspondence with the cited sources.
- Every `.lean` file uses the Lean module system and stays well under the
  Palomar per-file line cap; `Challenge.lean` additionally stays under its
  stricter limits.
- No `sorry` or `native_decide` in the proof development, except the single
  tracked placeholder in `Imbalance/Realizer.lean` while the proof is under
  construction. Keep `status.sorry_count` in `formalization.yaml` accurate.
- Run before submitting changes:

  ```text
  python3 scripts/check-lean-sources.py
  lake build
  ruby scripts/validate-formalization.rb
  ./scripts/verify-comparator.sh
  ```

  Comparator passes only once the proof is complete.
