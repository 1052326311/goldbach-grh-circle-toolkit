# Attribution: literature deduplication input and revision fixes

- Contributor: [hongwei-2026](https://github.com/hongwei-2026).
- License: Apache-2.0, as in this repository. The existing implementation and
  authorship remain intact; the fixes and regression tests are newly written.
- Scope: [lit_dedup.py](../../scripts/lit_dedup.py) GitHub URL identity parsing
  ([#327](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/327)),
  incoming-batch and queued-record revision metadata
  ([#328](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/328)),
  and candidate-file validation before output
  ([#329](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/329)).
- Validation: regression tests in
  [test_lit_dedup_input_edges.py](../../tests/test_lit_dedup_input_edges.py),
  plus the repository's required offline checks.
- Python standard library only; no external source code was copied.
- Generated using GPT-6 through Codex; exact model and app versions unknown.
