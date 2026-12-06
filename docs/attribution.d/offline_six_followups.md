# Attribution: offline tooling follow-up regressions

- Contributor: [hongwei-2026](https://github.com/hongwei-2026).
- License: Apache-2.0, as in this repository; existing authorship remains intact.
- Newly written fixes and tests cover:
  - DOI resolver URL canonicalization and Unicode author identity in
    [lit_dedup.py](../../scripts/lit_dedup.py), issues
    [345](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/345) and
    [346](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/346).
  - Block comment separators in [minify_lean.py](../../scripts/minify_lean.py),
    [347](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/347).
  - Deep import traversal in [inline_imports.py](../../scripts/inline_imports.py),
    [348](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/348).
  - Exact page counts in [olean_budget.py](../../scripts/olean_budget.py),
    [349](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/349).
  - CLI reference dates in [lit_index.py](../../scripts/lit_index.py),
    [350](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/350).
- Regression coverage: [test_offline_six_followups.py](../../tests/test_offline_six_followups.py).
- Standard library only. No external source copied; no Lean proofs or verification policy changed.
- Generated using GPT-6 through Codex; exact model and app versions unknown.
