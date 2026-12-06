# Attribution: offline CLI regression fixes

- Contributor: [hongwei-2026](https://github.com/hongwei-2026).
- License: Apache-2.0, as in this repository. Existing toolkit implementations and
  their authorship remain intact; these changes and their regression tests are newly written.
- Scope and issue references:
  - [Python 3.10 locale API compatibility](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/319)
    in [windows_env_probe.py](../../scripts/windows_env_probe.py).
  - [Percent-encoded local Markdown paths](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/320)
    in [check_links.py](../../scripts/check_links.py).
  - [arXiv URL canonicalization](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/321)
    and [Unicode title retention](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/322)
    in [lit_dedup.py](../../scripts/lit_dedup.py).
  - [Catalog help and malformed-input diagnostics](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/323)
    in [tool_catalog.py](../../scripts/tool_catalog.py).
  - [Deep dependency graph traversal](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/324)
    in [plan_fragments.py](../../scripts/plan_fragments.py).
- The fixes use only Python's standard library. No external code, Lean proofs,
  verification allowlists, or workflow configurations are added or changed.
- The Python 3.10 fix concerns a missing locale API, independently of the UTF-8
  stream and explicit-override changes proposed in PRs
  [190](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/190)
  and [307](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/307).
- Generated with GPT-6 (exact version unknown), using Codex (version unknown).
