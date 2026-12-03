# ContinuousParsevalTrigKit

Apache-2.0. The proof refactors the finite-range orthogonality and Parseval argument already present in this repository's `lean/GoldbachCircleToolkit/FareySobolevKit.lean` into an independent pure-Mathlib module for arbitrary finite integer frequencies. The natural-number interface is a corollary through the canonical embedding into integers.

Motivation: [toolkit issue #175](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/175), candidate A. Upstream occurrence cited there: `Conjectures/Goldbach/AlmostAllExceptionDensity.lean:10` in `CGandGameEngineLearner/goldbach-proofs`. The implementation uses the repository's existing phase convention and Mathlib's `integral_exp_mul_complex`.

Prepared with Codex assistance; checked with Lean 4.36.0 and the repository's static and catalog checks before submission.
