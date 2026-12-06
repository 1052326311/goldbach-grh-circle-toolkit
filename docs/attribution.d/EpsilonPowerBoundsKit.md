# Attribution: EpsilonPowerBoundsKit

- Author: [hongwei-2026](https://github.com/hongwei-2026).
- License: Apache-2.0, as in the repository LICENSE.
- Source: newly written proofs using Mathlib's real powers, filters, finite sums,
  and finite union cardinality inequalities. No third-party proof source was copied.
- Scope: absorb fixed coefficients into positive power losses; combine an arbitrary
  fixed finite family of estimates, uniformly in an unrestricted extra parameter;
  transfer the result to cardinalities of finite unions, allowing overlaps.
- Relationship to existing tools: FiniteCoveringPigeonholeKit supplies finite weighted
  covering bounds and LargeValuesRankinSieveKit supplies moment tail estimates.
  This module supplies the eventual power-loss assembly interface rather than
  duplicating those pointwise inequalities.
- This is an elementary auxiliary tool. It supplies no analytic estimate for an
  unproved input, and contains no platform task statement or task-specific proof.
- Generated with GPT-6 (exact model version unknown), using Codex (version unknown).
  Formal validation uses Lean 4.36.0 and Mathlib revision
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

Files:

- [Module](../../lean/GoldbachCircleToolkit/EpsilonPowerBoundsKit.lean)
- [Examples](../../lean/Examples/EpsilonPowerBoundsKitDemo.lean)
