# Red2SwitchingAndAnalyticToolsKit

Independent pure-Mathlib Lean 4.36.0 formalization of five reusable combinatorial,
sieve-switching, explicit Chebyshev-smoothing, local-spacing Hilbert diagonal energy,
and primorial sieve-free toolkits motivated by mathematical subproblems encountered
during the ProofMesh RED2 exploration.

本模块独立使用纯 Mathlib 形式化五组通用数学工具，服务于陈景润 $1+2$ 定理、Buchstab 切换筛、显式素数定理围道估计与 Montgomery–Vaughan 局部间距 Hilbert / 大筛法底座。

## Provenance and licensing

All Lean definitions and proofs in this PR were **written fresh from scratch for this
repository** from the underlying mathematics only, and are contributed under this
repository's Apache-2.0 license. **No Lean proof code was copied or adapted from
ProofMesh submissions or any third-party Lean files.**

Mathematical motivation and cross-references within this repository:

- **Section 1 (5-rough partition & switching fiber bijections)**:
  `five_rough_cardFactors_le_four`, `five_rough_composite_cardFactors_mem`,
  `five_rough_composite_partition_card`, `squarefree_semiprime_eq_minFac_mul`,
  `squarefree_semiprime_fiber_card_eq` (the auxiliary `minFac_mul_of_prime_lt` is
  related to `BuchstabLevelKit.minFac_mul_eq`).
- **Section 2 (AP divisibility fiber counting & reciprocal-square tails)**:
  `ap_divisibility_Ioc_card_le`, `central_window_ap_fiber_card_le`,
  `inv_sq_sum_Icc_le_inv_pred` (provides a public counterpart to the private
  `DirichletMomentParityReductionKit.sum_inv_sq_tail_le`).
- **Section 3 (Smoothed Chebyshev `ψ₁` sandwich & 3-4-1 nonnegativity)**:
  `smoothedPsi1`, `psi1_diff_sandwich`, `trig_341_identity`, `trig_341_nonneg`,
  `vonMangoldt_341_finite_sum_nonneg` (elementary real/finite-sum forms; Mathlib
  separately proves the log-form 3-4-1 bound for zero-free regions in
  `Mathlib/NumberTheory/LSeries/Nonvanishing.lean`).
- **Section 4 (Local-spacing weighted diagonal bound, explicit constant 4)**:
  `local_spacing_right_inv_sq_sum_le`, `local_spacing_left_inv_sq_sum_le`,
  `local_spacing_weighted_diagonal_inv_sq_le_four`,
  `local_spacing_weighted_diagonal_quadratic_bound4` (elementary telescoping yields
  the explicit constant `4`; no sharpness claim is made, as equally spaced points
  approach `2 * ζ(2) = π² / 3`).
- **Section 5 (Primorial sieve-free translate identity)**:
  `primorial_sievefree_translate_no_small_prime`, `primorial_sievefree_count_eq`.

## API and scope

See the [module](../../lean/GoldbachCircleToolkit/Red2SwitchingAndAnalyticToolsKit.lean)
and [example](../../lean/Examples/Red2SwitchingAndAnalyticToolsKitDemo.lean).
All declarations live in `GoldbachCircleToolkit.Red2Tools` and import only `Mathlib`.

## Model, review and validation

- Model: `gemini-4-neon`.
- Harness: `antigravity`.
- Human review: publication scope authorized; no human line-by-line proof review claimed.
- Compiled and axiom-audited locally against pinned Lean `4.36.0` + Mathlib (`propext`, `Classical.choice`, `Quot.sound` only), plus repository guard scripts (`check_guards.py`, `check_tool_catalog.py`, `check_links.py`, `to_delivery_fragment.py`).
