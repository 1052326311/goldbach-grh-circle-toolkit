# Attribution: `VonMangoldtNoncoprimeAndLogSeriesKit`

- **Module**: [`lean/GoldbachCircleToolkit/VonMangoldtNoncoprimeAndLogSeriesKit.lean`](../../lean/GoldbachCircleToolkit/VonMangoldtNoncoprimeAndLogSeriesKit.lean)
- **Demo**: [`lean/Examples/VonMangoldtNoncoprimeAndLogSeriesDemo.lean`](../../lean/Examples/VonMangoldtNoncoprimeAndLogSeriesDemo.lean)
- **Author / Contributor**: `@waw129420-tech`
- **License**: Apache-2.0
- **Upstream Provenance**: Distilled and generalized from the recurring `32`-file non-coprime von Mangoldt and hyperbolic logarithm-series lemma cluster in [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) (`Conjectures/**`, author `@CGandGameEngineLearner`, commit `f2566a035f7d8d52d5a12e28e66f966e8c425e52`, Apache-2.0; Issue #175 Candidate F). Rewritten in pure Mathlib (`v4.36.0`) with zero external axioms.
- **Relationship to Existing `GoldbachCircleToolkit` Modules & Mathlib**:
  - `vonMangoldt_noncoprime_sum_eq` gives the exact prime-factor identity `∑ = ∑_{p ∣ q} ⌊log_p N⌋ log p`, from which both the `(log₂ X) log q` bound and `vonMangoldt_noncoprime_sum_le_omega_mul_log` (equivalent on `Finset.Icc 1 N` to `CenteredBilinearReflectionKit.nonunit_mangoldt_sum_le` since `Λ 0 = 0`) follow directly; unlike `ChebyshevKernelSieveKit.sum_vonMangoldt_not_rough_le` (rough-number list sieves) and `DirichletMomentParityReductionKit.sum_even_vonMangoldt_le_log` (even integers only), this targets arbitrary modulus `q ≥ 1`.
  - `hasSum_log_one_add_div_one_sub` and `hasSum_log_one_add_inv'` are derived directly from Mathlib's `Real.hasSum_log_sub_log_of_abs_lt_one` and `Real.hasSum_log_one_add_inv`, while `log_one_add_inv_ge_partial_sum` and `log_one_add_inv_sub_partial_sum_le` give certified `N`-term lower bounds and explicit geometric tail bounds (complementing the fixed-order two-sided bounds in `ChebyshevKernelSieveKit.log_one_add_inv_bounds`).

## Generic partial-sum interfaces / 通用部分和接口

Added by **Runfeng Tsui (`@runfengtsui`)**, under Apache-2.0. These additions are
independent formalizations using Mathlib declarations; the original module authorship,
copyright, and provenance above are unchanged.

- `GoldbachCircleToolkit.VonMangoldtLogSeries.partial_sum_le_log_sub_log` proves
  `∑_{j < N} 2 x^(2j+1)/(2j+1) ≤ log(1+x) - log(1-x)` for arbitrary
  `N : ℕ` and `0 ≤ x < 1`, including `x = 0` and `N = 0`.
- `rat_partial_sum_le_log_sub_log` exposes the same result when the finite sum is
  evaluated in `ℚ` and cast to `ℝ`.
- Unlike `log_one_add_inv_ge_partial_sum`, callers supply `x` directly and do not
  need to introduce a positive parameter `a` with `x = (2a+1)⁻¹`.
- Proof: apply `Real.hasSum_log_sub_log_of_abs_lt_one`, use nonnegative terms and
  `Summable.sum_le_tsum`, and normalize the summand. No additional analytic estimate
  or external mathematical assumption is introduced.
- [Standalone examples](../../lean/Examples/LogPartialSumDemo.lean) show arbitrary
  truncations for `log 2` and exact rational finite arithmetic.

新增接口适用于任意截断长度及任意 `0 ≤ x < 1`，可直接用于对数的有限和下界；
不含任何特定研究任务的参数、证明或未完成前提。

AI/tool disclosure: session-declared model `gpt-6.1-sol`, harness `codex`
(version unknown). The generic inequality was first kernel-checked as a standalone
helper through ProofMesh; this contribution simplifies its proof using Mathlib's
existing odd-power series. The source and demo are rechecked against Lean 4.36.0
and the pinned Mathlib before submission. No independent human line-by-line review
is claimed.
