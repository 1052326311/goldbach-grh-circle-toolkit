import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Small-argument estimates for Bessel J

The normalized factor is entire in the argument for each fixed complex order.
Its finite Taylor sums give a remainder estimate to every order, including
when the reciprocal Gamma coefficients vanish at nonpositive integers.
-/

open Asymptotics Filter
open scoped Topology

namespace GoldbachCircleToolkit.BesselJSmallArgument

/-- The analytic factor remaining after extracting the principal power from `J_ν`. -/
noncomputable def normalizedBesselJ (ν z : ℂ) : ℂ :=
  Complex.regularizedHGFun 0 {ν + 1} (-(z / 2) ^ 2)

theorem analyticAt_normalizedBesselJ (ν z : ℂ) :
    AnalyticAt ℂ (normalizedBesselJ ν) z := by
  unfold normalizedBesselJ
  fun_prop

theorem besselJ_eq_cpow_mul_normalizedBesselJ (ν z : ℂ) :
    Complex.besselJ ν z = (z / 2) ^ ν * normalizedBesselJ ν z := rfl

theorem normalizedBesselJ_zero (ν : ℂ) :
    normalizedBesselJ ν 0 = (Complex.Gamma (ν + 1))⁻¹ := by
  simp [normalizedBesselJ, Complex.regularizedHGFunCoeff, one_div]

/-- Truncation after `N` terms has remainder of order `z ^ (2 * N)` at zero.
The order `ν` is fixed, and the Gamma factors are interpreted with the regularized convention. -/
theorem normalizedBesselJ_sub_sum_isBigO (ν : ℂ) (N : ℕ) :
    (fun z : ℂ ↦ normalizedBesselJ ν z -
      ∑ k ∈ Finset.range N, (-(z / 2) ^ 2) ^ k /
        ((k.factorial : ℂ) * Complex.Gamma (ν + 1 + k))) =O[𝓝 0]
      (fun z : ℂ ↦ z ^ (2 * N)) := by
  let p := Complex.regularizedHGFunSeries 0 {ν + 1}
  have hp : HasFPowerSeriesAt (Complex.regularizedHGFun 0 {ν + 1}) p 0 := by
    change HasFPowerSeriesAt p.sum p 0
    exact (p.hasFPowerSeriesOnBall (by simp [p])).hasFPowerSeriesAt
  have harg : Tendsto (fun z : ℂ ↦ -(z / 2) ^ 2) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℂ ↦ -(z / 2) ^ 2) 0 := by fun_prop
    simpa using hc.tendsto
  have hpoly (w : ℂ) : p.partialSum N w =
      ∑ k ∈ Finset.range N, w ^ k /
        ((k.factorial : ℂ) * Complex.Gamma (ν + 1 + k)) := by
    unfold FormalMultilinearSeries.partialSum
    apply Finset.sum_congr rfl
    intro k _
    simp [p, Complex.regularizedHGFunSeries,
      Complex.regularizedHGFunCoeff, div_eq_mul_inv, mul_comm]
  obtain ⟨C, hC⟩ := isBigO_iff.mp ((hp.isBigO_sub_partialSum_pow N).comp_tendsto harg)
  refine isBigO_iff.mpr ⟨C / 2 ^ (2 * N), ?_⟩
  filter_upwards [hC] with z hz
  have hscale : ‖‖(-(z / 2) ^ 2 : ℂ)‖ ^ N‖ =
      ‖z ^ (2 * N)‖ / (2 : ℝ) ^ (2 * N) := by
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), norm_neg, ← norm_pow,
      ← pow_mul, norm_pow, norm_div, Complex.norm_ofNat, div_pow, ← norm_pow]
  simpa only [Function.comp_apply, zero_add, hpoly, normalizedBesselJ, hscale,
    mul_div_assoc, div_mul_eq_mul_div] using hz

/-- On a positive real argument, the principal power contributes exactly
`(x / 2) ^ ν.re` to the norm. The remainder bound is for each fixed order. -/
theorem besselJ_sub_sum_isBigO_nhdsGT_zero (ν : ℂ) (N : ℕ) :
    (fun x : ℝ ↦ Complex.besselJ ν x -
      ((x : ℂ) / 2) ^ ν *
        ∑ k ∈ Finset.range N, (-((x : ℂ) / 2) ^ 2) ^ k /
          ((k.factorial : ℂ) * Complex.Gamma (ν + 1 + k))) =O[𝓝[>] 0]
      (fun x : ℝ ↦ (x / 2) ^ ν.re * x ^ (2 * N)) := by
  have hcast : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    exact (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨C, hC⟩ := isBigO_iff.mp
    ((normalizedBesselJ_sub_sum_isBigO ν N).comp_tendsto hcast)
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with x hx hxpos
  have hx' : 0 < x := hxpos
  have hpow : ‖((x : ℂ) / 2) ^ ν‖ = (x / 2) ^ ν.re := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hx' (by norm_num : 0 < (2 : ℝ))) ν
  rw [besselJ_eq_cpow_mul_normalizedBesselJ, ← mul_sub, norm_mul, hpow,
    Real.norm_of_nonneg (by positivity)]
  simp only [Function.comp_apply, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx'.le] at hx
  calc
    _ ≤ (x / 2) ^ ν.re * (C * x ^ (2 * N)) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = C * ((x / 2) ^ ν.re * x ^ (2 * N)) := by ring

end GoldbachCircleToolkit.BesselJSmallArgument
