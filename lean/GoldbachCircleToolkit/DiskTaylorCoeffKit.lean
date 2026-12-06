/-
Copyright (c) 2026 21dora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Taylor coefficients of a holomorphic function bounded on the open unit disk.

Mathlib's `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le` (Cauchy's estimate)
assumes the function is bounded on the *sphere* of radius `R` and continuous on the closure of
the ball. Here only boundedness on the *open* ball is assumed; passing to the limit `r → 1`
recovers the same coefficient bound. The packaged form below gives a power series all of whose
coefficients are bounded by `M`, which is the shape needed by tempered / coefficient-bound
arguments.
-/
import Mathlib

open Complex

namespace GoldbachCircleToolkit.DiskTaylorCoeff

/-- A function holomorphic on the open unit ball is holomorphic on any strictly smaller open
ball and continuous on its closure. -/
theorem diffContOnCl_of_ball {f : ℂ → ℂ} {R : ℝ} (hR0 : 0 < R) (hR : R < 1)
    (hd : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) :
    DiffContOnCl ℂ f (Metric.ball (0 : ℂ) R) := by
  refine ⟨hd.mono ?_, ?_⟩
  · intro z hz
    exact Metric.ball_subset_ball hR.le hz
  · have hsub : closure (Metric.ball (0 : ℂ) R) ⊆ Metric.ball (0 : ℂ) 1 := by
      rw [closure_ball (0 : ℂ) (ne_of_gt hR0)]
      exact Metric.closedBall_subset_ball hR
    exact (hd.continuousOn).mono hsub

/-- **Cauchy's estimate from open-ball boundedness.** If `f` is holomorphic on the open unit ball
and `‖f z‖ ≤ M` there, then `‖iteratedDeriv m f 0‖ ≤ m! * M`. -/
theorem norm_iteratedDeriv_le_of_bounded_unitBall {f : ℂ → ℂ} {M : ℝ} (m : ℕ)
    (hd : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M) :
    ‖iteratedDeriv m f 0‖ ≤ (m.factorial : ℝ) * M := by
  have hkey : ∀ R : ℝ, 0 < R → R < 1 → ‖iteratedDeriv m f 0‖ ≤ (m.factorial : ℝ) * M / R ^ m := by
    intro R hR0 hR1
    have hC : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ M := by
      intro z hz
      apply hb z
      have hzR : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      rw [Metric.mem_ball, dist_zero_right, hzR]
      exact hR1
    exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      (F := ℂ) m hR0 (diffContOnCl_of_ball hR0 hR1 hd) hC
  have hcont : ContinuousAt (fun R : ℝ => (m.factorial : ℝ) * M / R ^ m) 1 := by
    apply ContinuousAt.div continuousAt_const (continuousAt_id.pow m)
    simp
  have htend : Filter.Tendsto (fun R : ℝ => (m.factorial : ℝ) * M / R ^ m)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds ((m.factorial : ℝ) * M)) := by
    have h1 : (m.factorial : ℝ) * M / (1 : ℝ) ^ m = (m.factorial : ℝ) * M := by simp
    have h2 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    rwa [h1] at h2
  have hpos : ∀ᶠ R : ℝ in nhdsWithin (1 : ℝ) (Set.Iio 1), 0 < R :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_
  filter_upwards [self_mem_nhdsWithin, hpos] with R hR hR0
  exact hkey R hR0 hR
/-- **Main result.** A function holomorphic on the open unit ball and bounded there by `M` has a
power series all of whose coefficients are bounded by `M`, converging to it on the whole ball. -/
theorem exists_powerSeries_of_bounded_unitBall {f : ℂ → ℂ} {M : ℝ}
    (hd : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M) :
    ∃ P : PowerSeries ℂ, (∀ m : ℕ, ‖PowerSeries.coeff m P‖ ≤ M) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun m : ℕ => PowerSeries.coeff m P * z ^ m) (f z) := by
  refine ⟨PowerSeries.mk (fun m => (m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0), ?_, ?_⟩
  · intro m
    rw [PowerSeries.coeff_mk]
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hb' := norm_iteratedDeriv_le_of_bounded_unitBall m hd hb
    have hnorm : ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0‖
        = (m.factorial : ℝ)⁻¹ * ‖iteratedDeriv m f 0‖ := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
    rw [hnorm]
    calc (m.factorial : ℝ)⁻¹ * ‖iteratedDeriv m f 0‖
        ≤ (m.factorial : ℝ)⁻¹ * ((m.factorial : ℝ) * M) := by
          apply mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = M := by
          rw [inv_mul_eq_div]
          field_simp
  · intro z hz
    have h := Complex.hasSum_taylorSeries_on_ball (c := (0 : ℂ)) (r := 1) (f := f) hd hz
    have hfun : (fun m : ℕ => PowerSeries.coeff m
        (PowerSeries.mk (fun m => (m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0)) * z ^ m)
        = fun m : ℕ => (m.factorial : ℂ)⁻¹ • (z - 0) ^ m • iteratedDeriv m f 0 := by
      funext m
      rw [PowerSeries.coeff_mk, sub_zero, smul_eq_mul, smul_eq_mul]
      ring
    rw [hfun]
    exact h

end GoldbachCircleToolkit.DiskTaylorCoeff
