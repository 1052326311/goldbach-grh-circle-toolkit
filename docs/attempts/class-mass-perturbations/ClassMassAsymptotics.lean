/-
Power decay of the dimension factor times the scalar Matrix Chernoff bound.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Topology

namespace ClassMassAsymptotics

/-- The paper's substituted scalar tail bound tends to zero once the
threshold times the decay exponent exceeds one. -/
theorem tendsto_dimension_mul_chernoff_envelope
    {c β A : ℝ} (hc : 0 ≤ c) (hA : 0 < A) (h : 1 < β * A) :
    Tendsto (fun x : ℝ => x * ((Real.exp 1 * c / A) * x ^ (-β)) ^ A)
      atTop (𝓝 0) := by
  have hk : 0 ≤ Real.exp 1 * c / A :=
    div_nonneg (mul_nonneg (Real.exp_pos _).le hc) hA.le
  have hlim : Tendsto
      (fun x : ℝ => (Real.exp 1 * c / A) ^ A * x ^ (-(β * A - 1)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr h)).const_mul ((Real.exp 1 * c / A) ^ A)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.mul_rpow hk (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le, neg_mul]
  calc
    _ = (Real.exp 1 * c / A) ^ A * x ^ (1 + -(β * A)) := by
      rw [show -(β * A - 1) = 1 + -(β * A) by ring]
    _ = x * ((Real.exp 1 * c / A) ^ A * x ^ (-(β * A))) := by
      rw [Real.rpow_add hx, Real.rpow_one]
      ring

end ClassMassAsymptotics
