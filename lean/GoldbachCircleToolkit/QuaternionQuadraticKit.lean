/- Copyright (c) 2026 the goldbach-grh-circle-toolkit contributors. Released under Apache-2.0. -/
import Mathlib

/-!
# Quadratic expressions: a quaternion `q (1 - q)` and the real parabola `a (1 - a)`

For a quaternion `q` over `ℝ`, the product `q * (1 - q)` is the quadratic expression
`q - q ^ 2`. This file records its four components in terms of those of `q`:

* `(q * (1 - q)).re = q.re * (1 - q.re) + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2`;
* `(q * (1 - q)).imI = (1 - 2 * q.re) * q.imI`, and likewise for `imJ` and `imK`.

Consequently, if `q * (1 - q)` is a real quaternion and `q.re ≠ 1/2`, then `q` itself is real.

The second half collects the one-variable facts about the parabola `a ↦ a * (1 - a)` on an
interval `(c, 1)` with `c > 1/2`: it is strictly decreasing there, so its range is exactly
`(0, c * (1 - c))`. Both halves are stated without reference to any particular application.
-/

namespace GoldbachCircleToolkit.QuaternionQuadratic

/-- The real part of the quadratic expression `q * (1 - q)`. -/
theorem re_mul_one_sub (q : Quaternion ℝ) :
    (q * (1 - q)).re = q.re * (1 - q.re) + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  simp only [Quaternion.re_mul, Quaternion.re_sub, Quaternion.re_one, Quaternion.imI_sub,
    Quaternion.imI_one, Quaternion.imJ_sub, Quaternion.imJ_one, Quaternion.imK_sub,
    Quaternion.imK_one, zero_sub]
  ring

/-- The `imI` component of `q * (1 - q)`. -/
theorem imI_mul_one_sub (q : Quaternion ℝ) :
    (q * (1 - q)).imI = (1 - 2 * q.re) * q.imI := by
  simp only [Quaternion.imI_mul, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_sub, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
    Quaternion.re_one, zero_sub]
  ring

/-- The `imJ` component of `q * (1 - q)`. -/
theorem imJ_mul_one_sub (q : Quaternion ℝ) :
    (q * (1 - q)).imJ = (1 - 2 * q.re) * q.imJ := by
  simp only [Quaternion.imJ_mul, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_sub, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
    Quaternion.re_one, zero_sub]
  ring

/-- The `imK` component of `q * (1 - q)`. -/
theorem imK_mul_one_sub (q : Quaternion ℝ) :
    (q * (1 - q)).imK = (1 - 2 * q.re) * q.imK := by
  simp only [Quaternion.imK_mul, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_sub, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
    Quaternion.re_one, zero_sub]
  ring

/-- If the `imI` component of `q * (1 - q)` vanishes and `q.re ≠ 1/2`, then `q.imI = 0`. -/
theorem imI_eq_zero_of_imI_mul_one_sub_eq_zero {q : Quaternion ℝ} (hre : q.re ≠ 1 / 2)
    (h : (q * (1 - q)).imI = 0) : q.imI = 0 := by
  have h1 : (1 - 2 * q.re) * q.imI = 0 := by rw [← imI_mul_one_sub]; exact h
  have hne : (1 - 2 * q.re) ≠ 0 := by
    intro hh
    apply hre
    linarith
  exact (mul_eq_zero.mp h1).resolve_left hne

/-- If the `imJ` component of `q * (1 - q)` vanishes and `q.re ≠ 1/2`, then `q.imJ = 0`. -/
theorem imJ_eq_zero_of_imJ_mul_one_sub_eq_zero {q : Quaternion ℝ} (hre : q.re ≠ 1 / 2)
    (h : (q * (1 - q)).imJ = 0) : q.imJ = 0 := by
  have h1 : (1 - 2 * q.re) * q.imJ = 0 := by rw [← imJ_mul_one_sub]; exact h
  have hne : (1 - 2 * q.re) ≠ 0 := by
    intro hh
    apply hre
    linarith
  exact (mul_eq_zero.mp h1).resolve_left hne

/-- If the `imK` component of `q * (1 - q)` vanishes and `q.re ≠ 1/2`, then `q.imK = 0`. -/
theorem imK_eq_zero_of_imK_mul_one_sub_eq_zero {q : Quaternion ℝ} (hre : q.re ≠ 1 / 2)
    (h : (q * (1 - q)).imK = 0) : q.imK = 0 := by
  have h1 : (1 - 2 * q.re) * q.imK = 0 := by rw [← imK_mul_one_sub]; exact h
  have hne : (1 - 2 * q.re) ≠ 0 := by
    intro hh
    apply hre
    linarith
  exact (mul_eq_zero.mp h1).resolve_left hne

/-- If `q * (1 - q)` is a real quaternion and `q.re ≠ 1/2`, then every imaginary component
of `q` vanishes (that is, `q` is a real quaternion). -/
theorem imI_imJ_imK_eq_zero_of_mul_one_sub_im_eq_zero {q : Quaternion ℝ} (hre : q.re ≠ 1 / 2)
    (hI : (q * (1 - q)).imI = 0) (hJ : (q * (1 - q)).imJ = 0)
    (hK : (q * (1 - q)).imK = 0) : q.imI = 0 ∧ q.imJ = 0 ∧ q.imK = 0 :=
  ⟨imI_eq_zero_of_imI_mul_one_sub_eq_zero hre hI,
    imJ_eq_zero_of_imJ_mul_one_sub_eq_zero hre hJ,
    imK_eq_zero_of_imK_mul_one_sub_eq_zero hre hK⟩

/-- On `(c, 1)` with `c > 1/2` the parabola `a ↦ a * (1 - a)` stays strictly below its
value at `c`. -/
theorem mul_one_sub_lt_mul_one_sub {c a : ℝ} (hc : 1 / 2 < c) (h1 : c < a) :
    a * (1 - a) < c * (1 - c) := by
  have h : c * (1 - c) - a * (1 - a) = (a - c) * (a + c - 1) := by ring
  have h3 : 0 < a - c := by linarith
  have h4 : 0 < a + c - 1 := by linarith
  nlinarith [mul_pos h3 h4]

/-- For `c > 1/2` and `0 < t < c * (1 - c)` there is `a ∈ (c, 1)` with `a * (1 - a) = t`. -/
theorem exists_mul_one_sub_eq {c t : ℝ} (hc : 1 / 2 < c) (ht0 : 0 < t) (ht : t < c * (1 - c)) :
    ∃ a : ℝ, c < a ∧ a < 1 ∧ a * (1 - a) = t := by
  have h4 : 0 < 1 - 4 * t := by nlinarith
  have h2 : (2 * c - 1) ^ 2 < 1 - 4 * t := by nlinarith
  refine ⟨(1 + Real.sqrt (1 - 4 * t)) / 2, ?_, ?_, ?_⟩
  · have hsq : Real.sqrt (1 - 4 * t) ^ 2 = 1 - 4 * t := Real.sq_sqrt (le_of_lt h4)
    have hnn : (0 : ℝ) ≤ Real.sqrt (1 - 4 * t) := Real.sqrt_nonneg _
    have hlt : 2 * c - 1 < Real.sqrt (1 - 4 * t) := by nlinarith
    linarith
  · have hsq : Real.sqrt (1 - 4 * t) ^ 2 = 1 - 4 * t := Real.sq_sqrt (le_of_lt h4)
    have hnn : (0 : ℝ) ≤ Real.sqrt (1 - 4 * t) := Real.sqrt_nonneg _
    have hlt : Real.sqrt (1 - 4 * t) < 1 := by nlinarith
    linarith
  · have hsq : Real.sqrt (1 - 4 * t) ^ 2 = 1 - 4 * t := Real.sq_sqrt (le_of_lt h4)
    nlinarith [hsq]

/-- The range of `a ↦ a * (1 - a)` on `(c, 1)` for `c > 1/2` is exactly `(0, c * (1 - c))`. -/
theorem exists_mul_one_sub_eq_iff {c t : ℝ} (hc : 1 / 2 < c) (ht0 : 0 < t) :
    (∃ a : ℝ, c < a ∧ a < 1 ∧ a * (1 - a) = t) ↔ t < c * (1 - c) := by
  constructor
  · rintro ⟨a, h1, h2, rfl⟩
    exact mul_one_sub_lt_mul_one_sub hc h1
  · intro ht
    exact exists_mul_one_sub_eq hc ht0 ht

end GoldbachCircleToolkit.QuaternionQuadratic
