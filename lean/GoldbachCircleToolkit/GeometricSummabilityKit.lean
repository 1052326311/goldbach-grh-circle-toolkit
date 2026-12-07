/- Copyright (c) 2026 the goldbach-grh-circle-toolkit contributors. Released under Apache-2.0. -/
import Mathlib

/-!
# Geometric domination and summability of `p`-th powers

If `|a n| ≤ C * l ^ n` for some `0 ≤ C` and `0 ≤ l < 1`, then for every exponent `p > 0`
the series `∑ |a n| ^ p` converges, with the explicit bound
`∑' n, |a n| ^ p ≤ C ^ p / (1 - l ^ p)`.

The proof compares with the geometric series `∑ (l ^ p) ^ n` and uses `l ^ p < 1` (which holds
for every `p > 0` once `0 ≤ l < 1`). A companion form takes the geometric domination as an
existential hypothesis, so that it applies to sequences only known to be dominated by *some*
geometric sequence.
-/

namespace GoldbachCircleToolkit.GeometricSummability

/-- For `0 < p`, geometric domination `|a n| ≤ C * l ^ n` with `0 ≤ l < 1` makes the series of
`p`-th powers summable. -/
theorem summable_abs_rpow_of_geometric_bound {C l : ℝ} (hC : 0 ≤ C) (hl0 : 0 ≤ l) (hl1 : l < 1)
    (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ C * l ^ n) {p : ℝ} (hp : 0 < p) :
    Summable (fun n : ℕ => |a n| ^ p) := by
  have hlp0 : (0 : ℝ) ≤ l ^ p := Real.rpow_nonneg hl0 p
  have hlp1 : l ^ p < 1 := Real.rpow_lt_one hl0 hl1 hp
  have hl : ∀ n : ℕ, (l ^ n : ℝ) ^ p = (l ^ p) ^ n := by
    intro n
    have h1 : (l ^ n : ℝ) = l ^ (n : ℝ) := by rw [Real.rpow_natCast]
    have h2 : (l ^ p) ^ n = (l ^ p) ^ (n : ℝ) := by rw [Real.rpow_natCast]
    rw [h1, h2, ← Real.rpow_mul hl0, ← Real.rpow_mul hl0]
    congr 1
    ring
  have hgeo : Summable (fun n : ℕ => C ^ p * (l ^ p) ^ n) := by
    have hb : Summable (fun n : ℕ => (l ^ p) ^ n) := summable_geometric_of_lt_one hlp0 hlp1
    exact hb.mul_left (C ^ p)
  refine Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (abs_nonneg _) p) (fun n => ?_) hgeo
  calc |a n| ^ p ≤ (C * l ^ n) ^ p := Real.rpow_le_rpow (abs_nonneg _) (ha n) hp.le
    _ = C ^ p * (l ^ n) ^ p := Real.mul_rpow hC (pow_nonneg hl0 n)
    _ = C ^ p * (l ^ p) ^ n := by rw [hl n]

/-- If `a` is dominated by *some* geometric sequence and `p > 0`, then the series of `p`-th
powers converges. This form takes the domination as an existential hypothesis, so it applies
whenever an existential geometric bound is available. -/
theorem summable_abs_rpow_of_exists_geometric_bound (a : ℕ → ℝ) {p : ℝ} (hp : 0 < p)
    (h : ∃ C l : ℝ, 0 ≤ C ∧ 0 ≤ l ∧ l < 1 ∧ ∀ n, |a n| ≤ C * l ^ n) :
    Summable (fun n : ℕ => |a n| ^ p) := by
  obtain ⟨C, l, hC, hl0, hl1, ha⟩ := h
  exact summable_abs_rpow_of_geometric_bound hC hl0 hl1 a ha hp

/-- Explicit tail bound for the series of `p`-th powers. -/
theorem tsum_abs_rpow_le {C l : ℝ} (hC : 0 ≤ C) (hl0 : 0 ≤ l) (hl1 : l < 1)
    (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ C * l ^ n) {p : ℝ} (hp : 0 < p) :
    ∑' n : ℕ, |a n| ^ p ≤ C ^ p / (1 - l ^ p) := by
  have hlp0 : (0 : ℝ) ≤ l ^ p := Real.rpow_nonneg hl0 p
  have hlp1 : l ^ p < 1 := Real.rpow_lt_one hl0 hl1 hp
  have hl : ∀ n : ℕ, (l ^ n : ℝ) ^ p = (l ^ p) ^ n := by
    intro n
    have h1 : (l ^ n : ℝ) = l ^ (n : ℝ) := by rw [Real.rpow_natCast]
    have h2 : (l ^ p) ^ n = (l ^ p) ^ (n : ℝ) := by rw [Real.rpow_natCast]
    rw [h1, h2, ← Real.rpow_mul hl0, ← Real.rpow_mul hl0]
    congr 1
    ring
  have hsum : Summable (fun n : ℕ => |a n| ^ p) :=
    summable_abs_rpow_of_geometric_bound hC hl0 hl1 a ha hp
  have hgeo : Summable (fun n : ℕ => C ^ p * (l ^ p) ^ n) := by
    have hb : Summable (fun n : ℕ => (l ^ p) ^ n) := summable_geometric_of_lt_one hlp0 hlp1
    exact hb.mul_left (C ^ p)
  have hle : ∀ n : ℕ, |a n| ^ p ≤ C ^ p * (l ^ p) ^ n := by
    intro n
    calc |a n| ^ p ≤ (C * l ^ n) ^ p := Real.rpow_le_rpow (abs_nonneg _) (ha n) hp.le
      _ = C ^ p * (l ^ n) ^ p := Real.mul_rpow hC (pow_nonneg hl0 n)
      _ = C ^ p * (l ^ p) ^ n := by rw [hl n]
  calc ∑' n : ℕ, |a n| ^ p ≤ ∑' n : ℕ, C ^ p * (l ^ p) ^ n :=
        hsum.tsum_le_tsum hle hgeo
    _ = C ^ p * ∑' n : ℕ, (l ^ p) ^ n := tsum_mul_left
    _ = C ^ p * (1 - l ^ p)⁻¹ := by rw [tsum_geometric_of_lt_one hlp0 hlp1]
    _ = C ^ p / (1 - l ^ p) := by rw [div_eq_mul_inv]


end GoldbachCircleToolkit.GeometricSummability