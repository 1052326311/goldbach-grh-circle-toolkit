/- Copyright (c) 2026 the goldbach-grh-circle-toolkit contributors. Released under Apache-2.0. -/
import Mathlib

/-!
# Overlap lengths of real intervals and truncated telescoping

For real numbers the *overlap* of the intervals `(a, b]` and `(x, y]` is the length of their
intersection, written without any measure theory as

`overlap a b x y = max 0 (min b y - max a x)`.

The module provides:

* `overlap_eq`: the overlap is the increment of the potential `t ↦ max 0 (min b t - a)`, so
  sums of overlaps telescope (`overlap_split`, `sum_overlap_eq`);
* `sum_prefix_telescope_nat`: a truncated telescoping identity for `Nat`-indexed sequences;
* `sum_fin_le`: conversion of a `Fin` initial-segment sum into a `range` sum.

These are the elementary ingredients of rearrangement and majorization arguments, where one
couples two families of intervals that each tile a common segment.
-/

namespace GoldbachCircleToolkit.IntervalOverlap

/-- Length of the intersection of the intervals `(a, b]` and `(x, y]`. -/
def overlap (a b x y : ℝ) : ℝ := max 0 (min b y - max a x)

theorem overlap_nonneg (a b x y : ℝ) : 0 ≤ overlap a b x y := le_max_left 0 _

/-- The overlap is the increment of the potential `t ↦ max 0 (min b t - a)`. -/
theorem overlap_eq (a b x y : ℝ) (hxy : x ≤ y) :
    overlap a b x y = max 0 (min b y - a) - max 0 (min b x - a) := by
  unfold overlap
  by_cases h1 : x < a
  · have hx : max a x = a := max_eq_left (le_of_lt h1)
    rw [hx]
    have hminx : min b x - a ≤ 0 := by
      have h2 : min b x ≤ x := min_le_right _ _
      linarith
    rw [max_eq_left hminx]
    ring
  · have h1' : a ≤ x := le_of_not_gt h1
    have hx : max a x = x := max_eq_right h1'
    rw [hx]
    by_cases h2 : b ≤ x
    · have hby : b ≤ y := le_trans h2 hxy
      rw [min_eq_left hby, min_eq_left h2]
      have h3 : b - x ≤ 0 := by linarith
      rw [max_eq_left h3]
      ring
    · have h2' : x < b := lt_of_not_ge h2
      rw [min_eq_right (le_of_lt h2')]
      have hxa : 0 ≤ x - a := by linarith
      rw [max_eq_right hxa]
      by_cases h3 : y ≤ b
      · rw [min_eq_right h3]
        rw [max_eq_right (by linarith : (0:ℝ) ≤ y - x),
          max_eq_right (by linarith : (0:ℝ) ≤ y - a)]
        ring
      · have h3' : b ≤ y := le_of_not_ge h3
        rw [min_eq_left h3']
        rw [max_eq_right (by linarith : (0:ℝ) ≤ b - x),
          max_eq_right (by linarith : (0:ℝ) ≤ b - a)]
        ring

/-- Overlaps add up when an interval is split in the middle. -/
theorem overlap_split (a b x y z : ℝ) (hxy : x ≤ y) (hyz : y ≤ z) :
    overlap a b x z = overlap a b x y + overlap a b y z := by
  rw [overlap_eq a b x z (le_trans hxy hyz), overlap_eq a b x y hxy, overlap_eq a b y z hyz]
  ring

/-- The overlaps of a segment with the pieces of a monotone partition add up to the length of
the segment. -/
theorem sum_overlap_eq (a b : ℝ) (hab : a ≤ b) (g : ℕ → ℝ) (hg : Monotone g) (n : ℕ)
    (h0 : g 0 ≤ a) (hn : b ≤ g n) :
    ∑ j ∈ Finset.range n, overlap a b (g j) (g (j + 1)) = b - a := by
  have hstep : ∀ j : ℕ, overlap a b (g j) (g (j + 1))
      = (max 0 (min b (g (j + 1)) - a) - max 0 (min b (g j) - a)) :=
    fun j => overlap_eq a b (g j) (g (j + 1)) (hg (Nat.le_succ j))
  rw [Finset.sum_congr rfl (fun j _ => hstep j)]
  rw [show (∑ j ∈ Finset.range n,
        (max 0 (min b (g (j + 1)) - a) - max 0 (min b (g j) - a)))
      = (max 0 (min b (g n) - a) - max 0 (min b (g 0) - a)) from
    Finset.sum_range_sub (fun t => max 0 (min b (g t) - a)) n]
  have h1 : min b (g n) = b := min_eq_left hn
  have h2 : min b (g 0) = g 0 := min_eq_right (le_trans h0 hab)
  rw [h1, h2]
  have h3 : g 0 - a ≤ 0 := by linarith
  rw [max_eq_left h3]
  have h4 : (0:ℝ) ≤ b - a := by linarith
  rw [max_eq_right h4]
  ring

/-- Summing over the `Fin` indices below `J` is summing over `range (J.val + 1)`. -/
theorem sum_fin_le {m : ℕ} (J : Fin m) (f : Fin m → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≤ J), f j
      = ∑ k ∈ Finset.range (J.val + 1), (if h : k < m then f ⟨k, h⟩ else 0) := by
  apply Finset.sum_bij (fun (j : Fin m) _ => j.val)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_range]
    have := Fin.le_def.mp hj
    omega
  · intro i hi j hj hij
    exact Fin.ext hij
  · intro k hk
    simp only [Finset.mem_range] at hk
    have hkm : k < m := by omega
    refine ⟨⟨k, hkm⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hk' : k ≤ J.val := by omega
    exact Fin.le_def.mpr (by simpa using hk')
  · intro i _
    rw [dite_eq_left i.isLt]

/-- Truncated telescoping for a `Nat`-indexed sequence, summed over an initial `Fin` segment. -/
theorem sum_prefix_telescope_nat {m : ℕ} (g : ℕ → ℝ) (J : Fin m) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≤ J), (g (j.val + 1) - g j.val)
      = g (J.val + 1) - g 0 := by
  rw [sum_fin_le J (fun j : Fin m => g (j.val + 1) - g j.val)]
  have hcongr : (∑ k ∈ Finset.range (J.val + 1),
        (if h : k < m then (g (k + 1) - g k) else 0))
      = ∑ k ∈ Finset.range (J.val + 1), (g (k + 1) - g k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k < m := by
      have := Finset.mem_range.mp hk
      omega
    rw [dite_eq_left hkm]
  rw [hcongr]
  exact Finset.sum_range_sub g (J.val + 1)

end GoldbachCircleToolkit.IntervalOverlap