import GoldbachCircleToolkit.IntervalOverlapKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.IntervalOverlap

/-- The overlaps of the two unit pieces of `[0, 2]` with the segment `(0, 1]` add up to its
length. -/
theorem intervalOverlapPartitionDemo :
    ∑ j ∈ Finset.range 2, overlap 0 1 ((j : ℝ)) ((j : ℝ) + 1) = 1 := by
  have h := sum_overlap_eq (a := 0) (b := 1) (by norm_num)
    (fun j : ℕ => (j : ℝ)) (by intro i j hij; exact Nat.cast_le.mpr hij) 2 (by norm_num) (by norm_num)
  simpa using h

/-- A concrete numeric value of the overlap. -/
theorem intervalOverlapValueDemo : overlap (1 / 2) 2 (1 / 4) 3 = 3 / 2 := by
  unfold overlap
  norm_num

/-- The telescoping form on a concrete triple. -/
theorem intervalOverlapTelescopeDemo : overlap 0 2 (1 / 2 : ℝ) (3 / 2 : ℝ) = 1 := by
  have h := overlap_eq (0 : ℝ) 2 (1 / 2 : ℝ) (3 / 2 : ℝ) (by norm_num)
  rw [h]
  norm_num

end GoldbachCircleToolkitExamples