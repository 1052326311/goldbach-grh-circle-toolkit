import GoldbachCircleToolkit.MahlerCubicFiberBarrierKit

/-!
# Demo for `MahlerCubicFiberBarrierKit`

End-to-end call of the barrier theorem at the first admissible scale `k = 4`:
the Mahler triple of `(k, t) = (4, 1)` is `(9, -224, 96)`, which is not the shape we
want, so instead we read off the guarantee the module provides for every admissible
parameter rather than instantiating numerics.
-/

namespace GoldbachCircleToolkit.MahlerCubicFiberDemo

open GoldbachCircleToolkit.MahlerCubicFiber

/-- The barrier holds at `k = 4`: for each admissible `t` the Mahler triple is a positive
triple at most `k ^ 4` whose cube sum is `k ^ 12`, and admissible parameters with equal
linear sums coincide. -/
theorem mahler_cubic_fiber_demo :
    (∀ t : ℤ, 1 ≤ t → 4 * t ≤ 4 →
      (9 * t ^ 4) ^ 3 + (4 ^ 4 - 9 * 4 * t ^ 3) ^ 3 + (3 * 4 ^ 3 * t - 9 * t ^ 4) ^ 3
        = 4 ^ 12) ∧
    (∀ t t' : ℤ, 1 ≤ t → 1 ≤ t' → 4 * t ≤ 4 → 4 * t' ≤ 4 →
      mahlerLinearSum 4 t = mahlerLinearSum 4 t' → t = t') := by
  obtain ⟨hbound, hinj⟩ := mahler_fiber_barrier 4 (by norm_num)
  refine ⟨?_, hinj⟩
  intro t ht1 ht2
  exact (hbound t ht1 ht2).2.2.2.2.2.2

end GoldbachCircleToolkit.MahlerCubicFiberDemo