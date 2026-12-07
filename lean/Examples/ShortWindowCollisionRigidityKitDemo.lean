import GoldbachCircleToolkit.ShortWindowCollisionRigidityKit

/-!
# Demo for `ShortWindowCollisionRigidityKit`

Re-exports the two rigidity phenomena so a single `theorem` exercises both entry points
of the module at their full generality.
-/

namespace GoldbachCircleToolkit.ShortWindowCollisionRigidityDemo

open GoldbachCircleToolkit.ShortWindowCollisionRigidity

/-- Both short-window rigidity statements, packaged as one conjunction. -/
theorem short_window_collision_rigidity_demo :
    (∀ (N L : ℤ) (x y : Fin 3 → ℤ), 1 ≤ N → 0 ≤ L → 100 * L ^ 3 ≤ N →
      (∀ i, N ≤ x i ∧ x i ≤ N + L) → (∀ i, N ≤ y i ∧ y i ≤ N + L) →
      (∑ i, (x i) ^ 4 = ∑ i, (y i) ^ 4) →
      (∑ i, x i = ∑ i, y i) ∧ (∑ i, (x i) ^ 2 = ∑ i, (y i) ^ 2)) ∧
    (∀ (P : Polynomial ℤ) (N L : ℤ) (x y : Fin 3 → ℤ), P.natDegree = 3 →
      1 ≤ N → 0 ≤ L → L ≤ N → 2 * |P.coeff 2| + |P.coeff 1| ≤ N →
      (∀ i, N ≤ x i ∧ x i ≤ N + L) → (∀ i, N ≤ y i ∧ y i ≤ N + L) →
      (∑ i, P.eval (x i) = ∑ i, P.eval (y i)) →
      |N * (∑ i, x i - ∑ i, y i)| ≤ 8 * L ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro N L x y hN hL hNL hx hy heq
    exact quartic_short_window_power_sum_rigidity hN hL hNL hx hy heq
  · intro P N L x y hP hN hL hLN hNbc hx hy heq
    exact cubic_short_window_linear_defect P hP hN hL hLN hNbc hx hy heq

end GoldbachCircleToolkit.ShortWindowCollisionRigidityDemo