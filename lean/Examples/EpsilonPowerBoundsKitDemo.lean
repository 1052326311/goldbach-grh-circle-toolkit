import GoldbachCircleToolkit.EpsilonPowerBoundsKit

namespace GoldbachCircleToolkitExamples

open Filter GoldbachCircleToolkit.EpsilonPowerBounds

/-- Two independently bounded terms can have their fixed coefficients absorbed. -/
theorem epsilonPowerBoundsAddDemo (b ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      7 * (N : ℝ) ^ b + 11 * (N : ℝ) ^ b ≤ (N : ℝ) ^ (b + ε) := by
  have h := eventually_uniform_add_le_rpow
    (fun N (_ : Unit) => 7 * (N : ℝ) ^ b)
    (fun N (_ : Unit) => 11 * (N : ℝ) ^ b) b
    (fun δ hδ => (eventually_mul_rpow_le 7 b δ hδ).mono (fun _ h _ => h))
    (fun δ hδ => (eventually_mul_rpow_le 11 b δ hδ).mono (fun _ h _ => h)) ε hε
  exact h.mono (fun _ h => h ())

/-- A varying finite family may overlap; the estimate remains uniform in `a`. -/
theorem epsilonPowerBoundsUnionDemo {α : Type*} (S : Fin 3 → ℕ → α → Finset ℕ)
    (b : ℝ)
    (hS : ∀ i, ∀ δ : ℝ, 0 < δ →
      ∀ᶠ N : ℕ in atTop, ∀ a : α, ((S i N a).card : ℝ) ≤ (N : ℝ) ^ (b + δ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : α,
      (((Finset.univ : Finset (Fin 3)).biUnion (fun i => S i N a)).card : ℝ) ≤
        (N : ℝ) ^ (b + ε) := by
  exact eventually_uniform_card_biUnion_le_rpow Finset.univ S b
    (fun i _ => hS i) ε hε

end GoldbachCircleToolkitExamples
