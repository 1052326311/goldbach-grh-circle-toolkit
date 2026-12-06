import GoldbachCircleToolkit.PrimeTranslateOmissionsKit

namespace GoldbachCircleToolkitExamples

/-- In every 36 consecutive natural numbers, at least two numbers congruent
to one modulo four cannot be written as two plus a prime. -/
theorem omittedTranslateDemo (x : ℕ) :
    ∃ S : Finset ℕ, 2 ≤ S.card ∧ ∀ n ∈ S,
      x < n ∧ n ≤ x+36 ∧ Nat.ModEq 4 n 1 ∧ ∀ p, p.Prime → n ≠ 2+p := by
  let d : Fin 2 → ℕ := ![4,3]
  obtain ⟨S,hcard,hs⟩ := PrimeTranslateOmissions.omissions (k := 1) d (fun _ => 2)
    1 x 3 (by decide) (by decide) (by decide)
  refine ⟨S,hcard,?_⟩
  intro n hn
  obtain ⟨hl,hu,hr,hm⟩ := hs n hn
  have hprod : (∏ i, d i) = 12 := by decide
  rw [hprod] at hu
  exact ⟨hl,hu,hr,hm 0⟩

end GoldbachCircleToolkitExamples
