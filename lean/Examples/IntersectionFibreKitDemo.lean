import GoldbachCircleToolkit.IntersectionFibreKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit

/-- Of the `C(6, 4) = 15` four-element subsets of `{0, …, 5}`, exactly
`C(3, 2) * C(3, 2) = 9` meet `{0, 1, 2}` in two points. -/
theorem intersectionFibreKitDemo :
    (((Finset.range 6).powersetCard 4).filter
        (fun B => (({0, 1, 2} : Finset ℕ) ∩ B).card = 2)).card = 9 := by
  have hA : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range 6 := by decide
  rw [IntersectionFibre.card_filter_powersetCard_inter_eq (Finset.range 6)
    ({0, 1, 2} : Finset ℕ) 4 2 hA (by decide)]
  decide

/-- Universe form on `Fin 6`: the same count, with `Fintype.card (Fin 6) = 6`. -/
theorem intersectionFibreKitUnivDemo :
    (((Finset.univ : Finset (Fin 6)).powersetCard 4).filter
        (fun B => (({0, 1, 2} : Finset (Fin 6)) ∩ B).card = 2)).card = 9 := by
  rw [IntersectionFibre.card_filter_powersetCard_inter_eq_univ
    ({0, 1, 2} : Finset (Fin 6)) 4 2 (by decide)]
  decide

end GoldbachCircleToolkitExamples
