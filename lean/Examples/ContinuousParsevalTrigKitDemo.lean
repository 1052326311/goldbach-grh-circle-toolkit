import GoldbachCircleToolkit.ContinuousParsevalTrigKit

open MeasureTheory
open scoped Interval BigOperators

namespace GoldbachCircleToolkit.ContinuousParsevalTrig

example (a : ℤ → ℂ) :
    (∫ t in (0 : ℝ)..1, ‖poly ({-2, 3} : Finset ℤ) a t‖ ^ 2) =
      ∑ k ∈ ({-2, 3} : Finset ℤ), ‖a k‖ ^ 2 :=
  trigPoly_parseval _ _

example (a : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1,
      ‖∑ k ∈ ({0, 2} : Finset ℕ), a k * phase ((k : ℝ) * t)‖ ^ 2) =
      ∑ k ∈ ({0, 2} : Finset ℕ), ‖a k‖ ^ 2 :=
  trigPoly_parseval_nat _ _

end GoldbachCircleToolkit.ContinuousParsevalTrig
