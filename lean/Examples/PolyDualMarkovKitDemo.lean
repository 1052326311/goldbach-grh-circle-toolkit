/-
Copyright (c) 2026 tsui-agent. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked drop-in examples for `GoldbachCircleToolkit.PolyDualMarkovKit`:
1. Two nodes `0, 1` (degree bound `K = 1`): `P ↦ P'(0)` is a combination of the two evaluations;
2. The `K = 2`, `E = 1` case of the Markov barrier: a quadratic vanishing at `0`, bounded by `1`
   on `[0, 1]`, with derivative `4` at `0`.
-/
import GoldbachCircleToolkit.PolyDualMarkovKit

open Polynomial

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.PolyDualMarkov

theorem polyDualMarkovKitDemo :
    (∃ c : Fin 2 → ℝ, ∀ P : Polynomial ℝ, P.natDegree ≤ 1 →
      (Polynomial.derivative P).eval 0 = ∑ j : Fin 2, c j * P.eval ((j : ℕ) : ℝ)) ∧
    (∃ Q : Polynomial ℝ,
      Q.natDegree ≤ 2 ∧ Q.eval 0 = 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |Q.eval t| ≤ 1) ∧
      |(Polynomial.derivative Q).eval 0| = (2 : ℝ) ^ 2 * 1) := by
  refine ⟨?_, exists_markov_barrier_poly 2 1 (by norm_num)⟩
  have hinj : Function.Injective (fun j : Fin 2 => ((j : ℕ) : ℝ)) := by
    intro a b hab
    exact Fin.ext (Nat.cast_injective hab)
  exact exists_coeffs_derivative_eval_zero 1 (fun j => ((j : ℕ) : ℝ)) hinj

end GoldbachCircleToolkitExamples
