/-
Copyright (c) 2026 tsui-agent. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Two degree-exact polynomial facts, extracted from a realised task solution and stated without any
Goldbach-specific input:

1. `exists_coeffs_derivative_eval_zero`: on polynomials of degree at most `K`, the linear functional
   `P ↦ P'(0)` is a linear combination of the `K + 1` evaluations at any `K + 1` distinct nodes.
   Equivalently, the node evaluations span the dual of the degree-`≤ K` polynomial space. The proof
   interpolates `P` at the nodes (Lagrange) and differentiates the interpolating polynomial.

2. `exists_markov_barrier_poly`: the sharp `K ^ 2` constant in the Markov-type inequality for
   polynomials vanishing at `0` and bounded by `E` on `[0, 1]` is attained, by the rescaled
   Chebyshev polynomial `(E / 2) * (1 - T_K (1 - 2 t))`. The sup-norm bound on `T_K` over
   `[-1, 1]` is imported from `GoldbachCircleToolkit.ChebyshevOperatorKit`.

Dependencies: Mathlib plus `GoldbachCircleToolkit.ChebyshevOperatorKit` only.
-/
import Mathlib
import GoldbachCircleToolkit.ChebyshevOperatorKit

open Polynomial

namespace GoldbachCircleToolkit.PolyDualMarkov

section Dual

/-- **Node duality for `P ↦ P'(0)`.** For `K + 1` distinct real nodes `x`, the derivative at `0` of
any polynomial of degree at most `K` is a fixed linear combination of its values at those nodes. -/
theorem exists_coeffs_derivative_eval_zero (K : ℕ) (x : Fin (K + 1) → ℝ)
    (hx : Function.Injective x) :
    ∃ c : Fin (K + 1) → ℝ, ∀ P : Polynomial ℝ, P.natDegree ≤ K →
      (Polynomial.derivative P).eval 0 = ∑ j : Fin (K + 1), c j * P.eval (x j) := by
  refine ⟨fun j => (Lagrange.basis Finset.univ x j).derivative.eval 0, ?_⟩
  intro P hP
  have hinj : Set.InjOn x (Finset.univ : Finset (Fin (K + 1))) := by
    intro a _ b _ hab
    exact hx hab
  have hdeg : P.degree < ((Finset.univ : Finset (Fin (K + 1))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hP)
  have hkey : (Polynomial.derivative P).eval 0
      = ∑ j : Fin (K + 1),
          P.eval (x j) * (Polynomial.derivative (Lagrange.basis Finset.univ x j)).eval 0 := by
    conv_lhs => rw [Lagrange.eq_interpolate (s := Finset.univ) (v := x) hinj hdeg]
    rw [Lagrange.interpolate_apply, Polynomial.derivative_sum]
    simp only [Polynomial.derivative_C_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C]
  simpa [mul_comm] using hkey

end Dual

section Barrier

/-- **The `K ^ 2` barrier is attained.** For every degree bound `K` and every `E ≥ 0` there is a
polynomial of degree at most `K`, vanishing at `0`, bounded by `E` on `[0, 1]`, whose derivative at
`0` has modulus exactly `K ^ 2 * E`. -/
theorem exists_markov_barrier_poly (K : ℕ) (E : ℝ) (hE : 0 ≤ E) :
    ∃ Q : Polynomial ℝ,
      Q.natDegree ≤ K ∧
      Q.eval 0 = 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |Q.eval t| ≤ E) ∧
      |(Polynomial.derivative Q).eval 0| = (K : ℝ) ^ 2 * E := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    refine ⟨0, ?_, ?_, ?_, ?_⟩ <;> simp [hE]
  · have hTbnd : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
        |(Polynomial.Chebyshev.T ℝ (K : ℤ)).eval y| ≤ 1 := by
      intro y hy
      have hy' : |y| ≤ 1 := abs_le.mpr hy
      exact GoldbachCircleToolkit.ChebyshevOperator.abs_chebyshevT_eval_le_one (K : ℤ) hy'
    set Tp : Polynomial ℝ :=
      (Polynomial.Chebyshev.T ℝ (K : ℤ)).comp
        (Polynomial.C (1 : ℝ) - Polynomial.C (2 : ℝ) * Polynomial.X) with hTp
    have hTpdeg : Tp.natDegree ≤ K := by
      rw [hTp]
      have hT : (Polynomial.Chebyshev.T ℝ (K : ℤ)).natDegree = K := by
        rw [Polynomial.Chebyshev.natDegree_T]
        simp
      have hinner : (Polynomial.C (1 : ℝ)
          - Polynomial.C (2 : ℝ) * Polynomial.X).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_sub_le
          (p := Polynomial.C (1 : ℝ)) (q := Polynomial.C (2 : ℝ) * Polynomial.X)) ?_
        refine max_le ?_ ?_
        · simp
        · calc (Polynomial.C (2 : ℝ) * Polynomial.X).natDegree
              ≤ Polynomial.X.natDegree := Polynomial.natDegree_C_mul_le _ _
            _ = 1 := Polynomial.natDegree_X
      calc ((Polynomial.Chebyshev.T ℝ (K : ℤ)).comp
            (Polynomial.C (1 : ℝ) - Polynomial.C (2 : ℝ) * Polynomial.X)).natDegree
          ≤ (Polynomial.Chebyshev.T ℝ (K : ℤ)).natDegree *
            (Polynomial.C (1 : ℝ) - Polynomial.C (2 : ℝ) * Polynomial.X).natDegree :=
            Polynomial.natDegree_comp_le
        _ ≤ K * 1 := by
            rw [hT]
            exact Nat.mul_le_mul_left K hinner
        _ = K := by ring
    have hTp0 : Tp.eval 0 = 1 := by
      rw [hTp, Polynomial.eval_comp]
      have : (Polynomial.C (1 : ℝ) - Polynomial.C (2 : ℝ) * Polynomial.X).eval 0 = 1 := by simp
      rw [this, Polynomial.Chebyshev.T_eval_one]
    have hTpbnd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |Tp.eval t| ≤ 1 := by
      intro t ht
      rw [hTp, Polynomial.eval_comp]
      have hy : (Polynomial.C (1 : ℝ) - Polynomial.C (2 : ℝ) * Polynomial.X).eval t = 1 - 2 * t := by
        simp
      rw [hy]
      exact hTbnd _ ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    have hderTp : (Polynomial.derivative Tp).eval 0 = -(2 * (K : ℝ) ^ 2) := by
      rw [hTp, Polynomial.derivative_comp]
      have hy : (Polynomial.C (1 : ℝ) - Polynomial.C (2 : ℝ) * Polynomial.X).eval 0 = 1 := by simp
      have hdq : (Polynomial.derivative
            (Polynomial.C (1 : ℝ) - Polynomial.C (2 : ℝ) * Polynomial.X)).eval 0 = -2 := by simp
      rw [Polynomial.eval_mul, hdq, Polynomial.eval_comp, hy,
        Polynomial.Chebyshev.derivative_T_eval_one]
      push_cast
      ring
    refine ⟨Polynomial.C (E / 2) * (1 - Tp), ?_, ?_, ?_, ?_⟩
    · have h1 : (Polynomial.C (E / 2) * (1 - Tp)).natDegree ≤ (1 - Tp).natDegree :=
        Polynomial.natDegree_C_mul_le _ _
      have h2 : (1 - Tp).natDegree ≤ max (1 : Polynomial ℝ).natDegree Tp.natDegree :=
        Polynomial.natDegree_sub_le _ _
      have h3 : max (1 : Polynomial ℝ).natDegree Tp.natDegree ≤ K := by
        rw [Polynomial.natDegree_one]
        exact max_le_iff.mpr ⟨Nat.zero_le _, hTpdeg⟩
      exact le_trans h1 (le_trans h2 h3)
    · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one, hTp0]
      ring
    · intro t ht
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one]
      have h1 : |Tp.eval t| ≤ 1 := hTpbnd t ht
      have hE2 : 0 ≤ E / 2 := by linarith
      calc |E / 2 * (1 - Tp.eval t)| = E / 2 * |1 - Tp.eval t| := by
            rw [abs_mul, abs_of_nonneg hE2]
        _ ≤ E / 2 * 2 := by
            gcongr
            calc |1 - Tp.eval t| ≤ |(1 : ℝ)| + |Tp.eval t| := abs_sub _ _
              _ ≤ 1 + 1 := by rw [abs_one]; linarith
              _ = 2 := by norm_num
        _ = E := by ring
    · have hderQ : (Polynomial.derivative
          (Polynomial.C (E / 2) * (1 - Tp))).eval 0 = E / 2 * (2 * (K : ℝ) ^ 2) := by
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
          zero_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_neg, hderTp]
        ring
      rw [hderQ, abs_of_nonneg (by positivity : (0 : ℝ) ≤ E / 2 * (2 * (K : ℝ) ^ 2))]
      ring

end Barrier

end GoldbachCircleToolkit.PolyDualMarkov
