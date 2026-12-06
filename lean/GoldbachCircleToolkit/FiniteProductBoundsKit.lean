/-
# Finite product bounds

Two classical product inequalities for nonnegative real weights, packaged for
`Finset`:

* `∏ (1 + a i) ≤ exp (∑ a i)` for `0 ≤ a i`;
* `∏ (1 - a i) ≤ exp (-∑ a i)` for `a i ≤ 1`;
* the Weierstrass product inequality `1 - ∑ a i ≤ ∏ (1 - a i)` for
  `0 ≤ a i ≤ 1` with `∑ a i ≤ 1`.

These are the standard comparison steps in sieve and Mertens-type estimates:
they replace a product of local factors by the exponential of the summed
exponents, and bound a product of `1 - a` factors from below by the first-order
union bound.  Mathlib has the pointwise inputs `Real.add_one_le_exp`,
`Real.one_sub_le_exp_neg` and `Real.exp_sum`, but no packaged `Finset` form.

Independently authored by @CCCAUCHY; Apache-2.0; Mathlib only.
-/
import Mathlib

namespace GoldbachCircleToolkit.FiniteProductBounds

open Finset

variable {α : Type*}

/-- **Product-to-exponential bound.** For nonnegative `a`, the product
`∏ (1 + a i)` is at most `exp (∑ a i)`. -/
theorem prod_one_add_le_exp_sum (s : Finset α) (a : α → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∏ i ∈ s, (1 + a i) ≤ Real.exp (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      have hx0 : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
      have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (Finset.mem_insert_of_mem hi)
      have ih' := ih hs0
      have h1 : 1 + a x ≤ Real.exp (a x) := by
        linarith [Real.add_one_le_exp (a x)]
      have h2 : 0 ≤ ∏ i ∈ s, (1 + a i) :=
        Finset.prod_nonneg fun i hi => by linarith [hs0 i hi]
      have h3 : 0 ≤ Real.exp (a x) := (Real.exp_pos _).le
      calc (1 + a x) * ∏ i ∈ s, (1 + a i)
          ≤ Real.exp (a x) * Real.exp (∑ i ∈ s, a i) := mul_le_mul h1 ih' h2 h3
        _ = Real.exp (a x + ∑ i ∈ s, a i) := (Real.exp_add _ _).symm

/-- **Complement product bound.** For `a i ≤ 1`, the product `∏ (1 - a i)` is at
most `exp (-∑ a i)`. -/
theorem prod_one_sub_le_exp_neg_sum (s : Finset α) (a : α → ℝ)
    (ha : ∀ i ∈ s, a i ≤ 1) :
    ∏ i ∈ s, (1 - a i) ≤ Real.exp (-∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      have hx1 : a x ≤ 1 := ha x (Finset.mem_insert_self x s)
      have hs1 : ∀ i ∈ s, a i ≤ 1 := fun i hi => ha i (Finset.mem_insert_of_mem hi)
      have ih' := ih hs1
      have h1 : 1 - a x ≤ Real.exp (-a x) := Real.one_sub_le_exp_neg (a x)
      have h2 : 0 ≤ ∏ i ∈ s, (1 - a i) :=
        Finset.prod_nonneg fun i hi => by linarith [hs1 i hi]
      have h3 : 0 ≤ Real.exp (-a x) := (Real.exp_pos _).le
      calc (1 - a x) * ∏ i ∈ s, (1 - a i)
          ≤ Real.exp (-a x) * Real.exp (-∑ i ∈ s, a i) := mul_le_mul h1 ih' h2 h3
        _ = Real.exp (-a x + -∑ i ∈ s, a i) := (Real.exp_add _ _).symm
        _ = Real.exp (-(a x + ∑ i ∈ s, a i)) := by
            congr 1
            ring

/-- **Weierstrass product inequality.** If `0 ≤ a i ≤ 1` and `∑ a i ≤ 1`, then
`1 - ∑ a i ≤ ∏ (1 - a i)`. -/
theorem one_sub_sum_le_prod_one_sub (s : Finset α) (a : α → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1)
    (hsum : ∑ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      have h0x : 0 ≤ a x := h0 x (Finset.mem_insert_self x s)
      have h1x : a x ≤ 1 := h1 x (Finset.mem_insert_self x s)
      have h0s : ∀ i ∈ s, 0 ≤ a i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      have h1s : ∀ i ∈ s, a i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
      have hsums : ∑ i ∈ s, a i ≤ 1 := by
        have h := hsum
        rw [Finset.sum_insert hx] at h
        linarith
      have ih' := ih h0s h1s hsums
      rw [Finset.sum_insert hx, Finset.prod_insert hx]
      have hstep : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤
          (1 - a x) * ∏ i ∈ s, (1 - a i) :=
        mul_le_mul_of_nonneg_left ih' (by linarith [h1x])
      have hnonneg : 0 ≤ a x * ∑ i ∈ s, a i :=
        mul_nonneg h0x (Finset.sum_nonneg h0s)
      nlinarith [hstep, hnonneg]

end GoldbachCircleToolkit.FiniteProductBounds
