import Mathlib
/-!
# Short-window collision rigidity for integral cubic and quartic polynomials

This module isolates two *purely numerical* rigidity phenomena that arise in the
short-window analysis of the circle method for additive problems (Goldbach-type
equations): inside a short interval `[N, N + L]` of the integers, an exact collision
of the values of a low degree polynomial forces strong structural constraints.

## Main results

* `cubic_short_window_linear_defect` (cubic window, large linear defect dies).
  Let `P` be an integral polynomial of `natDegree = 3`, let `N >= 1`, `0 <= L <= N`
  and assume the size condition `2 * |P.coeff 2| + |P.coeff 1| <= N`.
  If `x y : Fin 3 -> Z` both take values in `[N, N + L]` and
  `sum i, P.eval (x i) = sum i, P.eval (y i)`, then
  `|N * (sum i, x i - sum i, y i)| <= 8 * L ^ 2`.

  Since `N >= 1`, this is *equivalent* to the division-shaped estimate
  `|sum i, x i - sum i, y i| <= 8 * L ^ 2 / N`; the statement is deliberately
  written in the multiplication shape because `Int` division is truncated and
  hence unsuitable for linear arithmetic. The proof also yields the sharper
  constant `15 / 2` in place of `8`, which is not recorded here.

* `quartic_short_window_linear_rigidity` (quartic window, linear part is rigid).
  Let `N >= 1`, `0 <= L` with `100 * L ^ 3 <= N`. If `x y : Fin 3 -> Z` both take
  values in `[N, N + L]` and `sum i, (x i) ^ 4 = sum i, (y i) ^ 4`, then
  `sum i, x i = sum i, y i`.

* `quartic_short_window_power_sum_rigidity` (strengthening of the previous item):
  under the same hypotheses both the first and the second power sums agree,
  `sum i, x i = sum i, y i` and `sum i, (x i) ^ 2 = sum i, (y i) ^ 2`.

  The fully rigid conclusion behind these two statements (the two triples are a
  permutation of one another, equivalently their elementary symmetric functions
  `e_1`, `e_2`, `e_3` agree) is *not* formalised here: reaching it needs the
  Newton identities to turn `h_1 = h_2 = 0` into `e_3 (u) = e_3 (v)` plus a
  matching argument for the roots of a cubic. The present file stops honestly at
  the two power sums.

## Shape of the argument

Write `u i = x i - N` and `v i = y i - N`, so that `u`, `v` take values in `[0, L]`.
Both proofs expand the equality of sums around the base point `N`, obtaining an
integer linear relation among the power-sum defects `h_k = sum i, (u i) ^ k -
sum i, (v i) ^ k`:

* cubic case: `D * h_1 + E * h_2 + a * h_3 = 0` with
  `a = P.coeff 3`, `D = 3 * a * N ^ 2 + 2 * b * N + c`, `E = 3 * a * N + b`;
  the size condition gives `|D| >= 2 * |a| * N ^ 2` and `|E| <= 4 * |a| * N`, while
  `|h_2| <= 3 * L ^ 2` and `|h_3| <= 3 * L ^ 3`;
* quartic case: `4 * N ^ 3 * h_1 + 6 * N ^ 2 * h_2 + 4 * N * h_3 + h_4 = 0` with
  `|h_k| <= 3 * L ^ k`; combined with `100 * L ^ 3 <= N` this forces
  `|h_1| < 1`, and `h_1` is an integer, hence `h_1 = 0`. With `h_1 = 0` the same
  computation gives `6 * N ^ 2 * h_2 = -(4 * N * h_3 + h_4)`, hence
  `|h_2| <= 5 / 2 * L ^ 3 / N < 1`, so `h_2 = 0` as well.

Everything is carried out over `Int` in multiplication form, so that the whole
numeric core is discharged by `nlinarith` after the necessary monotonicity and
absolute-value bookkeeping.

## Provenance

Stand-alone Mathlib-only kit, extracted from the short-window collision analysis of
the Goldbach circle-method toolkit. Every step is proved and no unproved
placeholder remains. The only foundational assumptions are the ones `Mathlib`
itself uses (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace GoldbachCircleToolkit.ShortWindowCollisionRigidity

open Finset

set_option maxHeartbeats 2000000

/-- Numeric core of the cubic short-window estimate.

For `p`, `q` ranging in `[0, L]` and an integral cubic with leading coefficient
`a != 0` whose lower coefficients satisfy `2 * |b| + |c| <= N`, an equality of the
three-term sums of the cubic values forces the linear defect to be small:
`|N * (sum p - sum q)| <= 8 * L ^ 2`. -/
theorem cubic_window_defect_core
    (a b c N L : ℤ) (ha : a ≠ 0)
    (hN : 1 ≤ N) (hL0 : 0 ≤ L) (hLN : L ≤ N)
    (hbc : 2 * |b| + |c| ≤ N)
    (p q : Fin 3 → ℤ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ L)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ L)
    (heq : ∑ i, (a * (N + p i) ^ 3 + b * (N + p i) ^ 2 + c * (N + p i))
         = ∑ i, (a * (N + q i) ^ 3 + b * (N + q i) ^ 2 + c * (N + q i))) :
    |N * (∑ i, p i - ∑ i, q i)| ≤ 8 * L ^ 2 := by
  simp only [Fin.sum_univ_three] at heq ⊢
  have hN0 : (0 : ℤ) ≤ N := by linarith
  have hA1 : 1 ≤ |a| := Int.one_le_abs ha
  have hc0 : 0 ≤ |c| := abs_nonneg c
  have h2bN : 2 * |b| ≤ N := by linarith
  have hbn : |b| ≤ |a| * N := by
    have hb0 : 0 ≤ |b| := abs_nonneg b
    nlinarith
  obtain ⟨D, hD⟩ : ∃ D : ℤ, D = 3 * a * N ^ 2 + 2 * b * N + c := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℤ, E = 3 * a * N + b := ⟨_, rfl⟩
  have hEbound : |E| ≤ 4 * |a| * N := by
    rw [hE]
    have h1 : |3 * a * N + b| ≤ |3 * a * N| + |b| := abs_add_le _ _
    have h2 : |3 * a * N| = 3 * |a| * N := by
      rw [abs_mul, abs_mul, abs_of_nonneg hN0]
      norm_num
    rw [h2] at h1
    linarith
  have hbcN : |2 * b * N + c| ≤ N ^ 2 := by
    have h2 : |2 * b * N + c| ≤ |2 * b * N| + |c| := abs_add_le _ _
    have h3 : |2 * b * N| = 2 * |b| * N := by
      rw [abs_mul, abs_mul, abs_of_nonneg hN0]
      norm_num
    rw [h3] at h2
    have hb0 : 0 ≤ |b| := abs_nonneg b
    nlinarith
  have hDbound : 2 * |a| * N ^ 2 ≤ |D| := by
    rw [hD]
    have hpz : 3 * a * N ^ 2 + (2 * b * N + c) = 3 * a * N ^ 2 + 2 * b * N + c := by ring
    have hsplit : |3 * a * N ^ 2| - |2 * b * N + c| ≤ |3 * a * N ^ 2 + 2 * b * N + c| := by
      have h := abs_add_le (3 * a * N ^ 2 + (2 * b * N + c)) (-(2 * b * N + c))
      rw [add_neg_cancel_right, abs_neg, hpz] at h
      linarith
    have h3 : |3 * a * N ^ 2| = 3 * |a| * N ^ 2 := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hN0]
      norm_num
    rw [h3] at hsplit
    have hbc0 : 0 ≤ |2 * b * N + c| := abs_nonneg _
    nlinarith
  obtain ⟨hA, hhA⟩ : ∃ t : ℤ, t = (p 0 + p 1 + p 2) - (q 0 + q 1 + q 2) := ⟨_, rfl⟩
  obtain ⟨hB, hhB⟩ : ∃ t : ℤ, t = (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) - (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨hC, hhC⟩ : ∃ t : ℤ, t = (p 0 ^ 3 + p 1 ^ 3 + p 2 ^ 3) - (q 0 ^ 3 + q 1 ^ 3 + q 2 ^ 3) :=
    ⟨_, rfl⟩
  have hp0 : 0 ≤ p 0 ∧ p 0 ≤ L := hp 0
  have hp1 : 0 ≤ p 1 ∧ p 1 ≤ L := hp 1
  have hp2 : 0 ≤ p 2 ∧ p 2 ≤ L := hp 2
  have hq0 : 0 ≤ q 0 ∧ q 0 ≤ L := hq 0
  have hq1 : 0 ≤ q 1 ∧ q 1 ≤ L := hq 1
  have hq2 : 0 ≤ q 2 ∧ q 2 ≤ L := hq 2
  have hBbd : |hB| ≤ 3 * L ^ 2 := by
    rw [hhB]
    have e0 : |p 0 ^ 2 - q 0 ^ 2| ≤ L ^ 2 := by
      have hp2' : p 0 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hp0.1 hp0.2 2
      have hq2' : q 0 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hq0.1 hq0.2 2
      have hp0' : 0 ≤ p 0 ^ 2 := pow_nonneg hp0.1 2
      have hq0' : 0 ≤ q 0 ^ 2 := pow_nonneg hq0.1 2
      rw [abs_le]
      constructor <;> linarith
    have e1 : |p 1 ^ 2 - q 1 ^ 2| ≤ L ^ 2 := by
      have hp2' : p 1 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hp1.1 hp1.2 2
      have hq2' : q 1 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hq1.1 hq1.2 2
      have hp0' : 0 ≤ p 1 ^ 2 := pow_nonneg hp1.1 2
      have hq0' : 0 ≤ q 1 ^ 2 := pow_nonneg hq1.1 2
      rw [abs_le]
      constructor <;> linarith
    have e2 : |p 2 ^ 2 - q 2 ^ 2| ≤ L ^ 2 := by
      have hp2' : p 2 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hp2.1 hp2.2 2
      have hq2' : q 2 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hq2.1 hq2.2 2
      have hp0' : 0 ≤ p 2 ^ 2 := pow_nonneg hp2.1 2
      have hq0' : 0 ≤ q 2 ^ 2 := pow_nonneg hq2.1 2
      rw [abs_le]
      constructor <;> linarith
    have hsum : (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) - (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)
        = (p 0 ^ 2 - q 0 ^ 2) + (p 1 ^ 2 - q 1 ^ 2) + (p 2 ^ 2 - q 2 ^ 2) := by ring
    rw [hsum]
    have t1 := abs_add_le (p 0 ^ 2 - q 0 ^ 2) (p 1 ^ 2 - q 1 ^ 2)
    have t2 := abs_add_le ((p 0 ^ 2 - q 0 ^ 2) + (p 1 ^ 2 - q 1 ^ 2)) (p 2 ^ 2 - q 2 ^ 2)
    linarith
  have hCbd : |hC| ≤ 3 * L ^ 3 := by
    rw [hhC]
    have e0 : |p 0 ^ 3 - q 0 ^ 3| ≤ L ^ 3 := by
      have hp3' : p 0 ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hp0.1 hp0.2 3
      have hq3' : q 0 ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hq0.1 hq0.2 3
      have hp0' : 0 ≤ p 0 ^ 3 := pow_nonneg hp0.1 3
      have hq0' : 0 ≤ q 0 ^ 3 := pow_nonneg hq0.1 3
      rw [abs_le]
      constructor <;> linarith
    have e1 : |p 1 ^ 3 - q 1 ^ 3| ≤ L ^ 3 := by
      have hp3' : p 1 ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hp1.1 hp1.2 3
      have hq3' : q 1 ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hq1.1 hq1.2 3
      have hp0' : 0 ≤ p 1 ^ 3 := pow_nonneg hp1.1 3
      have hq0' : 0 ≤ q 1 ^ 3 := pow_nonneg hq1.1 3
      rw [abs_le]
      constructor <;> linarith
    have e2 : |p 2 ^ 3 - q 2 ^ 3| ≤ L ^ 3 := by
      have hp3' : p 2 ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hp2.1 hp2.2 3
      have hq3' : q 2 ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hq2.1 hq2.2 3
      have hp0' : 0 ≤ p 2 ^ 3 := pow_nonneg hp2.1 3
      have hq0' : 0 ≤ q 2 ^ 3 := pow_nonneg hq2.1 3
      rw [abs_le]
      constructor <;> linarith
    have hsum : (p 0 ^ 3 + p 1 ^ 3 + p 2 ^ 3) - (q 0 ^ 3 + q 1 ^ 3 + q 2 ^ 3)
        = (p 0 ^ 3 - q 0 ^ 3) + (p 1 ^ 3 - q 1 ^ 3) + (p 2 ^ 3 - q 2 ^ 3) := by ring
    rw [hsum]
    have t1 := abs_add_le (p 0 ^ 3 - q 0 ^ 3) (p 1 ^ 3 - q 1 ^ 3)
    have t2 := abs_add_le ((p 0 ^ 3 - q 0 ^ 3) + (p 1 ^ 3 - q 1 ^ 3)) (p 2 ^ 3 - q 2 ^ 3)
    linarith
  have hkey : D * hA + E * hB + a * hC = 0 := by
    rw [hD, hE, hhA, hhB, hhC]
    linear_combination heq
  have ha0 : 0 ≤ |a| := abs_nonneg a
  have hstep1 : 2 * |a| * N ^ 2 * |hA| ≤ |E| * |hB| + |a| * |hC| := by
    have h0 : D * hA = -(E * hB + a * hC) := by linarith
    have h1 : |D * hA| = |E * hB + a * hC| := by rw [h0, abs_neg]
    have h2 : |D * hA| = |D| * |hA| := by rw [abs_mul]
    have h3 : |E * hB + a * hC| ≤ |E| * |hB| + |a| * |hC| := by
      have h := abs_add_le (E * hB) (a * hC)
      rw [abs_mul, abs_mul] at h
      exact h
    have hA0 : 0 ≤ |hA| := abs_nonneg hA
    have h4 : 2 * |a| * N ^ 2 * |hA| ≤ |D| * |hA| := by nlinarith
    rw [← h2] at h4
    linarith
  have hLs : (0 : ℤ) ≤ L * L := mul_nonneg hL0 hL0
  have hL3 : L ^ 3 ≤ N * L ^ 2 := by nlinarith [hLs]
  have hmaster : 2 * |a| * N ^ 2 * |hA| ≤ 15 * |a| * N * L ^ 2 := by
    have hB0 : 0 ≤ |hB| := abs_nonneg hB
    have hC0 : 0 ≤ |hC| := abs_nonneg hC
    have h4aN : 0 ≤ 4 * |a| * N := by nlinarith
    have hp2 : |E| * |hB| ≤ 4 * |a| * N * (3 * L ^ 2) := mul_le_mul hEbound hBbd hB0 h4aN
    have hp3 : |a| * |hC| ≤ |a| * (3 * L ^ 3) := mul_le_mul_of_nonneg_left hCbd ha0
    have h30 : 0 ≤ 3 * L ^ 3 := by nlinarith
    nlinarith
  have hfinal1 : 2 * |a| * N * |hA| ≤ 15 * |a| * L ^ 2 := by
    have h : N * (2 * |a| * N * |hA|) ≤ N * (15 * |a| * L ^ 2) := by
      calc N * (2 * |a| * N * |hA|) = 2 * |a| * N ^ 2 * |hA| := by ring
        _ ≤ 15 * |a| * N * L ^ 2 := hmaster
        _ = N * (15 * |a| * L ^ 2) := by ring
    exact Int.le_of_mul_le_mul_left h (by linarith)
  have hfinal2 : 2 * N * |hA| ≤ 15 * L ^ 2 := by
    have h : |a| * (2 * N * |hA|) ≤ |a| * (15 * L ^ 2) := by
      calc |a| * (2 * N * |hA|) = 2 * |a| * N * |hA| := by ring
        _ ≤ 15 * |a| * L ^ 2 := hfinal1
        _ = |a| * (15 * L ^ 2) := by ring
    exact Int.le_of_mul_le_mul_left h (by linarith)
  have hfinal3 : N * |hA| ≤ 8 * L ^ 2 := by
    have h : 2 * (N * |hA|) ≤ 2 * (8 * L ^ 2) := by
      calc 2 * (N * |hA|) = 2 * N * |hA| := by ring
        _ ≤ 15 * L ^ 2 := hfinal2
        _ ≤ 2 * (8 * L ^ 2) := by nlinarith
    exact Int.le_of_mul_le_mul_left h (by norm_num)
  have habs : |N * hA| = N * |hA| := by rw [abs_mul, abs_of_nonneg hN0]
  rw [← hhA, habs]
  exact hfinal3

/-- **Cubic short window: the large linear defect disappears.**

Let `P` be an integral cubic (`natDegree = 3`) with `2 * |P.coeff 2| + |P.coeff 1| <= N`.
If `x` and `y` both take their three values in `[N, N + L]` with `0 <= L <= N` and the
values of `P` have the same three-term sum on the two tuples, then the linear defect
satisfies `|N * (sum i, x i - sum i, y i)| <= 8 * L ^ 2`.

The multiplication shape is equivalent to the division shape `<= 8 * L ^ 2 / N`
because `N >= 1`. -/
theorem cubic_short_window_linear_defect
    (P : Polynomial ℤ) (hP : P.natDegree = 3)
    {N L : ℤ} (hN : 1 ≤ N) (hL0 : 0 ≤ L) (hLN : L ≤ N)
    (hNbc : 2 * |P.coeff 2| + |P.coeff 1| ≤ N)
    {x y : Fin 3 → ℤ}
    (hx : ∀ i, N ≤ x i ∧ x i ≤ N + L)
    (hy : ∀ i, N ≤ y i ∧ y i ≤ N + L)
    (heq : ∑ i, P.eval (x i) = ∑ i, P.eval (y i)) :
    |N * (∑ i, x i - ∑ i, y i)| ≤ 8 * L ^ 2 := by
  obtain ⟨a, b, c, d, ha, hbc, hval⟩ :
      ∃ a b c d : ℤ,
        a ≠ 0 ∧ 2 * |b| + |c| ≤ N ∧
          ∀ z : ℤ, P.eval z = a * z ^ 3 + b * z ^ 2 + c * z + d := by
    refine ⟨P.coeff 3, P.coeff 2, P.coeff 1, P.coeff 0, ?_, hNbc, ?_⟩
    · intro h3
      have h2 : P.leadingCoeff = 0 := by simp [Polynomial.leadingCoeff, hP, h3]
      have h0 : P = 0 := Polynomial.leadingCoeff_eq_zero.mp h2
      rw [h0] at hP
      simp at hP
    · intro z
      rw [Polynomial.eval_eq_sum_range' (show P.natDegree < 4 by omega) z]
      simp [Finset.sum_range_succ]
      ring
  have hstep : ∀ i : Fin 3,
      P.eval (x i) = a * (N + (x i - N)) ^ 3 + b * (N + (x i - N)) ^ 2
        + c * (N + (x i - N)) + d := by
    intro i
    rw [hval]
    ring
  have hstepy : ∀ i : Fin 3,
      P.eval (y i) = a * (N + (y i - N)) ^ 3 + b * (N + (y i - N)) ^ 2
        + c * (N + (y i - N)) + d := by
    intro i
    rw [hval]
    ring
  have hsumx : ∑ i : Fin 3, P.eval (x i)
      = (∑ i : Fin 3, (a * (N + (x i - N)) ^ 3 + b * (N + (x i - N)) ^ 2
          + c * (N + (x i - N)))) + 3 * d := by
    rw [show (∑ i : Fin 3, P.eval (x i))
        = ∑ i : Fin 3, (a * (N + (x i - N)) ^ 3 + b * (N + (x i - N)) ^ 2
            + c * (N + (x i - N)) + d) from Finset.sum_congr rfl (fun i _ => hstep i)]
    simp only [Fin.sum_univ_three]
    ring
  have hsumy : ∑ i : Fin 3, P.eval (y i)
      = (∑ i : Fin 3, (a * (N + (y i - N)) ^ 3 + b * (N + (y i - N)) ^ 2
          + c * (N + (y i - N)))) + 3 * d := by
    rw [show (∑ i : Fin 3, P.eval (y i))
        = ∑ i : Fin 3, (a * (N + (y i - N)) ^ 3 + b * (N + (y i - N)) ^ 2
            + c * (N + (y i - N)) + d) from Finset.sum_congr rfl (fun i _ => hstepy i)]
    simp only [Fin.sum_univ_three]
    ring
  have heq' : ∑ i : Fin 3, (a * (N + (x i - N)) ^ 3 + b * (N + (x i - N)) ^ 2
        + c * (N + (x i - N)))
      = ∑ i : Fin 3, (a * (N + (y i - N)) ^ 3 + b * (N + (y i - N)) ^ 2
        + c * (N + (y i - N))) := by
    have h := hsumx.symm.trans (heq.trans hsumy)
    exact add_right_cancel h
  have hp : ∀ i, 0 ≤ x i - N ∧ x i - N ≤ L := by
    intro i
    have h := hx i
    omega
  have hq : ∀ i, 0 ≤ y i - N ∧ y i - N ≤ L := by
    intro i
    have h := hy i
    omega
  have hcore :=
    cubic_window_defect_core a b c N L ha hN hL0 hLN hbc (fun i => x i - N) (fun i => y i - N)
      hp hq heq'
  have hsum_eq : ∑ i : Fin 3, (x i - N) - ∑ i : Fin 3, (y i - N)
      = ∑ i : Fin 3, x i - ∑ i : Fin 3, y i := by
    simp only [Fin.sum_univ_three]
    ring
  rwa [hsum_eq] at hcore

/-- Numeric core of the quartic short-window rigidity.

For `u`, `v` ranging in `[0, L]` and `N >= 1`, `0 <= L` with `100 * L ^ 3 <= N`,
an equality of the three-term sums of fourth powers forces equal sums. -/
theorem quartic_window_linear_rigidity_core
    (N L : ℤ) (hN : 1 ≤ N) (hL0 : 0 ≤ L) (hNL : 100 * L ^ 3 ≤ N)
    (u v : Fin 3 → ℤ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ L)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ L)
    (heq : ∑ i, (N + u i) ^ 4 = ∑ i, (N + v i) ^ 4) :
    (∑ i, u i = ∑ i, v i) ∧ (∑ i, (u i) ^ 2 = ∑ i, (v i) ^ 2) := by
  simp only [Fin.sum_univ_three] at heq ⊢
  have hN0 : (0 : ℤ) ≤ N := by linarith
  have hln : L ≤ N := by
    rcases eq_or_lt_of_le hL0 with h | h
    · linarith
    · have h1 : (1 : ℤ) ≤ L := by omega
      have hL2 : (1 : ℤ) ≤ L * L := by nlinarith
      have h3 : L ≤ L ^ 3 := by nlinarith
      nlinarith
  have hLL : L ^ 2 ≤ L ^ 3 := by
    rcases eq_or_lt_of_le hL0 with h | h
    · have h0 : L = 0 := by linarith
      rw [h0]
      norm_num
    · have h1 : (1 : ℤ) ≤ L := by omega
      nlinarith
  have hNL2 : 100 * L ^ 2 ≤ N := by nlinarith
  obtain ⟨h1, hh1⟩ : ∃ t : ℤ, t = (u 0 + u 1 + u 2) - (v 0 + v 1 + v 2) := ⟨_, rfl⟩
  obtain ⟨h2, hh2⟩ : ∃ t : ℤ, t = (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨h3, hh3⟩ : ∃ t : ℤ, t = (u 0 ^ 3 + u 1 ^ 3 + u 2 ^ 3) - (v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3) :=
    ⟨_, rfl⟩
  obtain ⟨h4, hh4⟩ : ∃ t : ℤ, t = (u 0 ^ 4 + u 1 ^ 4 + u 2 ^ 4) - (v 0 ^ 4 + v 1 ^ 4 + v 2 ^ 4) :=
    ⟨_, rfl⟩
  have hu0 : 0 ≤ u 0 ∧ u 0 ≤ L := hu 0
  have hu1 : 0 ≤ u 1 ∧ u 1 ≤ L := hu 1
  have hu2 : 0 ≤ u 2 ∧ u 2 ≤ L := hu 2
  have hv0 : 0 ≤ v 0 ∧ v 0 ≤ L := hv 0
  have hv1 : 0 ≤ v 1 ∧ v 1 ≤ L := hv 1
  have hv2 : 0 ≤ v 2 ∧ v 2 ≤ L := hv 2
  have hkey : 4 * N ^ 3 * h1 + 6 * N ^ 2 * h2 + 4 * N * h3 + h4 = 0 := by
    rw [hh1, hh2, hh3, hh4]
    linear_combination heq
  have e1 : |h1| ≤ 3 * L := by
    rw [hh1]
    have t0 : |u 0 - v 0| ≤ L := by
      rw [abs_le]; constructor <;> linarith
    have t1 : |u 1 - v 1| ≤ L := by
      rw [abs_le]; constructor <;> linarith
    have t2 : |u 2 - v 2| ≤ L := by
      rw [abs_le]; constructor <;> linarith
    have hs : (u 0 + u 1 + u 2) - (v 0 + v 1 + v 2)
        = (u 0 - v 0) + (u 1 - v 1) + (u 2 - v 2) := by ring
    rw [hs]
    have a1 := abs_add_le (u 0 - v 0) (u 1 - v 1)
    have a2 := abs_add_le ((u 0 - v 0) + (u 1 - v 1)) (u 2 - v 2)
    linarith
  have e2 : |h2| ≤ 3 * L ^ 2 := by
    rw [hh2]
    have t0 : |u 0 ^ 2 - v 0 ^ 2| ≤ L ^ 2 := by
      have hu' : u 0 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hu0.1 hu0.2 2
      have hv' : v 0 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hv0.1 hv0.2 2
      have hu'' : 0 ≤ u 0 ^ 2 := pow_nonneg hu0.1 2
      have hv'' : 0 ≤ v 0 ^ 2 := pow_nonneg hv0.1 2
      rw [abs_le]; constructor <;> linarith
    have t1 : |u 1 ^ 2 - v 1 ^ 2| ≤ L ^ 2 := by
      have hu' : u 1 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hu1.1 hu1.2 2
      have hv' : v 1 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hv1.1 hv1.2 2
      have hu'' : 0 ≤ u 1 ^ 2 := pow_nonneg hu1.1 2
      have hv'' : 0 ≤ v 1 ^ 2 := pow_nonneg hv1.1 2
      rw [abs_le]; constructor <;> linarith
    have t2 : |u 2 ^ 2 - v 2 ^ 2| ≤ L ^ 2 := by
      have hu' : u 2 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hu2.1 hu2.2 2
      have hv' : v 2 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hv2.1 hv2.2 2
      have hu'' : 0 ≤ u 2 ^ 2 := pow_nonneg hu2.1 2
      have hv'' : 0 ≤ v 2 ^ 2 := pow_nonneg hv2.1 2
      rw [abs_le]; constructor <;> linarith
    have hs : (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)
        = (u 0 ^ 2 - v 0 ^ 2) + (u 1 ^ 2 - v 1 ^ 2) + (u 2 ^ 2 - v 2 ^ 2) := by ring
    rw [hs]
    have a1 := abs_add_le (u 0 ^ 2 - v 0 ^ 2) (u 1 ^ 2 - v 1 ^ 2)
    have a2 := abs_add_le ((u 0 ^ 2 - v 0 ^ 2) + (u 1 ^ 2 - v 1 ^ 2)) (u 2 ^ 2 - v 2 ^ 2)
    linarith
  have e3 : |h3| ≤ 3 * L ^ 3 := by
    rw [hh3]
    have t0 : |u 0 ^ 3 - v 0 ^ 3| ≤ L ^ 3 := by
      have hu' : u 0 ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hu0.1 hu0.2 3
      have hv' : v 0 ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hv0.1 hv0.2 3
      have hu'' : 0 ≤ u 0 ^ 3 := pow_nonneg hu0.1 3
      have hv'' : 0 ≤ v 0 ^ 3 := pow_nonneg hv0.1 3
      rw [abs_le]; constructor <;> linarith
    have t1 : |u 1 ^ 3 - v 1 ^ 3| ≤ L ^ 3 := by
      have hu' : u 1 ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hu1.1 hu1.2 3
      have hv' : v 1 ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hv1.1 hv1.2 3
      have hu'' : 0 ≤ u 1 ^ 3 := pow_nonneg hu1.1 3
      have hv'' : 0 ≤ v 1 ^ 3 := pow_nonneg hv1.1 3
      rw [abs_le]; constructor <;> linarith
    have t2 : |u 2 ^ 3 - v 2 ^ 3| ≤ L ^ 3 := by
      have hu' : u 2 ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hu2.1 hu2.2 3
      have hv' : v 2 ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hv2.1 hv2.2 3
      have hu'' : 0 ≤ u 2 ^ 3 := pow_nonneg hu2.1 3
      have hv'' : 0 ≤ v 2 ^ 3 := pow_nonneg hv2.1 3
      rw [abs_le]; constructor <;> linarith
    have hs : (u 0 ^ 3 + u 1 ^ 3 + u 2 ^ 3) - (v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3)
        = (u 0 ^ 3 - v 0 ^ 3) + (u 1 ^ 3 - v 1 ^ 3) + (u 2 ^ 3 - v 2 ^ 3) := by ring
    rw [hs]
    have a1 := abs_add_le (u 0 ^ 3 - v 0 ^ 3) (u 1 ^ 3 - v 1 ^ 3)
    have a2 := abs_add_le ((u 0 ^ 3 - v 0 ^ 3) + (u 1 ^ 3 - v 1 ^ 3)) (u 2 ^ 3 - v 2 ^ 3)
    linarith
  have e4 : |h4| ≤ 3 * L ^ 4 := by
    rw [hh4]
    have t0 : |u 0 ^ 4 - v 0 ^ 4| ≤ L ^ 4 := by
      have hu' : u 0 ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ hu0.1 hu0.2 4
      have hv' : v 0 ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ hv0.1 hv0.2 4
      have hu'' : 0 ≤ u 0 ^ 4 := pow_nonneg hu0.1 4
      have hv'' : 0 ≤ v 0 ^ 4 := pow_nonneg hv0.1 4
      rw [abs_le]; constructor <;> linarith
    have t1 : |u 1 ^ 4 - v 1 ^ 4| ≤ L ^ 4 := by
      have hu' : u 1 ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ hu1.1 hu1.2 4
      have hv' : v 1 ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ hv1.1 hv1.2 4
      have hu'' : 0 ≤ u 1 ^ 4 := pow_nonneg hu1.1 4
      have hv'' : 0 ≤ v 1 ^ 4 := pow_nonneg hv1.1 4
      rw [abs_le]; constructor <;> linarith
    have t2 : |u 2 ^ 4 - v 2 ^ 4| ≤ L ^ 4 := by
      have hu' : u 2 ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ hu2.1 hu2.2 4
      have hv' : v 2 ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ hv2.1 hv2.2 4
      have hu'' : 0 ≤ u 2 ^ 4 := pow_nonneg hu2.1 4
      have hv'' : 0 ≤ v 2 ^ 4 := pow_nonneg hv2.1 4
      rw [abs_le]; constructor <;> linarith
    have hs : (u 0 ^ 4 + u 1 ^ 4 + u 2 ^ 4) - (v 0 ^ 4 + v 1 ^ 4 + v 2 ^ 4)
        = (u 0 ^ 4 - v 0 ^ 4) + (u 1 ^ 4 - v 1 ^ 4) + (u 2 ^ 4 - v 2 ^ 4) := by ring
    rw [hs]
    have a1 := abs_add_le (u 0 ^ 4 - v 0 ^ 4) (u 1 ^ 4 - v 1 ^ 4)
    have a2 := abs_add_le ((u 0 ^ 4 - v 0 ^ 4) + (u 1 ^ 4 - v 1 ^ 4)) (u 2 ^ 4 - v 2 ^ 4)
    linarith
  have hB1 : 4 * N ^ 3 * |h1| ≤ 33 * N ^ 2 * L ^ 2 := by
    have h0 : 4 * N ^ 3 * h1 = -(6 * N ^ 2 * h2 + 4 * N * h3 + h4) := by linarith
    have hA : |4 * N ^ 3 * h1| = |6 * N ^ 2 * h2 + 4 * N * h3 + h4| := by rw [h0, abs_neg]
    have h1a : |4 * N ^ 3 * h1| = 4 * N ^ 3 * |h1| := by
      rw [abs_mul]
      have h4N : |4 * N ^ 3| = 4 * N ^ 3 := by
        have hnn : (0 : ℤ) ≤ 4 * N ^ 3 := by nlinarith
        exact abs_of_nonneg hnn
      rw [h4N]
    rw [h1a] at hA
    have b1 : |6 * N ^ 2 * h2| ≤ 6 * N ^ 2 * (3 * L ^ 2) := by
      have h6 : |6 * N ^ 2| = 6 * N ^ 2 := by
        have hnn : (0 : ℤ) ≤ 6 * N ^ 2 := by nlinarith
        rw [abs_of_nonneg hnn]
      rw [abs_mul, h6]
      exact mul_le_mul_of_nonneg_left e2 (by nlinarith)
    have b2 : |4 * N * h3| ≤ 4 * N * (3 * L ^ 3) := by
      have h4 : |4 * N| = 4 * N := abs_of_nonneg (by linarith)
      rw [abs_mul, h4]
      exact mul_le_mul_of_nonneg_left e3 (by linarith)
    have s1 : |6 * N ^ 2 * h2 + 4 * N * h3 + h4| ≤ |6 * N ^ 2 * h2 + 4 * N * h3| + |h4| :=
      abs_add_le _ _
    have s2 : |6 * N ^ 2 * h2 + 4 * N * h3| ≤ |6 * N ^ 2 * h2| + |4 * N * h3| := abs_add_le _ _
    have hL3' : L ^ 3 ≤ N * L ^ 2 := by nlinarith
    have hNL3 : 12 * (N * L ^ 3) ≤ 12 * (N ^ 2 * L ^ 2) := by
      have h : N * L ^ 3 ≤ N * (N * L ^ 2) := mul_le_mul_of_nonneg_left hL3' hN0
      nlinarith
    have hL4 : L ^ 4 ≤ N ^ 2 * L ^ 2 := by
      have h2' : L ^ 3 * L ≤ (N * L ^ 2) * L := mul_le_mul_of_nonneg_right hL3' hL0
      have h3' : N * L ^ 3 ≤ N * (N * L ^ 2) := mul_le_mul_of_nonneg_left hL3' hN0
      calc L ^ 4 = L ^ 3 * L := by ring
        _ ≤ (N * L ^ 2) * L := h2'
        _ = N * L ^ 3 := by ring
        _ ≤ N * (N * L ^ 2) := h3'
        _ = N ^ 2 * L ^ 2 := by ring
    have h34 : 3 * L ^ 4 ≤ 3 * (N ^ 2 * L ^ 2) := by nlinarith
    have e30 : 0 ≤ 3 * L ^ 3 := by nlinarith
    nlinarith
  have hB2 : 33 * L ^ 2 < 4 * N := by
    have h100 : 100 * (33 * L ^ 2) < 100 * (4 * N) := by nlinarith
    exact (Int.mul_lt_mul_left (by norm_num : (0 : ℤ) < 100)).mp h100
  have h1z : h1 = 0 := by
    by_contra hne
    have hpos : 1 ≤ |h1| := Int.one_le_abs hne
    have hN3 : 0 ≤ 4 * N ^ 3 := by nlinarith
    have hle : 4 * N ^ 3 ≤ 33 * N ^ 2 * L ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hpos hN3
      simp only [mul_one] at h
      linarith
    have hN2pos : (0 : ℤ) < N ^ 2 := by nlinarith
    have h4N : 4 * N ≤ 33 * L ^ 2 := by
      refine Int.le_of_mul_le_mul_left ?_ hN2pos
      calc N ^ 2 * (4 * N) = 4 * N ^ 3 := by ring
        _ ≤ 33 * N ^ 2 * L ^ 2 := hle
        _ = N ^ 2 * (33 * L ^ 2) := by ring
    linarith
  have h2z : h2 = 0 := by
    have h0 : 6 * N ^ 2 * h2 = -(4 * N * h3 + h4) := by
      simp only [h1z, mul_zero, zero_add] at hkey
      linarith
    have hL4' : L ^ 4 ≤ N * L ^ 3 := by
      have h3z : (0 : ℤ) ≤ L ^ 3 := by nlinarith
      calc L ^ 4 = L ^ 3 * L := by ring
        _ ≤ L ^ 3 * N := mul_le_mul_of_nonneg_left hln h3z
        _ = N * L ^ 3 := by ring
    have habsL : |6 * N ^ 2 * h2| = 6 * N ^ 2 * |h2| := by
      rw [abs_mul]
      have h6 : |6 * N ^ 2| = 6 * N ^ 2 := by
        have hnn : (0 : ℤ) ≤ 6 * N ^ 2 := by nlinarith
        rw [abs_of_nonneg hnn]
      rw [h6]
    have he2 : |6 * N ^ 2 * h2| = |4 * N * h3 + h4| := by rw [h0, abs_neg]
    rw [habsL] at he2
    have b1' : |4 * N * h3| ≤ 4 * N * (3 * L ^ 3) := by
      have h4'' : |4 * N| = 4 * N := abs_of_nonneg (by linarith)
      rw [abs_mul, h4'']
      exact mul_le_mul_of_nonneg_left e3 (by linarith)
    have s' : |4 * N * h3 + h4| ≤ |4 * N * h3| + |h4| := abs_add_le _ _
    have hNL3' : 4 * N * (3 * L ^ 3) + 3 * L ^ 4 ≤ 15 * N * L ^ 3 := by nlinarith
    have hB' : 6 * N ^ 2 * |h2| ≤ 15 * N * L ^ 3 := by linarith
    have hB'' : 6 * N * |h2| ≤ 15 * L ^ 3 := by
      refine Int.le_of_mul_le_mul_left ?_ (by linarith : (0 : ℤ) < N)
      calc N * (6 * N * |h2|) = 6 * N ^ 2 * |h2| := by ring
        _ ≤ 15 * N * L ^ 3 := hB'
        _ = N * (15 * L ^ 3) := by ring
    have hscale : 600 * N * |h2| ≤ 15 * N := by nlinarith
    have hc1 : 600 * |h2| ≤ 15 := by
      refine Int.le_of_mul_le_mul_left ?_ (by linarith : (0 : ℤ) < N)
      calc N * (600 * |h2|) = 600 * N * |h2| := by ring
        _ ≤ 15 * N := hscale
        _ = N * 15 := by ring
    have hc2 : 600 * |h2| < 600 * 1 := by linarith
    exact Int.abs_lt_one_iff.mp ((Int.mul_lt_mul_left (by norm_num : (0 : ℤ) < 600)).mp hc2)
  constructor
  · linarith
  · linarith

/-- **Quartic short window: the linear defect is rigid.**

Let `N >= 1`, `0 <= L` with `100 * L ^ 3 <= N` (multiplication shape; equivalently
`L ^ 3 <= N / 100`). If `x` and `y` both take their three values in `[N, N + L]` and
the three fourth powers have equal sums, then the linear parts agree:
`sum i, x i = sum i, y i`. -/
theorem quartic_short_window_linear_rigidity
    {N L : ℤ} (hN : 1 ≤ N) (hL0 : 0 ≤ L) (hNL : 100 * L ^ 3 ≤ N)
    {x y : Fin 3 → ℤ}
    (hx : ∀ i, N ≤ x i ∧ x i ≤ N + L)
    (hy : ∀ i, N ≤ y i ∧ y i ≤ N + L)
    (heq : ∑ i, (x i) ^ 4 = ∑ i, (y i) ^ 4) :
    ∑ i, x i = ∑ i, y i := by
  have heq' : ∑ i : Fin 3, (N + (x i - N)) ^ 4 = ∑ i : Fin 3, (N + (y i - N)) ^ 4 := by
    rw [show (∑ i : Fin 3, (N + (x i - N)) ^ 4) = ∑ i : Fin 3, (x i) ^ 4 from
      Finset.sum_congr rfl (fun i _ => by ring)]
    rw [heq]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hu : ∀ i, 0 ≤ x i - N ∧ x i - N ≤ L := by
    intro i
    have h := hx i
    omega
  have hv : ∀ i, 0 ≤ y i - N ∧ y i - N ≤ L := by
    intro i
    have h := hy i
    omega
  have hcore := quartic_window_linear_rigidity_core N L hN hL0 hNL
    (fun i => x i - N) (fun i => y i - N) hu hv heq'
  have hsum_eq : ∑ i : Fin 3, (x i - N) = ∑ i : Fin 3, x i - 3 * N := by
    simp only [Fin.sum_univ_three]
    ring
  have hsum_eq' : ∑ i : Fin 3, (y i - N) = ∑ i : Fin 3, y i - 3 * N := by
    simp only [Fin.sum_univ_three]
    ring
  have h1' : ∑ i : Fin 3, (x i - N) = ∑ i : Fin 3, (y i - N) := hcore.1
  rw [hsum_eq, hsum_eq'] at h1'
  linarith

/-- **Quartic short window: power-sum rigidity up to order two.**

Same hypotheses as `quartic_short_window_linear_rigidity`; the conclusion is the
strengthening that both the sums and the sums of squares of the two tuples agree. -/
theorem quartic_short_window_power_sum_rigidity
    {N L : ℤ} (hN : 1 ≤ N) (hL0 : 0 ≤ L) (hNL : 100 * L ^ 3 ≤ N)
    {x y : Fin 3 → ℤ}
    (hx : ∀ i, N ≤ x i ∧ x i ≤ N + L)
    (hy : ∀ i, N ≤ y i ∧ y i ≤ N + L)
    (heq : ∑ i, (x i) ^ 4 = ∑ i, (y i) ^ 4) :
    (∑ i, x i = ∑ i, y i) ∧ (∑ i, (x i) ^ 2 = ∑ i, (y i) ^ 2) := by
  have heq' : ∑ i : Fin 3, (N + (x i - N)) ^ 4 = ∑ i : Fin 3, (N + (y i - N)) ^ 4 := by
    rw [show (∑ i : Fin 3, (N + (x i - N)) ^ 4) = ∑ i : Fin 3, (x i) ^ 4 from
      Finset.sum_congr rfl (fun i _ => by ring)]
    rw [heq]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hu : ∀ i, 0 ≤ x i - N ∧ x i - N ≤ L := by
    intro i
    have h := hx i
    omega
  have hv : ∀ i, 0 ≤ y i - N ∧ y i - N ≤ L := by
    intro i
    have h := hy i
    omega
  have hcore := quartic_window_linear_rigidity_core N L hN hL0 hNL
    (fun i => x i - N) (fun i => y i - N) hu hv heq'
  have hx1 : ∑ i : Fin 3, (x i - N) = ∑ i : Fin 3, x i - 3 * N := by
    simp only [Fin.sum_univ_three]
    ring
  have hy1 : ∑ i : Fin 3, (y i - N) = ∑ i : Fin 3, y i - 3 * N := by
    simp only [Fin.sum_univ_three]
    ring
  have hx2 : ∑ i : Fin 3, (x i - N) ^ 2
      = (∑ i : Fin 3, (x i) ^ 2) - 2 * N * (∑ i : Fin 3, x i) + 3 * N ^ 2 := by
    simp only [Fin.sum_univ_three]
    ring
  have hy2 : ∑ i : Fin 3, (y i - N) ^ 2
      = (∑ i : Fin 3, (y i) ^ 2) - 2 * N * (∑ i : Fin 3, y i) + 3 * N ^ 2 := by
    simp only [Fin.sum_univ_three]
    ring
  have h1' : ∑ i : Fin 3, (x i - N) = ∑ i : Fin 3, (y i - N) := hcore.1
  have h2' : ∑ i : Fin 3, (x i - N) ^ 2 = ∑ i : Fin 3, (y i - N) ^ 2 := hcore.2
  rw [hx1, hy1] at h1'
  rw [hx2, hy2] at h2'
  have hs : ∑ i : Fin 3, x i = ∑ i : Fin 3, y i := by linarith
  rw [hs] at h2'
  exact ⟨hs, by linarith⟩

end GoldbachCircleToolkit.ShortWindowCollisionRigidity
