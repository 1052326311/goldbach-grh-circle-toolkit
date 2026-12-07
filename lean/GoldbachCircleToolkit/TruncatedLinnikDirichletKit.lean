import Mathlib

/-!
# TruncatedLinnikDirichletKit

General pure-Mathlib algebraic identities in the Dirichlet convolution ring
`ArithmeticFunction ℝ`, together with finite-product logarithmic binning bounds
and prime-power totient weighted conductor sums:

1. **Dirichlet logarithmic derivative** `dirichletLogDeriv`:
   linear derivation on `ArithmeticFunction ℝ` satisfying the Leibniz rule
   `dirichletLogDeriv (f * g) = dirichletLogDeriv f * g + f * dirichletLogDeriv g`
   and power rule `dirichletLogDeriv (f ^ (k + 1)) = ((k + 1 : ℕ) : ℝ) • (f ^ k * dirichletLogDeriv f)`.
2. **Support propagation** for Dirichlet convolution powers:
   if `f` vanishes below `m`, then `f ^ (k + 1)` and `dirichletLogDeriv (f ^ (k + 1))`
   vanish below `m ^ (k + 1)`.
3. **Coprime filter & Möbius convolution inverse**:
   completely multiplicative indicator `coprimeFilter W`, its Dirichlet inverse
   `coprimeFilterInv W`, and the von Mangoldt identity
   `(dirichletLogDeriv (coprimeFilter W) * coprimeFilterInv W) n = coprimeFilter W n * Λ n`.
4. **General truncated Linnik convolution identity** (exact finite-order remainder
   and support-truncated equality on `n < m ^ (K + 1)`) plus a quadratic
   **truncated sieve-splitting identity** on `n < (B + 1) ^ 2`.
5. **Product log-binning inequality** for finite families of positive reals.
6. **Prime-power totient weighted sum & average log-conductor identity** for any
   prime `p` and exponent `m`.

All results are completely general, parametric, and independent of any task-specific
constants or external repositories.
-/

namespace GoldbachCircleToolkit.TruncatedLinnikDirichlet

open scoped ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.zeta
open scoped BigOperators
open ArithmeticFunction Finset

/-! ### 0. Scalar-Convolution Helpers -/

private theorem smul_mul_dirichlet (c : ℝ) (f g : ArithmeticFunction ℝ) :
    (c • f) * g = c • (f * g) := by
  ext n
  simp only [ArithmeticFunction.mul_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

private theorem mul_smul_dirichlet (c : ℝ) (f g : ArithmeticFunction ℝ) :
    f * (c • g) = c • (f * g) := by
  rw [mul_comm, smul_mul_dirichlet, mul_comm]

/-! ### 1. Dirichlet Logarithmic Derivative -/

/-- The logarithmic derivation `D(f)(n) = f(n) * log n` on `ArithmeticFunction ℝ`. -/
noncomputable def dirichletLogDeriv (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ where
  toFun n := f n * Real.log (n : ℝ)
  map_zero' := by simp

@[simp]
theorem dirichletLogDeriv_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    dirichletLogDeriv f n = f n * Real.log (n : ℝ) :=
  rfl

@[simp]
theorem dirichletLogDeriv_zero : dirichletLogDeriv 0 = 0 := by
  ext n
  simp

@[simp]
theorem dirichletLogDeriv_one : dirichletLogDeriv 1 = 0 := by
  ext n
  by_cases hn : n = 1
  · subst hn
    simp
  · simp [hn]

theorem dirichletLogDeriv_add (f g : ArithmeticFunction ℝ) :
    dirichletLogDeriv (f + g) = dirichletLogDeriv f + dirichletLogDeriv g := by
  ext n
  simp [add_mul]

theorem dirichletLogDeriv_sub (f g : ArithmeticFunction ℝ) :
    dirichletLogDeriv (f - g) = dirichletLogDeriv f - dirichletLogDeriv g := by
  ext n
  simp [sub_mul]

theorem dirichletLogDeriv_smul (c : ℝ) (f : ArithmeticFunction ℝ) :
    dirichletLogDeriv (c • f) = c • dirichletLogDeriv f := by
  ext n
  simp [mul_assoc]

/-- Leibniz rule for the Dirichlet logarithmic derivative:
`D(f * g) = D(f) * g + f * D(g)`. -/
theorem dirichletLogDeriv_mul (f g : ArithmeticFunction ℝ) :
    dirichletLogDeriv (f * g) = dirichletLogDeriv f * g + f * dirichletLogDeriv g := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [dirichletLogDeriv_apply, add_apply,
      ArithmeticFunction.mul_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hx1 : (x.1 : ℝ) ≠ 0 := by
      have : x.1 ≠ 0 := fun h => hn (by simpa [h] using hmul.symm)
      exact Nat.cast_ne_zero.mpr this
    have hx2 : (x.2 : ℝ) ≠ 0 := by
      have : x.2 ≠ 0 := fun h => hn (by simpa [h] using hmul.symm)
      exact Nat.cast_ne_zero.mpr this
    have hlog : Real.log (n : ℝ) = Real.log (x.1 : ℝ) + Real.log (x.2 : ℝ) := by
      rw [← hmul, Nat.cast_mul, Real.log_mul hx1 hx2]
    rw [hlog]
    ring

/-- Power rule for the Dirichlet logarithmic derivative:
`D(f ^ (k + 1)) = ((k + 1 : ℕ) : ℝ) • (f ^ k * D(f))`. -/
theorem dirichletLogDeriv_pow_succ (f : ArithmeticFunction ℝ) :
    ∀ k : ℕ,
      dirichletLogDeriv (f ^ (k + 1)) =
        ((k + 1 : ℕ) : ℝ) • (f ^ k * dirichletLogDeriv f)
  | 0 => by
      simp
  | k + 1 => by
      rw [pow_succ, dirichletLogDeriv_mul, dirichletLogDeriv_pow_succ f k, smul_mul_dirichlet]
      have hcomm : f ^ k * dirichletLogDeriv f * f = f ^ (k + 1) * dirichletLogDeriv f := by
        rw [pow_succ]
        ring
      rw [hcomm]
      ext n
      simp only [add_apply, smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring

/-! ### 2. Support Propagation Under Dirichlet Convolution -/

/-- If `f` vanishes on `n < a` and `g` vanishes on `n < b`, then `f * g` vanishes on `n < a * b`. -/
theorem mul_apply_eq_zero_of_support_ge
    {f g : ArithmeticFunction ℝ} {a b : ℕ}
    (hf : ∀ d < a, f d = 0) (hg : ∀ d < b, g d = 0)
    {n : ℕ} (hn : n < a * b) :
    (f * g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
  by_cases h1 : x.1 < a
  · simp [hf x.1 h1]
  · have h1' : a ≤ x.1 := Nat.le_of_not_lt h1
    have h2 : x.2 < b := by
      by_contra h2'
      have h2'' : b ≤ x.2 := Nat.le_of_not_lt h2'
      have : a * b ≤ x.1 * x.2 := Nat.mul_le_mul h1' h2''
      omega
    simp [hg x.2 h2]

/-- If `f` vanishes on `n < m`, then `f ^ (k + 1)` vanishes on `n < m ^ (k + 1)`. -/
theorem pow_succ_apply_eq_zero_of_support_ge
    {f : ArithmeticFunction ℝ} {m : ℕ}
    (hf : ∀ d < m, f d = 0) :
    ∀ k : ℕ, ∀ n < m ^ (k + 1), (f ^ (k + 1)) n = 0
  | 0, n, hn => by
      simpa using hf n (by simpa using hn)
  | k + 1, n, hn => by
      rw [pow_succ]
      exact mul_apply_eq_zero_of_support_ge
        (fun d hd => pow_succ_apply_eq_zero_of_support_ge hf k d hd)
        hf
        (by simpa [pow_succ] using hn)

/-- If `f` vanishes on `n < m`, then `dirichletLogDeriv (f ^ (k + 1))` vanishes on `n < m ^ (k + 1)`. -/
theorem dirichletLogDeriv_pow_succ_eq_zero_of_support_ge
    {f : ArithmeticFunction ℝ} {m : ℕ}
    (hf : ∀ d < m, f d = 0) (k n : ℕ) (hn : n < m ^ (k + 1)) :
    dirichletLogDeriv (f ^ (k + 1)) n = 0 := by
  simp [dirichletLogDeriv_apply, pow_succ_apply_eq_zero_of_support_ge hf k n hn]

/-- If `f` agrees with `g` on all `d ≤ N`, then `(h * f) n = (h * g) n` for all `n ≤ N`. -/
theorem mul_apply_congr_le
    (h f g : ArithmeticFunction ℝ) {N : ℕ}
    (hfg : ∀ d ≤ N, f d = g d) {n : ℕ} (hn : n ≤ N) :
    (h * f) n = (h * g) n := by
  simp only [ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
  have hne : n ≠ 0 := (Nat.mem_divisorsAntidiagonal.mp hx).2
  have hx1_pos : 0 < x.1 := Nat.pos_of_ne_zero fun h => hne (by simpa [h] using hmul.symm)
  have hx2_le : x.2 ≤ n := by
    calc
      x.2 = 1 * x.2 := (one_mul _).symm
      _ ≤ x.1 * x.2 := Nat.mul_le_mul_right x.2 hx1_pos
      _ = n := hmul
  rw [hfg x.2 (le_trans hx2_le hn)]

/-! ### 3. Coprime Filter & Möbius Convolution Inverse -/

/-- Completely multiplicative indicator of integers coprime to `W`. -/
def coprimeFilter (W : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n ≠ 0 ∧ Nat.Coprime n W then 1 else 0
  map_zero' := by simp

/-- Dirichlet convolution inverse of `coprimeFilter W`, given by `μ(n) * coprimeFilter W n`. -/
def coprimeFilterInv (W : ℕ) : ArithmeticFunction ℝ where
  toFun n := (μ n : ℝ) * coprimeFilter W n
  map_zero' := by simp

@[simp]
theorem coprimeFilter_apply (W n : ℕ) :
    coprimeFilter W n = if n ≠ 0 ∧ Nat.Coprime n W then 1 else 0 :=
  rfl

@[simp]
theorem coprimeFilterInv_apply (W n : ℕ) :
    coprimeFilterInv W n = (μ n : ℝ) * coprimeFilter W n :=
  rfl

theorem coprimeFilter_mul_apply (W a b : ℕ) :
    coprimeFilter W (a * b) = coprimeFilter W a * coprimeFilter W b := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  simp only [coprimeFilter_apply, ha, hb, hab, ne_eq, not_false_eq_true, true_and,
    Nat.coprime_mul_iff_left]
  split_ifs <;> simp_all

/-- `coprimeFilter W * coprimeFilterInv W = 1` in `ArithmeticFunction ℝ`. -/
theorem coprimeFilter_mul_inv (W : ℕ) :
    coprimeFilter W * coprimeFilterInv W = 1 := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ArithmeticFunction.mul_apply]
    have hterm :
        ∀ x ∈ Nat.divisorsAntidiagonal n,
          coprimeFilter W x.1 * coprimeFilterInv W x.2 =
            coprimeFilter W n * (μ x.2 : ℝ) := by
      intro x hx
      have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
      rw [coprimeFilterInv_apply]
      calc
        coprimeFilter W x.1 * ((μ x.2 : ℝ) * coprimeFilter W x.2)
            = (coprimeFilter W x.1 * coprimeFilter W x.2) * (μ x.2 : ℝ) := by ring
        _ = coprimeFilter W n * (μ x.2 : ℝ) := by
            rw [← coprimeFilter_mul_apply W x.1 x.2, hmul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hmu :
        (∑ x ∈ Nat.divisorsAntidiagonal n, (μ x.2 : ℝ)) =
          ((1 : ArithmeticFunction ℝ) n) := by
      have h1 : (((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) * μ) n =
          (1 : ArithmeticFunction ℤ) n := by
        rw [ArithmeticFunction.coe_zeta_mul_moebius]
      have h2 :
          (∑ x ∈ Nat.divisorsAntidiagonal n, (μ x.2 : ℤ)) =
            (1 : ArithmeticFunction ℤ) n := by
        rw [← h1, ArithmeticFunction.mul_apply]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
        have hx1 : x.1 ≠ 0 := fun h => hn (by simpa [h] using hmul.symm)
        simp [ArithmeticFunction.zeta_apply, hx1]
      have h3 := congrArg (Int.cast (R := ℝ)) h2
      simpa [ArithmeticFunction.one_apply] using h3
    rw [hmu]
    by_cases h1 : n = 1
    · subst h1
      simp
    · simp [h1]

theorem coprimeFilterInv_mul (W : ℕ) :
    coprimeFilterInv W * coprimeFilter W = 1 := by
  rw [mul_comm]
  exact coprimeFilter_mul_inv W

/-- Pointwise von Mangoldt identity for the coprime filter:
`((dirichletLogDeriv (coprimeFilter W)) * coprimeFilterInv W) n = coprimeFilter W n * Λ n`. -/
theorem dirichletLogDeriv_coprimeFilter_mul_inv (W n : ℕ) :
    (dirichletLogDeriv (coprimeFilter W) * coprimeFilterInv W) n =
      coprimeFilter W n * Λ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ArithmeticFunction.mul_apply]
    have hterm :
        ∀ x ∈ Nat.divisorsAntidiagonal n,
          dirichletLogDeriv (coprimeFilter W) x.1 * coprimeFilterInv W x.2 =
            coprimeFilter W n * (Real.log (x.1 : ℝ) * (μ x.2 : ℝ)) := by
      intro x hx
      have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
      rw [dirichletLogDeriv_apply, coprimeFilterInv_apply]
      calc
        coprimeFilter W x.1 * Real.log (x.1 : ℝ) * ((μ x.2 : ℝ) * coprimeFilter W x.2)
            = (coprimeFilter W x.1 * coprimeFilter W x.2) *
                (Real.log (x.1 : ℝ) * (μ x.2 : ℝ)) := by ring
        _ = coprimeFilter W n * (Real.log (x.1 : ℝ) * (μ x.2 : ℝ)) := by
            rw [← coprimeFilter_mul_apply W x.1 x.2, hmul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    have hconv :
        ((ArithmeticFunction.log : ArithmeticFunction ℝ) * (μ : ArithmeticFunction ℝ)) n = Λ n := by
      rw [ArithmeticFunction.log_mul_moebius_eq_vonMangoldt]
    rw [← hconv, ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [ArithmeticFunction.log_apply]

/-! ### 4. Truncated Linnik Convolution & Quadratic Sieve-Splitting Identities -/

/-- Order-`K` truncated Linnik logarithmic series:
`L_K(A) = ∑_{k=0}^{K-1} ((-1)^k / (k + 1)) • D(A^(k + 1))`. -/
noncomputable def linnikTrunc (A : ArithmeticFunction ℝ) (K : ℕ) : ArithmeticFunction ℝ :=
  ∑ k ∈ Finset.range K,
    ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) • dirichletLogDeriv (A ^ (k + 1))

/-- Rewrites `linnikTrunc A K` as an alternating geometric sum times `D(A)`. -/
theorem linnikTrunc_eq_geom_mul_logDeriv (A : ArithmeticFunction ℝ) (K : ℕ) :
    linnikTrunc A K =
      (∑ k ∈ Finset.range K, ((-1 : ℝ) ^ k) • (A ^ k)) * dirichletLogDeriv A := by
  unfold linnikTrunc
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dirichletLogDeriv_pow_succ, smul_smul, smul_mul_dirichlet]
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ hk]

/-- Exact finite-order Linnik convolution remainder identity (valid for all `A`, `K`, and `n`):
`(1 + A) * linnikTrunc A K = D(A) - (-1)^K • (A^K * D(A))`. -/
theorem linnikTrunc_exact_remainder (A : ArithmeticFunction ℝ) :
    ∀ K : ℕ,
      (1 + A) * linnikTrunc A K =
        dirichletLogDeriv A - ((-1 : ℝ) ^ K) • (A ^ K * dirichletLogDeriv A)
  | 0 => by
      simp [linnikTrunc]
  | K + 1 => by
      have hsplit :
          linnikTrunc A (K + 1) =
            linnikTrunc A K +
              ((-1 : ℝ) ^ K / ((K + 1 : ℕ) : ℝ)) • dirichletLogDeriv (A ^ (K + 1)) := by
        simp [linnikTrunc, Finset.sum_range_succ]
      rw [hsplit, mul_add, linnikTrunc_exact_remainder A K, dirichletLogDeriv_pow_succ, smul_smul]
      have hK : ((K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [div_mul_cancel₀ _ hK]
      have hmul :
          (1 + A) * (((-1 : ℝ) ^ K) • (A ^ K * dirichletLogDeriv A)) =
            ((-1 : ℝ) ^ K) • (A ^ K * dirichletLogDeriv A) +
            ((-1 : ℝ) ^ K) • (A ^ (K + 1) * dirichletLogDeriv A) := by
        rw [add_mul, one_mul, mul_smul_dirichlet, ← mul_assoc, ← pow_succ']
      rw [hmul]
      ext n
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, pow_succ]
      ring

/-- General truncated Linnik convolution identity:
if `A` vanishes below `m`, then on `n < m ^ (K + 1)` we have
`((1 + A) * linnikTrunc A K) n = dirichletLogDeriv (1 + A) n`. -/
theorem truncated_linnik_conv_identity
    {A : ArithmeticFunction ℝ} {m : ℕ}
    (hA : ∀ d < m, A d = 0) (K n : ℕ) (hn : n < m ^ (K + 1)) :
    ((1 + A) * linnikTrunc A K) n = dirichletLogDeriv (1 + A) n := by
  rw [linnikTrunc_exact_remainder, dirichletLogDeriv_add, dirichletLogDeriv_one, zero_add]
  have hzero : (A ^ K * dirichletLogDeriv A) n = 0 := by
    have hpow := dirichletLogDeriv_pow_succ_eq_zero_of_support_ge hA K n hn
    rw [dirichletLogDeriv_pow_succ] at hpow
    simp only [smul_apply, smul_eq_mul] at hpow
    have hK : ((K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hpow).resolve_left hK
  rw [sub_apply, smul_apply, smul_eq_mul, hzero]
  ring

/-- General quadratic truncated sieve-splitting identity:
if `coprimeFilter W = S * (1 + Q)` where `S * S_inv = 1` and `Q` vanishes on `d ≤ B`,
then for every `n < (B + 1) ^ 2`,
`coprimeFilter W n * Λ n = (dirichletLogDeriv S * S_inv + dirichletLogDeriv Q) n`. -/
theorem truncated_sieve_splitting_identity
    {W B : ℕ} {S S_inv Q : ArithmeticFunction ℝ}
    (hfactor : coprimeFilter W = S * (1 + Q))
    (hSinv : S * S_inv = 1)
    (hQ : ∀ d ≤ B, Q d = 0)
    {n : ℕ} (hn : n < (B + 1) ^ 2) :
    coprimeFilter W n * Λ n =
      (dirichletLogDeriv S * S_inv + dirichletLogDeriv Q) n := by
  have hQ' : ∀ d < B + 1, Q d = 0 := fun d hd => hQ d (Nat.lt_succ_iff.mp hd)
  have hlin : ∀ d ≤ n, ((1 + Q) * dirichletLogDeriv Q) d = dirichletLogDeriv Q d := by
    intro d hd
    have hd_lt : d < (B + 1) ^ (1 + 1) := by
      simpa [pow_two] using lt_of_le_of_lt hd hn
    have h1 := truncated_linnik_conv_identity hQ' 1 d hd_lt
    simpa [linnikTrunc, dirichletLogDeriv_add, dirichletLogDeriv_one] using h1
  have hmain :
      ∀ d ≤ n,
        (coprimeFilter W * (dirichletLogDeriv S * S_inv + dirichletLogDeriv Q)) d =
          dirichletLogDeriv (coprimeFilter W) d := by
    intro d hd
    rw [hfactor, mul_add, dirichletLogDeriv_mul]
    have hterm1 :
        S * (1 + Q) * (dirichletLogDeriv S * S_inv) = dirichletLogDeriv S * (1 + Q) := by
      calc
        S * (1 + Q) * (dirichletLogDeriv S * S_inv)
            = (S * S_inv) * (dirichletLogDeriv S * (1 + Q)) := by ring
        _ = 1 * (dirichletLogDeriv S * (1 + Q)) := by rw [hSinv]
        _ = dirichletLogDeriv S * (1 + Q) := one_mul _
    rw [hterm1]
    simp only [add_apply]
    congr 1
    rw [mul_assoc]
    have hterm2 := mul_apply_congr_le S ((1 + Q) * dirichletLogDeriv Q) (dirichletLogDeriv Q) hlin hd
    have hDQ : dirichletLogDeriv (1 + Q) = dirichletLogDeriv Q := by
      rw [dirichletLogDeriv_add, dirichletLogDeriv_one, zero_add]
    rw [hDQ]
    exact hterm2
  have hconv :=
    mul_apply_congr_le (coprimeFilterInv W)
      (coprimeFilter W * (dirichletLogDeriv S * S_inv + dirichletLogDeriv Q))
      (dirichletLogDeriv (coprimeFilter W))
      hmain
      le_rfl
  have hlhs :
      (coprimeFilterInv W *
        (coprimeFilter W * (dirichletLogDeriv S * S_inv + dirichletLogDeriv Q))) n =
      (dirichletLogDeriv S * S_inv + dirichletLogDeriv Q) n := by
    rw [← mul_assoc, coprimeFilterInv_mul, one_mul]
  have hrhs :
      (coprimeFilterInv W * dirichletLogDeriv (coprimeFilter W)) n =
      coprimeFilter W n * Λ n := by
    rw [mul_comm]
    exact dirichletLogDeriv_coprimeFilter_mul_inv W n
  rw [← hrhs, ← hconv, hlhs]

/-! ### 5. Finite Product Logarithmic Binning Bounds -/

/-- Logarithmic binning inequality for a finite product of positive reals:
`∑_{i ∈ s} ⌊S log b_i⌋ ≤ S log(∏_{i ∈ s} b_i) < ∑_{i ∈ s} ⌊S log b_i⌋ + |s|`
whenever `s` is nonempty and every `b_i > 0`. -/
theorem log_binning_prod_bounds
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 < b i) (S : ℝ) :
    (∑ i ∈ s, (⌊S * Real.log (b i)⌋ : ℝ)) ≤ S * Real.log (∏ i ∈ s, b i) ∧
      S * Real.log (∏ i ∈ s, b i) <
        (∑ i ∈ s, (⌊S * Real.log (b i)⌋ : ℝ)) + (s.card : ℝ) := by
  have hlog : Real.log (∏ i ∈ s, b i) = ∑ i ∈ s, Real.log (b i) :=
    Real.log_prod fun i hi => ne_of_gt (hb i hi)
  rw [hlog, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ => Int.floor_le (S * Real.log (b i))
  · have hlt :
        ∑ i ∈ s, S * Real.log (b i) < ∑ i ∈ s, ((⌊S * Real.log (b i)⌋ : ℝ) + 1) :=
      Finset.sum_lt_sum_of_nonempty hs fun i _ => Int.lt_floor_add_one (S * Real.log (b i))
    simpa [Finset.sum_add_distrib] using hlt

/-! ### 6. Prime-Power Totient Weighted Sum & Average Log Conductor -/

/-- Weighted totient index sum over prime powers `p^1, …, p^m`:
`∑_{j=1}^m φ(p^j) * j = m * p^m - (p^m - 1) / (p - 1)`. -/
theorem prime_power_totient_weighted_sum
    {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, (Nat.totient (p ^ j) : ℝ) * (j : ℝ)) =
      (m : ℝ) * (p : ℝ) ^ m - ((p : ℝ) ^ m - 1) / ((p : ℝ) - 1) := by
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  induction m with
  | zero =>
      simp
  | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hIcc, Finset.sum_insert hnotmem, ih]
      have htot : (Nat.totient (p ^ (m + 1)) : ℝ) = (p : ℝ) ^ m * ((p : ℝ) - 1) := by
        rw [Nat.totient_prime_pow hp (Nat.succ_pos m)]
        simp only [Nat.cast_mul, Nat.cast_pow]
        rw [Nat.cast_sub hp.one_le]
        simp
      rw [htot]
      field_simp [hp1]
      push_cast
      ring

/-- Average logarithmic conductor of characters modulo `p^m`:
`(∑_{j=1}^m φ(p^j) log(p^j)) / p^m = (m - (1 - p^(-m)) / (p - 1)) * log p`. -/
noncomputable def avgLogConductorPrimePower (p m : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 m, (Nat.totient (p ^ j) : ℝ) * Real.log ((p ^ j : ℕ) : ℝ)) /
    ((p : ℝ) ^ m)

theorem avgLogConductorPrimePower_eq
    {p : ℕ} (hp : p.Prime) (m : ℕ) :
    avgLogConductorPrimePower p m =
      ((m : ℝ) - (1 - ((p : ℝ) ^ m)⁻¹) / ((p : ℝ) - 1)) * Real.log (p : ℝ) := by
  unfold avgLogConductorPrimePower
  have hlog_sum :
      (∑ j ∈ Finset.Icc 1 m, (Nat.totient (p ^ j) : ℝ) * Real.log ((p ^ j : ℕ) : ℝ)) =
        (∑ j ∈ Finset.Icc 1 m, (Nat.totient (p ^ j) : ℝ) * (j : ℝ)) * Real.log (p : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
    ring
  rw [hlog_sum, prime_power_totient_weighted_sum hp m]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpm_ne : (p : ℝ) ^ m ≠ 0 := pow_ne_zero m (ne_of_gt hp_pos)
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  field_simp [hpm_ne, hp1]

end GoldbachCircleToolkit.TruncatedLinnikDirichlet
