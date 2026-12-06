import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# The finite binary Markov gate certificate

The word of length twelve is read as an integer from `0` to `4095`. The first
bit is fair and the switch probability is `3/16`. The computation uses integer
numerators with shared denominators and is checked by Lean's kernel.
-/

open Finset
open scoped BigOperators

namespace ClassMassBinaryGate

/-- Count switches among the lowest `n + 1` bits of a binary word. -/
def switches : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, word => (if word % 2 = word / 2 % 2 then 0 else 1) + switches n (word / 2)

theorem switches_le (n word : ℕ) : switches n word ≤ n := by
  induction n generalizing word with
  | zero => simp [switches]
  | succ n ih =>
    simp only [switches]
    split <;> have := ih (word / 2) <;> omega

/-- The probability of a word has numerator `weight word` and denominator `massDen`. -/
def weight (word : ℕ) : ℤ := 3 ^ switches 11 word * 13 ^ (11 - switches 11 word)

def massDen : ℤ := 2 * 16 ^ 11

def polyArgNum (word : ℕ) : ℤ := 3141593 * ((min word (4096 - word) : ℕ) : ℤ)

def polyArgDen : ℤ := 2048 * 10 ^ 6

/-- Common denominator for the first eight even terms of the cosine series. -/
def polyDen : ℤ := polyArgDen ^ 14 * Nat.factorial 14

private def polyTerm (a : ℤ) (k : ℕ) : ℤ :=
  (-1) ^ k * a ^ (2 * k) * polyArgDen ^ (14 - 2 * k) *
    (Nat.factorial 14 / Nat.factorial (2 * k) : ℕ)

/-- Split the sum into equal halves to bound the depth of kernel reduction. -/
private def dyadicSum {R : Type*} [Add R] (f : ℕ → R) : ℕ → ℕ → R
  | 0, start => f start
  | n + 1, start => dyadicSum f n start + dyadicSum f n (start + 2 ^ n)

private theorem dyadicSum_eq {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n start : ℕ) :
    dyadicSum f n start = ∑ k ∈ range (2 ^ n), f (start + k) := by
  induction n generalizing start with
  | zero => simp [dyadicSum]
  | succ n ih =>
    rw [dyadicSum, ih, ih, pow_succ, mul_two, sum_range_add]
    simp only [Nat.add_assoc]

def polyNum (word : ℕ) : ℤ := dyadicSum (polyTerm (polyArgNum word)) 3 0

def momentNum : ℤ := dyadicSum (fun word => weight word * polyNum word) 12 0

def momentDen : ℤ := massDen * polyDen

set_option maxRecDepth 2048 in
theorem mass_numerator_sum : ∑ word ∈ range 4096, weight word = massDen := by
  have h : dyadicSum weight 12 0 = ∑ word ∈ range 4096, weight word := by
    simpa using dyadicSum_eq weight 12 0
  rw [← h]
  decide +kernel

set_option maxRecDepth 2048 in
/-- Two rational bounds for the Taylor-polynomial expectation, before adding error. -/
theorem moment_numerator_bounds :
    503 * momentDen < 1000 * momentNum ∧ 1000 * momentNum < 507 * momentDen := by
  decide +kernel

theorem entropy_integer_bound : (16 : ℕ) ^ 16 > 2 ^ 11 * 3 ^ 3 * 13 ^ 13 := by
  decide

/-- Shannon entropy of a `3/16` switch in bits. -/
noncomputable def switchEntropy : ℝ :=
  (-(3 / 16 : ℝ) * Real.log (3 / 16) - (13 / 16 : ℝ) * Real.log (13 / 16)) / Real.log 2

theorem entropy_gt : (11 / 16 : ℝ) < switchEntropy := by
  have hpow : (2 : ℝ) ^ 11 * 3 ^ 3 * 13 ^ 13 < 16 ^ 16 := by
    exact_mod_cast entropy_integer_bound
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at hlog
  simp only [Real.log_pow, Nat.cast_ofNat] at hlog
  rw [switchEntropy, lt_div_iff₀ (Real.log_pos (by norm_num)),
    Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
  linarith

noncomputable def probability (word : ℕ) : ℝ := (weight word : ℝ) / (massDen : ℝ)

theorem probability_formula (word : ℕ) : probability word =
    (3 / 16 : ℝ) ^ switches 11 word * (13 / 16 : ℝ) ^ (11 - switches 11 word) / 2 := by
  have ht := switches_le 11 word
  rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le ht]
  simp only [probability, weight, massDen, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  ring

theorem probability_nonneg (word : ℕ) : 0 ≤ probability word := by
  rw [probability_formula]
  positivity

theorem sum_probability : ∑ word ∈ range 4096, probability word = 1 := by
  simp only [probability, ← sum_div, ← Int.cast_sum, mass_numerator_sum]
  exact div_self (by norm_num [massDen])

noncomputable def polyValue (word : ℕ) : ℝ := (polyNum word : ℝ) / (polyDen : ℝ)

theorem polynomial_expectation_eq :
    ∑ word ∈ range 4096, probability word * polyValue word =
      (momentNum : ℝ) / (momentDen : ℝ) := by
  simp only [probability, polyValue, div_mul_div_comm, ← Int.cast_mul, ← sum_div, ← Int.cast_sum]
  rw [momentDen, momentNum, dyadicSum_eq]
  simp

theorem polynomial_expectation_bounds :
    (503 / 1000 : ℝ) < ∑ word ∈ range 4096, probability word * polyValue word ∧
      ∑ word ∈ range 4096, probability word * polyValue word < (507 / 1000 : ℝ) := by
  rw [polynomial_expectation_eq]
  have hd : (0 : ℝ) < (momentDen : ℤ) := by norm_num [momentDen, massDen, polyDen, polyArgDen, Nat.factorial]
  constructor
  · rw [lt_div_iff₀ hd]
    have h : (503 : ℝ) * (momentDen : ℝ) < 1000 * (momentNum : ℝ) := by
      exact_mod_cast moment_numerator_bounds.1
    linarith
  · rw [div_lt_iff₀ hd]
    have h : (1000 : ℝ) * (momentNum : ℝ) < 507 * (momentDen : ℝ) := by
      exact_mod_cast moment_numerator_bounds.2
    linarith

private noncomputable def cosineTaylor (x : ℝ) : ℝ :=
  ∑ k ∈ range 8, (-1) ^ k * x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)

private theorem polyValue_eq_cosineTaylor (word : ℕ) :
    polyValue word = cosineTaylor ((polyArgNum word : ℝ) / (polyArgDen : ℝ)) := by
  rw [polyValue, polyNum, dyadicSum_eq, Int.cast_sum, sum_div, cosineTaylor]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k < 8 := mem_range.mp hk
  interval_cases k <;> norm_num [polyTerm, polyDen, polyArgDen, Nat.factorial] <;> ring

private theorem cosine_derivative_zero (k : ℕ) :
    iteratedDeriv k Real.cos 0 = if k % 2 = 0 then (-1) ^ (k / 2) else 0 := by
  split_ifs with hk
  · conv_lhs => rw [show k = 2 * (k / 2) by omega]
    simp [Real.iteratedDeriv_even_cos]
  · conv_lhs => rw [show k = 2 * (k / 2) + 1 by omega]
    simp

private theorem cosineTaylor_remainder (x : ℝ) (hx : 0 ≤ x) :
    |Real.cos x - cosineTaylor x| ≤ x ^ 16 / (Nat.factorial 16 : ℝ) := by
  rcases hx.eq_or_lt with rfl | hx'
  · norm_num [cosineTaylor, sum_range_succ]
  have hne : (0 : ℝ) ≠ x := hx'.ne
  have hTaylor : taylorWithinEval Real.cos 15 (Set.uIcc 0 x) 0 x = cosineTaylor x := by
    have hDeriv (k : ℕ) : iteratedDerivWithin k Real.cos (Set.uIcc 0 x) 0 =
        iteratedDeriv k Real.cos 0 :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
        Real.contDiff_cos.contDiffAt Set.left_mem_uIcc
    simp only [taylor_within_apply, hDeriv, cosine_derivative_zero, cosineTaylor, sub_zero, smul_eq_mul]
    norm_num [sum_range_succ, Nat.factorial]
    ring
  obtain ⟨y, _, hRemainder⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 15) hne Real.contDiff_cos.contDiffOn
  rw [hTaylor, sub_zero] at hRemainder
  rw [hRemainder, abs_div, abs_mul, abs_of_nonneg (pow_nonneg hx _), Nat.abs_cast]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (pow_nonneg hx _) (Real.abs_iteratedDeriv_cos_le_one 16 y))
    (by positivity)

private noncomputable def piApprox : ℝ := 3141593 / 1000000

private theorem pi_err : |Real.pi - piApprox| ≤ (1 / 1000000 : ℝ) := by
  have hlow := Real.pi_gt_d6
  have hhigh := Real.pi_lt_d6
  rw [abs_le]
  constructor <;> norm_num [piApprox] at * <;> linarith

/-- Every continuation of a twelve-bit word has approximately the same cosine. -/
theorem cosine_cell_error (word : ℕ) (hw : word < 4096) (x : ℝ)
    (hx : |x - (word : ℝ) / 4096| ≤ 1 / 4096) :
    |Real.cos (2 * Real.pi * x) - polyValue word| ≤ 1 / 500 := by
  let z : ℕ := min word (4096 - word)
  have hz : z ≤ 2048 := by dsimp [z]; omega
  have hz' : (z : ℝ) ≤ 2048 := by exact_mod_cast hz
  have hreflect : Real.cos (2 * Real.pi * ((word : ℝ) / 4096)) =
      Real.cos (2 * Real.pi * ((z : ℝ) / 4096)) := by
    by_cases hword : word ≤ 4096 - word
    · simp [z, min_eq_left hword]
    · rw [show z = 4096 - word by exact min_eq_right (by omega), Nat.cast_sub (by omega)]
      convert (Real.cos_two_pi_sub (2 * Real.pi * ((word : ℝ) / 4096))).symm using 2
      ring
  have harg : (polyArgNum word : ℝ) / (polyArgDen : ℝ) =
      2 * piApprox * ((z : ℝ) / 4096) := by
    change ((3141593 * (z : ℤ) : ℤ) : ℝ) / (polyArgDen : ℝ) = _
    rw [Int.cast_mul, Int.cast_natCast]
    norm_num [piApprox, polyArgDen]
    ring
  let a : ℝ := 2 * piApprox * ((z : ℝ) / 4096)
  have ha₀ : 0 ≤ a := by dsimp [a, piApprox]; positivity
  have ha₁ : a ≤ piApprox := by dsimp [a, piApprox]; linarith
  have hcell : |Real.cos (2 * Real.pi * x) -
      Real.cos (2 * Real.pi * ((word : ℝ) / 4096))| ≤ 2 * piApprox / 4096 := by
    refine (Real.abs_cos_sub_cos_le ..).trans ?_
    rw [show 2 * Real.pi * x - 2 * Real.pi * ((word : ℝ) / 4096) =
      (2 * Real.pi) * (x - ((word : ℝ) / 4096)) by ring, abs_mul, abs_of_nonneg (by positivity)]
    calc
      _ ≤ 2 * Real.pi * (1 / 4096) := by gcongr
      _ ≤ 2 * piApprox / 4096 := by
        have hp := Real.pi_lt_d6
        norm_num [piApprox] at hp ⊢
        linarith
  have hpi : |Real.cos (2 * Real.pi * ((z : ℝ) / 4096)) - Real.cos a| ≤ 1 / 1000000 := by
    refine (Real.abs_cos_sub_cos_le ..).trans ?_
    rw [show 2 * Real.pi * ((z : ℝ) / 4096) - a =
      (2 * ((z : ℝ) / 4096)) * (Real.pi - piApprox) by dsimp [a]; ring,
      abs_mul, abs_of_nonneg (by positivity)]
    calc
      _ ≤ 2 * ((z : ℝ) / 4096) * (1 / 1000000) := by gcongr; exact pi_err
      _ ≤ 1 / 1000000 := by linarith
  have htaylor : |Real.cos a - polyValue word| ≤ piApprox ^ 16 / (Nat.factorial 16 : ℝ) := by
    rw [polyValue_eq_cosineTaylor, harg]
    refine (cosineTaylor_remainder a ha₀).trans ?_
    gcongr
  calc
    _ ≤ |Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * ((word : ℝ) / 4096))| +
        |Real.cos (2 * Real.pi * ((word : ℝ) / 4096)) - polyValue word| := abs_sub_le _ _ _
    _ ≤ 2 * piApprox / 4096 + (1 / 1000000 + piApprox ^ 16 / (Nat.factorial 16 : ℝ)) := by
      apply add_le_add hcell
      rw [hreflect]
      exact (abs_sub_le _ (Real.cos a) _).trans (add_le_add hpi htaylor)
    _ ≤ 1 / 500 := by norm_num [piApprox, Nat.factorial]

private theorem within_expectation_error {X Y : ℝ} (h₁ : 503 / 1000 < Y)
    (h₂ : Y < 507 / 1000) (h : |X - Y| ≤ 1 / 500) :
    501 / 1000 < X ∧ X < 509 / 1000 := by
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- Bounds the average of any cell observable within the specified error of the Taylor values. -/
theorem expectation_bounds_of_error (value : ℕ → ℝ)
    (hvalue : ∀ word < 4096, |value word - polyValue word| ≤ 1 / 500) :
    (501 / 1000 : ℝ) < ∑ word ∈ range 4096, probability word * value word ∧
      ∑ word ∈ range 4096, probability word * value word < (509 / 1000 : ℝ) := by
  let x := ∑ word ∈ range 4096, probability word * value word
  let y := ∑ word ∈ range 4096, probability word * polyValue word
  have hpoly : (503 / 1000 : ℝ) < y ∧ y < 507 / 1000 := polynomial_expectation_bounds
  have herr : |x - y| ≤ 1 / 500 := by
    dsimp only [x, y]
    simp only [← sum_sub_distrib, ← mul_sub]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ word ∈ range 4096, probability word * (1 / 500) := by
        apply sum_le_sum
        intro word hw
        rw [abs_mul, abs_of_nonneg (probability_nonneg word)]
        exact mul_le_mul_of_nonneg_left (hvalue word (mem_range.mp hw)) (probability_nonneg word)
      _ = 1 / 500 := by rw [← sum_mul, sum_probability, one_mul]
  change (501 / 1000 : ℝ) < x ∧ x < 509 / 1000
  clear_value x y
  exact within_expectation_error hpoly.1 hpoly.2 herr

/-- The cosine expectation bound is uniform over the continuation chosen for each word. -/
theorem cosine_expectation_bounds (point : ℕ → ℝ)
    (hpoint : ∀ word < 4096, |point word - (word : ℝ) / 4096| ≤ 1 / 4096) :
    (501 / 1000 : ℝ) < ∑ word ∈ range 4096, probability word * Real.cos (2 * Real.pi * point word) ∧
      ∑ word ∈ range 4096, probability word * Real.cos (2 * Real.pi * point word) < (509 / 1000 : ℝ) := by
  exact expectation_bounds_of_error (fun word => Real.cos (2 * Real.pi * point word))
    (fun word hw => cosine_cell_error word hw (point word) (hpoint word hw))

noncomputable def midpointCosine (word : ℕ) : ℝ :=
  Real.cos (2 * Real.pi * (((word : ℝ) + 1 / 2) / 4096))

/-- Complementing all bits preserves the cosine measured at the cell midpoint. -/
theorem midpointCosine_complement (word : ℕ) (hw : word < 4096) :
    midpointCosine (4095 - word) = midpointCosine word := by
  rw [midpointCosine, midpointCosine, Nat.cast_sub (by omega)]
  convert Real.cos_two_pi_sub (2 * Real.pi * (((word : ℝ) + 1 / 2) / 4096)) using 2
  push_cast
  ring

theorem midpoint_expectation_bounds :
    (501 / 1000 : ℝ) < ∑ word ∈ range 4096, probability word * midpointCosine word ∧
      ∑ word ∈ range 4096, probability word * midpointCosine word < (509 / 1000 : ℝ) := by
  refine cosine_expectation_bounds (fun word => ((word : ℝ) + 1 / 2) / 4096) ?_
  intro word _
  rw [show ((word : ℝ) + 1 / 2) / 4096 - (word : ℝ) / 4096 = 1 / 8192 by ring]
  norm_num

/-- The ordered switch bits of a binary word, read from its least significant bit. -/
def switchDigits : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, word => decide (word % 2 ≠ word / 2 % 2) :: switchDigits n (word / 2)

theorem eq_or_complement_of_switchDigits_eq (n x y : ℕ) (hx : x < 2 ^ (n + 1))
    (hy : y < 2 ^ (n + 1)) (h : switchDigits n x = switchDigits n y) :
    x = y ∨ x + y + 1 = 2 ^ (n + 1) := by
  induction n generalizing x y with
  | zero =>
    change x < 2 at hx
    change y < 2 at hy
    change x = y ∨ x + y + 1 = 2
    omega
  | succ n ih =>
    simp only [switchDigits, List.cons.injEq, decide_eq_decide] at h
    rw [pow_succ] at hx hy ⊢
    rcases ih (x / 2) (y / 2) (by omega) (by omega) h.2 with heq | hcomp
    · left
      have hp := h.1
      omega
    · right
      have hp := h.1
      have heven : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ _ _
      omega

/-- The midpoint cosine depends only on the eleven internal switches of the cell. -/
theorem midpointCosine_eq_of_switchDigits_eq {x y : ℕ} (hx : x < 4096) (hy : y < 4096)
    (h : switchDigits 11 x = switchDigits 11 y) : midpointCosine x = midpointCosine y := by
  rcases eq_or_complement_of_switchDigits_eq 11 x y hx hy h with heq | hcomp
  · rw [heq]
  · rw [show x = 4095 - y by norm_num at hcomp; omega]
    exact midpointCosine_complement y hy

/-- The oscillation from a cell midpoint to any point of the cell is below `0.0008`. -/
theorem cosine_sub_midpoint_le (word : ℕ) (x : ℝ)
    (hleft : (word : ℝ) / 4096 ≤ x) (hright : x ≤ ((word : ℝ) + 1) / 4096) :
    |Real.cos (2 * Real.pi * x) - midpointCosine word| ≤ 1 / 1250 := by
  rw [midpointCosine]
  refine (Real.abs_cos_sub_cos_le ..).trans ?_
  rw [show 2 * Real.pi * x - 2 * Real.pi * (((word : ℝ) + 1 / 2) / 4096) =
    (2 * Real.pi) * (x - (((word : ℝ) + 1 / 2) / 4096)) by ring, abs_mul,
    abs_of_nonneg (by positivity)]
  have habs : |x - (((word : ℝ) + 1 / 2) / 4096)| ≤ 1 / 8192 := by
    rw [abs_le]
    constructor <;> linarith
  calc
    _ ≤ 2 * Real.pi * (1 / 8192) := by gcongr
    _ ≤ 1 / 1250 := by linarith [Real.pi_lt_four, Real.pi_lt_d6]

#print axioms mass_numerator_sum
#print axioms moment_numerator_bounds
#print axioms entropy_integer_bound
#print axioms entropy_gt
#print axioms polynomial_expectation_bounds
#print axioms cosine_expectation_bounds
#print axioms midpoint_expectation_bounds
#print axioms midpointCosine_eq_of_switchDigits_eq
#print axioms cosine_sub_midpoint_le

end ClassMassBinaryGate
