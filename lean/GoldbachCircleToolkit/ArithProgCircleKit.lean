/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 toolkit for arithmetic-progression circle-method problems
(e.g., Goldbach representations with primes in prescribed residue classes mod q).
Depends ONLY on Mathlib and GoldbachCircleToolkit modules
(zero external axioms; strictly [propext, Classical.choice, Quot.sound]).
Static-guard clean: no double quotes, no guillemets, no percent operator.
-/
import Mathlib
import GoldbachCircleToolkit.AnalyticTricksKit
import GoldbachCircleToolkit.VinogradovReciprocalKit
import GoldbachCircleToolkit.PlancherelMellinPrimeKit

section ArithProgCircleKitSection

open MeasureTheory AddCircle Finset ArithmeticFunction
open scoped BigOperators Classical

namespace GoldbachCircleToolkit

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ## Section 1: Arithmetic-Progression Geometric Sums (Residue-Class Independence) -/

/-- Geometric exponential sum along the arithmetic progression `q * j + a` for `0 ≤ j < M`
evaluated at `t : AddCircle 1`. -/
noncomputable def apGeomSum (q a M : ℕ) (t : AddCircle (1 : ℝ)) : ℂ :=
  ∑ j ∈ range M, (fourier ((q * j + a : ℕ) : ℤ) t : ℂ)

/-- Scaling identity: `fourier q t = fourier 1 (q • t)` on `AddCircle 1`. -/
theorem fourier_nat_eq_fourier_one_nsmul (q : ℕ) (t : AddCircle (1 : ℝ)) :
    (fourier (q : ℤ) t : ℂ) = (fourier 1 (q • t) : ℂ) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, fourier_coe_apply, fourier_coe_apply]
  congr 1
  push_cast
  ring

/-- Exact power expansion of `fourier ((q * j + a : ℕ) : ℤ) t` isolating the residue phase
`fourier (a : ℤ) t` from the step phase `fourier 1 (q • t)`. -/
theorem fourier_ap_term (q a j : ℕ) (t : AddCircle (1 : ℝ)) :
    (fourier ((q * j + a : ℕ) : ℤ) t : ℂ) =
      (fourier (a : ℤ) t : ℂ) * (fourier 1 (q • t) : ℂ) ^ j := by
  have hpow : (fourier ((q * j : ℕ) : ℤ) t : ℂ) = (fourier (q : ℤ) t : ℂ) ^ j := by
    induction j with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Nat.cast_add, fourier_add, ih, pow_succ]
  have hadd : (fourier ((q * j + a : ℕ) : ℤ) t : ℂ) =
      (fourier ((q * j : ℕ) : ℤ) t : ℂ) * (fourier (a : ℤ) t : ℂ) := by
    rw [Nat.cast_add, fourier_add]
  rw [hadd, hpow, fourier_nat_eq_fourier_one_nsmul, mul_comm]

/-- The norm of `apGeomSum q a M t` is completely independent of the residue shift `a`. -/
theorem apGeomSum_norm_eq (q a M : ℕ) (t : AddCircle (1 : ℝ)) :
    ‖apGeomSum q a M t‖ = ‖∑ j ∈ range M, (fourier 1 (q • t) : ℂ) ^ j‖ := by
  unfold apGeomSum
  simp_rw [fourier_ap_term q a _ t]
  rw [← Finset.mul_sum, norm_mul]
  have ha : ‖(fourier (a : ℤ) t : ℂ)‖ = 1 := by simp
  rw [ha, one_mul]

/-- Uniform-in-residue kernel bound on an arithmetic-progression geometric sum:
`‖apGeomSum q a M t‖ ≤ 2 / (1 / M + ‖q • t‖)` for all `1 ≤ M` and all residues `a`. -/
theorem apGeomSum_norm_le_kernel {q a M : ℕ} (hM : 1 ≤ M) (t : AddCircle (1 : ℝ)) :
    ‖apGeomSum q a M t‖ ≤ 2 * circleKernel (1 / (M : ℝ)) (q • t) := by
  rw [apGeomSum_norm_eq]
  set z : ℂ := (fourier 1 (q • t) : ℂ)
  set S : ℂ := ∑ j ∈ range M, z ^ j
  have hz : ‖z‖ = 1 := by simp [z]
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have h1 : ‖S‖ ≤ (M : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j ∈ range M, ‖z ^ j‖ = 1 := fun j _ => by rw [norm_pow, hz, one_pow]
    rw [sum_congr rfl hterm]
    simp
  have hmul : S * (z - 1) = z ^ M - 1 := geom_sum_mul z M
  have hzM : ‖z ^ M - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, hz, one_pow, norm_one]
    norm_num
  have hgap : 4 * ‖q • t‖ ≤ ‖z - 1‖ := fourier_one_sub_norm_ge (q • t)
  have hprod : ‖S‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, hmul]
    exact hzM
  have h2 : ‖q • t‖ * ‖S‖ ≤ 1 := by
    have h4 : 4 * ‖q • t‖ * ‖S‖ ≤ 2 := by
      have := mul_le_mul_of_nonneg_right hgap (norm_nonneg S)
      linarith
    have hnn : 0 ≤ ‖q • t‖ * ‖S‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    linarith
  have h1' : ‖S‖ * (1 / (M : ℝ)) ≤ 1 := by
    rw [mul_one_div, div_le_iff₀ hMR]
    linarith
  unfold circleKernel
  have ht := norm_nonneg (q • t)
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- Reciprocal-kernel form tailored to Type-I sums: for `M ≤ N / (d * q)` and any residue `r`,
`‖apGeomSum (d * q) r M t‖ ≤ 2 / (d * (q / N) + ‖(d * q) • t‖)`. -/
theorem apGeomSum_norm_le_typeI_term {d q N r M : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hN : 1 ≤ N)
    (hMle : M ≤ N / (d * q)) (t : AddCircle (1 : ℝ)) :
    ‖apGeomSum (d * q) r M t‖ ≤
      2 / ((d : ℝ) * ((q : ℝ) / (N : ℝ)) + ‖(d * q) • t‖) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hdenPos : 0 < (d : ℝ) * ((q : ℝ) / (N : ℝ)) + ‖(d * q) • t‖ := by
    have := norm_nonneg ((d * q) • t)
    positivity
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · simp [apGeomSum]
    positivity
  · have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
    have hMbound : (M : ℝ) * ((d : ℝ) * (q : ℝ)) ≤ (N : ℝ) := by
      have h1 : M * (d * q) ≤ N :=
        (Nat.mul_le_mul_right (d * q) hMle).trans (Nat.div_mul_le_self N (d * q))
      exact_mod_cast h1
    have hdelta : (d : ℝ) * ((q : ℝ) / (N : ℝ)) ≤ 1 / (M : ℝ) := by
      rw [mul_div_assoc', div_le_div_iff₀ hNR hMR]
      nlinarith
    have hker := apGeomSum_norm_le_kernel (q := d * q) (a := r) (M := M) hMpos t
    unfold circleKernel at hker
    refine hker.trans ?_
    rw [mul_one_div]
    apply div_le_div_of_nonneg_left (by norm_num) hdenPos
    linarith

/-! ## Section 2: Uniform-in-Residue Vaughan Type-I Exponential Sum Bound -/

/-- General arithmetic-progression Type-I bilinear sum:
`∑_{d=1}^U c(d) * ∑_{j < N/(dq)} e((d * q * j + r(d)) * α)`.
Setting `r d` to the shifted residue for `d * m ≡ a (mod q)` makes this bound
completely uniform over all coprime residue classes `a mod q`. -/
noncomputable def apTypeISum (q N U : ℕ) (c : ℕ → ℂ) (r : ℕ → ℕ)
    (t : AddCircle (1 : ℝ)) : ℂ :=
  ∑ d ∈ Icc 1 U, c d * apGeomSum (d * q) (r d) (N / (d * q)) t

/-- Uniform-in-residue Vaughan Type-I minor-arc bound via `vinogradov_reciprocal_sum`
applied to the rescaled frequency `q * α`. Works uniformly across all moduli `q ≥ 1`
(including `q ≤ √N / (log N)^A`) and all residue-shift maps `r : ℕ → ℕ`. -/
theorem apTypeISum_norm_le_vinogradov {q N U : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N)
    {c : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hc : ∀ d ∈ Icc 1 U, ‖c d‖ ≤ C)
    (r : ℕ → ℕ) {α : ℝ} {a₀ : ℤ} {r₀ : ℕ}
    (hr₀ : 1 ≤ r₀) (hcop : Nat.Coprime a₀.natAbs r₀)
    (happrox : |(q : ℝ) * α - (a₀ : ℝ) / (r₀ : ℝ)| ≤ 1 / ((r₀ : ℝ) ^ 2)) :
    ‖apTypeISum q N U c r (α : AddCircle (1 : ℝ))‖ ≤
      2 * C * (2 * (r₀ : ℝ) +
        (2 * (N : ℝ)) / ((r₀ : ℝ) * (q : ℝ)) * (∑ s ∈ Icc 1 U, 1 / (s : ℝ)) +
        (2 * (U : ℝ) + (r₀ : ℝ)) * 28 * Real.log (1 + 2 * (r₀ : ℝ))) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hr₀R : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr₀
  set δ : ℝ := (q : ℝ) / (N : ℝ)
  have hδ : 0 < δ := by positivity
  have hstep1 : ‖apTypeISum q N U c r (α : AddCircle (1 : ℝ))‖ ≤
      2 * C * ∑ d ∈ Icc 1 U, 1 / ((d : ℝ) * δ + ‖d • (((q : ℝ) * α : ℝ) : AddCircle (1 : ℝ))‖) := by
    unfold apTypeISum
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have hsmul : (d * q) • (α : AddCircle (1 : ℝ)) =
        d • (((q : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul, nsmul_eq_mul]
      congr 1
      push_cast
      ring
    have hterm := apGeomSum_norm_le_typeI_term (r := r d) hd1 hq hN le_rfl (α : AddCircle (1 : ℝ))
    rw [hsmul] at hterm
    rw [norm_mul]
    have hcd : ‖c d‖ ≤ C := hc d hd
    have hgnn : 0 ≤ ‖apGeomSum (d * q) (r d) (N / (d * q)) (α : AddCircle (1 : ℝ))‖ :=
      norm_nonneg _
    have hmul1 : ‖c d‖ * ‖apGeomSum (d * q) (r d) (N / (d * q)) (α : AddCircle (1 : ℝ))‖ ≤
        C * (2 / ((d : ℝ) * δ + ‖d • (((q : ℝ) * α : ℝ) : AddCircle (1 : ℝ))‖)) :=
      mul_le_mul hcd hterm hgnn hC
    calc ‖c d‖ * ‖apGeomSum (d * q) (r d) (N / (d * q)) (α : AddCircle (1 : ℝ))‖
        ≤ C * (2 / ((d : ℝ) * δ + ‖d • (((q : ℝ) * α : ℝ) : AddCircle (1 : ℝ))‖)) := hmul1
      _ = 2 * C * (1 / ((d : ℝ) * δ + ‖d • (((q : ℝ) * α : ℝ) : AddCircle (1 : ℝ))‖)) := by ring
  have hv := vinogradov_reciprocal_sum (x := (q : ℝ) * α) (a := a₀) (q := r₀)
    hr₀ hcop happrox U hδ
  have hmass := circleKernelMass_le (δ := 1 / (2 * (r₀ : ℝ))) (by positivity)
  have hlogEq : (1 : ℝ) + 1 / (1 / (2 * (r₀ : ℝ))) = 1 + 2 * (r₀ : ℝ) := by field_simp
  rw [hlogEq] at hmass
  have hcoefEq : 2 / ((r₀ : ℝ) * δ) = 2 * (N : ℝ) / ((r₀ : ℝ) * (q : ℝ)) := by
    dsimp only [δ]
    field_simp
  rw [hcoefEq] at hv
  have h2Ur : 0 ≤ 2 * (U : ℝ) + (r₀ : ℝ) := by positivity
  have hv2 : ∑ d ∈ Icc 1 U, 1 / ((d : ℝ) * δ + ‖d • (((q : ℝ) * α : ℝ) : AddCircle (1 : ℝ))‖) ≤
      2 * (r₀ : ℝ) +
        (2 * (N : ℝ)) / ((r₀ : ℝ) * (q : ℝ)) * (∑ s ∈ Icc 1 U, 1 / (s : ℝ)) +
        (2 * (U : ℝ) + (r₀ : ℝ)) * 28 * Real.log (1 + 2 * (r₀ : ℝ)) := by
    calc ∑ d ∈ Icc 1 U, 1 / ((d : ℝ) * δ + ‖d • (((q : ℝ) * α : ℝ) : AddCircle (1 : ℝ))‖)
        ≤ 2 * (r₀ : ℝ) +
          (2 * (N : ℝ)) / ((r₀ : ℝ) * (q : ℝ)) * (∑ s ∈ Icc 1 U, 1 / (s : ℝ)) +
          (2 * (U : ℝ) + (r₀ : ℝ)) * 14 * circleKernelMass (1 / (2 * (r₀ : ℝ))) := hv
      _ ≤ 2 * (r₀ : ℝ) +
          (2 * (N : ℝ)) / ((r₀ : ℝ) * (q : ℝ)) * (∑ s ∈ Icc 1 U, 1 / (s : ℝ)) +
          (2 * (U : ℝ) + (r₀ : ℝ)) * 14 * (2 * Real.log (1 + 2 * (r₀ : ℝ))) := by
            gcongr
      _ = 2 * (r₀ : ℝ) +
          (2 * (N : ℝ)) / ((r₀ : ℝ) * (q : ℝ)) * (∑ s ∈ Icc 1 U, 1 / (s : ℝ)) +
          (2 * (U : ℝ) + (r₀ : ℝ)) * 28 * Real.log (1 + 2 * (r₀ : ℝ)) := by ring
  exact hstep1.trans (mul_le_mul_of_nonneg_left hv2 (by positivity))

/-! ## Section 3: Prescribed-Residue Prime-Power Trimming Bridge -/

/-- von Mangoldt convolution restricted to summands `k ≡ a (mod q)` and `n - k ≡ b (mod q)`. -/
noncomputable def apMangoldtConv (q a b n : ℕ) : ℝ :=
  ∑ k ∈ (range (n + 1)).filter (fun k => Nat.mod k q = a ∧ Nat.mod (n - k) q = b),
    vonMangoldt k * vonMangoldt (n - k)

/-- Count of ordered prime pairs `p + r = n` with `p ≡ a (mod q)` and `r ≡ b (mod q)`. -/
def apPrimePairCount (q a b n : ℕ) : ℕ :=
  ((range (n + 1)).filter
    (fun p => Nat.Prime p ∧ Nat.Prime (n - p) ∧ Nat.mod p q = a ∧ Nat.mod (n - p) q = b)).card

/-- Prime-power trimming in prescribed residue classes:
`apMangoldtConv q a b n ≤ (log n)² · apPrimePairCount q a b n + 4 √n (log n)²`.
At `q ≤ √N / (log N)^A` (`A ≥ 3`), the `4 √n (log n)²` prime-power tail is automatically
`o(n / q)` against the `≍ n / q` main term. -/
theorem apMangoldtConv_le_primePairCount {q a b n : ℕ} (hn : 1 ≤ n) :
    apMangoldtConv q a b n ≤
      (Real.log n) ^ 2 * (apPrimePairCount q a b n : ℝ) +
        4 * Real.sqrt n * (Real.log n) ^ 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log n := Real.log_nonneg hn'
  have hΛ (j : ℕ) (hj : j ≤ n) : vonMangoldt j ≤ Real.log n := by
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · simpa using hl
    · exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hj))
  unfold apMangoldtConv
  let P : ℕ → Prop := fun k => Nat.mod k q = a ∧ Nat.mod (n - k) q = b
  have hterm : ∀ k ∈ (range (n + 1)).filter P,
      vonMangoldt k * vonMangoldt (n - k) ≤
        (if Nat.Prime k ∧ Nat.Prime (n - k) then (Real.log n) ^ 2 else 0) +
          (nonPrimeMangoldt k * Real.log n + nonPrimeMangoldt (n - k) * Real.log n) := by
    intro k hk
    have hkn : k ≤ n := by
      have := mem_range.mp (mem_filter.mp hk).1
      omega
    have a0 : 0 ≤ vonMangoldt k := vonMangoldt_nonneg
    have b0 : 0 ≤ vonMangoldt (n - k) := vonMangoldt_nonneg
    have a1 := hΛ k hkn
    have b1 := hΛ (n - k) (Nat.sub_le _ _)
    have n1 := mul_nonneg (nonPrimeMangoldt_nonneg k) hl
    have n2 := mul_nonneg (nonPrimeMangoldt_nonneg (n - k)) hl
    by_cases h1 : Nat.Prime k
    · by_cases h2 : Nat.Prime (n - k)
      · simp only [h1, h2, and_self, ↓reduceIte]
        nlinarith
      · have e2 : nonPrimeMangoldt (n - k) = vonMangoldt (n - k) := by
          simp [nonPrimeMangoldt, h2]
        simp only [h2, and_false, ↓reduceIte, e2]
        nlinarith
    · have e1 : nonPrimeMangoldt k = vonMangoldt k := by simp [nonPrimeMangoldt, h1]
      simp only [h1, false_and, ↓reduceIte]
      rw [e1] at n1 ⊢
      nlinarith
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  have hprime : ∑ k ∈ (range (n + 1)).filter P,
      (if Nat.Prime k ∧ Nat.Prime (n - k) then (Real.log n) ^ 2 else 0) =
      (Real.log n) ^ 2 * (apPrimePairCount q a b n : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    unfold apPrimePairCount
    congr 1
    ext k
    simp only [mem_filter, P]
    tauto
  have hsub1 : ∑ k ∈ (range (n + 1)).filter P, nonPrimeMangoldt k * Real.log n ≤
      ∑ k ∈ range (n + 1), nonPrimeMangoldt k * Real.log n :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ =>
      mul_nonneg (nonPrimeMangoldt_nonneg k) hl
  have hsub2 : ∑ k ∈ (range (n + 1)).filter P, nonPrimeMangoldt (n - k) * Real.log n ≤
      ∑ k ∈ range (n + 1), nonPrimeMangoldt (n - k) * Real.log n :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ =>
      mul_nonneg (nonPrimeMangoldt_nonneg (n - k)) hl
  have hflip : ∑ k ∈ range (n + 1), nonPrimeMangoldt (n - k) * Real.log n =
      ∑ k ∈ range (n + 1), nonPrimeMangoldt k * Real.log n := by
    simpa only [Nat.add_sub_cancel] using
      Finset.sum_range_reflect (fun k => nonPrimeMangoldt k * Real.log n) (n + 1)
  have hnp : ∑ k ∈ range (n + 1), nonPrimeMangoldt k * Real.log n ≤
      2 * Real.sqrt n * (Real.log n) ^ 2 := by
    rw [← sum_mul]
    have h := mul_le_mul_of_nonneg_right (nonPrimeMangoldt_sum_le hn) hl
    nlinarith
  rw [hprime]
  rw [hflip] at hsub2
  linarith

/-- One-line prescribed-residue Goldbach bridge: whenever `apMangoldtConv q a b n` exceeds
`4 √n (log n)²`, there exist primes `p, r` with `p + r = n`, `p ≡ a (mod q)`, `r ≡ b (mod q)`. -/
theorem ap_exists_prime_pair_of_mangoldtConv_gt {q a b n : ℕ} (hn : 1 ≤ n)
    (hgt : 4 * Real.sqrt n * (Real.log n) ^ 2 < apMangoldtConv q a b n) :
    ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ p + r = n ∧ Nat.mod p q = a ∧ Nat.mod r q = b := by
  have hbound := apMangoldtConv_le_primePairCount (q := q) (a := a) (b := b) hn
  have hpos : 0 < (Real.log n) ^ 2 * (apPrimePairCount q a b n : ℝ) := by linarith
  have hcnt : 0 < apPrimePairCount q a b n := by
    by_contra h0
    have hz : apPrimePairCount q a b n = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz] at hpos
    simp at hpos
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcnt
  simp only [mem_filter, mem_range] at hp
  exact ⟨p, n - p, hp.2.1, hp.2.2.1, by omega, hp.2.2.2.1, hp.2.2.2.2⟩

/-! ## Section 4: Uniform Markov Extraction of Exceptional Moduli & L² Exception Counting -/

/-- Uniform Markov extraction of an exceptional moduli set `T ⊆ I`:
any non-negative error functional `err` with total budget `∑ q ∈ I, err q ≤ M`
admits a bad subset `T ⊆ I` of cardinality `|T| ≤ M / τ` outside which `err q ≤ τ`. -/
theorem markov_exceptional_moduli_set (I : Finset ℕ) (err : ℕ → ℝ)
    (herr : ∀ q ∈ I, 0 ≤ err q) {τ M : ℝ}
    (hsum : ∑ q ∈ I, err q ≤ M) :
    ∃ T : Finset ℕ, T ⊆ I ∧ (T.card : ℝ) * τ ≤ M ∧ ∀ q ∈ I, q ∉ T → err q ≤ τ := by
  refine ⟨I.filter (fun q => τ < err q), filter_subset _ _, ?_, ?_⟩
  · have h1 : (I.filter (fun q => τ < err q)).card • τ ≤
        ∑ q ∈ I.filter (fun q => τ < err q), err q := by
      rw [← sum_const]
      exact sum_le_sum fun q hq => (mem_filter.mp hq).2.le
    rw [nsmul_eq_mul] at h1
    have h2 : ∑ q ∈ I.filter (fun q => τ < err q), err q ≤ ∑ q ∈ I, err q :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q hq _ => herr q hq
    exact (h1.trans h2).trans hsum
  · intro q hq hnot
    by_contra hgt
    push Not at hgt
    exact hnot (mem_filter.mpr ⟨hq, hgt⟩)

/-- Standard L²-Chebyshev counting lemma: on any finite set `S`, the number of targets
where `‖f n - g n‖ ≥ δ > 0` satisfies `|E| · δ² ≤ ∑ n ∈ S, ‖f n - g n‖²`. -/
theorem l2_exception_count_le {α : Type*} (S : Finset α) (f g : α → ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ((S.filter (fun n => δ ≤ ‖f n - g n‖)).card : ℝ) * δ ^ 2 ≤
      ∑ n ∈ S, ‖f n - g n‖ ^ 2 := by
  have h1 : (S.filter (fun n => δ ≤ ‖f n - g n‖)).card • (δ ^ 2) ≤
      ∑ n ∈ S.filter (fun n => δ ≤ ‖f n - g n‖), ‖f n - g n‖ ^ 2 := by
    rw [← sum_const]
    refine sum_le_sum fun n hn => ?_
    have hge : δ ≤ ‖f n - g n‖ := (mem_filter.mp hn).2
    nlinarith [norm_nonneg (f n - g n)]
  rw [nsmul_eq_mul] at h1
  exact h1.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ => sq_nonneg _)

end GoldbachCircleToolkit

end ArithProgCircleKitSection
