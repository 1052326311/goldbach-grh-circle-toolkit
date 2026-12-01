/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked examples for all pure-Mathlib modules in `GoldbachCircleToolkit`:
- `FareySobolevKit`
- `GreedyHittingSet`
- `AnalyticTricksKit`
- `VinogradovReciprocalKit`
- `FejerSamplingKit`
- `PlancherelMellinPrimeKit`
- `ArithProgCircleKit`
- `PolynomialMomentBarrierKit`
- `FiberGaussCircleKit`
Pure Mathlib (zero GRH or external axioms).
-/
import GoldbachCircleToolkit.FareySobolevKit
import GoldbachCircleToolkit.GreedyHittingSet
import GoldbachCircleToolkit.AnalyticTricksKit
import GoldbachCircleToolkit.VinogradovReciprocalKit
import GoldbachCircleToolkit.FejerSamplingKit
import GoldbachCircleToolkit.PlancherelMellinPrimeKit
import GoldbachCircleToolkit.ArithProgCircleKit
import GoldbachCircleToolkit.PolynomialMomentBarrierKit
import GoldbachCircleToolkit.FiberGaussCircleKit

namespace GoldbachCircleToolkitExamples

open Finset GoldbachCircleToolkit ArithmeticFunction
open scoped BigOperators Classical

/-- Example 1: On the Farey dissection of order `Q = 3`, summing the integral of `1`
across all Farey arcs recovers `1`. -/
theorem fareyUnitIntegralOrderThree :
    (∑ k ∈ Finset.range (fareyList 3).length,
      ∫ _t in (fareyPt 3 k)..(fareyPt 3 (k + 1)), (1 : ℝ)) = 1 := by
  have h := farey_integral_split (Q := 3) (by decide : 2 ≤ 3) (F := fun _ : ℝ => (1 : ℝ)) continuous_const
  simpa using h.symm

/-- Example 2: Concrete Gallagher-Sobolev short-window envelope on Farey arcs of order `Q = 2`
for the short-window set `E = {100, 102, 104} ⊆ [96, 104]` (`X = 104`, `H = 8`, `Q^2 ≤ H`). -/
theorem shortWindowSobolevDemo :
    let E : Finset ℕ := {100, 102, 104}
    let K : ℝ → ℂ := fun t => ∑ n ∈ E, phase (-(n : ℝ) * t)
    ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧
      (∀ k < (fareyList 2).length, ∀ t ∈ Set.Icc (fareyPt 2 k) (fareyPt 2 (k + 1)),
        ‖K t‖ ≤ M k) ∧
      (∑ k ∈ Finset.range (fareyList 2).length, M k ^ 2) ≤ 408 := by
  intro E K
  have hE : E ⊆ Finset.Icc (104 - 8) 104 := by decide
  obtain ⟨M, hM0, hMpt, hMsum⟩ :=
    short_window_sobolev_envelope (X := 104) (H := 8) (Q := 2) (by decide) (by decide) (by decide) hE
  have hcard : (E.card : ℝ) = 3 := by
    have : E.card = 3 := by decide
    exact_mod_cast this
  refine ⟨M, hM0, hMpt, ?_⟩
  have h408 : (17 : ℝ) * (8 : ℝ) * (E.card : ℝ) = 408 := by rw [hcard]; norm_num
  simpa [h408] using hMsum

/-- Example 3: Deterministic greedy hitting set (`greedy_hitting_set`) on `U = {0, 1, 2, 3}`
and a 3-set family of size-2 subsets: `t = 2` greedy steps guarantee a hitting set of size `≤ 2`
that intersects EVERY set in the family (`3 * (1 - 2/4)^2 = 3/4 < 1`). -/
theorem greedyHittingSetDemo :
    let U : Finset ℕ := {0, 1, 2, 3}
    let F : Finset ℕ := {0, 1, 2}
    let S : ℕ → Finset ℕ := fun n =>
      if n = 0 then {0, 1} else if n = 1 then {1, 2} else {2, 3}
    ∃ B : Finset ℕ, B ⊆ U ∧ B.card ≤ 2 ∧ ∀ n ∈ F, ¬ Disjoint B (S n) := by
  intro U F S
  have hsub : ∀ n ∈ F, S n ⊆ U := by
    intro n hn
    simp only [F, mem_insert, mem_singleton] at hn
    rcases hn with rfl | rfl | rfl <;> decide
  have hsize : ∀ n ∈ F, 2 ≤ (S n).card := by
    intro n hn
    simp only [F, mem_insert, mem_singleton] at hn
    rcases hn with rfl | rfl | rfl <;> decide
  obtain ⟨B, hBU, hBcard, hbound⟩ :=
    greedy_hitting_set (U := U) (F := F) S hsub (d := 2) (by decide) (by decide) hsize (by decide) 2
  have hUcard : (U.card : ℝ) = 4 := by
    have : U.card = 4 := by decide
    exact_mod_cast this
  have hFcard : (F.card : ℝ) = 3 := by
    have : F.card = 3 := by decide
    exact_mod_cast this
  have hlt1 : ((F.filter (fun n => Disjoint B (S n))).card : ℝ) < 1 := by
    rw [hUcard, hFcard] at hbound
    linarith [hbound]
  have hzero : (F.filter (fun n => Disjoint B (S n))).card = 0 := by
    have : (F.filter (fun n => Disjoint B (S n))).card < 1 := by exact_mod_cast hlt1
    omega
  refine ⟨B, hBU, hBcard, fun n hn hdisj => ?_⟩
  have hpos : 0 < (F.filter (fun m => Disjoint B (S m))).card :=
    Finset.card_pos.mpr ⟨n, Finset.mem_filter.mpr ⟨hn, hdisj⟩⟩
  omega

/-- Example 4: Concrete Vinogradov reciprocal-sum bound at `x = 1 / 2` (`a = 1, q = 2`)
combining `vinogradov_reciprocal_sum` with `circleKernelMass_le`. -/
theorem vinogradovHalfDemo (R : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∑ m ∈ Icc 1 R, 1 / ((m : ℝ) * δ + ‖m • ((1 / 2 : ℝ) : AddCircle (1 : ℝ))‖) ≤
      4 + (1 / δ) * ∑ s ∈ Icc 1 R, 1 / (s : ℝ) + (2 * (R : ℝ) + 2) * 28 * Real.log 5 := by
  have hv := vinogradov_reciprocal_sum (x := (1 / 2 : ℝ)) (a := (1 : ℤ)) (q := 2)
    (by decide) (by decide) (by norm_num) R hδ
  have hL := circleKernelMass_le (δ := (1 / 4 : ℝ)) (by norm_num)
  have h5 : (1 : ℝ) + 1 / (1 / 4 : ℝ) = 5 := by norm_num
  rw [h5] at hL
  have hq4 : (1 : ℝ) / (2 * ((2 : ℕ) : ℝ)) = 1 / 4 := by norm_num
  rw [hq4] at hv
  have h2R : (0 : ℝ) ≤ 2 * (R : ℝ) + 2 := by positivity
  have hcoef : (2 : ℝ) / (2 * δ) = 1 / δ := by field_simp
  push_cast at hv
  rw [hcoef] at hv
  nlinarith

/-- Example 5: Fejér kernel quadratic decay at `α = 1 / 4` (`distInt (1 / 4) = 1 / 4`):
`fejerKernel L (1 / 4) ≤ 4 / L²` for every `L ≥ 1`. -/
theorem fejerQuarterDecayDemo {L : ℕ} (hL : 1 ≤ L) :
    fejerKernel L (1 / 4 : ℝ) ≤ 4 / (L : ℝ) ^ 2 := by
  have hr : round (1 / 4 : ℝ) = 0 := by
    rw [round_eq]
    exact Int.floor_eq_zero_iff.mpr (by norm_num)
  have hd : distInt (1 / 4 : ℝ) = 1 / 4 := by
    unfold distInt
    rw [hr]
    norm_num
  have h := fejerKernel_le_inv_sq hL (α := (1 / 4 : ℝ)) (by rw [hd]; norm_num)
  rw [hd] at h
  have hLpos : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  calc fejerKernel L (1 / 4 : ℝ)
      ≤ 1 / (4 * (L : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2) := h
    _ = 4 / (L : ℝ) ^ 2 := by field_simp

/-- Example 6: Prime-power trimming Goldbach bridge:
any `n ≥ 1` whose von Mangoldt convolution exceeds `4 √n (log n)²` is a sum of two primes. -/
theorem primePairBridgeDemo {n : ℕ} (hn : 1 ≤ n)
    (hgt : 4 * Real.sqrt n * (Real.log n) ^ 2 <
      ∑ k ∈ range (n + 1), vonMangoldt k * vonMangoldt (n - k)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n :=
  exists_prime_pair_of_mangoldtConv_gt hn hgt

/-- Example 7: Prescribed-residue Goldbach bridge (`ArithProgCircleKit`):
whenever the residue-filtered von Mangoldt convolution exceeds `4 √n (log n)²`,
`n` admits primes `p + r = n` with `p ≡ a (mod q)` and `r ≡ b (mod q)`. -/
theorem apPrescribedResidueBridgeDemo {q a b n : ℕ} (hn : 1 ≤ n)
    (hgt : 4 * Real.sqrt n * (Real.log n) ^ 2 < apMangoldtConv q a b n) :
    ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ p + r = n ∧ Nat.mod p q = a ∧ Nat.mod r q = b :=
  ap_exists_prime_pair_of_mangoldtConv_gt hn hgt

/-- Example 8a: Sharp 8th-moment barrier reproducing `#5624` Post 3 (`r = 4`, `α = 3 / 7`,
`η = 1 / 14`, `β = 17 / 3`, where `η + α β = 35 / 14 < 36 / 14 = 6 α`). -/
theorem quadraticThreeSeventhsBarrierDemo (C : ℝ) (hC : 0 < C) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      C * (N : ℝ) ^ (1 / 14 : ℝ) * (A.card : ℝ) ^ (17 / 3 : ℝ) < (quadEnergy 4 A : ℝ) :=
  quadratic_moment_barrier_sharp (r := 4) (by decide) (α := 3 / 7)
    (by norm_num) (by norm_num) hC (by norm_num) N₀

/-- Example 8b: Universal 6th-moment (`r = 3`) barrier at `α = 3 / 7` (`η = 0`, `β = 11 / 3`),
showing even L⁶ black-box moment methods fail to break the quadratic `1 / 2` barrier. -/
theorem universalSixthMomentBarrierDemo (C : ℝ) (hC : 0 < C) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      C * (N : ℝ) ^ (0 : ℝ) * (A.card : ℝ) ^ (11 / 3 : ℝ) < (quadEnergy 3 A : ℝ) :=
  universal_quadratic_moment_barrier (r := 3) (by decide) (α := 3 / 7)
    (by norm_num) (by norm_num) hC (by norm_num) N₀

/-- Example 9a: Principal-character fiber Gauss sum vanishes at `q = 4`, `r₁ = 2`, `u = 1`
(`gcd(2, 4) = 2 > 1`). -/
theorem fiberGaussPrincipalVanishDemo (a : (ZMod 4)ˣ) :
    fiberGaussSum 4 2 1 a (1 : DirichletCharacter ℂ (2 * 4)) = 0 :=
  fiberGaussSum_principal_eq_zero_of_not_coprime 4 2 (by decide) (by decide) a

/-- Example 9b: Cube-root modulus margin (`q ≤ N^{1/3} / L^{4/3}`):
the `q`-scaled GRH pointwise error `N^{3/4} / q^{1/4}` beats `N / q` by `L`. -/
theorem qScaledCubeRootDemo {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N)
    {L : ℝ} (hL : 0 < L) (hcond : (q : ℝ) ^ 3 * L ^ 4 ≤ (N : ℝ)) :
    (N : ℝ) ^ (3 / 4 : ℝ) / (q : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) / ((q : ℝ) * L) :=
  qScaled_grh_cubeRoot_margin hq hN hL hcond

/-- Example 9c: Single-modulus Type-II barrier (`M < q`): unimodular weights matching the exact
trivial pair count at any frequency `α : ℝ`. -/
theorem singleModulusTypeIIBarrierDemo {q a M L : ℕ} (hq : 1 ≤ q) (hMq : M < q)
    (ha : Nat.Coprime a q) (α : ℝ) :
    ∃ (α_coeff β_coeff : ℕ → ℂ),
      (∀ m, ‖α_coeff m‖ = 1) ∧
      (∀ n, ‖β_coeff n‖ = 1) ∧
      (∑ p ∈ ((Icc 1 M) ×ˢ (Icc 1 L)).filter (fun p => Nat.mod (p.1 * p.2) q = Nat.mod a q),
        α_coeff p.1 * β_coeff p.2 *
          (fourier (((p.1 * p.2 : ℕ) : ℤ)) (α : AddCircle (1 : ℝ)) : ℂ)) =
        ((((Icc 1 M) ×ˢ (Icc 1 L)).filter
          (fun p => Nat.mod (p.1 * p.2) q = Nat.mod a q)).card : ℂ) :=
  typeII_single_modulus_barrier hq hMq ha α

end GoldbachCircleToolkitExamples
