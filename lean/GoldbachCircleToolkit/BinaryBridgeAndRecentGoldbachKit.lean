/-
Parameterized binary bridge, compactly supported reflection inequality,
conditional Goldbach exceptional-set exponent, Harman signed minorant/majorant
sandwich, uniform Chen 1+2 sieve positivity, and Liouville sign-change criteria.

Independent pure-Mathlib formalizations motivated by 2025-2026 analytic number
theory preprints (see docs/attribution.d/BinaryBridgeAndRecentGoldbachKit.md).

Licensed under the Apache License, Version 2.0 (the License);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an AS IS BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib

open scoped BigOperators

namespace GoldbachCircleToolkit.RecentGoldbach

/-!
## 1. Parameterized Binary Bridge for Linnik-Goldbach
-/

/-- Exact representation of `N` as two primes plus `r` positive powers of two. -/
def ExactPowTwoRep (r N : ℕ) : Prop :=
  ∃ (p q : ℕ) (a : Fin r → ℕ),
    p.Prime ∧ q.Prime ∧ (∀ i, 1 ≤ a i) ∧ p + q + ∑ i : Fin r, 2 ^ (a i) = N

/-- Representation of `N` as two primes plus at most `r` positive powers of two. -/
def AtMostPowTwoRep (r N : ℕ) : Prop :=
  ∃ k ≤ r, ExactPowTwoRep k N

/-- Overlapping power-of-two window cover: whenever `a + 2 ^ (K - 1) ≤ b` and `1 ≤ K`,
every integer in `[a + 2, b + 2 ^ K]` drops into `[a, b]` by subtracting some `2 ^ k`
with `1 ≤ k ≤ K`. -/
theorem exists_pow_two_step_window {a b K N : ℕ}
    (hK : 1 ≤ K) (hgap : a + 2 ^ (K - 1) ≤ b)
    (hlo : a + 2 ≤ N) (hhi : N ≤ b + 2 ^ K) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧ 2 ^ k ≤ N ∧ a ≤ N - 2 ^ k ∧ N - 2 ^ k ≤ b := by
  induction K with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨1, le_rfl, le_rfl, by omega, by omega, by omega⟩
    | succ m' =>
      have hgap2 : a + 2 ^ (m' + 1) ≤ b := by
        simpa [Nat.add_sub_cancel] using hgap
      by_cases hmid : N ≤ b + 2 ^ (m' + 1)
      · have hgap' : a + 2 ^ (m' + 1 - 1) ≤ b := by
          have hpow : 2 ^ m' ≤ 2 ^ (m' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          simpa [Nat.add_sub_cancel] using le_trans (Nat.add_le_add_left hpow a) hgap2
        obtain ⟨k, hk1, hk2, hkn, hsub1, hsub2⟩ := ih (by omega) hgap' hmid
        exact ⟨k, hk1, le_trans hk2 (Nat.le_succ _), hkn, hsub1, hsub2⟩
      · have hpow : 2 ^ (m' + 2) = 2 ^ (m' + 1) + 2 ^ (m' + 1) := by ring
        refine ⟨m' + 2, by omega, le_rfl, by omega, by omega, by omega⟩

private theorem even_sub_pow_two {N k : ℕ} (hN : Even N) (hk : 1 ≤ k) (hle : 2 ^ k ≤ N) :
    Even (N - 2 ^ k) := by
  have hev2 : Even (2 ^ k) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    refine ⟨2 ^ m, ?_⟩
    ring
  rcases hN with ⟨u, hu⟩
  rcases hev2 with ⟨v, hv⟩
  refine ⟨u - v, ?_⟩
  omega

private theorem two_mul_le_pow_two {r : ℕ} (hr : 1 ≤ r) : 2 * r ≤ 2 ^ r := by
  induction r with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      have hprev := ih (by omega)
      have hpow : 2 ^ (m' + 2) = 2 ^ (m' + 1) + 2 ^ (m' + 1) := by ring
      have hge2 : 2 ≤ 2 ^ (m' + 1) := by
        have : 2 ^ 1 ≤ 2 ^ (m' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        simpa using this
      omega

/-- Parameterized binary bridge (Luo-Song, 2026): a finite Goldbach verification on
even integers in `[4, B]` extends to exact `r`-power representations on
`[2 * r + 4, B + (2 ^ (r + 1) - 2) * 2 ^ E]` whenever `1 ≤ r ≤ E` and `4 + 2 ^ E ≤ B`. -/
theorem parameterized_binary_bridge_exact {B E r : ℕ}
    (hG : ∀ m : ℕ, 4 ≤ m → m ≤ B → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m)
    (hr1 : 1 ≤ r) (hrE : r ≤ E) (hBE : 4 + 2 ^ E ≤ B) :
    ∀ N : ℕ, 2 * r + 4 ≤ N → N ≤ B + (2 ^ (r + 1) - 2) * 2 ^ E → Even N →
      ExactPowTwoRep r N := by
  induction r with
  | zero => omega
  | succ m ih =>
    intro N hlo hhi hEven
    cases m with
    | zero =>
      have hhi1 : N ≤ B + 2 ^ (E + 1) := by
        have hcalc : (2 ^ 2 - 2) * 2 ^ E = 2 ^ (E + 1) := by ring
        omega
      obtain ⟨k, hk1, _, hkn, hsub1, hsub2⟩ :=
        exists_pow_two_step_window (a := 4) (b := B) (K := E + 1) (N := N)
          (by omega) (by simpa using hBE) (by omega) hhi1
      obtain ⟨p, q, hp, hq, hpq⟩ := hG (N - 2 ^ k) hsub1 hsub2 (even_sub_pow_two hEven hk1 hkn)
      refine ⟨p, q, fun _ => k, hp, hq, fun _ => hk1, ?_⟩
      simp
      omega
    | succ m' =>
      set r0 := m' + 1
      have hr0_1 : 1 ≤ r0 := by omega
      have hr0_E : r0 ≤ E := by omega
      set a0 := 2 * r0 + 4
      set b0 := B + (2 ^ (r0 + 1) - 2) * 2 ^ E
      have hpow_ge2 : 2 ≤ 2 ^ r0 := by
        have : 2 ^ 1 ≤ 2 ^ r0 := Nat.pow_le_pow_right (by omega) hr0_1
        simpa using this
      have h2r0_le_E : 2 * r0 ≤ 2 ^ E :=
        le_trans (two_mul_le_pow_two hr0_1) (Nat.pow_le_pow_right (by omega) hr0_E)
      have hgap : a0 + 2 ^ (E + r0) ≤ b0 := by
        have hsplit : 2 ^ (r0 + 1) - 2 = 2 ^ r0 + (2 ^ r0 - 2) := by
          have : 2 ^ (r0 + 1) = 2 ^ r0 + 2 ^ r0 := by ring
          omega
        have hmul : (2 ^ (r0 + 1) - 2) * 2 ^ E = 2 ^ r0 * 2 ^ E + (2 ^ r0 - 2) * 2 ^ E := by
          rw [hsplit, add_mul]
        have hpoweq : 2 ^ (E + r0) = 2 ^ r0 * 2 ^ E := by
          rw [pow_add, mul_comm]
        have hnonneg : 0 ≤ (2 ^ r0 - 2) * 2 ^ E := Nat.zero_le _
        dsimp only [a0, b0]
        omega
      have hhi' : N ≤ b0 + 2 ^ (E + r0 + 1) := by
        have hsplit : 2 ^ (r0 + 2) - 2 = (2 ^ (r0 + 1) - 2) + 2 ^ (r0 + 1) := by
          have h2 : 2 ≤ 2 ^ (r0 + 1) := le_trans hpow_ge2 (Nat.pow_le_pow_right (by omega) (by omega))
          have h3 : 2 ^ (r0 + 2) = 2 ^ (r0 + 1) + 2 ^ (r0 + 1) := by ring
          omega
        have hmul : (2 ^ (r0 + 2) - 2) * 2 ^ E = (2 ^ (r0 + 1) - 2) * 2 ^ E + 2 ^ (E + r0 + 1) := by
          rw [hsplit, add_mul]
          congr 1
          rw [← pow_add]
          congr 1
          omega
        have hhi0 : N ≤ B + (2 ^ (r0 + 2) - 2) * 2 ^ E := hhi
        rw [hmul] at hhi0
        dsimp only [b0]
        omega
      obtain ⟨k, hk1, _, hkn, hsub1, hsub2⟩ :=
        exists_pow_two_step_window (a := a0) (b := b0) (K := E + r0 + 1) (N := N)
          (by omega) (by simpa [Nat.add_sub_cancel] using hgap) (by dsimp only [a0]; omega) hhi'
      obtain ⟨p, q, a', hp, hq, ha', hsum⟩ :=
        ih hr0_1 hr0_E (N - 2 ^ k) hsub1 hsub2 (even_sub_pow_two hEven hk1 hkn)
      refine ⟨p, q, Fin.snoc a' k, hp, hq, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp [hk1]
        · intro j
          simp [ha' j]
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        omega

/-- At-most-`r` version of the parameterized binary bridge, covering all even integers
from `4` through `B + (2 ^ (r + 1) - 2) * 2 ^ E`. -/
theorem parameterized_binary_bridge_at_most {B E r : ℕ}
    (hG : ∀ m : ℕ, 4 ≤ m → m ≤ B → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m)
    (hr1 : 1 ≤ r) (hrE : r ≤ E) (hBE : 4 + 2 ^ E ≤ B) :
    ∀ N : ℕ, 4 ≤ N → N ≤ B + (2 ^ (r + 1) - 2) * 2 ^ E → Even N →
      AtMostPowTwoRep r N := by
  intro N hlo hhi hEven
  by_cases hB : N ≤ B
  · obtain ⟨p, q, hp, hq, hpq⟩ := hG N hlo hB hEven
    refine ⟨0, Nat.zero_le r, p, q, Fin.elim0, hp, hq, fun i => Fin.elim0 i, ?_⟩
    simpa using hpq
  · have h2r : 2 * r ≤ 2 ^ E :=
      le_trans (two_mul_le_pow_two hr1) (Nat.pow_le_pow_right (by omega) hrE)
    exact ⟨r, le_rfl, parameterized_binary_bridge_exact hG hr1 hrE hBE N (by omega) hhi hEven⟩

/-- Explicit endpoint `H_18 = 1208925207928610747318272` for `B = 4 * 10 ^ 18`, `E = 61`,
and `r = 18` from Luo-Song (2026). -/
theorem linnik_eighteen_powers_endpoint_H18
    (hG : ∀ m : ℕ, 4 ≤ m → m ≤ 4000000000000000000 → Even m →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m) :
    (∀ N : ℕ, 40 ≤ N → N ≤ 1208925207928610747318272 → Even N → ExactPowTwoRep 18 N) ∧
    (∀ N : ℕ, 4 ≤ N → N ≤ 1208925207928610747318272 → Even N → AtMostPowTwoRep 18 N) := by
  have hBE : 4 + 2 ^ 61 ≤ 4000000000000000000 := by norm_num
  have hEnd : 4000000000000000000 + (2 ^ (18 + 1) - 2) * 2 ^ 61 = 1208925207928610747318272 := by
    norm_num
  refine ⟨?_, ?_⟩
  · intro N hlo hhi hEven
    exact parameterized_binary_bridge_exact hG (by omega) (by omega) hBE N (by omega) (hEnd.symm ▸ hhi) hEven
  · intro N hlo hhi hEven
    exact parameterized_binary_bridge_at_most hG (by omega) (by omega) hBE N hlo (hEnd.symm ▸ hhi) hEven

/-!
## 2. Compactly Supported `sin^2(pi * x / N)` Weight and Weighted Reflection Inequality
-/

/-- Compactly supported sine-squared weight `sin^2(pi * x / N)`. -/
noncomputable def sinSqWeight (N x : ℝ) : ℝ :=
  (Real.sin (Real.pi * x / N)) ^ 2

theorem sinSqWeight_nonneg (N x : ℝ) : 0 ≤ sinSqWeight N x :=
  sq_nonneg _

theorem sinSqWeight_le_one (N x : ℝ) : sinSqWeight N x ≤ 1 := by
  unfold sinSqWeight
  nlinarith [Real.sin_sq_le_one (Real.pi * x / N)]

theorem sinSqWeight_symm {N : ℝ} (hN : N ≠ 0) (x : ℝ) :
    sinSqWeight N (N - x) = sinSqWeight N x := by
  unfold sinSqWeight
  have harg : Real.pi * (N - x) / N = Real.pi - Real.pi * x / N := by
    field_simp [hN]
  rw [harg, Real.sin_pi_sub]

theorem sinSqWeight_eq_half_sub_cos (N x : ℝ) :
    sinSqWeight N x = (1 - Real.cos (2 * Real.pi * x / N)) / 2 := by
  unfold sinSqWeight
  have harg : 2 * Real.pi * x / N = 2 * (Real.pi * x / N) := by ring
  rw [harg, Real.cos_two_mul']
  linarith [Real.sin_sq_add_cos_sq (Real.pi * x / N)]

/-- Weighted Cauchy-Schwarz inequality on a finite set with nonnegative weights. -/
theorem weighted_reflection_cauchy_schwarz {ι : Type*} (s : Finset ι) (w A : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * A i) ^ 2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * (A i) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * A i)
  have hlhs : ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * A i) = ∑ i ∈ s, w i * A i := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have hrhs1 : ∑ i ∈ s, (Real.sqrt (w i)) ^ 2 = ∑ i ∈ s, w i := by
    refine Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hw i hi))
  have hrhs2 : ∑ i ∈ s, (Real.sqrt (w i) * A i) ^ 2 = ∑ i ∈ s, w i * (A i) ^ 2 := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [hlhs, hrhs1, hrhs2] at hcs
  exact hcs

/-- Exact weighted reflection identity on `0, ..., N` for any symmetric weight `w(N - m) = w(m)`. -/
theorem weighted_reflection_identity (N : ℕ) (w A : ℕ → ℝ)
    (hsym : ∀ m ≤ N, w (N - m) = w m) :
    2 * ∑ m ∈ Finset.range (N + 1), w m * A m * A (N - m) =
      2 * ∑ m ∈ Finset.range (N + 1), w m * (A m) ^ 2 -
        ∑ m ∈ Finset.range (N + 1), w m * (A m - A (N - m)) ^ 2 := by
  have hrefl : ∑ m ∈ Finset.range (N + 1), w m * (A (N - m)) ^ 2 =
      ∑ m ∈ Finset.range (N + 1), w m * (A m) ^ 2 := by
    have h1 := Finset.sum_range_reflect (fun m => w m * (A m) ^ 2) (N + 1)
    rw [← h1]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hmle : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hsub : N + 1 - 1 - m = N - m := by omega
    rw [hsub, hsym m hmle]
  have hexpand : ∑ m ∈ Finset.range (N + 1), w m * (A m - A (N - m)) ^ 2 =
      ∑ m ∈ Finset.range (N + 1), w m * (A m) ^ 2 +
      ∑ m ∈ Finset.range (N + 1), w m * (A (N - m)) ^ 2 -
      2 * ∑ m ∈ Finset.range (N + 1), w m * A m * A (N - m) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    ring
  linarith

/-- Second-moment positivity reduction via weighted reflection: a first-moment lower bound
and a reflection second-moment upper bound guarantee a positive weighted convolution term. -/
theorem weighted_reflection_pos_of_moment_gap (N : ℕ) (w A : ℕ → ℝ)
    (hw : ∀ m ≤ N, 0 ≤ w m) (hsym : ∀ m ≤ N, w (N - m) = w m)
    (hWpos : 0 < ∑ m ∈ Finset.range (N + 1), w m)
    (hgap : (∑ m ∈ Finset.range (N + 1), w m) *
      (∑ m ∈ Finset.range (N + 1), w m * (A m - A (N - m)) ^ 2) <
      2 * (∑ m ∈ Finset.range (N + 1), w m * A m) ^ 2) :
    0 < ∑ m ∈ Finset.range (N + 1), w m * A m * A (N - m) := by
  have hcs := weighted_reflection_cauchy_schwarz (Finset.range (N + 1)) w A
    (fun m hm => hw m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
  have hid := weighted_reflection_identity N w A hsym
  nlinarith

/-!
## 3. Conditional Goldbach Exceptional-Set Exponent and L2 Transfer
-/

/-- Conditional Goldbach exceptional-set exponent `g(theta) = theta * (5 - 4 * theta) / (2 * (2 - theta))`
from Pintz-Althofer (2026) for `1 / 2 <= theta <= 2 / 3`. -/
noncomputable def pintzAlthoferExp (θ : ℝ) : ℝ :=
  θ * (5 - 4 * θ) / (2 * (2 - θ))

theorem pintzAlthoferExp_half : pintzAlthoferExp (1 / 2) = 1 / 2 := by
  unfold pintzAlthoferExp
  norm_num

theorem pintzAlthoferExp_two_thirds : pintzAlthoferExp (2 / 3) = 7 / 12 := by
  unfold pintzAlthoferExp
  norm_num

theorem pintzAlthoferExp_strictMono {θ₁ θ₂ : ℝ}
    (_h1 : 1 / 2 ≤ θ₁) (h12 : θ₁ < θ₂) (h2 : θ₂ ≤ 2 / 3) :
    pintzAlthoferExp θ₁ < pintzAlthoferExp θ₂ := by
  unfold pintzAlthoferExp
  have hd1 : 0 < 2 * (2 - θ₁) := by linarith
  have hd2 : 0 < 2 * (2 - θ₂) := by linarith
  rw [div_lt_div_iff₀ hd1 hd2]
  have hfac : 0 < 4 * (2 - θ₁) * (2 - θ₂) - 6 := by
    have ha : (4 : ℝ) / 3 ≤ 2 - θ₁ := by linarith
    have hb : (4 : ℝ) / 3 ≤ 2 - θ₂ := by linarith
    nlinarith
  have hdiff : θ₂ * (5 - 4 * θ₂) * (2 * (2 - θ₁)) - θ₁ * (5 - 4 * θ₁) * (2 * (2 - θ₂)) =
      2 * (θ₂ - θ₁) * (4 * (2 - θ₁) * (2 - θ₂) - 6) := by ring
  nlinarith

theorem pintzAlthoferExp_lt_seven_twelfths {θ : ℝ}
    (h1 : 1 / 2 ≤ θ) (h2 : θ < 2 / 3) :
    pintzAlthoferExp θ < 7 / 12 := by
  rw [← pintzAlthoferExp_two_thirds]
  exact pintzAlthoferExp_strictMono h1 h2 le_rfl

/-- General L2-to-exceptional-set Markov bound: if `R n <= c * M n` on `E` with `c < 1`
and `M n >= Mmin > 0`, then `|E| * ((1 - c) * Mmin)^2 <= sum_{n in E} (R n - M n)^2`. -/
theorem exceptional_set_l2_card_le {ι : Type*} (E : Finset ι) (R M : ι → ℝ)
    {c Mmin E2 : ℝ} (hc : c < 1) (hMmin : 0 < Mmin)
    (hM : ∀ n ∈ E, Mmin ≤ M n) (hfail : ∀ n ∈ E, R n ≤ c * M n)
    (hl2 : ∑ n ∈ E, (R n - M n) ^ 2 ≤ E2) :
    (E.card : ℝ) * ((1 - c) * Mmin) ^ 2 ≤ E2 := by
  have hterm : ∀ n ∈ E, ((1 - c) * Mmin) ^ 2 ≤ (R n - M n) ^ 2 := by
    intro n hn
    have h1 : (1 - c) * Mmin ≤ M n - R n := by
      have hMn := hM n hn
      have hfn := hfail n hn
      nlinarith
    have hnonneg : 0 ≤ (1 - c) * Mmin := by nlinarith
    nlinarith
  calc (E.card : ℝ) * ((1 - c) * Mmin) ^ 2
      = ∑ _n ∈ E, ((1 - c) * Mmin) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ E, (R n - M n) ^ 2 := Finset.sum_le_sum hterm
    _ ≤ E2 := hl2

/-!
## 4. Harman Signed Minorant/Majorant AP Sandwich Bridge
-/

/-- Signed minorant lower bound: `rhoMinus <= ind` transfers directly to nonnegative
weighted sums even when `rhoMinus` takes negative values (Harman sieve setting). -/
theorem harman_signed_minorant_sum_le {ι : Type*} (S : Finset ι) (ind rhoMinus w : ι → ℝ)
    (hminor : ∀ n ∈ S, rhoMinus n ≤ ind n) (hw : ∀ n ∈ S, 0 ≤ w n) :
    ∑ n ∈ S, rhoMinus n * w n ≤ ∑ n ∈ S, ind n * w n :=
  Finset.sum_le_sum (fun n hn => mul_le_mul_of_nonneg_right (hminor n hn) (hw n hn))

/-- Pointwise AP sandwich from Harman majorant and minorant mean-value decompositions. -/
theorem harman_majorant_minorant_ap_sandwich {ι : Type*} (Q : Finset ι)
    (piA rhoMinusSum rhoPlusSum mainMinus mainPlus errMinus errPlus : ι → ℝ)
    (hlo : ∀ q ∈ Q, rhoMinusSum q ≤ piA q)
    (hhi : ∀ q ∈ Q, piA q ≤ rhoPlusSum q)
    (hElo : ∀ q ∈ Q, |rhoMinusSum q - mainMinus q| ≤ errMinus q)
    (hEhi : ∀ q ∈ Q, |rhoPlusSum q - mainPlus q| ≤ errPlus q) :
    ∀ q ∈ Q, mainMinus q - errMinus q ≤ piA q ∧ piA q ≤ mainPlus q + errPlus q := by
  intro q hq
  have h1 := (abs_le.mp (hElo q hq)).1
  have h2 := (abs_le.mp (hEhi q hq)).2
  have hl := hlo q hq
  have hu := hhi q hq
  exact ⟨by linarith, by linarith⟩

/-- Almost-all-moduli bad-set count bound from combined majorant/minorant error budget. -/
theorem harman_almost_all_moduli_bad_card_le {ι : Type*} [DecidableEq ι] (Q : Finset ι)
    (errMinus errPlus : ι → ℝ) {δ B : ℝ} (_hδ : 0 < δ)
    (hlo : ∀ q ∈ Q, 0 ≤ errMinus q) (hhi : ∀ q ∈ Q, 0 ≤ errPlus q)
    (hsum : ∑ q ∈ Q, (errMinus q + errPlus q) ≤ B) :
    ((Q.filter (fun q => δ ≤ errMinus q ∨ δ ≤ errPlus q)).card : ℝ) * δ ≤ B := by
  classical
  set Bad := Q.filter (fun q => δ ≤ errMinus q ∨ δ ≤ errPlus q)
  have hsub : Bad ⊆ Q := Finset.filter_subset _ _
  calc (Bad.card : ℝ) * δ
      = ∑ _q ∈ Bad, δ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ Bad, (errMinus q + errPlus q) := by
        refine Finset.sum_le_sum (fun q hq => ?_)
        have hqQ : q ∈ Q := hsub hq
        have h1 := hlo q hqQ
        have h2 := hhi q hqQ
        rcases (Finset.mem_filter.mp hq).2 with h | h <;> linarith
    _ ≤ ∑ q ∈ Q, (errMinus q + errPlus q) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ => add_nonneg (hlo q hq) (hhi q hq))
    _ ≤ B := hsum

/-!
## 5. Uniform Weighted Chen 1+2 Sieve and Liouville Sign-Change Bridges
-/

/-- Uniform weighted Chen 1+2 sieve upper bound: any weight `w <= 1` that is nonpositive on
numbers with `Omega(n) >= 3` has sum bounded by the count of `P_2` elements (`Omega(n) <= 2`). -/
theorem chen_uniform_weight_sieve_le_p2_card (S : Finset ℕ) (w : ℕ → ℝ)
    (hle1 : ∀ n ∈ S, w n ≤ 1)
    (hnonpos : ∀ n ∈ S, 3 ≤ ArithmeticFunction.cardFactors n → w n ≤ 0) :
    ∑ n ∈ S, w n ≤ ((S.filter (fun n => ArithmeticFunction.cardFactors n ≤ 2)).card : ℝ) := by
  classical
  have hsplit := (Finset.sum_filter_add_sum_filter_not S
    (fun n => ArithmeticFunction.cardFactors n ≤ 2) w).symm
  have hp2 : ∑ n ∈ S.filter (fun n => ArithmeticFunction.cardFactors n ≤ 2), w n ≤
      ((S.filter (fun n => ArithmeticFunction.cardFactors n ≤ 2)).card : ℝ) := by
    calc ∑ n ∈ S.filter (fun n => ArithmeticFunction.cardFactors n ≤ 2), w n
        ≤ ∑ _n ∈ S.filter (fun n => ArithmeticFunction.cardFactors n ≤ 2), (1 : ℝ) :=
          Finset.sum_le_sum (fun n hn => hle1 n (Finset.mem_filter.mp hn).1)
      _ = ((S.filter (fun n => ArithmeticFunction.cardFactors n ≤ 2)).card : ℝ) := by
          simp
  have hrest : ∑ n ∈ S.filter (fun n => ¬ ArithmeticFunction.cardFactors n ≤ 2), w n ≤ 0 := by
    refine Finset.sum_nonpos (fun n hn => ?_)
    obtain ⟨hnS, hnot⟩ := Finset.mem_filter.mp hn
    exact hnonpos n hnS (by omega)
  linarith

/-- Positivity of a single uniform Chen sieve weight yields an element with at most two
prime factors counted with multiplicity (Li-Shen, 2026). -/
theorem chen_exists_p2_of_uniform_weight_pos (S : Finset ℕ) (w : ℕ → ℝ)
    (hle1 : ∀ n ∈ S, w n ≤ 1)
    (hnonpos : ∀ n ∈ S, 3 ≤ ArithmeticFunction.cardFactors n → w n ≤ 0)
    (hpos : 0 < ∑ n ∈ S, w n) :
    ∃ n ∈ S, ArithmeticFunction.cardFactors n ≤ 2 := by
  have hcard_pos : (0 : ℝ) < ((S.filter (fun n => ArithmeticFunction.cardFactors n ≤ 2)).card : ℝ) :=
    lt_of_lt_of_le hpos (chen_uniform_weight_sieve_le_p2_card S w hle1 hnonpos)
  have hne : (S.filter (fun n => ArithmeticFunction.cardFactors n ≤ 2)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty] at hcard_pos
    simp at hcard_pos
  obtain ⟨n, hn⟩ := hne
  exact ⟨n, (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩

private theorem liouville_eq_one_or_neg_one {n : ℕ} (hn : 0 < n) :
    ArithmeticFunction.liouville n = 1 ∨ ArithmeticFunction.liouville n = -1 := by
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  have hliouv : ArithmeticFunction.liouville n = (-1 : ℤ) ^ ArithmeticFunction.cardFactors n := by
    rw [ArithmeticFunction.liouville_apply]
    exact hne
  rw [hliouv]
  rcases Nat.even_or_odd (ArithmeticFunction.cardFactors n) with hev | hodd
  · left
    exact hev.neg_one_pow
  · right
    exact hodd.neg_one_pow

/-- Weighted Liouville sign-change criterion (Ford-Radziwill, 2026): strict cancellation
`|sum_{n in A} w(n) * lambda(n)| < sum_{n in A} w(n)` forces both `lambda(m) = -1` and
`lambda(n) = 1` on positive-weight elements of `A`. -/
theorem liouville_weighted_sign_change_of_abs_sum_lt {A : Finset ℕ} (w : ℕ → ℝ)
    (hw : ∀ n ∈ A, 0 ≤ w n) (hposA : ∀ n ∈ A, 0 < n)
    (hlt : |∑ n ∈ A, w n * (ArithmeticFunction.liouville n : ℝ)| < ∑ n ∈ A, w n) :
    (∃ m ∈ A, 0 < w m ∧ ArithmeticFunction.liouville m = -1) ∧
    (∃ n ∈ A, 0 < w n ∧ ArithmeticFunction.liouville n = 1) := by
  have hsum_nonneg : 0 ≤ ∑ n ∈ A, w n := Finset.sum_nonneg hw
  refine ⟨?_, ?_⟩
  · by_contra hno
    push Not at hno
    have heq : ∑ n ∈ A, w n * (ArithmeticFunction.liouville n : ℝ) = ∑ n ∈ A, w n := by
      refine Finset.sum_congr rfl (fun n hn => ?_)
      by_cases hw0 : w n = 0
      · simp [hw0]
      · have hwpos : 0 < w n := lt_of_le_of_ne (hw n hn) (Ne.symm hw0)
        rcases liouville_eq_one_or_neg_one (hposA n hn) with h1 | hm1
        · simp [h1]
        · exact absurd hm1 (hno n hn hwpos)
    rw [heq, abs_of_nonneg hsum_nonneg] at hlt
    exact lt_irrefl _ hlt
  · by_contra hno
    push Not at hno
    have heq : ∑ n ∈ A, w n * (ArithmeticFunction.liouville n : ℝ) = -∑ n ∈ A, w n := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      by_cases hw0 : w n = 0
      · simp [hw0]
      · have hwpos : 0 < w n := lt_of_le_of_ne (hw n hn) (Ne.symm hw0)
        rcases liouville_eq_one_or_neg_one (hposA n hn) with h1 | hm1
        · exact absurd h1 (hno n hn hwpos)
        · simp [hm1]
    rw [heq, abs_neg, abs_of_nonneg hsum_nonneg] at hlt
    exact lt_irrefl _ hlt

/-- Unweighted Liouville sign-change criterion on any finite set of positive integers
(such as an arithmetic progression segment `n <= X, n = a mod q`). -/
theorem liouville_sign_change_of_abs_sum_lt_card {A : Finset ℕ}
    (hposA : ∀ n ∈ A, 0 < n)
    (hlt : |∑ n ∈ A, (ArithmeticFunction.liouville n : ℝ)| < (A.card : ℝ)) :
    (∃ m ∈ A, ArithmeticFunction.liouville m = -1) ∧
    (∃ n ∈ A, ArithmeticFunction.liouville n = 1) := by
  have hlt' : |∑ n ∈ A, (1 : ℝ) * (ArithmeticFunction.liouville n : ℝ)| < ∑ _n ∈ A, (1 : ℝ) := by
    simpa using hlt
  obtain ⟨⟨m, hm, _, hlm⟩, ⟨n, hn, _, hln⟩⟩ :=
    liouville_weighted_sign_change_of_abs_sum_lt (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) hposA hlt'
  exact ⟨⟨m, hm, hlm⟩, ⟨n, hn, hln⟩⟩

end GoldbachCircleToolkit.RecentGoldbach
