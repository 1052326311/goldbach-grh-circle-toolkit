/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 toolkit for polynomial additive-energy barriers and
dyadic/structural exception-set reductions.
Depends ONLY on Mathlib (zero external axioms; strictly [propext, Classical.choice, Quot.sound]).
Static-guard clean: no double quotes, no guillemets, no percent operator.

Key result (`universal_quadratic_moment_barrier`):
  For EVERY moment order r ≥ 2, EVERY target exponent α ∈ (0, 1 / 2) (such as α = 3 / 7),
  and EVERY parameter pair (η, β) that would make the GRH L¹/L²-interpolated inequality
  |A|^(2r) ≤ N · (N^η |A|^β) imply |A| ≤ N^α (i.e., 1 + η + α β ≤ 2 r α),
  there exist arbitrarily large N and scaled arithmetic progressions A ⊆ [1, N] whose
  2r-th quadratic additive energy strictly exceeds C · N^η · |A|^β.
  Thus NO pure black-box L^(2r)-moment bound can break the quadratic 1 / 2 barrier.
-/
import Mathlib

section PolynomialMomentBarrierKitSection

open Filter Finset
open scoped BigOperators Classical

namespace GoldbachCircleToolkit

/-! ## Section 1: Fiberwise Cauchy-Schwarz for General Collision Counts -/

/-- Number of ordered collision pairs `(x, y) ∈ S × S` with `F x = F y`. -/
def collisionCount {α β : Type*} [DecidableEq β] (S : Finset α) (F : α → β) : ℕ :=
  ((S ×ˢ S).filter (fun z => F z.1 = F z.2)).card

/-- Exact fiber-square decomposition: `collisionCount S F = ∑ b ∈ S.image F, |F⁻¹(b) ∩ S|²`. -/
theorem collisionCount_eq_sum_fiber_sq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (F : α → β) :
    collisionCount S F = ∑ b ∈ S.image F, (S.filter (fun x => F x = b)).card ^ 2 := by
  unfold collisionCount
  have hbi : (S ×ˢ S).filter (fun z => F z.1 = F z.2) =
      (S.image F).biUnion (fun b => S.filter (fun x => F x = b) ×ˢ S.filter (fun x => F x = b)) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, mem_biUnion, mem_image]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy⟩
      exact ⟨F x, ⟨x, hx, rfl⟩, ⟨hx, rfl⟩, ⟨hy, hxy.symm⟩⟩
    · rintro ⟨b, -, ⟨hx, hxb⟩, ⟨hy, hyb⟩⟩
      exact ⟨⟨hx, hy⟩, hxb.trans hyb.symm⟩
  have hdisj : Set.PairwiseDisjoint (↑(S.image F) : Set β)
      (fun b => S.filter (fun x => F x = b) ×ˢ S.filter (fun x => F x = b)) := by
    intro b₁ _ b₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [mem_product, mem_filter] at h1 h2
    exact hne (h1.1.2.symm.trans h2.1.2)
  rw [hbi, card_biUnion hdisj]
  apply sum_congr rfl
  intro b _
  rw [card_product, sq]

/-- Fiberwise Cauchy-Schwarz lower bound on collision counts:
`|S|² ≤ |F(S)| · collisionCount S F`. -/
theorem collisionCount_ge_sq_div_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (F : α → β) :
    (S.card : ℝ) ^ 2 ≤ ((S.image F).card : ℝ) * (collisionCount S F : ℝ) := by
  set s := S.image F
  set f : β → ℝ := fun b => ((S.filter (fun x => F x = b)).card : ℝ)
  have hsumNat : ∑ b ∈ s, (S.filter (fun x => F x = b)).card = S.card :=
    (Finset.card_eq_sum_card_image F S).symm
  have hsumR : ∑ b ∈ s, f b = (S.card : ℝ) := by
    dsimp [f]
    exact_mod_cast hsumNat
  have hcolR : ∑ b ∈ s, (f b) ^ 2 = (collisionCount S F : ℝ) := by
    dsimp [f, s]
    rw [collisionCount_eq_sum_fiber_sq]
    push_cast
    rfl
  have h0 : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 :=
    sum_nonneg fun a _ => sum_nonneg fun b _ => sq_nonneg _
  have hcross : ∑ a ∈ s, ∑ b ∈ s, (2 * f a * f b) = 2 * (∑ a ∈ s, f a) ^ 2 := by
    have h1 : ∀ a ∈ s, ∑ b ∈ s, (2 * f a * f b) = (2 * f a) * ∑ b ∈ s, f b :=
      fun a _ => (Finset.mul_sum s f (2 * f a)).symm
    rw [sum_congr rfl h1, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hleft : ∑ a ∈ s, ∑ b ∈ s, (f a) ^ 2 = (s.card : ℝ) * ∑ a ∈ s, (f a) ^ 2 := by
    simp only [sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hright : ∑ a ∈ s, ∑ b ∈ s, (f b) ^ 2 = (s.card : ℝ) * ∑ b ∈ s, (f b) ^ 2 := by
    simp only [sum_const, nsmul_eq_mul]
  have hexp : ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 =
      2 * ((s.card : ℝ) * ∑ a ∈ s, (f a) ^ 2 - (∑ a ∈ s, f a) ^ 2) := by
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib]
    rw [hleft, hright, hcross]
    ring
  rw [hexp, hsumR, hcolR] at h0
  linarith

/-! ## Section 2: Scaled Arithmetic Progression & Universal All-r Moment Barrier -/

/-- Scaled arithmetic progression `A(d, L) = {d * (L + i) | 0 ≤ i < L}`. -/
def scaledAP (d L : ℕ) : Finset ℕ :=
  (range L).image (fun i => d * (L + i))

theorem scaledAP_card {d L : ℕ} (hd : 1 ≤ d) : (scaledAP d L).card = L := by
  unfold scaledAP
  rw [card_image_of_injective]
  · exact card_range L
  · intro i j hij
    have hd0 : d ≠ 0 := by omega
    have h1 : L + i = L + j := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) hij
    omega

theorem scaledAP_subset_Icc {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) :
    scaledAP d L ⊆ Icc 1 (2 * d * L) := by
  intro x hx
  unfold scaledAP at hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  have hiL : i < L := mem_range.mp hi
  rw [mem_Icc]
  constructor
  · have h1 : 1 * 1 ≤ d * (L + i) := Nat.mul_le_mul hd (by omega)
    omega
  · have h2 : d * (L + i) ≤ d * (2 * L) := Nat.mul_le_mul_left d (by omega)
    linarith

/-- The `r`-fold quadratic additive energy `E_r(A)` counting ordered pairs of `r`-tuples
`(u, v) ∈ A^r × A^r` with `∑ u_j² = ∑ v_j²`. -/
def quadEnergy (r : ℕ) (A : Finset ℕ) : ℕ :=
  collisionCount (Fintype.piFinset (fun _ : Fin r => A)) (fun u => ∑ j : Fin r, (u j) ^ 2)

/-- Lower bound on the `r`-fold quadratic additive energy of `scaledAP d L`:
`L^(2r) ≤ 4 r L² · E_r(scaledAP d L)`. -/
theorem scaledAP_quadEnergy_lower {r d L : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) (hL : 1 ≤ L) :
    (L : ℝ) ^ (2 * r) ≤ 4 * (r : ℝ) * (L : ℝ) ^ 2 * (quadEnergy r (scaledAP d L) : ℝ) := by
  set A := scaledAP d L
  set S := Fintype.piFinset (fun _ : Fin r => A)
  set F : (Fin r → ℕ) → ℕ := fun u => ∑ j : Fin r, (u j) ^ 2
  have hScard : S.card = L ^ r := by
    dsimp [S]
    rw [Fintype.card_piFinset]
    simp [A, scaledAP_card hd]
  have himgSub : S.image F ⊆ (range (4 * r * L ^ 2)).image (fun m => d ^ 2 * m) := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
    have hmem : ∀ j : Fin r, ∃ i < L, u j = d * (L + i) := by
      intro j
      have hj : u j ∈ A := (Fintype.mem_piFinset.mp hu) j
      obtain ⟨i, hi, heq⟩ := mem_image.mp hj
      exact ⟨i, mem_range.mp hi, heq.symm⟩
    choose idx hidx hval using hmem
    refine mem_image.mpr ⟨∑ j : Fin r, (L + idx j) ^ 2, ?_, ?_⟩
    · rw [mem_range]
      have hterm : ∀ j : Fin r, (L + idx j) ^ 2 < 4 * L ^ 2 := by
        intro j
        have h1 : L + idx j < 2 * L := by have := hidx j; omega
        nlinarith
      have hfin : (Finset.univ : Finset (Fin r)).Nonempty := by
        exact ⟨⟨0, by omega⟩, mem_univ _⟩
      calc ∑ j : Fin r, (L + idx j) ^ 2
          < ∑ _j : Fin r, (4 * L ^ 2) := Finset.sum_lt_sum_of_nonempty hfin fun j _ => hterm j
        _ = r * (4 * L ^ 2) := by simp
        _ = 4 * r * L ^ 2 := by ring
    · dsimp [F]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hval j]
      ring
  have himgCard : (S.image F).card ≤ 4 * r * L ^ 2 :=
    (card_le_card himgSub).trans (card_image_le.trans (by rw [card_range]))
  have hcs := collisionCount_ge_sq_div_image S F
  have hScardR : ((S.card : ℝ) ^ 2) = (L : ℝ) ^ (2 * r) := by
    rw [hScard]
    push_cast
    rw [← pow_mul, mul_comm]
  have himgR : ((S.image F).card : ℝ) ≤ 4 * (r : ℝ) * (L : ℝ) ^ 2 := by
    exact_mod_cast himgCard
  rw [hScardR] at hcs
  calc (L : ℝ) ^ (2 * r)
      ≤ ((S.image F).card : ℝ) * (collisionCount S F : ℝ) := hcs
    _ ≤ (4 * (r : ℝ) * (L : ℝ) ^ 2) * (collisionCount S F : ℝ) :=
        mul_le_mul_of_nonneg_right himgR (Nat.cast_nonneg _)

/-- **Sharp All-`r` Quadratic Moment Barrier**:
For EVERY `r ≥ 1`, EVERY `α ∈ (0, 1)`, and EVERY `(η, β)` with `η + α * β < (2 * r - 2) * α`,
there exist arbitrarily large `N` and scaled arithmetic progressions `A ⊆ [1, N]` whose `r`-fold
quadratic energy strictly exceeds `C * N^η * |A|^β`.
Specializing `r = 4, α = 3 / 7, η = 1 / 14, β = 17 / 3` (`35 / 14 < 36 / 14`) immediately
recovers and generalizes the 8th-moment obstruction in `#5624`. -/
theorem quadratic_moment_barrier_sharp {r : ℕ} (hr : 1 ≤ r) {α η β C : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hC : 0 < C)
    (hsharp : η + α * β < (2 * (r : ℝ) - 2) * α) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧
      C * (N : ℝ) ^ η * (A.card : ℝ) ^ β < (quadEnergy r A : ℝ) := by
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  set γ : ℝ := (1 - α) / α
  have hγPos : 0 < γ := div_pos (by linarith) hα0
  have hγOne : γ + 1 = 1 / α := by
    dsimp [γ]
    field_simp
    ring
  set Δ : ℝ := (2 * (r : ℝ) - 2) - (η / α + β)
  have hΔPos : 0 < Δ := by
    have hmul : α * Δ = α * (2 * (r : ℝ) - 2) - (η + α * β) := by
      dsimp [Δ]
      field_simp
    have hpos : 0 < α * Δ := by linarith
    exact (mul_pos_iff_of_pos_left hα0).mp hpos
  set K : ℝ := max ((2 : ℝ) ^ η) ((4 : ℝ) ^ η)
  have hKpos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) η) (le_max_left _ _)
  have h4rCK : 0 < 4 * (r : ℝ) * C * K := by positivity
  have htend : Tendsto (fun t : ℕ => (t : ℝ) ^ Δ) atTop atTop :=
    (tendsto_rpow_atTop hΔPos).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ t : ℕ in atTop, 4 * (r : ℝ) * C * K < (t : ℝ) ^ Δ :=
    htend.eventually (eventually_gt_atTop (4 * (r : ℝ) * C * K))
  obtain ⟨t, htBig, htMax⟩ := (hev.and (eventually_ge_atTop (max 2 N₀))).exists
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) htMax
  have htN₀ : N₀ ≤ t := le_trans (le_max_right _ _) htMax
  have ht1 : 1 ≤ t := by omega
  have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
  have htPos : (0 : ℝ) < (t : ℝ) := by positivity
  set d : ℕ := Nat.ceil ((t : ℝ) ^ γ)
  have htγGe1 : (1 : ℝ) ≤ (t : ℝ) ^ γ := Real.one_le_rpow htR hγPos.le
  have hdGe : (t : ℝ) ^ γ ≤ (d : ℝ) := Nat.le_ceil _
  have hd1 : 1 ≤ d := by
    have : (1 : ℝ) ≤ (d : ℝ) := htγGe1.trans hdGe
    exact_mod_cast this
  have hdLe : (d : ℝ) ≤ 2 * (t : ℝ) ^ γ := by
    have hlt : (d : ℝ) < (t : ℝ) ^ γ + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  set N : ℕ := 2 * d * t
  have hNN₀ : N₀ ≤ N := by
    have : t ≤ 2 * d * t := by nlinarith
    exact htN₀.trans this
  have hNlow : 2 * (t : ℝ) ^ (1 / α) ≤ (N : ℝ) := by
    have h1 : (N : ℝ) = 2 * (d : ℝ) * (t : ℝ) := by dsimp [N]; push_cast; ring
    rw [h1, ← hγOne, Real.rpow_add htPos, Real.rpow_one]
    nlinarith
  have hNhigh : (N : ℝ) ≤ 4 * (t : ℝ) ^ (1 / α) := by
    have h1 : (N : ℝ) = 2 * (d : ℝ) * (t : ℝ) := by dsimp [N]; push_cast; ring
    rw [h1, ← hγOne, Real.rpow_add htPos, Real.rpow_one]
    nlinarith
  have hNeta : (N : ℝ) ^ η ≤ K * (t : ℝ) ^ (η / α) := by
    have hpow : ((t : ℝ) ^ (1 / α)) ^ η = (t : ℝ) ^ (η / α) := by
      rw [← Real.rpow_mul htPos.le]
      congr 1
      ring
    by_cases hη : 0 ≤ η
    · calc (N : ℝ) ^ η
          ≤ (4 * (t : ℝ) ^ (1 / α)) ^ η := Real.rpow_le_rpow (by positivity) hNhigh hη
        _ = (4 : ℝ) ^ η * ((t : ℝ) ^ (1 / α)) ^ η :=
            Real.mul_rpow (by norm_num) (Real.rpow_nonneg htPos.le _)
        _ = (4 : ℝ) ^ η * (t : ℝ) ^ (η / α) := by rw [hpow]
        _ ≤ K * (t : ℝ) ^ (η / α) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg htPos.le _)
    · push Not at hη
      calc (N : ℝ) ^ η
          ≤ (2 * (t : ℝ) ^ (1 / α)) ^ η :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hNlow hη.le
        _ = (2 : ℝ) ^ η * ((t : ℝ) ^ (1 / α)) ^ η :=
            Real.mul_rpow (by norm_num) (Real.rpow_nonneg htPos.le _)
        _ = (2 : ℝ) ^ η * (t : ℝ) ^ (η / α) := by rw [hpow]
        _ ≤ K * (t : ℝ) ^ (η / α) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg htPos.le _)
  refine ⟨N, hNN₀, scaledAP d t, scaledAP_subset_Icc hd1 ht1, ?_⟩
  rw [scaledAP_card hd1]
  have hlow := scaledAP_quadEnergy_lower hr hd1 ht1
  have hEge : (t : ℝ) ^ (2 * (r : ℝ) - 2) / (4 * (r : ℝ)) ≤ (quadEnergy r (scaledAP d t) : ℝ) := by
    have hpow1 : (t : ℝ) ^ (2 * r) = (t : ℝ) ^ (2 * (r : ℝ) - 2) * (t : ℝ) ^ (2 : ℕ) := by
      have hcast : (t : ℝ) ^ (2 * r) = (t : ℝ) ^ ((2 * r : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      have hcast2 : (t : ℝ) ^ (2 : ℕ) = (t : ℝ) ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      rw [hcast, hcast2, ← Real.rpow_add htPos]
      congr 1
      push_cast
      ring
    rw [hpow1] at hlow
    have ht2pos : (0 : ℝ) < (t : ℝ) ^ (2 : ℕ) := by positivity
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hstrict : C * K * (t : ℝ) ^ (η / α + β) < (t : ℝ) ^ (2 * (r : ℝ) - 2) / (4 * (r : ℝ)) := by
    have hsplit : (t : ℝ) ^ (2 * (r : ℝ) - 2) = (t : ℝ) ^ Δ * (t : ℝ) ^ (η / α + β) := by
      rw [← Real.rpow_add htPos]
      congr 1
      dsimp [Δ]
      ring
    rw [hsplit, lt_div_iff₀ (by positivity)]
    have hposPow : 0 < (t : ℝ) ^ (η / α + β) := Real.rpow_pos_of_pos htPos _
    have h1 := mul_lt_mul_of_pos_right htBig hposPow
    linarith
  have hrhsLe : C * (N : ℝ) ^ η * (t : ℝ) ^ β ≤ C * K * (t : ℝ) ^ (η / α + β) := by
    rw [Real.rpow_add htPos]
    have hβpos : 0 ≤ (t : ℝ) ^ β := Real.rpow_nonneg htPos.le _
    have h1 := mul_le_mul_of_nonneg_left hNeta hC.le
    have h2 := mul_le_mul_of_nonneg_right h1 hβpos
    linarith
  exact lt_of_le_of_lt hrhsLe (lt_of_lt_of_le hstrict hEge)

/-- **Universal All-`r` Quadratic Moment Barrier**:
For EVERY `r ≥ 2`, EVERY target exponent `α ∈ (0, 1 / 2)` (e.g. `α = 3 / 7`), and EVERY pair
`(η, β)` satisfying `1 + η + α * β ≤ 2 * r * α` (the necessary condition for an abstract bound
`E_r(A) ≤ C N^η |A|^β` combined with the GRH `L¹/L²` interpolation `|A|^(2r) ≤ N · E_r(A)`
to imply `|A| ≤ N^α`), the energy bound fails on scaled arithmetic progressions `A ⊆ [1, N]`
for arbitrarily large `N` and every constant `C > 0`. -/
theorem universal_quadratic_moment_barrier {r : ℕ} (hr : 2 ≤ r) {α η β C : ℝ}
    (hα0 : 0 < α) (hαHalf : α < 1 / 2) (hC : 0 < C)
    (hnec : 1 + η + α * β ≤ 2 * (r : ℝ) * α) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧
      C * (N : ℝ) ^ η * (A.card : ℝ) ^ β < (quadEnergy r A : ℝ) :=
  quadratic_moment_barrier_sharp (by omega) hα0 (by linarith) hC (by linarith) N₀

/-! ## Section 3: Structural Divisor Partition & Dyadic Power-Saving Assembly -/

/-- Exact partition of any finite set `A ⊆ ℕ` at divisor cutoff `D`:
elements carrying a divisor `d > D` plus `D`-divisor-bounded elements.
Note: because `n ∣ n` for every `n`, the second filter is empty whenever every element
of `A` exceeds `D`. For non-vacuous structural/pseudorandom decomposition on a dyadic
slice `[L, 2L)` with `D < L`, use `properDivisor_split_card` below or
`QuadraticStructuralDecompKit.heavy_divisor_fiber_peeling`. -/
theorem divisor_split_card (A : Finset ℕ) (D : ℕ) :
    A.card = (A.filter (fun n => ∃ d, D < d ∧ d ∣ n)).card +
      (A.filter (fun n => ∀ d, d ∣ n → d ≤ D)).card := by
  have hunion : A = A.filter (fun n => ∃ d, D < d ∧ d ∣ n) ∪
      A.filter (fun n => ∀ d, d ∣ n → d ≤ D) := by
    ext n
    simp only [mem_union, mem_filter]
    constructor
    · intro hn
      by_cases h : ∃ d, D < d ∧ d ∣ n
      · exact Or.inl ⟨hn, h⟩
      · refine Or.inr ⟨hn, fun d hd => ?_⟩
        by_contra hlt
        push Not at hlt
        exact h ⟨d, hlt, hd⟩
    · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
  have hdisj : Disjoint (A.filter (fun n => ∃ d, D < d ∧ d ∣ n))
      (A.filter (fun n => ∀ d, d ∣ n → d ≤ D)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    obtain ⟨d, hgt, hd⟩ := (mem_filter.mp h1).2
    have hle := (mem_filter.mp h2).2 d hd
    omega
  conv_lhs => rw [hunion]
  exact card_union_of_disjoint hdisj

/-- Non-vacuous proper-divisor partition of `A ⊆ ℕ` at cutoff `D`:
elements possessing a strictly proper divisor `D < d < n` (`d ∣ n`) plus elements whose
proper divisors all lie in `[1, D]` (which in particular retains all primes in `A`). -/
theorem properDivisor_split_card (A : Finset ℕ) (D : ℕ) :
    A.card = (A.filter (fun n => ∃ d, D < d ∧ d < n ∧ d ∣ n)).card +
      (A.filter (fun n => ∀ d, d < n → d ∣ n → d ≤ D)).card := by
  have hunion : A = A.filter (fun n => ∃ d, D < d ∧ d < n ∧ d ∣ n) ∪
      A.filter (fun n => ∀ d, d < n → d ∣ n → d ≤ D) := by
    ext n
    simp only [mem_union, mem_filter]
    constructor
    · intro hn
      by_cases h : ∃ d, D < d ∧ d < n ∧ d ∣ n
      · exact Or.inl ⟨hn, h⟩
      · refine Or.inr ⟨hn, fun d hdn hd => ?_⟩
        by_contra hlt
        push Not at hlt
        exact h ⟨d, hlt, hdn, hd⟩
    · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
  have hdisj : Disjoint (A.filter (fun n => ∃ d, D < d ∧ d < n ∧ d ∣ n))
      (A.filter (fun n => ∀ d, d < n → d ∣ n → d ≤ D)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    obtain ⟨d, hgt, hlt, hd⟩ := (mem_filter.mp h1).2
    have hle := (mem_filter.mp h2).2 d hlt hd
    omega
  conv_lhs => rw [hunion]
  exact card_union_of_disjoint hdisj

/-- Reusable dyadic-to-interval power-saving assembly:
if every dyadic slice `[2^k, 2^(k+1))` has at most `C₀ · (2^k)^γ` bad elements (`γ > 0`),
then `[1, N]` has at most `C₀ · (2^γ / (2^γ - 1)) · N^γ` bad elements for every `N ≥ 1`. -/
theorem dyadic_power_union_bound (bad : ℕ → Prop) {C₀ γ : ℝ} (hC₀ : 0 ≤ C₀) (hγ : 0 < γ)
    (hdyadic : ∀ k : ℕ, (((Ico (2 ^ k) (2 ^ (k + 1))).filter bad).card : ℝ) ≤
      C₀ * ((2 ^ k : ℕ) : ℝ) ^ γ) {N : ℕ} (hN : 1 ≤ N) :
    (((Icc 1 N).filter bad).card : ℝ) ≤
      (C₀ * ((2 : ℝ) ^ γ / ((2 : ℝ) ^ γ - 1))) * (N : ℝ) ^ γ := by
  set K := Nat.log 2 N
  have hKle : 2 ^ K ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hKlt : N < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hsub : (Icc 1 N).filter bad ⊆
      (range (K + 1)).biUnion (fun k => (Ico (2 ^ k) (2 ^ (k + 1))).filter bad) := by
    intro n hn
    simp only [mem_filter, mem_Icc, mem_biUnion, mem_range, mem_Ico] at hn ⊢
    refine ⟨Nat.log 2 n, ?_, ⟨Nat.pow_log_le_self 2 (by omega),
      Nat.lt_pow_succ_log_self (by decide) n⟩, hn.2⟩
    have hlogle : Nat.log 2 n ≤ Nat.log 2 N := Nat.log_mono_right hn.1.2
    omega
  have hcard : (((Icc 1 N).filter bad).card : ℝ) ≤
      ∑ k ∈ range (K + 1), (((Ico (2 ^ k) (2 ^ (k + 1))).filter bad).card : ℝ) := by
    have hnat : ((Icc 1 N).filter bad).card ≤
        ∑ k ∈ range (K + 1), ((Ico (2 ^ k) (2 ^ (k + 1))).filter bad).card :=
      (card_le_card hsub).trans card_biUnion_le
    exact_mod_cast hnat
  set r : ℝ := (2 : ℝ) ^ γ
  have hrGt1 : 1 < r := Real.one_lt_rpow (by norm_num) hγ
  have hrSubPos : 0 < r - 1 := by linarith
  have hterm : ∀ k ∈ range (K + 1),
      (((Ico (2 ^ k) (2 ^ (k + 1))).filter bad).card : ℝ) ≤ C₀ * r ^ k := by
    intro k _
    have hk := hdyadic k
    have hpow : ((2 ^ k : ℕ) : ℝ) ^ γ = r ^ k := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) k,
        ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_natCast]
    rwa [hpow] at hk
  have hsum : ∑ k ∈ range (K + 1), (((Ico (2 ^ k) (2 ^ (k + 1))).filter bad).card : ℝ) ≤
      C₀ * ∑ k ∈ range (K + 1), r ^ k := by
    rw [Finset.mul_sum]
    exact sum_le_sum hterm
  have hgeom : ∑ k ∈ range (K + 1), r ^ k = (r ^ (K + 1) - 1) / (r - 1) :=
    geom_sum_eq hrGt1.ne' (K + 1)
  have hgeomLe : (r ^ (K + 1) - 1) / (r - 1) ≤ (r / (r - 1)) * r ^ K := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hrSubPos, pow_succ']
    linarith
  have hrKLe : r ^ K ≤ (N : ℝ) ^ γ := by
    have hpow : r ^ K = ((2 ^ K : ℕ) : ℝ) ^ γ := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) K,
        ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_natCast]
    rw [hpow]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hKle) hγ.le
  calc (((Icc 1 N).filter bad).card : ℝ)
      ≤ ∑ k ∈ range (K + 1), (((Ico (2 ^ k) (2 ^ (k + 1))).filter bad).card : ℝ) := hcard
    _ ≤ C₀ * ∑ k ∈ range (K + 1), r ^ k := hsum
    _ = C₀ * ((r ^ (K + 1) - 1) / (r - 1)) := by rw [hgeom]
    _ ≤ C₀ * ((r / (r - 1)) * r ^ K) := mul_le_mul_of_nonneg_left hgeomLe hC₀
    _ ≤ C₀ * ((r / (r - 1)) * (N : ℝ) ^ γ) := by
        apply mul_le_mul_of_nonneg_left _ hC₀
        exact mul_le_mul_of_nonneg_left hrKLe (by positivity)
    _ = (C₀ * (r / (r - 1))) * (N : ℝ) ^ γ := by ring

end GoldbachCircleToolkit

end PolynomialMomentBarrierKitSection
