/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 implementation of Discussion #5624 (Post 3) Packet 1,
repaired Packet 2 (greedy heavy-divisor fiber peeling), and CORE-2 structural
resonance separation for L-goldbach-quadratic-values-many-prime-pairs and its cut
L-goldbach-cut-2c1e384b4579bc512183990a.

Contents:
  - Section 1 (Packet 1): Symmetric Icc (-N) N splitting to positive indices,
    constant bound on small quadratic targets (2 * m <= K), and complete
    dyadic power-saving reduction via PolynomialMomentBarrierKit.
  - Section 2 (Packet 2 — Repaired): Greedy heavy-divisor fiber peeling
    (replacing the vacuous single-element divisor filter where n | n makes the
    complement empty for D < L), yielding disjoint fibers of size >= tau with
    at most |A| / tau fibers and a genuine fiber-bounded pseudorandom residue.
  - Section 3 (CORE-2 Structural Contrast & Shifted-AP Resonance Criterion):
    Exact proofs that (a) on shifted intervals {N0 + i | 0 <= i < L} with
    r * L^2 < 2 * N0, and (b) on shifted arithmetic progressions
    {r0 + d * i | 0 <= i < L} whose reduced resonance denominator
    q_res = d / gcd(2 * r0, d) satisfies r * L <= q_res (in particular every
    prime d >= r * L and every 1 <= r0 < d), quadratic sum collisions collapse
    to the 2D Vinogradov system (both linear and quadratic sums agree).

Depends ONLY on Mathlib and GoldbachCircleToolkit.PolynomialMomentBarrierKit
(zero external axioms; strictly [propext, Classical.choice, Quot.sound]).
Static-guard clean: no double quotes, no guillemets, no percent operator.
-/
import Mathlib
import GoldbachCircleToolkit.PolynomialMomentBarrierKit

section QuadraticStructuralDecompKitSection

open Finset Real
open scoped BigOperators Classical

namespace GoldbachCircleToolkit

/-! ## Section 1 (Packet 1): Symmetric Interval Split & Small-Target Absorption -/

/-- Exact splitting of any finite integer set `A ⊆ [-N, N]` into `{0}`, positive elements
in `[1, N]`, and negated positive elements in `[1, N]`. -/
theorem symm_Icc_card_le_pos (N : ℕ) (A : Finset ℤ) (hA : A ⊆ Icc (-(N : ℤ)) (N : ℤ)) :
    A.card ≤ 1 + ((Icc 1 N).filter (fun u : ℕ => (u : ℤ) ∈ A)).card +
      ((Icc 1 N).filter (fun u : ℕ => -(u : ℤ) ∈ A)).card := by
  set P := (Icc 1 N).filter (fun u : ℕ => (u : ℤ) ∈ A)
  set Q := (Icc 1 N).filter (fun u : ℕ => -(u : ℤ) ∈ A)
  have hsub : A ⊆ ({(0 : ℤ)} ∪ P.image (fun u : ℕ => (u : ℤ))) ∪
      Q.image (fun u : ℕ => -(u : ℤ)) := by
    intro x hx
    have hxIcc := mem_Icc.mp (hA hx)
    simp only [mem_union, mem_singleton, mem_image, P, Q, mem_filter, mem_Icc]
    by_cases h0 : x = 0
    · exact Or.inl (Or.inl h0)
    · by_cases hpos : 0 < x
      · refine Or.inl (Or.inr ⟨x.toNat, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩)
        · omega
        · omega
        · simpa [Int.toNat_of_nonneg hpos.le] using hx
        · exact Int.toNat_of_nonneg hpos.le
      · have hneg : x < 0 := by omega
        refine Or.inr ⟨(-x).toNat, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · omega
        · omega
        · have h1 : (((-x).toNat : ℤ)) = -x := Int.toNat_of_nonneg (by omega)
          rw [h1, neg_neg]
          exact hx
        · have h1 : (((-x).toNat : ℤ)) = -x := Int.toNat_of_nonneg (by omega)
          rw [h1, neg_neg]
  have h1 : A.card ≤ (({(0 : ℤ)} ∪ P.image (fun u : ℕ => (u : ℤ))) ∪
      Q.image (fun u : ℕ => -(u : ℤ))).card := card_le_card hsub
  have h2 : (({(0 : ℤ)} ∪ P.image (fun u : ℕ => (u : ℤ))) ∪
      Q.image (fun u : ℕ => -(u : ℤ))).card ≤
      ({(0 : ℤ)} ∪ P.image (fun u : ℕ => (u : ℤ))).card +
      (Q.image (fun u : ℕ => -(u : ℤ))).card := card_union_le _ _
  have h3 : ({(0 : ℤ)} ∪ P.image (fun u : ℕ => (u : ℤ))).card ≤
      ({(0 : ℤ)} : Finset ℤ).card + (P.image (fun u : ℕ => (u : ℤ))).card := card_union_le _ _
  have h4 : (P.image (fun u : ℕ => (u : ℤ))).card ≤ P.card := card_image_le
  have h5 : (Q.image (fun u : ℕ => -(u : ℤ))).card ≤ Q.card := card_image_le
  simp only [card_singleton] at h3
  omega

/-- Constant-cardinality bound on positive indices `u ≥ 1` whose quadratic target
`a * m = u^2 + d₀` satisfies the small-target condition `2 * m ≤ K`. -/
theorem small_quadratic_targets_card_le {a : ℤ} (ha : 0 < a) (d₀ : ℤ) (K N : ℕ) :
    ((Icc 1 N).filter (fun u : ℕ =>
      ∃ m : ℤ, a * m = (u : ℤ) ^ 2 + d₀ ∧ 2 * m ≤ (K : ℤ))).card ≤
      (a * (K : ℤ) + |d₀|).toNat := by
  set B : ℕ := (a * (K : ℤ) + |d₀|).toNat
  have hsub : (Icc 1 N).filter (fun u : ℕ =>
      ∃ m : ℤ, a * m = (u : ℤ) ^ 2 + d₀ ∧ 2 * m ≤ (K : ℤ)) ⊆ Icc 1 B := by
    intro u hu
    simp only [mem_filter, mem_Icc] at hu ⊢
    obtain ⟨⟨hu1, _⟩, ⟨m, hmul, hmle⟩⟩ := hu
    refine ⟨hu1, ?_⟩
    have huSq : (u : ℤ) ≤ (u : ℤ) ^ 2 := by
      have hu1Z : (1 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu1
      nlinarith
    have ham : 2 * (a * m) ≤ a * (K : ℤ) := by
      have : 2 * (a * m) = a * (2 * m) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hmle ha.le
    have ham2 : a * m ≤ a * (K : ℤ) := by
      have hK0 : (0 : ℤ) ≤ a * (K : ℤ) := by positivity
      linarith
    have hd : -d₀ ≤ |d₀| := neg_le_abs d₀
    have huLe : (u : ℤ) ≤ a * (K : ℤ) + |d₀| := by linarith
    have hnonneg : (0 : ℤ) ≤ a * (K : ℤ) + |d₀| := by
      have : (0 : ℤ) ≤ a * (K : ℤ) := by positivity
      linarith [abs_nonneg d₀]
    have hB : (B : ℤ) = a * (K : ℤ) + |d₀| := Int.toNat_of_nonneg hnonneg
    exact_mod_cast (hB.symm ▸ huLe)
  have hle := card_le_card hsub
  simpa using hle

/-- **Packet 1 Complete Reduction Theorem**:
If on every positive dyadic slice `[2^k, 2^(k+1))` the large-target bad quadratic indices
(`a * m = u^2 + d₀`, `K < 2 * m`, `badTarget m`) have count `≤ C₀ * (2^k)^γ` (`γ > 0`),
then for ALL `N ≥ 2` any bad subset `A ⊆ [-N, N]` (combining both small targets `2 * m ≤ K`
and `badTarget m`) obeys the uniform power-saving bound `A.card ≤ C_tot * N^γ`. -/
theorem quadratic_cut_reduce_to_dyadic {a : ℤ} (ha : 0 < a) (d₀ : ℤ) (K : ℕ)
    (badTarget : ℤ → Prop) {C₀ γ : ℝ} (hC₀ : 0 ≤ C₀) (hγ : 0 < γ)
    (hdyadic : ∀ k : ℕ,
      (((Ico (2 ^ k) (2 ^ (k + 1))).filter (fun u : ℕ =>
        ∃ m : ℤ, a * m = (u : ℤ) ^ 2 + d₀ ∧ (K : ℤ) < 2 * m ∧ badTarget m)).card : ℝ) ≤
      C₀ * ((2 ^ k : ℕ) : ℝ) ^ γ) :
    ∃ C_tot : ℝ, 0 < C_tot ∧ ∀ N : ℕ, 2 ≤ N → ∀ A : Finset ℤ, A ⊆ Icc (-(N : ℤ)) (N : ℤ) →
      (∀ u ∈ A, ∃ m : ℤ, a * m = u ^ 2 + d₀ ∧ (2 * m ≤ (K : ℤ) ∨ badTarget m)) →
      (A.card : ℝ) ≤ C_tot * (N : ℝ) ^ γ := by
  set B : ℕ := (a * (K : ℤ) + |d₀|).toNat
  set C₁ : ℝ := C₀ * ((2 : ℝ) ^ γ / ((2 : ℝ) ^ γ - 1))
  set C_tot : ℝ := 1 + 2 * (B : ℝ) + 2 * C₁
  have h2gt1 : (1 : ℝ) < (2 : ℝ) ^ γ := Real.one_lt_rpow (by norm_num) hγ
  have hC₁nn : 0 ≤ C₁ := by
    have : 0 < (2 : ℝ) ^ γ - 1 := by linarith
    positivity
  refine ⟨C_tot, by positivity, ?_⟩
  intro N hN A hA hbad
  have hN1 : 1 ≤ N := by omega
  have hNpow : (1 : ℝ) ≤ (N : ℝ) ^ γ := Real.one_le_rpow (by exact_mod_cast hN1) hγ.le
  set smallP : ℕ → Prop := fun u => ∃ m : ℤ, a * m = (u : ℤ) ^ 2 + d₀ ∧ 2 * m ≤ (K : ℤ)
  set largeP : ℕ → Prop := fun u =>
    ∃ m : ℤ, a * m = (u : ℤ) ^ 2 + d₀ ∧ (K : ℤ) < 2 * m ∧ badTarget m
  have hside : ∀ (S : Finset ℕ), S ⊆ Icc 1 N →
      (∀ u ∈ S, smallP u ∨ largeP u) →
      (S.card : ℝ) ≤ (B : ℝ) + C₁ * (N : ℝ) ^ γ := by
    intro S hS hSL
    have hsub : S ⊆ (Icc 1 N).filter smallP ∪ (Icc 1 N).filter largeP := by
      intro u hu
      simp only [mem_union, mem_filter]
      rcases hSL u hu with h1 | h2
      · exact Or.inl ⟨hS hu, h1⟩
      · exact Or.inr ⟨hS hu, h2⟩
    have hcardNat : S.card ≤ ((Icc 1 N).filter smallP).card + ((Icc 1 N).filter largeP).card :=
      (card_le_card hsub).trans (card_union_le _ _)
    have hcardR : (S.card : ℝ) ≤ (((Icc 1 N).filter smallP).card : ℝ) +
        (((Icc 1 N).filter largeP).card : ℝ) := by exact_mod_cast hcardNat
    have hsmall : (((Icc 1 N).filter smallP).card : ℝ) ≤ (B : ℝ) := by
      exact_mod_cast small_quadratic_targets_card_le ha d₀ K N
    have hlarge : (((Icc 1 N).filter largeP).card : ℝ) ≤ C₁ * (N : ℝ) ^ γ :=
      dyadic_power_union_bound largeP hC₀ hγ hdyadic hN1
    linarith
  set Ppos := (Icc 1 N).filter (fun u : ℕ => (u : ℤ) ∈ A)
  set Pneg := (Icc 1 N).filter (fun u : ℕ => -(u : ℤ) ∈ A)
  have hPpos : (Ppos.card : ℝ) ≤ (B : ℝ) + C₁ * (N : ℝ) ^ γ := by
    refine hside Ppos (filter_subset _ _) fun u hu => ?_
    obtain ⟨m, hmul, hdisj⟩ := hbad (u : ℤ) (mem_filter.mp hu).2
    by_cases hm : 2 * m ≤ (K : ℤ)
    · exact Or.inl ⟨m, hmul, hm⟩
    · rcases hdisj with hm' | hb
      · exact Or.inl ⟨m, hmul, hm'⟩
      · exact Or.inr ⟨m, hmul, by omega, hb⟩
  have hPneg : (Pneg.card : ℝ) ≤ (B : ℝ) + C₁ * (N : ℝ) ^ γ := by
    refine hside Pneg (filter_subset _ _) fun u hu => ?_
    obtain ⟨m, hmul, hdisj⟩ := hbad (-(u : ℤ)) (mem_filter.mp hu).2
    have hmul' : a * m = (u : ℤ) ^ 2 + d₀ := by simpa only [neg_sq] using hmul
    by_cases hm : 2 * m ≤ (K : ℤ)
    · exact Or.inl ⟨m, hmul', hm⟩
    · rcases hdisj with hm' | hb
      · exact Or.inl ⟨m, hmul', hm'⟩
      · exact Or.inr ⟨m, hmul', by omega, hb⟩
  have hsymm : (A.card : ℝ) ≤ 1 + (Ppos.card : ℝ) + (Pneg.card : ℝ) := by
    exact_mod_cast symm_Icc_card_le_pos N A hA
  have h1le : (1 : ℝ) + 2 * (B : ℝ) ≤ (1 + 2 * (B : ℝ)) * (N : ℝ) ^ γ := by
    have hnn : (0 : ℝ) ≤ 1 + 2 * (B : ℝ) := by positivity
    nlinarith
  dsimp only [C_tot]
  linarith

/-! ## Section 2 (Packet 2 — Repaired): Greedy Heavy-Divisor Fiber Peeling -/

/-- **Repaired Packet 2 Main Theorem (Greedy Heavy-Divisor Fiber Peeling)**:
Unlike single-element divisor filtering (which is vacuous whenever `D < min(A)` because `n ∣ n`),
this greedy peeling extracts pairwise disjoint heavy congruence fibers `F_j = A_rem ∩ d_j ℤ`
with `d_j > D` and `|F_j| ≥ τ` until every divisor `d > D` divides strictly fewer than `τ`
elements of the pseudorandom residue `Apseudo`. -/
theorem heavy_divisor_fiber_peeling (A : Finset ℕ) (hpos : ∀ n ∈ A, 1 ≤ n)
    (D τ : ℕ) (hτ : 1 ≤ τ) :
    ∃ (fibers : List (ℕ × Finset ℕ)) (Apseudo : Finset ℕ),
      (∀ p ∈ fibers, D < p.1 ∧ τ ≤ p.2.card ∧ p.2 ⊆ A ∧ ∀ n ∈ p.2, p.1 ∣ n) ∧
      fibers.length * τ ≤ A.card ∧
      Apseudo ⊆ A ∧
      (∀ d : ℕ, D < d → (Apseudo.filter (fun n => d ∣ n)).card < τ) ∧
      (∀ n ∈ A, n ∈ Apseudo ∨ ∃ p ∈ fibers, n ∈ p.2) ∧
      A.card = (fibers.map (fun p => p.2.card)).sum + Apseudo.card := by
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | ind m ih =>
    by_cases hex : ∃ d : ℕ, D < d ∧ τ ≤ (A.filter (fun n => d ∣ n)).card
    · obtain ⟨d, hdGt, hdCard⟩ := hex
      set F : Finset ℕ := A.filter (fun n => d ∣ n)
      set A' : Finset ℕ := A \ F
      have hFsub : F ⊆ A := filter_subset _ _
      have hA'sub : A' ⊆ A := sdiff_subset
      have hA'pos : ∀ n ∈ A', 1 ≤ n := fun n hn => hpos n (hA'sub hn)
      have hsplitCard : A.card = F.card + A'.card := by
        dsimp only [A']
        have h := Finset.card_sdiff_add_card_eq_card hFsub
        omega
      have hA'lt : A'.card < m := by omega
      obtain ⟨fibers', Apseudo, hfib', hlen', hApSub', hApPseudo, hcov', hsum'⟩ :=
        ih A'.card hA'lt A' hA'pos rfl
      refine ⟨(d, F) :: fibers', Apseudo, ?_, ?_, hApSub'.trans hA'sub, hApPseudo, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hdGt, hdCard, hFsub, fun n hn => (mem_filter.mp hn).2⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hfib' p hp'
          exact ⟨h1, h2, h3.trans hA'sub, h4⟩
      · simp only [List.length_cons]
        have : (fibers'.length + 1) * τ = fibers'.length * τ + τ := by ring
        omega
      · intro n hn
        by_cases hnF : n ∈ F
        · exact Or.inr ⟨(d, F), List.mem_cons_self, hnF⟩
        · have hnA' : n ∈ A' := mem_sdiff.mpr ⟨hn, hnF⟩
          rcases hcov' n hnA' with hAp | ⟨p, hp, hnp⟩
          · exact Or.inl hAp
          · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hnp⟩
      · simp only [List.map_cons, List.sum_cons]
        omega
    · push Not at hex
      refine ⟨[], A, ?_, ?_, Subset.refl A, hex, fun n hn => Or.inl hn, ?_⟩
      · intro p hp
        simp at hp
      · simp
      · simp [hcard]

/-! ## Section 3 (CORE-2 Structural Contrast & Shifted-AP Resonance Criterion) -/

/-- **CORE-2 Structural Contrast Theorem (Shifted-Interval 2D Vinogradov Collapse)**:
On a shifted interval `{N₀ + i | 0 ≤ i < L}` with `r * L^2 < 2 * N₀` (for instance `L = N^(3/7)`
on `[N/2, N]`, where `r * L^2 ≈ r * N^(6/7) ≪ N`), any `r`-fold quadratic collision
`∑ (N₀ + u_j)^2 = ∑ (N₀ + v_j)^2` forces BOTH the linear sums `∑ u_j = ∑ v_j` AND the
quadratic sums `∑ u_j^2 = ∑ v_j^2` to match simultaneously. -/
theorem shiftedInterval_quadSum_inj_linear_and_sq {r N₀ L : ℕ}
    (hgap : r * L ^ 2 < 2 * N₀)
    (u v : Fin r → ℕ) (hu : ∀ j, u j < L) (hv : ∀ j, v j < L)
    (heq : ∑ j : Fin r, (N₀ + u j) ^ 2 = ∑ j : Fin r, (N₀ + v j) ^ 2) :
    (∑ j : Fin r, u j = ∑ j : Fin r, v j) ∧
      (∑ j : Fin r, (u j) ^ 2 = ∑ j : Fin r, (v j) ^ 2) := by
  have hexpand : ∀ w : Fin r → ℕ,
      ∑ j : Fin r, (N₀ + w j) ^ 2 =
        r * N₀ ^ 2 + 2 * N₀ * (∑ j : Fin r, w j) + ∑ j : Fin r, (w j) ^ 2 := by
    intro w
    have hterm : ∀ j : Fin r, (N₀ + w j) ^ 2 = N₀ ^ 2 + 2 * N₀ * w j + (w j) ^ 2 :=
      fun j => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Finset.mul_sum]
  rw [hexpand u, hexpand v] at heq
  set S1u := ∑ j : Fin r, u j
  set S1v := ∑ j : Fin r, v j
  set S2u := ∑ j : Fin r, (u j) ^ 2
  set S2v := ∑ j : Fin r, (v j) ^ 2
  have hS2u : S2u ≤ r * L ^ 2 := by
    calc S2u ≤ ∑ _j : Fin r, L ^ 2 := Finset.sum_le_sum fun j _ => by
            have := hu j
            nlinarith
      _ = r * L ^ 2 := by simp
  have hS2v : S2v ≤ r * L ^ 2 := by
    calc S2v ≤ ∑ _j : Fin r, L ^ 2 := Finset.sum_le_sum fun j _ => by
            have := hv j
            nlinarith
      _ = r * L ^ 2 := by simp
  have hlin : S1u = S1v := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : S1u + 1 ≤ S1v := hlt
      have h2 : 2 * N₀ * S1u + 2 * N₀ ≤ 2 * N₀ * S1v := by nlinarith
      omega
    · have h1 : S1v + 1 ≤ S1u := hgt
      have h2 : 2 * N₀ * S1v + 2 * N₀ ≤ 2 * N₀ * S1u := by nlinarith
      omega
  refine ⟨hlin, ?_⟩
  rw [hlin] at heq
  omega

/-- **CORE-2 Exact Shifted-AP Resonance Criterion**:
On any shifted congruence progression `{r₀ + d * i | 0 ≤ i < L}` (`d ≥ 1`), define the
reduced resonance denominator `q_res = d / gcd(2 * r₀, d)`.
Whenever `r * L ≤ q_res` (equivalently `r * L * gcd(2 * r₀, d) ≤ d` — in particular for
EVERY odd prime `d ≥ r * L` and EVERY nonzero residue `1 ≤ r₀ < d`), there is NO quadratic
resonance: every collision `∑ (r₀ + d * u_j)^2 = ∑ (r₀ + d * v_j)^2` forces BOTH
`∑ u_j = ∑ v_j` and `∑ u_j^2 = ∑ v_j^2` (collapsing `E_r` to 2D Vinogradov energy).
Conversely, quadratic resonance (`E_r ≍ L^(2r-2)`) can ONLY occur when `q_res < r * L`
(e.g. `r₀ = 0`, `2 * r₀ = d`, or `r₀ / d` near a small-denominator fraction). -/
theorem shiftedAP_quadSum_inj_of_res_denom {r d r₀ L : ℕ}
    (hd : 1 ≤ d) (hres : r * L * Nat.gcd (2 * r₀) d ≤ d)
    (u v : Fin r → ℕ) (hu : ∀ j, u j < L) (hv : ∀ j, v j < L)
    (heq : ∑ j : Fin r, (r₀ + d * u j) ^ 2 = ∑ j : Fin r, (r₀ + d * v j) ^ 2) :
    (∑ j : Fin r, u j = ∑ j : Fin r, v j) ∧
      (∑ j : Fin r, (u j) ^ 2 = ∑ j : Fin r, (v j) ^ 2) := by
  rcases Nat.eq_zero_or_pos r with rfl | hrPos
  · simp
  have hexpand : ∀ w : Fin r → ℕ,
      ∑ j : Fin r, (r₀ + d * w j) ^ 2 =
        r * r₀ ^ 2 + d * (2 * r₀ * (∑ j : Fin r, w j) + d * (∑ j : Fin r, (w j) ^ 2)) := by
    intro w
    have hterm : ∀ j : Fin r, (r₀ + d * w j) ^ 2 =
        r₀ ^ 2 + (d * (2 * r₀) * w j + (d * d) * (w j) ^ 2) := fun j => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hexpand u, hexpand v] at heq
  set S1u := ∑ j : Fin r, u j
  set S1v := ∑ j : Fin r, v j
  set S2u := ∑ j : Fin r, (u j) ^ 2
  set S2v := ∑ j : Fin r, (v j) ^ 2
  have hcancel : 2 * r₀ * S1u + d * S2u = 2 * r₀ * S1v + d * S2v := by
    have h1 : d * (2 * r₀ * S1u + d * S2u) = d * (2 * r₀ * S1v + d * S2v) := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) h1
  have hS1uLt : S1u < r * L := by
    have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hrPos⟩, mem_univ _⟩
    calc S1u < ∑ _j : Fin r, L := Finset.sum_lt_sum_of_nonempty hne fun j _ => hu j
      _ = r * L := by simp
  have hS1vLt : S1v < r * L := by
    have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hrPos⟩, mem_univ _⟩
    calc S1v < ∑ _j : Fin r, L := Finset.sum_lt_sum_of_nonempty hne fun j _ => hv j
      _ = r * L := by simp
  set g := Nat.gcd (2 * r₀) d
  have hgPos : 0 < g := Nat.gcd_pos_of_pos_right (2 * r₀) (by omega)
  have hgd : g ∣ d := Nat.gcd_dvd_right (2 * r₀) d
  have hgr : g ∣ 2 * r₀ := Nat.gcd_dvd_left (2 * r₀) d
  set qres := d / g
  set ares := (2 * r₀) / g
  have hdEq : g * qres = d := Nat.mul_div_cancel' hgd
  have hrEq : g * ares = 2 * r₀ := Nat.mul_div_cancel' hgr
  have hqresGe : r * L ≤ qres := by
    have hmul : g * (r * L) ≤ g * qres := by
      rw [hdEq, mul_comm]
      exact hres
    exact Nat.le_of_mul_le_mul_left hmul hgPos
  have hcop : Nat.Coprime qres ares := (Nat.coprime_div_gcd_div_gcd hgPos).symm
  have hlin : S1u = S1v := by
    have hdivZ : ((qres : ℤ)) ∣ ((ares : ℤ)) * ((S1u : ℤ) - (S1v : ℤ)) := by
      refine ⟨(S2v : ℤ) - (S2u : ℤ), ?_⟩
      have hZ : (2 * r₀ : ℤ) * (S1u : ℤ) + (d : ℤ) * (S2u : ℤ) =
          (2 * r₀ : ℤ) * (S1v : ℤ) + (d : ℤ) * (S2v : ℤ) := by exact_mod_cast hcancel
      have hdZ : (g : ℤ) * (qres : ℤ) = (d : ℤ) := by exact_mod_cast hdEq
      have hrZ : (g : ℤ) * (ares : ℤ) = (2 * r₀ : ℤ) := by exact_mod_cast hrEq
      have hmulZ : (g : ℤ) * ((ares : ℤ) * ((S1u : ℤ) - (S1v : ℤ))) =
          (g : ℤ) * ((qres : ℤ) * ((S2v : ℤ) - (S2u : ℤ))) := by
        rw [← mul_assoc, hrZ, ← mul_assoc, hdZ]
        linarith
      exact mul_left_cancel₀ (by exact_mod_cast hgPos.ne') hmulZ
    have hcopZ : IsCoprime (qres : ℤ) (ares : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have hdvdDiff : (qres : ℤ) ∣ ((S1u : ℤ) - (S1v : ℤ)) := hcopZ.dvd_of_dvd_mul_left hdivZ
    obtain ⟨k, hk⟩ := hdvdDiff
    have hk0 : k = 0 := by
      by_contra hkne
      have h1 : 1 ≤ |k| := Int.one_le_abs hkne
      have hqPosZ : (0 : ℤ) ≤ (qres : ℤ) := Nat.cast_nonneg qres
      have habs : (qres : ℤ) ≤ |(S1u : ℤ) - (S1v : ℤ)| := by
        rw [hk, abs_mul, abs_of_nonneg hqPosZ]
        nlinarith
      have hltZ : |(S1u : ℤ) - (S1v : ℤ)| < (qres : ℤ) := by
        rw [abs_lt]
        omega
      linarith
    rw [hk0, mul_zero] at hk
    omega
  refine ⟨hlin, ?_⟩
  rw [hlin] at hcancel
  have hmul : d * S2u = d * S2v := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) hmul

end GoldbachCircleToolkit

end QuadraticStructuralDecompKitSection
