/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 Selberg Sieve Weights, Arbitrary Squarefree-Wheel
Admissible Residue Counting, Ordered Power-Sum Fibers, and Linnik Binary
Shift Bridges.

Upstream Inspirations & Provenance (all proofs independently generalized and
refactored into pure Mathlib; zero third-party file copies):
  - Section 1 (General Squarefree Multiplicative Convolution & Selberg Weight
    Identity): inspired by `Conjectures.Goldbach.SelbergLambdaAbsSumIdentity`
    (@Qmhou, goldbach-proofs main `32c310c1d`). Solves the exact double-sum
    contraction of odd squarefree Selberg sieve weights into a single sum.
  - Section 2 (Arbitrary Squarefree-Wheel Goldbach Admissible Residues):
    inspired by `PR #7147 SquarefreeWheelResidueBound` (@fuck-tecent).
    Generalizes fixed-modulus wheel certificates (such as W = 30030) to an
    exact CRT product formula and totient-squared bound for ANY squarefree W.
  - Section 3 (Ordered Power-Sum Fiber Multiplicity Bound):
    inspired by `PR #7091 OrderedPowerSumFibers` (@cyanseek, Discussion #6810).
    Bounds ordered r-tuple base-b power-sum multiplicities uniformly in the
    target (sharpening 6-power binary multiplicity from 518,400 to 77,760).
  - Section 4 (Exact K-Power-of-Two Splitting & Linnik K-Shift Bridges):
    inspired by `Conjectures.Goldbach.LinnikShortIntervalBridge` and
    `LinnikElevenBinaryBridge` (@RagdollSandrone, goldbach-proofs main
    `4a1fef5dd` / `4c68c3a07`). Lifts any short-interval or finite Goldbach
    input into an all-range Linnik K-powers-of-two representation.

Depends ONLY on Mathlib (zero external axioms; strictly
[propext, Classical.choice, Quot.sound]).
Static-guard clean after the import header for direct single-file delivery.
-/
import Mathlib

section SelbergSieveWheelKitSection

open Finset
open scoped BigOperators Classical

namespace GoldbachCircleToolkit

/-! ## Section 1: Squarefree Multiplicative Convolution & Selberg Sieve Weight Identity -/

private theorem prime_dvd_finset_prod {p : ℕ} (hp : Nat.Prime p) :
    ∀ {α : Type*} (s : Finset α) (f : α → ℕ), p ∣ ∏ x ∈ s, f x → ∃ x ∈ s, p ∣ f x := by
  intro α s f
  induction s using Finset.induction_on with
  | empty =>
    intro h
    simp only [Finset.prod_empty] at h
    exact absurd (Nat.eq_one_of_dvd_one h) hp.ne_one
  | insert a s ha ih =>
    intro h
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, mem_insert_self a s, h1⟩
    · obtain ⟨x, hx, hpx⟩ := ih h2
      exact ⟨x, mem_insert_of_mem hx, hpx⟩

/-- A positive natural number `n` is squarefree iff it equals the product of its prime factors. -/
theorem prod_primeFactors_eq_iff (n : ℕ) :
    (∏ p ∈ n.primeFactors, p = n) ↔ (1 ≤ n ∧ Squarefree n) := by
  constructor
  · intro h
    have hne : n ≠ 0 := by
      intro h0
      subst h0
      simp at h
    refine ⟨Nat.pos_of_ne_zero hne, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_mul_left p p) hpp, hne⟩
    have hsplit : n = p * ∏ q ∈ n.primeFactors.erase p, q := by
      conv_lhs => rw [← h]
      exact (Finset.mul_prod_erase n.primeFactors (fun q => q) hp_mem).symm
    have hndvd : ¬ p ∣ ∏ q ∈ n.primeFactors.erase p, q := by
      intro hdvd
      obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp _ _ hdvd
      have hq_mem := Finset.mem_erase.mp hq
      have hq_prime : Nat.Prime q := (Nat.mem_primeFactors.mp hq_mem.2).1
      exact hq_mem.1 ((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq).symm
    rw [hsplit] at hpp
    exact hndvd ((mul_dvd_mul_iff_left hp.ne_zero).mp hpp)
  · rintro ⟨hn1, hsq⟩
    exact Nat.prod_primeFactors_of_squarefree hsq

/-- For coprime squarefree `d, m`, `(d * m).primeFactors` is the disjoint union of their prime factors. -/
theorem primeFactors_mul_disjoint {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hcop : Nat.Coprime d m) :
    Disjoint d.primeFactors m.primeFactors ∧ (d * m).primeFactors = d.primeFactors ∪ m.primeFactors := by
  have hdisj : Disjoint d.primeFactors m.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpd hpm
    have hp := (Nat.mem_primeFactors.mp hpd).1
    have hdvd1 := (Nat.mem_primeFactors.mp hpd).2.1
    have hdvd2 := (Nat.mem_primeFactors.mp hpm).2.1
    have hg := Nat.dvd_gcd hdvd1 hdvd2
    rw [hcop.gcd_eq_one] at hg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
  exact ⟨hdisj, Nat.primeFactors_mul (by omega) (by omega)⟩

/-- **General Squarefree Multiplicative Dirichlet Convolution Identity**:
for any predicate `P : ℕ → Prop` closed under positive divisors and coprime products,
any cutoff `z : ℕ`, and any prime weights `f g : ℕ → ℝ`,
`∑_{d < z sqfree, P d} (∏_{p|d} f p) ∑_{m < z sqfree, P m, (m,d)=1, d*m < z} (∏_{p|m} g p)`
equals `∑_{k < z sqfree, P k} ∏_{p|k} (f p + g p)`. -/
theorem sqfree_mult_conv_eq_sum (P : ℕ → Prop)
    (hP_dvd : ∀ a b : ℕ, 1 ≤ a → a ∣ b → P b → P a)
    (hP_mul : ∀ a b : ℕ, P a → P b → P (a * b))
    (z : ℕ) (f g : ℕ → ℝ) :
    (∑ d ∈ (Finset.range z).filter (fun d => P d ∧ ∏ p ∈ d.primeFactors, p = d),
      (∏ p ∈ d.primeFactors, f p) *
        ∑ m ∈ (Finset.range z).filter (fun m => P m ∧ ∏ p ∈ m.primeFactors, p = m ∧ Nat.Coprime m d ∧ d * m < z),
          ∏ p ∈ m.primeFactors, g p) =
      ∑ k ∈ (Finset.range z).filter (fun k => P k ∧ ∏ p ∈ k.primeFactors, p = k),
        ∏ p ∈ k.primeFactors, (f p + g p) := by
  set S_all := (Finset.range z).filter (fun k => P k ∧ ∏ p ∈ k.primeFactors, p = k)
  -- Rewrite LHS as a single sum over the pair finset `Pairs`
  set Pairs := (S_all ×ˢ S_all).filter (fun dm => Nat.Coprime dm.2 dm.1 ∧ dm.1 * dm.2 < z)
  have hLHS :
      (∑ d ∈ S_all, (∏ p ∈ d.primeFactors, f p) *
          ∑ m ∈ (Finset.range z).filter (fun m => P m ∧ ∏ p ∈ m.primeFactors, p = m ∧ Nat.Coprime m d ∧ d * m < z),
            ∏ p ∈ m.primeFactors, g p) =
        ∑ dm ∈ Pairs, (∏ p ∈ dm.1.primeFactors, f p) * (∏ p ∈ dm.2.primeFactors, g p) := by
    have hinner : ∀ d ∈ S_all,
        (Finset.range z).filter (fun m => P m ∧ ∏ p ∈ m.primeFactors, p = m ∧ Nat.Coprime m d ∧ d * m < z) =
          S_all.filter (fun m => Nat.Coprime m d ∧ d * m < z) := by
      intro d _
      ext m
      simp only [S_all, mem_filter, mem_range]
      tauto
    calc ∑ d ∈ S_all, (∏ p ∈ d.primeFactors, f p) *
            ∑ m ∈ (Finset.range z).filter (fun m => P m ∧ ∏ p ∈ m.primeFactors, p = m ∧ Nat.Coprime m d ∧ d * m < z),
              ∏ p ∈ m.primeFactors, g p
        = ∑ d ∈ S_all, ∑ m ∈ S_all.filter (fun m => Nat.Coprime m d ∧ d * m < z),
            (∏ p ∈ d.primeFactors, f p) * (∏ p ∈ m.primeFactors, g p) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [hinner d hd, Finset.mul_sum]
      _ = ∑ d ∈ S_all, ∑ m ∈ S_all,
            if Nat.Coprime m d ∧ d * m < z then
              (∏ p ∈ d.primeFactors, f p) * (∏ p ∈ m.primeFactors, g p)
            else 0 := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_filter]
      _ = ∑ dm ∈ S_all ×ˢ S_all,
            if Nat.Coprime dm.2 dm.1 ∧ dm.1 * dm.2 < z then
              (∏ p ∈ dm.1.primeFactors, f p) * (∏ p ∈ dm.2.primeFactors, g p)
            else 0 := by
          rw [Finset.sum_product]
      _ = ∑ dm ∈ Pairs, (∏ p ∈ dm.1.primeFactors, f p) * (∏ p ∈ dm.2.primeFactors, g p) := by
          rw [← Finset.sum_filter]
  rw [hLHS]
  -- Fiber `Pairs` over product `k = dm.1 * dm.2 ∈ S_all`
  have hmaps : ∀ dm ∈ Pairs, dm.1 * dm.2 ∈ S_all := by
    intro ⟨d, m⟩ hdm
    simp only [Pairs, S_all, mem_filter, mem_product, mem_range] at hdm ⊢
    obtain ⟨⟨⟨_, hPd, hsqd⟩, ⟨_, hPm, hsqm⟩⟩, hcop, hlt⟩ := hdm
    have hd1 : 1 ≤ d := ((prod_primeFactors_eq_iff d).mp hsqd).1
    have hm1 : 1 ≤ m := ((prod_primeFactors_eq_iff m).mp hsqm).1
    have hdisj := primeFactors_mul_disjoint hd1 hm1 hcop.symm
    refine ⟨hlt, hP_mul d m hPd hPm, ?_⟩
    rw [hdisj.2, Finset.prod_union hdisj.1, hsqd, hsqm]
  have hfib := (Finset.sum_fiberwise_of_maps_to (s := Pairs) (t := S_all)
    (g := fun dm : ℕ × ℕ => dm.1 * dm.2) hmaps
    (fun dm => (∏ p ∈ dm.1.primeFactors, f p) * (∏ p ∈ dm.2.primeFactors, g p))).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_info := mem_filter.mp hk
  have hk_lt : k < z := mem_range.mp hk_info.1
  have hPk : P k := hk_info.2.1
  have hsqk : ∏ p ∈ k.primeFactors, p = k := hk_info.2.2
  have hk1 : 1 ≤ k := ((prod_primeFactors_eq_iff k).mp hsqk).1
  -- Expand RHS via `Finset.prod_add` over subsets `A ⊆ k.primeFactors`
  rw [Finset.prod_add]
  refine Finset.sum_bij (fun dm _ => dm.1.primeFactors) ?_ ?_ ?_ ?_
  · intro ⟨d, m⟩ hdm
    simp only [Pairs, S_all, mem_filter, mem_product, mem_range] at hdm
    rw [mem_powerset]
    have hd_dvd : d ∣ k := ⟨m, hdm.2.symm⟩
    exact Nat.primeFactors_mono hd_dvd (by omega)
  · intro ⟨d₁, m₁⟩ h1 ⟨d₂, m₂⟩ h2 hEq
    simp only [Pairs, S_all, mem_filter, mem_product, mem_range] at h1 h2
    have hd1 : d₁ = d₂ := by rw [← h1.1.1.1.2.2, ← h2.1.1.1.2.2, hEq]
    have hd1_pos : 0 < d₁ := ((prod_primeFactors_eq_iff d₁).mp h1.1.1.1.2.2).1
    have hm1 : m₁ = m₂ := Nat.eq_of_mul_eq_mul_left hd1_pos (by rw [h1.2, ← h2.2, hd1])
    exact Prod.ext hd1 hm1
  · intro A hA
    rw [mem_powerset] at hA
    set d : ℕ := ∏ p ∈ A, p
    set m : ℕ := ∏ p ∈ k.primeFactors \ A, p
    have hdisjA : Disjoint A (k.primeFactors \ A) := Finset.disjoint_sdiff
    have hunionA : A ∪ (k.primeFactors \ A) = k.primeFactors := Finset.union_sdiff_of_subset hA
    have hdm_eq : d * m = k := by
      dsimp only [d, m]
      rw [← Finset.prod_union hdisjA, hunionA, hsqk]
    have hA_prime : ∀ p ∈ A, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp (hA hp)).1
    have hB_prime : ∀ p ∈ k.primeFactors \ A, Nat.Prime p :=
      fun p hp => (Nat.mem_primeFactors.mp (mem_sdiff.mp hp).1).1
    have hd_pf : d.primeFactors = A := by
      ext q
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hq, hqd, _⟩
        obtain ⟨p, hpA, hqp⟩ := prime_dvd_finset_prod hq _ _ hqd
        have heq := (Nat.prime_dvd_prime_iff_eq hq (hA_prime p hpA)).mp hqp
        rwa [heq]
      · intro hqA
        refine ⟨hA_prime q hqA, Finset.dvd_prod_of_mem id hqA, ?_⟩
        exact (Finset.prod_pos fun p hp => (hA_prime p hp).pos).ne'
    have hm_pf : m.primeFactors = k.primeFactors \ A := by
      ext q
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hq, hqm, _⟩
        obtain ⟨p, hpB, hqp⟩ := prime_dvd_finset_prod hq _ _ hqm
        have heq := (Nat.prime_dvd_prime_iff_eq hq (hB_prime p hpB)).mp hqp
        rwa [heq]
      · intro hqB
        refine ⟨hB_prime q hqB, Finset.dvd_prod_of_mem id hqB, ?_⟩
        exact (Finset.prod_pos fun p hp => (hB_prime p hp).pos).ne'
    have hd_pos : 1 ≤ d := Finset.prod_pos fun p hp => (hA_prime p hp).pos
    have hm_pos : 1 ≤ m := Finset.prod_pos fun p hp => (hB_prime p hp).pos
    have hcop_md : Nat.Coprime m d := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      set q := (Nat.gcd m d).minFac
      have hq : Nat.Prime q := Nat.minFac_prime hne
      have hqm : q ∣ m := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left m d)
      have hqd : q ∣ d := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right m d)
      have hqA : q ∈ A := by rw [← hd_pf]; exact Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩
      have hqB : q ∈ k.primeFactors \ A := by rw [← hm_pf]; exact Nat.mem_primeFactors.mpr ⟨hq, hqm, by omega⟩
      exact (mem_sdiff.mp hqB).2 hqA
    have hd_lt : d < z := lt_of_le_of_lt (Nat.le_mul_of_pos_right d hm_pos) (hdm_eq ▸ hk_lt)
    have hm_lt : m < z := lt_of_le_of_lt (Nat.le_mul_of_pos_left m hd_pos) (hdm_eq ▸ hk_lt)
    refine ⟨(d, m), ?_, hd_pf⟩
    simp only [Pairs, S_all, mem_filter, mem_product, mem_range]
    refine ⟨⟨⟨⟨hd_lt, hP_dvd d k hd_pos ⟨m, hdm_eq.symm⟩ hPk, by rw [hd_pf]⟩,
      ⟨hm_lt, hP_dvd m k hm_pos ⟨d, by rw [mul_comm, hdm_eq]⟩ hPk, by rw [hm_pf]⟩⟩,
      hcop_md, hdm_eq ▸ hk_lt⟩, hdm_eq⟩
  · intro ⟨d, m⟩ hdm
    simp only [Pairs, S_all, mem_filter, mem_product, mem_range] at hdm
    have hd1 : 1 ≤ d := ((prod_primeFactors_eq_iff d).mp hdm.1.1.1.2.2).1
    have hm1 : 1 ≤ m := ((prod_primeFactors_eq_iff m).mp hdm.1.1.2.2.2).1
    have hdisj := primeFactors_mul_disjoint hd1 hm1 hdm.1.2.1.symm
    have hpf_m : m.primeFactors = k.primeFactors \ d.primeFactors := by
      rw [← hdm.2, hdisj.2, Finset.union_sdiff_cancel_left hdisj.1]
    rw [hpf_m]

/-- **Selberg Sieve Odd-Squarefree Weight Identity** (inspired by
`Conjectures.Goldbach.SelbergLambdaAbsSumIdentity`, @Qmhou):
for every `z : ℕ`,
`∑_{d < z odd sqfree} (∏_{p|d} (p-1)/(p-2)) * ∑_{m < z odd sqfree, (m,d)=1, d*m < z} (∏_{p|m} 1/(p-2))`
`= ∑_{k < z odd sqfree} ∏_{p|k} p / (p - 2)`. -/
theorem selberg_lambda_abs_sum_identity (z : ℕ) :
    (∑ d ∈ (Finset.range z).filter (fun d => Nat.mod d 2 = 1 ∧ ∏ p ∈ d.primeFactors, p = d),
      (∏ p ∈ d.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        ∑ m ∈ (Finset.range z).filter (fun m => Nat.mod m 2 = 1 ∧ ∏ p ∈ m.primeFactors, p = m ∧ Nat.Coprime m d ∧ d * m < z),
          (1 : ℝ) / ∏ p ∈ m.primeFactors, ((p : ℝ) - 2)) =
      ∑ k ∈ (Finset.range z).filter (fun k => Nat.mod k 2 = 1 ∧ ∏ p ∈ k.primeFactors, p = k),
        ∏ p ∈ k.primeFactors, (p : ℝ) / ((p : ℝ) - 2) := by
  have hodd_iff : ∀ n : ℕ, Nat.mod n 2 = 1 ↔ Odd n := fun n => Nat.odd_iff.symm
  have hP_dvd : ∀ a b : ℕ, 1 ≤ a → a ∣ b → Nat.mod b 2 = 1 → Nat.mod a 2 = 1 :=
    fun a b _ hab hb => (hodd_iff a).mpr (Odd.of_dvd_nat ((hodd_iff b).mp hb) hab)
  have hP_mul : ∀ a b : ℕ, Nat.mod a 2 = 1 → Nat.mod b 2 = 1 → Nat.mod (a * b) 2 = 1 :=
    fun a b ha hb => (hodd_iff (a * b)).mpr (((hodd_iff a).mp ha).mul ((hodd_iff b).mp hb))
  have h := sqfree_mult_conv_eq_sum (fun n => Nat.mod n 2 = 1) hP_dvd hP_mul z
    (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)) (fun p => (1 : ℝ) / ((p : ℝ) - 2))
  have hL :
      (∑ d ∈ (Finset.range z).filter (fun d => Nat.mod d 2 = 1 ∧ ∏ p ∈ d.primeFactors, p = d),
        (∏ p ∈ d.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          ∑ m ∈ (Finset.range z).filter (fun m => Nat.mod m 2 = 1 ∧ ∏ p ∈ m.primeFactors, p = m ∧ Nat.Coprime m d ∧ d * m < z),
            (1 : ℝ) / ∏ p ∈ m.primeFactors, ((p : ℝ) - 2)) =
      (∑ d ∈ (Finset.range z).filter (fun d => Nat.mod d 2 = 1 ∧ ∏ p ∈ d.primeFactors, p = d),
        (∏ p ∈ d.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          ∑ m ∈ (Finset.range z).filter (fun m => Nat.mod m 2 = 1 ∧ ∏ p ∈ m.primeFactors, p = m ∧ Nat.Coprime m d ∧ d * m < z),
            ∏ p ∈ m.primeFactors, (1 : ℝ) / ((p : ℝ) - 2)) := by
    refine Finset.sum_congr rfl fun d _ => congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
  have hR :
      (∑ k ∈ (Finset.range z).filter (fun k => Nat.mod k 2 = 1 ∧ ∏ p ∈ k.primeFactors, p = k),
        ∏ p ∈ k.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2) + (1 : ℝ) / ((p : ℝ) - 2))) =
      ∑ k ∈ (Finset.range z).filter (fun k => Nat.mod k 2 = 1 ∧ ∏ p ∈ k.primeFactors, p = k),
        ∏ p ∈ k.primeFactors, (p : ℝ) / ((p : ℝ) - 2) := by
    refine Finset.sum_congr rfl fun k _ => Finset.prod_congr rfl fun p _ => ?_
    rw [← add_div]
    ring
  calc (∑ d ∈ (Finset.range z).filter (fun d => Nat.mod d 2 = 1 ∧ ∏ p ∈ d.primeFactors, p = d),
          (∏ p ∈ d.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
            ∑ m ∈ (Finset.range z).filter (fun m => Nat.mod m 2 = 1 ∧ ∏ p ∈ m.primeFactors, p = m ∧ Nat.Coprime m d ∧ d * m < z),
              (1 : ℝ) / ∏ p ∈ m.primeFactors, ((p : ℝ) - 2))
      = ∑ d ∈ (Finset.range z).filter (fun d => Nat.mod d 2 = 1 ∧ ∏ p ∈ d.primeFactors, p = d),
          (∏ p ∈ d.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
            ∑ m ∈ (Finset.range z).filter (fun m => Nat.mod m 2 = 1 ∧ ∏ p ∈ m.primeFactors, p = m ∧ Nat.Coprime m d ∧ d * m < z),
              ∏ p ∈ m.primeFactors, (1 : ℝ) / ((p : ℝ) - 2) := hL
    _ = ∑ k ∈ (Finset.range z).filter (fun k => Nat.mod k 2 = 1 ∧ ∏ p ∈ k.primeFactors, p = k),
          ∏ p ∈ k.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2) + (1 : ℝ) / ((p : ℝ) - 2)) := by
        convert h using 2
        · ext d; simp
        · congr 1; apply Finset.sum_congr (by ext m; simp) (fun _ _ => rfl)
        · ext k; simp
    _ = ∑ k ∈ (Finset.range z).filter (fun k => Nat.mod k 2 = 1 ∧ ∏ p ∈ k.primeFactors, p = k),
          ∏ p ∈ k.primeFactors, (p : ℝ) / ((p : ℝ) - 2) := hR

/-! ## Section 2: Arbitrary Squarefree-Wheel Goldbach Admissible Residues -/

/-- Goldbach admissible residues modulo a wheel `W` for target `n`:
`a < W` with both `a` and `n + W - a` coprime to `W`. -/
def wheelAdmissible (W n : ℕ) : Finset ℕ :=
  (Finset.range W).filter (fun a => Nat.Coprime a W ∧ Nat.Coprime (n + W - a) W)

/-- Euler-type wheel factor `∏_{p | d} p / (p - 1)`. -/
noncomputable def wheelFactor (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (p : ℝ) / ((p : ℝ) - 1)

/-- Residue count in `ZMod W` equivalent to `wheelAdmissible W n` (for `W ≥ 1`):
`{x : ZMod W | IsUnit x ∧ IsUnit ((n : ZMod W) - x)}`. -/
def wheelAdmissibleZMod (W : ℕ) [NeZero W] (n : ℕ) : Finset (ZMod W) :=
  Finset.univ.filter (fun x : ZMod W => IsUnit x ∧ IsUnit ((n : ZMod W) - x))

theorem card_wheelAdmissible_eq_zmod {W : ℕ} [NeZero W] (n : ℕ) :
    (wheelAdmissible W n).card = (wheelAdmissibleZMod W n).card := by
  have hW : 0 < W := Nat.pos_of_ne_zero (NeZero.ne W)
  refine Finset.card_bij (fun a _ => (a : ZMod W)) ?_ ?_ ?_
  · intro a ha
    simp only [wheelAdmissible, wheelAdmissibleZMod, mem_filter, mem_range, mem_univ, true_and] at ha ⊢
    obtain ⟨haW, hc1, hc2⟩ := ha
    refine ⟨(ZMod.isUnit_iff_coprime a W).mpr hc1, ?_⟩
    have hcast : ((n + W - a : ℕ) : ZMod W) = (n : ZMod W) - (a : ZMod W) := by
      rw [Nat.cast_sub (by omega : a ≤ n + W), Nat.cast_add, ZMod.natCast_self, add_zero]
    rw [← hcast]
    exact (ZMod.isUnit_iff_coprime (n + W - a) W).mpr hc2
  · intro a₁ h₁ a₂ h₂ hEq
    have ha1 := (mem_range.mp (mem_filter.mp h₁).1)
    have ha2 := (mem_range.mp (mem_filter.mp h₂).1)
    have hv := congrArg ZMod.val hEq
    rwa [ZMod.val_natCast_of_lt ha1, ZMod.val_natCast_of_lt ha2] at hv
  · intro x hx
    simp only [wheelAdmissibleZMod, mem_filter, mem_univ, true_and] at hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    simp only [wheelAdmissible, mem_filter, mem_range]
    have hxlt : x.val < W := ZMod.val_lt x
    refine ⟨hxlt, ?_, ?_⟩
    · exact (ZMod.isUnit_iff_coprime x.val W).mp (by simpa [ZMod.natCast_zmod_val] using hx.1)
    · apply (ZMod.isUnit_iff_coprime (n + W - x.val) W).mp
      rw [Nat.cast_sub (by omega : x.val ≤ n + W), Nat.cast_add, ZMod.natCast_self, add_zero,
        ZMod.natCast_zmod_val]
      exact hx.2

/-- Exact admissible residue count modulo a prime `p`:
`p - 1` if `p ∣ n`, and `p - 2` if `p ∤ n`. -/
theorem card_wheelAdmissibleZMod_prime {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    (wheelAdmissibleZMod p n).card = p - 1 - (if p ∣ n then 0 else 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hrew : wheelAdmissibleZMod p n =
      (Finset.univ : Finset (ZMod p)).filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ (n : ZMod p)) := by
    ext x
    simp only [wheelAdmissibleZMod, mem_filter, mem_univ, true_and, isUnit_iff_ne_zero, sub_ne_zero]
    tauto
  rw [hrew]
  by_cases hpn : p ∣ n
  · have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
    simp only [hpn, ↓reduceIte, Nat.sub_zero, hn0, and_self]
    have h0 : (Finset.univ : Finset (ZMod p)).filter (fun x : ZMod p => x ≠ 0) =
        (Finset.univ : Finset (ZMod p)).erase 0 := by ext x; simp
    rw [h0, card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card]
  · have hn0 : (n : ZMod p) ≠ 0 := fun h => hpn ((ZMod.natCast_eq_zero_iff n p).mp h)
    simp only [hpn, ↓reduceIte]
    have h0 : (Finset.univ : Finset (ZMod p)).filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ (n : ZMod p)) =
        ((Finset.univ : Finset (ZMod p)).erase 0).erase (n : ZMod p) := by
      ext x; simp [mem_erase, and_comm]
    have hmem : (n : ZMod p) ∈ (Finset.univ : Finset (ZMod p)).erase 0 :=
      mem_erase.mpr ⟨hn0, mem_univ _⟩
    rw [h0, card_erase_of_mem hmem, card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card]

/-- CRT multiplicativity of `wheelAdmissibleZMod` for coprime moduli `q₁, q₂`. -/
theorem card_wheelAdmissibleZMod_mul {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (hcop : Nat.Coprime q₁ q₂) (n : ℕ) :
    letI : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
    (wheelAdmissibleZMod (q₁ * q₂) n).card =
      (wheelAdmissibleZMod q₁ n).card * (wheelAdmissibleZMod q₂ n).card := by
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  let e := ZMod.chineseRemainder hcop
  rw [← Finset.card_product]
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    simp only [wheelAdmissibleZMod, mem_filter, mem_univ, true_and, mem_product] at hx ⊢
    have hu1 : IsUnit (e x) := hx.1.map e.toRingHom
    have hu2 : IsUnit (e ((n : ZMod (q₁ * q₂)) - x)) := hx.2.map e.toRingHom
    rw [map_sub, map_natCast] at hu2
    rw [Prod.isUnit_iff] at hu1 hu2
    exact ⟨⟨hu1.1, hu2.1⟩, ⟨hu1.2, hu2.2⟩⟩
  · intro x₁ _ x₂ _ hEq; exact e.injective hEq
  · intro y hy
    simp only [wheelAdmissibleZMod, mem_product, mem_filter, mem_univ, true_and] at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [wheelAdmissibleZMod, mem_filter, mem_univ, true_and]
    have hu1 : IsUnit y := Prod.isUnit_iff.mpr ⟨hy.1.1, hy.2.1⟩
    have hu2 : IsUnit (((n : ZMod q₁), (n : ZMod q₂)) - y) := Prod.isUnit_iff.mpr ⟨hy.1.2, hy.2.2⟩
    have h1 : IsUnit (e.symm y) := hu1.map e.symm.toRingHom
    have h2 : IsUnit (e.symm (((n : ZMod q₁), (n : ZMod q₂)) - y)) := hu2.map e.symm.toRingHom
    have heq : e.symm (((n : ZMod q₁), (n : ZMod q₂)) - y) = (n : ZMod (q₁ * q₂)) - e.symm y := by
      rw [map_sub]
      congr 1
      apply e.injective
      rw [e.apply_symm_apply, map_natCast]
      rfl
    rw [heq] at h2
    exact ⟨h1, h2⟩

/-- **Exact Squarefree-Wheel Admissible Residue Product Formula**:
for EVERY squarefree `W ≥ 1` and EVERY `n : ℕ`,
`#(wheelAdmissible W n) = ∏ p ∈ W.primeFactors, (p - 1 - if p ∣ n then 0 else 1)`. -/
theorem card_wheelAdmissible_eq_prod :
    ∀ W : ℕ, 1 ≤ W → Squarefree W → ∀ n : ℕ,
      (wheelAdmissible W n).card =
        ∏ p ∈ W.primeFactors, (p - 1 - (if p ∣ n then 0 else 1)) := by
  intro W
  induction W using Nat.strong_induction_on with
  | ind W ih =>
    intro hW1 hsq n
    have : NeZero W := ⟨by omega⟩
    rw [card_wheelAdmissible_eq_zmod]
    rcases eq_or_lt_of_le hW1 with rfl | hWgt
    · have hcard : (wheelAdmissibleZMod 1 n).card = 1 := by
        have hEq : wheelAdmissibleZMod 1 n = Finset.univ := by
          ext x
          simp only [wheelAdmissibleZMod, mem_filter, mem_univ, true_and]
          exact iff_true_intro ⟨isUnit_of_subsingleton x, isUnit_of_subsingleton _⟩
        rw [hEq, Finset.card_univ, ZMod.card]
      simp [hcard]
    · set p := W.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ W := Nat.minFac_dvd W
      set W' := W / p
      have hmul : p * W' = W := Nat.mul_div_cancel' hp_dvd
      have hW'1 : 1 ≤ W' := Nat.pos_of_mul_pos_left (a := p) (by rw [hmul]; omega)
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero W' := ⟨by omega⟩
      have hcop : Nat.Coprime p W' := by
        rw [hp.coprime_iff_not_dvd]
        intro hpW'
        have hpp : p * p ∣ W := by rw [← hmul]; exact Nat.mul_dvd_mul_left p hpW'
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hpp))
      have hsq_mul : Squarefree (p * W') := by rwa [hmul]
      have hsq' : Squarefree W' := Squarefree.of_mul_right hsq_mul
      have hW'lt : W' < W := by
        have := Nat.mul_lt_mul_of_pos_right hp.one_lt (by omega : 0 < W')
        omega
      have hsplit_card : (wheelAdmissibleZMod W n).card =
          (wheelAdmissibleZMod p n).card * (wheelAdmissibleZMod W' n).card := by
        have h : ∀ (r : ℕ) [NeZero r], p * W' = r →
            (wheelAdmissibleZMod r n).card =
              (wheelAdmissibleZMod p n).card * (wheelAdmissibleZMod W' n).card := by
          intro r _ hr
          subst hr
          exact card_wheelAdmissibleZMod_mul hcop n
        exact h W hmul
      have hpf : W.primeFactors = insert p W'.primeFactors := by
        have hdisj := primeFactors_mul_disjoint hp.one_lt.le hW'1 hcop
        rw [← hmul, hdisj.2, hp.primeFactors]
        ext q; simp
      have hp_notMem : p ∉ W'.primeFactors := by
        intro hmem
        exact (hp.coprime_iff_not_dvd.mp hcop) (Nat.mem_primeFactors.mp hmem).2.1
      rw [hsplit_card, card_wheelAdmissibleZMod_prime hp n, ← card_wheelAdmissible_eq_zmod,
        ih W' hW'lt hW'1 hsq' n, hpf, Finset.prod_insert hp_notMem]

/-- **Squarefree-Wheel Residue Bound** (inspired by `PR #7147 SquarefreeWheelResidueBound`,
@fuck-tecent): for EVERY squarefree `W ≥ 1` and EVERY `n : ℕ`,
`W * #(wheelAdmissible W n) ≤ φ(W)² * wheelFactor (Nat.gcd W n)`. -/
theorem squarefree_wheel_residue_bound {W : ℕ} (hW : 1 ≤ W) (hsq : Squarefree W) (n : ℕ) :
    (W : ℝ) * ((wheelAdmissible W n).card : ℝ) ≤
      (W.totient : ℝ) ^ 2 * wheelFactor (Nat.gcd W n) := by
  have hW_prod : W = ∏ p ∈ W.primeFactors, p := ((prod_primeFactors_eq_iff W).mpr ⟨hW, hsq⟩).symm
  have htot_prod : W.totient = ∏ p ∈ W.primeFactors, (p - 1) := by
    have h1 := Nat.totient_eq_prod_factorization (by omega : W ≠ 0)
    rw [Finsupp.prod] at h1
    rw [h1, Nat.support_factorization]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    have hfac1 : W.factorization p = 1 := by
      have hpos : 0 < W.factorization p := hp_prime.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp hp).2.1
      have hle : W.factorization p ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ W.factorization p := by omega
        have hpp : p * p ∣ W := by
          rw [← sq]
          exact (pow_dvd_pow p h2).trans (Nat.ordProj_dvd W p)
        exact hp_prime.ne_one (Nat.isUnit_iff.mp (hsq p hpp))
      omega
    rw [hfac1, pow_zero, one_mul]
  have hgcd_pf : (Nat.gcd W n).primeFactors = W.primeFactors.filter (· ∣ n) := by
    ext p
    simp only [Nat.mem_primeFactors, mem_filter]
    constructor
    · rintro ⟨hp, hpg, _⟩
      exact ⟨⟨hp, hpg.trans (Nat.gcd_dvd_left W n), by omega⟩, hpg.trans (Nat.gcd_dvd_right W n)⟩
    · rintro ⟨⟨hp, hpW, _⟩, hpn⟩
      exact ⟨hp, Nat.dvd_gcd hpW hpn, (Nat.gcd_pos_of_pos_left n (by omega)).ne'⟩
  have hwf : wheelFactor (Nat.gcd W n) =
      ∏ p ∈ W.primeFactors, if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 := by
    unfold wheelFactor
    rw [hgcd_pf, Finset.prod_filter]
  have hW_cast : (W : ℝ) = ∏ p ∈ W.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, ← hW_prod]
  rw [card_wheelAdmissible_eq_prod W hW hsq n, hwf, hW_cast, htot_prod]
  push_cast
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hprod_le : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
      (∀ p ∈ s, 0 ≤ f p) → (∀ p ∈ s, f p ≤ g p) → (∏ p ∈ s, f p) ≤ ∏ p ∈ s, g p := by
    intro s f g hf hfg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfs : ∀ p ∈ s, 0 ≤ f p := fun p hp => hf p (mem_insert_of_mem hp)
      have hfgs : ∀ p ∈ s, f p ≤ g p := fun p hp => hfg p (mem_insert_of_mem hp)
      exact mul_le_mul (hfg a (mem_insert_self a s)) (ih hfs hfgs)
        (Finset.prod_nonneg hfs) ((hf a (mem_insert_self a s)).trans (hfg a (mem_insert_self a s)))
  refine hprod_le W.primeFactors _ _ (fun p _ => by positivity) (fun p hp => ?_)
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  by_cases hpn : p ∣ n
  · simp only [hpn, ↓reduceIte, Nat.sub_zero]
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    field_simp [hp1_pos.ne']
    exact le_rfl
  · simp only [hpn, ↓reduceIte, mul_one]
    have hsub : ((p - 1 - 1 : ℕ) : ℝ) = (p : ℝ) - 2 := by
      have h1 : p - 1 - 1 = p - 2 := by omega
      rw [h1, Nat.cast_sub hp2]; norm_num
    rw [hsub, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    nlinarith

/-! ## Section 3: Ordered Power-Sum Fiber Multiplicity Bound -/

/-- Explicit upper bound on the number of ordered `r`-tuples of nonnegative exponents
with `∑ i : Fin r, b^(e i) = s`: `r! * ∏_{j=1}^r (1 + ⌊log_b j⌋)`. -/
def orderedPowerSumBound (b r : ℕ) : ℕ :=
  Nat.factorial r * ∏ j ∈ Finset.Icc 1 r, (1 + Nat.log b j)

/-- Finite set of all ordered `r`-tuples `e : Fin r → ℕ` with `∑ i, b^(e i) = s`. -/
def orderedPowerReps (b r s : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset (fun _ : Fin r => Finset.range (Nat.log b s + 1))).filter
    (fun e => ∑ i : Fin r, b ^ (e i) = s)

theorem mem_orderedPowerReps {b r s : ℕ} (hb : 2 ≤ b) (e : Fin r → ℕ) :
    e ∈ orderedPowerReps b r s ↔ ∑ i : Fin r, b ^ (e i) = s := by
  simp only [orderedPowerReps, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  intro hsum i
  have hle : b ^ (e i) ≤ s := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun j : Fin r => b ^ (e j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hlog : e i ≤ Nat.log b s := Nat.le_log_of_pow_le (by omega) hle
  omega

/-- **Uniform Ordered Power-Sum Fiber Multiplicity Bound** (inspired by
`PR #7091 OrderedPowerSumFibers`, @cyanseek, Discussion #6810):
for EVERY base `b ≥ 2`, length `r : ℕ`, and target `s : ℕ`,
`#(orderedPowerReps b r s) ≤ r! * ∏_{j=1}^r (1 + ⌊log_b j⌋)`. -/
theorem card_orderedPowerReps_le {b : ℕ} (hb : 2 ≤ b) :
    ∀ r s : ℕ, (orderedPowerReps b r s).card ≤ orderedPowerSumBound b r := by
  intro r
  induction r with
  | zero =>
    intro s
    have hle : (orderedPowerReps b 0 s).card ≤ (Finset.univ : Finset (Fin 0 → ℕ)).card :=
      card_le_card (subset_univ _)
    simp only [Finset.card_univ] at hle
    simpa [orderedPowerSumBound] using hle
  | succ r ih =>
    intro s
    by_cases hs0 : s = 0
    · have hempty : orderedPowerReps b (r + 1) 0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        have hsum := (mem_orderedPowerReps hb e).mp (hs0 ▸ he)
        have hpos : 1 ≤ ∑ i : Fin (r + 1), b ^ (e i) := by
          calc 1 ≤ b ^ (e 0) := Nat.one_le_pow _ _ (by omega)
            _ ≤ ∑ i : Fin (r + 1), b ^ (e i) :=
                Finset.single_le_sum (f := fun j : Fin (r + 1) => b ^ (e j))
                  (fun _ _ => Nat.zero_le _) (mem_univ (0 : Fin (r + 1)))
        omega
      rw [hs0, hempty, card_empty]
      exact Nat.zero_le _
    · -- Nonzero target `s ≥ 1`: every tuple has a max exponent `m` in an interval of size ≤ 1 + log_b (r+1)
      have hsPos : 1 ≤ s := by omega
      set L := Nat.log b s
      set D := Nat.log b (r + 1)
      set M_rng := Finset.Icc (L - D) L
      have hM_card : M_rng.card ≤ 1 + D := by
        rw [Nat.card_Icc]
        omega
      -- Each `e ∈ orderedPowerReps b (r + 1) s` maps injectively into
      -- `Σ (idx : Fin (r + 1)) (m ∈ M_rng), orderedPowerReps b r (s - b ^ m)`
      have hbound_step :
          (orderedPowerReps b (r + 1) s).card ≤
            ∑ _idx : Fin (r + 1), ∑ m ∈ M_rng, (orderedPowerReps b r (s - b ^ m)).card := by
        -- Pick a canonical max-index function `pickIdx : (Fin (r + 1) → ℕ) → Fin (r + 1)`
        have hne_univ : (Finset.univ : Finset (Fin (r + 1))).Nonempty := ⟨0, mem_univ 0⟩
        let pickIdx : (Fin (r + 1) → ℕ) → Fin (r + 1) :=
          fun e => Classical.choose (Finset.exists_max_image Finset.univ e hne_univ)
        have hpick_max : ∀ (e : Fin (r + 1) → ℕ) (i : Fin (r + 1)), e i ≤ e (pickIdx e) :=
          fun e i => (Classical.choose_spec (Finset.exists_max_image Finset.univ e hne_univ)).2 i (mem_univ i)
        have hmaps : ∀ e ∈ orderedPowerReps b (r + 1) s, (pickIdx e, e (pickIdx e)) ∈ Finset.univ ×ˢ M_rng := by
          intro e he
          have hsum := (mem_orderedPowerReps hb e).mp he
          set idx := pickIdx e
          set m := e idx
          have hm_le_L : m ≤ L := by
            have hle : b ^ m ≤ s := by
              rw [← hsum]
              exact Finset.single_le_sum (f := fun j : Fin (r + 1) => b ^ (e j))
                (fun _ _ => Nat.zero_le _) (mem_univ idx)
            exact Nat.le_log_of_pow_le (by omega) hle
          have hs_le_rbm : s ≤ (r + 1) * b ^ m := by
            rw [← hsum]
            calc ∑ i : Fin (r + 1), b ^ (e i)
                ≤ ∑ _i : Fin (r + 1), b ^ m :=
                  Finset.sum_le_sum fun i _ => Nat.pow_le_pow_right (by omega) (hpick_max e i)
              _ = (r + 1) * b ^ m := by simp
          have hrb_lt : (r + 1) < b ^ (D + 1) := Nat.lt_pow_succ_log_self (by omega) (r + 1)
          have hbm_pos : 0 < b ^ m := Nat.pow_pos (by omega)
          have hpow_lt : b ^ L < b ^ (D + 1 + m) := by
            calc b ^ L ≤ s := Nat.pow_log_le_self b (by omega)
              _ ≤ (r + 1) * b ^ m := hs_le_rbm
              _ < b ^ (D + 1) * b ^ m := Nat.mul_lt_mul_of_pos_right hrb_lt hbm_pos
              _ = b ^ (D + 1 + m) := (pow_add b (D + 1) m).symm
          have hL_lt : L < D + 1 + m := (Nat.pow_lt_pow_iff_right (by omega : 1 < b)).mp hpow_lt
          exact mem_product.mpr ⟨mem_univ _, mem_Icc.mpr ⟨by omega, hm_le_L⟩⟩
        rw [Finset.card_eq_sum_card_fiberwise (s := orderedPowerReps b (r + 1) s)
          (t := (Finset.univ : Finset (Fin (r + 1))) ×ˢ M_rng)
          (f := fun e : Fin (r + 1) → ℕ => (pickIdx e, e (pickIdx e))) hmaps,
          Finset.sum_product]
        refine Finset.sum_le_sum fun idx _ => Finset.sum_le_sum fun m _ => ?_
        apply Finset.card_le_card_of_injOn (Fin.removeNth idx)
        · intro e he
          rw [Finset.mem_coe] at he ⊢
          have he1 := (mem_filter.mp he).1
          have he2 := (mem_filter.mp he).2
          have hidx : pickIdx e = idx := congrArg Prod.fst he2
          have hm_eq : e idx = m := by rw [← hidx]; exact congrArg Prod.snd he2
          have hsum := (mem_orderedPowerReps hb e).mp he1
          have hsum_split : b ^ m + ∑ j : Fin r, b ^ (Fin.removeNth idx e j) = s := by
            have h1 := Fin.sum_univ_succAbove (fun i : Fin (r + 1) => b ^ (e i)) idx
            simpa [hm_eq, Fin.removeNth] using h1.symm.trans hsum
          rw [mem_orderedPowerReps hb]
          omega
        · intro e₁ h₁ e₂ h₂ hEq
          rw [Finset.mem_coe] at h₁ h₂
          have hidx1 : pickIdx e₁ = idx := congrArg Prod.fst (mem_filter.mp h₁).2
          have hm1 : e₁ idx = m := by rw [← hidx1]; exact congrArg Prod.snd (mem_filter.mp h₁).2
          have hidx2 : pickIdx e₂ = idx := congrArg Prod.fst (mem_filter.mp h₂).2
          have hm2 : e₂ idx = m := by rw [← hidx2]; exact congrArg Prod.snd (mem_filter.mp h₂).2
          have hr1 := Fin.insertNth_self_removeNth idx e₁
          have hr2 := Fin.insertNth_self_removeNth idx e₂
          rw [hm1] at hr1
          rw [hm2] at hr2
          rw [← hr1, ← hr2, hEq]
      have hstep_eq : orderedPowerSumBound b (r + 1) =
          (r + 1) * (1 + D) * orderedPowerSumBound b r := by
        unfold orderedPowerSumBound
        have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext j; simp only [mem_Icc, mem_insert]; omega
        have hnot : r + 1 ∉ Finset.Icc 1 r := by simp only [mem_Icc]; omega
        rw [Nat.factorial_succ, hIcc, Finset.prod_insert hnot]
        dsimp only [D]
        ring
      calc (orderedPowerReps b (r + 1) s).card
          ≤ ∑ _idx : Fin (r + 1), ∑ m ∈ M_rng, (orderedPowerReps b r (s - b ^ m)).card := hbound_step
        _ ≤ ∑ _idx : Fin (r + 1), ∑ _m ∈ M_rng, orderedPowerSumBound b r :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun m _ => ih (s - b ^ m)
        _ = (r + 1) * (M_rng.card * orderedPowerSumBound b r) := by simp [smul_eq_mul]
        _ ≤ (r + 1) * ((1 + D) * orderedPowerSumBound b r) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hM_card)
        _ = orderedPowerSumBound b (r + 1) := by rw [hstep_eq]; ring

/-- Sharp binary 6-power specialization (`77,760` vs earlier `518,400`, matching Discussion #6810 & PR #7091). -/
theorem card_orderedPowerReps_binary_six (s : ℕ) :
    (orderedPowerReps 2 6 s).card ≤ 77760 := by
  have h := card_orderedPowerReps_le (b := 2) (by decide) 6 s
  have hval : orderedPowerSumBound 2 6 = 77760 := by decide
  rwa [hval] at h

/-- Union bound over any finite target set `D : Finset ℕ`:
the number of ordered `r`-tuples whose base-`b` power sum lands in `D` is at most
`|D| * orderedPowerSumBound b r`. -/
theorem card_orderedPowerReps_in_finset_le {b : ℕ} (hb : 2 ≤ b) (r : ℕ)
    (D : Finset ℕ) (S : Finset (Fin r → ℕ))
    (hS : ∀ e ∈ S, ∑ i : Fin r, b ^ (e i) ∈ D) :
    S.card ≤ D.card * orderedPowerSumBound b r := by
  have hsub : S ⊆ D.biUnion (fun s => orderedPowerReps b r s) := by
    intro e he
    exact mem_biUnion.mpr ⟨∑ i : Fin r, b ^ (e i), hS e he, (mem_orderedPowerReps hb e).mpr rfl⟩
  calc S.card
      ≤ (D.biUnion (fun s => orderedPowerReps b r s)).card := card_le_card hsub
    _ ≤ ∑ s ∈ D, (orderedPowerReps b r s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ D, orderedPowerSumBound b r := Finset.sum_le_sum fun s _ => card_orderedPowerReps_le hb r s
    _ = D.card * orderedPowerSumBound b r := by simp [smul_eq_mul]

/-! ## Section 4: Exact Binary Splitting & Short-Interval / Finite Goldbach -> Linnik K-Shift Bridges -/

/-- Standard binary representation of `M < 2^c` as a subset sum of `{2^i : i < c}`. -/
theorem exists_subset_pow_two_sum :
    ∀ c M : ℕ, M < 2 ^ c → ∃ S ⊆ Finset.range c, ∑ i ∈ S, 2 ^ i = M := by
  intro c
  induction c with
  | zero =>
    intro M hM
    have h0 : M = 0 := by omega
    exact ⟨∅, empty_subset _, by simp [h0]⟩
  | succ c ih =>
    intro M hM
    by_cases hlt : M < 2 ^ c
    · obtain ⟨S, hS, hsum⟩ := ih M hlt
      exact ⟨S, hS.trans (Finset.range_mono (Nat.le_succ c)), hsum⟩
    · have hsub : M - 2 ^ c < 2 ^ c := by rw [pow_succ] at hM; omega
      obtain ⟨S, hS, hsum⟩ := ih (M - 2 ^ c) hsub
      have hnot : c ∉ S := fun hc => by have := mem_range.mp (hS hc); omega
      refine ⟨insert c S, ?_, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hxS
        · exact mem_range.mpr (Nat.lt_succ_self x)
        · exact mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp (hS hxS)))
      · rw [Finset.sum_insert hnot, hsum]; omega

/-- Splitting step: if a `k`-tuple of powers of `2` has sum `> k`, some exponent is `≥ 1`,
so splitting it yields a `(k + 1)`-tuple with the same sum. -/
theorem split_pow_two_tuple {k M : ℕ} (f : Fin k → ℕ) (hsum : ∑ i : Fin k, 2 ^ (f i) = M)
    (hgt : k < M) :
    ∃ g : Fin (k + 1) → ℕ, ∑ i : Fin (k + 1), 2 ^ (g i) = M := by
  have hex : ∃ i : Fin k, 1 ≤ f i := by
    by_contra hall
    push Not at hall
    have hle : M = k := by
      rw [← hsum]
      calc ∑ i : Fin k, 2 ^ (f i)
          = ∑ _i : Fin k, 1 := Finset.sum_congr rfl fun i _ => by
              have h0 : f i = 0 := Nat.lt_one_iff.mp (hall i)
              simp [h0]
        _ = k := by simp
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  set a := f i₀ - 1
  have h2a : 2 ^ (f i₀) = 2 ^ a + 2 ^ a := by
    have hf : f i₀ = a + 1 := by omega
    rw [hf, pow_succ]; ring
  let g : Fin (k + 1) → ℕ :=
    Fin.cons a (fun i => if i = i₀ then a else f i)
  refine ⟨g, ?_⟩
  rw [Fin.sum_univ_succ]
  dsimp only [g]
  rw [Fin.cons_zero]
  simp only [Fin.cons_succ]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin k))
    (fun i => 2 ^ (if i = i₀ then a else f i)) (mem_univ i₀)
  have hsplit_orig := Finset.add_sum_erase (Finset.univ : Finset (Fin k))
    (fun i => 2 ^ (f i)) (mem_univ i₀)
  have herase : (∑ i ∈ (Finset.univ : Finset (Fin k)).erase i₀, 2 ^ (if i = i₀ then a else f i)) =
      ∑ i ∈ (Finset.univ : Finset (Fin k)).erase i₀, 2 ^ (f i) :=
    Finset.sum_congr rfl fun i hi => by simp [(mem_erase.mp hi).1]
  rw [← hsplit, herase]
  simp only [↓reduceIte]
  omega

/-- **Exact `K`-Power-of-Two Representation Lemma**:
for EVERY `K ≥ 1` and EVERY integer `M` with `K ≤ M < 2 ^ K`, there exists
`a : Fin K → ℕ` such that `∑ i : Fin K, 2 ^ (a i) = M`. -/
theorem exists_exact_k_pow_two_sum {K M : ℕ} (hKM : K ≤ M) (hMlt : M < 2 ^ K) :
    ∃ a : Fin K → ℕ, ∑ i : Fin K, 2 ^ (a i) = M := by
  obtain ⟨S, hS, hSsum⟩ := exists_subset_pow_two_sum K M hMlt
  have hcard_le : S.card ≤ K := (card_le_card hS).trans (by simp)
  -- Convert subset sum over `S` to a tuple `Fin S.card → ℕ`
  have hinit : ∃ f : Fin S.card → ℕ, ∑ i : Fin S.card, 2 ^ (f i) = M := by
    let e := S.equivFin
    refine ⟨fun i => (e.symm i).1, ?_⟩
    rw [← hSsum]
    refine Finset.sum_bij (fun i _ => (e.symm i).1) ?_ ?_ ?_ ?_
    · intro i _; exact (e.symm i).2
    · intro i₁ _ i₂ _ hEq
      exact e.symm.injective (Subtype.ext hEq)
    · intro x hx
      refine ⟨e ⟨x, hx⟩, mem_univ _, ?_⟩
      simp
    · intro _ _; rfl
  -- Pad by induction on `d = K - S.card`
  have hpad : ∀ d k : ℕ, k + d = K → (∃ f : Fin k → ℕ, ∑ i : Fin k, 2 ^ (f i) = M) →
      ∃ a : Fin K → ℕ, ∑ i : Fin K, 2 ^ (a i) = M := by
    intro d
    induction d with
    | zero =>
      intro k hk h
      have hEq : k = K := by omega
      subst hEq
      exact h
    | succ d ihd =>
      intro k hk ⟨f, hf⟩
      have hgt : k < M := by omega
      obtain ⟨g, hg⟩ := split_pow_two_tuple f hf hgt
      exact ihd (k + 1) (by omega) ⟨g, hg⟩
  exact hpad (K - S.card) S.card (by omega) hinit

/-- **Linnik Short-Interval Goldbach Bridge (All `K ≥ 1`)** (inspired by
`Conjectures.Goldbach.LinnikShortIntervalBridge`, @RagdollSandrone):
any short-interval Goldbach existence bound of length `C * (log X)²` on `[X₀, X₁]`
automatically implies every even `N` with `X₀ ≤ N - (2^(K+1) - 2) ≤ X₁` and
`C * (log N)² ≤ 2^(K+1) - 2 - 2*K` is `p + q + ∑_{i : Fin K} 2^(a i + 1)`. -/
theorem linnik_short_interval_bridge (K : ℕ) (C X₀ X₁ : ℝ) (hC : 0 < C) (hX₀ : 1 ≤ X₀)
    (hShort : ∀ X : ℝ, X₀ ≤ X → X ≤ X₁ →
      ∃ n : ℕ, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + C * Real.log X ^ 2 ∧
        Even n ∧ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q)
    (N : ℕ) (hNeven : Even N)
    (hlo : X₀ ≤ (N : ℝ) - ((2 ^ (K + 1) - 2 : ℕ) : ℝ))
    (hhi : (N : ℝ) - ((2 ^ (K + 1) - 2 : ℕ) : ℝ) ≤ X₁)
    (hgap : C * Real.log (N : ℝ) ^ 2 ≤ ((2 ^ (K + 1) - 2 : ℕ) : ℝ) - 2 * (K : ℝ)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
      ∃ a : Fin K → ℕ, N = p + q + ∑ i : Fin K, 2 ^ (a i + 1) := by
  set Smax : ℕ := 2 ^ (K + 1) - 2
  set X : ℝ := (N : ℝ) - (Smax : ℝ)
  have hX_le_N : X ≤ (N : ℝ) := by dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) Smax]
  have hX_pos : 0 < X := by linarith
  obtain ⟨n, hXn, hnX, hneven, p, q, hp, hq, hnpq⟩ := hShort X hlo hhi
  have hlog_le : Real.log X ≤ Real.log (N : ℝ) := Real.log_le_log hX_pos hX_le_N
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (hX₀.trans hlo)
  have hlogsq_le : Real.log X ^ 2 ≤ Real.log (N : ℝ) ^ 2 :=
    pow_le_pow_left₀ hlogX_nn hlog_le 2
  have hn_le_N : (n : ℝ) ≤ (N : ℝ) - 2 * (K : ℝ) := by
    have h1 : C * Real.log X ^ 2 ≤ C * Real.log (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hlogsq_le hC.le
    dsimp only [X] at hnX
    linarith
  have hn_le_N_nat : n ≤ N := by
    have hR : (n : ℝ) ≤ (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) K]
    exact_mod_cast hR
  have hN_sub_ge : 2 * K ≤ N - n := by
    have hR : (n : ℝ) + 2 * (K : ℝ) ≤ (N : ℝ) := by linarith
    have hN1 : n + 2 * K ≤ N := by exact_mod_cast hR
    omega
  have hN_sub_le : N - n ≤ Smax := by
    have hR : (N : ℝ) ≤ (n : ℝ) + (Smax : ℝ) := by dsimp only [X] at hXn; linarith
    have hN1 : N ≤ n + Smax := by exact_mod_cast hR
    omega
  have hdiff_even : Even (N - n) := by
    obtain ⟨u, hu⟩ := hNeven
    obtain ⟨v, hv⟩ := hneven
    exact ⟨u - v, by omega⟩
  obtain ⟨M, hM⟩ := hdiff_even
  have h2pow : 2 ≤ 2 ^ (K + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have hKM : K ≤ M := by omega
  have hMlt : M < 2 ^ K := by
    have : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ, mul_comm]
    omega
  obtain ⟨a, ha⟩ := exists_exact_k_pow_two_sum hKM hMlt
  refine ⟨p, q, hp, hq, a, ?_⟩
  have hsum2 : ∑ i : Fin K, 2 ^ (a i + 1) = 2 * M := by
    have hpt : ∀ i : Fin K, 2 ^ (a i + 1) = 2 * 2 ^ (a i) := fun i => by rw [pow_succ, mul_comm]
    rw [Finset.sum_congr rfl fun i _ => hpt i, ← Finset.mul_sum, ha]
  omega

private theorem four_mul_le_two_pow_succ_add_two : ∀ K : ℕ, 4 * K ≤ 2 ^ (K + 1) + 2 := by
  intro K
  induction K with
  | zero => decide
  | succ t iht =>
    cases t with
    | zero => decide
    | succ t =>
      cases t with
      | zero => decide
      | succ t =>
        have h1 : 2 ^ (t + 2 + 1 + 1) = 2 * 2 ^ (t + 2 + 1) := by rw [pow_succ, mul_comm]
        omega

/-- **Linnik Finite-Goldbach Lifting Bridge (All `K ≥ 1` and All Strides `2^e`)** (inspired by
`Conjectures.Goldbach.LinnikElevenBinaryBridge`, @RagdollSandrone):
if every even integer in `[4, X_fin]` is a sum of two primes, and `2 * 2^e + 4 ≤ X_fin`,
then EVERY even integer `N` with `2 * K + 4 ≤ N ≤ (2^(K+1) - 2) * 2^e + X_fin`
satisfies `N = p + q + ∑_{i : Fin K} 2^(a i + 1)`. -/
theorem linnik_finite_goldbach_bridge {K X_fin : ℕ} (hK : 1 ≤ K)
    (hFin : ∀ n : ℕ, 4 ≤ n → n ≤ X_fin → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) :
    ∀ e N : ℕ, 2 * 2 ^ e + 4 ≤ X_fin →
      2 * K + 4 ≤ N → N ≤ (2 ^ (K + 1) - 2) * 2 ^ e + X_fin → Even N →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
        ∃ a : Fin K → ℕ, N = p + q + ∑ i : Fin K, 2 ^ (a i + 1) := by
  intro e
  induction e with
  | zero =>
    intro N hX hlo hhi hNeven
    simp only [pow_zero, mul_one] at hX hhi
    set Smax : ℕ := 2 ^ (K + 1) - 2
    have h2pow : 2 ≤ 2 ^ (K + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    have h2K : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ, mul_comm]
    have hSmax_ge : 2 * K ≤ Smax := by
      have hpow : K + 1 ≤ 2 ^ K := Nat.lt_two_pow_self
      omega
    set n : ℕ := if N ≤ Smax + 4 then 4 else N - Smax
    have hn_ge : 4 ≤ n := by
      dsimp only [n]
      split_ifs <;> omega
    have hn_le : n ≤ X_fin := by
      dsimp only [n]
      split_ifs <;> omega
    have hn_even : Even n := by
      obtain ⟨u, hu⟩ := hNeven
      dsimp only [n]
      split_ifs
      · exact ⟨2, by decide⟩
      · exact ⟨u - (2 ^ K - 1), by omega⟩
    obtain ⟨p, q, hp, hq, hnpq⟩ := hFin n hn_ge hn_le hn_even
    have hdiff_lo : 2 * K ≤ N - n := by dsimp only [n]; split_ifs <;> omega
    have hdiff_hi : N - n ≤ Smax := by dsimp only [n]; split_ifs <;> omega
    have hdiff_even : Even (N - n) := by
      obtain ⟨u, hu⟩ := hNeven
      obtain ⟨v, hv⟩ := hn_even
      exact ⟨u - v, by omega⟩
    obtain ⟨M, hM⟩ := hdiff_even
    obtain ⟨a, ha⟩ := exists_exact_k_pow_two_sum (by omega : K ≤ M) (by omega : M < 2 ^ K)
    refine ⟨p, q, hp, hq, a, ?_⟩
    have hsum2 : ∑ i : Fin K, 2 ^ (a i + 1) = 2 * M := by
      have hpt : ∀ i : Fin K, 2 ^ (a i + 1) = 2 * 2 ^ (a i) := fun i => by rw [pow_succ, mul_comm]
      rw [Finset.sum_congr rfl fun i _ => hpt i, ← Finset.mul_sum, ha]
    have hn_le_N : n ≤ N := by dsimp only [n]; split_ifs <;> omega
    omega
  | succ e ihe =>
    intro N hX hlo hhi hNeven
    set Smax : ℕ := 2 ^ (K + 1) - 2
    have hpow_succ : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ, mul_comm]
    have hXe : 2 * 2 ^ e + 4 ≤ X_fin := by rw [hpow_succ] at hX; omega
    by_cases hsmall : N ≤ Smax * 2 ^ e + X_fin
    · exact ihe N hXe hlo hsmall hNeven
    · have h2K : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ, mul_comm]
      have hpowK : K + 1 ≤ 2 ^ K := Nat.lt_two_pow_self
      have hSmax_even : Smax = 2 * (2 ^ K - 1) := by dsimp only [Smax]; omega
      have hstep : 0 < 2 * 2 ^ (e + 1) := by positivity
      set M : ℕ := min (2 ^ K - 1) ((N - 4) / (2 * 2 ^ (e + 1)))
      have hM_lt : M < 2 ^ K := by
        have h1 : M ≤ 2 ^ K - 1 := min_le_left _ _
        have h2 : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by decide)
        omega
      have h4K : 4 * K ≤ 2 ^ (K + 1) + 2 := four_mul_le_two_pow_succ_add_two K
      have hM_ge : K ≤ M := by
        refine le_min (by omega) ?_
        rw [Nat.le_div_iff_mul_le hstep]
        have h1 : 4 * K * 2 ^ e ≤ (2 ^ (K + 1) + 2) * 2 ^ e := Nat.mul_le_mul_right _ h4K
        have h2 : K * (2 * 2 ^ (e + 1)) = 4 * K * 2 ^ e := by rw [hpow_succ]; ring
        have h3 : (2 ^ (K + 1) + 2) * 2 ^ e = Smax * 2 ^ e + 4 * 2 ^ e := by
          have h2pow : 2 ≤ 2 ^ (K + 1) := by
            have : 2 ^ 1 ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            simpa using this
          dsimp only [Smax]
          have : 2 ^ (K + 1) + 2 = (2 ^ (K + 1) - 2) + 4 := by omega
          rw [this, add_mul]
        have h4 : 4 * 2 ^ e ≤ X_fin - 4 := by rw [hpow_succ] at hX; omega
        omega
      set shift : ℕ := 2 * M * 2 ^ (e + 1)
      have hshift_le : shift ≤ N - 4 := by
        have h1 : M ≤ (N - 4) / (2 * 2 ^ (e + 1)) := min_le_right _ _
        have h2 : M * (2 * 2 ^ (e + 1)) ≤ N - 4 := (Nat.le_div_iff_mul_le hstep).mp h1
        dsimp only [shift]; linarith
      set n : ℕ := N - shift
      have hn_ge : 4 ≤ n := by dsimp only [n]; omega
      have hn_le : n ≤ X_fin := by
        by_cases hcap : 2 ^ K - 1 ≤ (N - 4) / (2 * 2 ^ (e + 1))
        · have hMeq : M = 2 ^ K - 1 := min_eq_left hcap
          have hseq : shift = Smax * 2 ^ (e + 1) := by
            dsimp only [shift]; rw [hMeq, hSmax_even]
          dsimp only [n]; omega
        · have hMeq : M = (N - 4) / (2 * 2 ^ (e + 1)) := min_eq_right (by omega)
          have hdiv := Nat.div_add_mod (N - 4) (2 * 2 ^ (e + 1))
          have hmod := Nat.mod_lt (N - 4) hstep
          have hseq : shift = (2 * 2 ^ (e + 1)) * M := by dsimp only [shift]; ring
          dsimp only [n]; rw [hseq, hMeq]; omega
      have hn_even : Even n := by
        obtain ⟨u, hu⟩ := hNeven
        have hsh : shift = M * 2 ^ (e + 1) + M * 2 ^ (e + 1) := by dsimp only [shift]; ring
        refine ⟨u - M * 2 ^ (e + 1), ?_⟩
        dsimp only [n]
        omega
      obtain ⟨p, q, hp, hq, hnpq⟩ := hFin n hn_ge hn_le hn_even
      obtain ⟨b, hb⟩ := exists_exact_k_pow_two_sum hM_ge hM_lt
      refine ⟨p, q, hp, hq, fun i => b i + (e + 1), ?_⟩
      have hsum2 : ∑ i : Fin K, 2 ^ (b i + (e + 1) + 1) = shift := by
        have hpt : ∀ i : Fin K, 2 ^ (b i + (e + 1) + 1) = (2 * 2 ^ (e + 1)) * 2 ^ (b i) := fun i => by
          rw [show b i + (e + 1) + 1 = (e + 1) + 1 + b i by omega, pow_add, pow_succ]
          ring
        rw [Finset.sum_congr rfl fun i _ => hpt i, ← Finset.mul_sum, hb]
        dsimp only [shift]; ring
      dsimp only
      rw [hsum2]
      dsimp only [n] at hnpq
      omega

end GoldbachCircleToolkit

end SelbergSieveWheelKitSection
