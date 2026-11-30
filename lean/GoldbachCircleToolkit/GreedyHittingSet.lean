/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Standalone pure-Mathlib elementary combinatorial greedy hitting-set lemma.
Independently authored from scratch; depends ONLY on Mathlib (zero probability theory,
zero external axioms).

Replaces standard Erdős-style random-subset / probabilistic hitting-set arguments in
additive combinatorics and thin-basis constructions with a ~80-line deterministic
double-counting induction over `Finset ℕ`.
-/
import Mathlib

open Finset
open scoped BigOperators Classical

namespace GoldbachCircleToolkit

theorem greedy_hitting_set {U F : Finset ℕ} (S : ℕ → Finset ℕ)
    (hsub : ∀ n ∈ F, S n ⊆ U)
    {d : ℕ} (_hd : 0 < d) (hdU : d ≤ U.card) (hsize : ∀ n ∈ F, d ≤ (S n).card)
    (hU : 0 < U.card) (t : ℕ) :
    ∃ B : Finset ℕ, B ⊆ U ∧ B.card ≤ t ∧
      ((F.filter (fun n => Disjoint B (S n))).card : ℝ) ≤
        (F.card : ℝ) * (1 - (d : ℝ) / (U.card : ℝ)) ^ t := by
  have hUpos : (0 : ℝ) < U.card := by exact_mod_cast hU
  have hfac0 : 0 ≤ 1 - (d : ℝ) / (U.card : ℝ) := by
    have h1 : (d : ℝ) / (U.card : ℝ) ≤ 1 := (div_le_one hUpos).2 (by exact_mod_cast hdU)
    linarith
  induction t with
  | zero =>
    refine ⟨∅, Finset.empty_subset U, le_rfl, ?_⟩
    simp only [pow_zero, mul_one]
    exact_mod_cast Finset.card_filter_le F _
  | succ m ih =>
    obtain ⟨B, hBU, hBcard, hRle⟩ := ih
    let R := F.filter (fun n => Disjoint B (S n))
    have hdc : (∑ p ∈ U, (R.filter (fun n => p ∈ S n)).card) = ∑ n ∈ R, (S n).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (hsub n (Finset.mem_filter.mp hn).1)]
    have hex : ∃ p₀ ∈ U, R.card * d ≤ U.card * (R.filter (fun n => p₀ ∈ S n)).card := by
      by_contra hall
      push Not at hall
      have hlt : ∑ p ∈ U, U.card * (R.filter (fun n => p ∈ S n)).card < ∑ _p ∈ U, R.card * d :=
        Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hU) fun p hp => hall p hp
      rw [← Finset.mul_sum, hdc, Finset.sum_const, smul_eq_mul] at hlt
      have hge : R.card * d ≤ ∑ n ∈ R, (S n).card := by
        calc
          R.card * d = ∑ _n ∈ R, d := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ n ∈ R, (S n).card := Finset.sum_le_sum fun n hn => hsize n (Finset.mem_filter.mp hn).1
      have hmul := Nat.mul_le_mul_left U.card hge
      omega
    obtain ⟨p₀, hp₀U, hp₀hit⟩ := hex
    let B' := insert p₀ B
    refine ⟨B', Finset.insert_subset hp₀U hBU, (Finset.card_insert_le p₀ B).trans (by omega), ?_⟩
    let R' := F.filter (fun n => Disjoint B' (S n))
    have hsubR' : R' ⊆ R.filter (fun n => p₀ ∉ S n) := by
      intro n hn
      obtain ⟨hnF, hdisj⟩ := Finset.mem_filter.mp hn
      have hdisjB : Disjoint B (S n) := hdisj.mono_left (Finset.subset_insert p₀ B)
      have hp0_not : p₀ ∉ S n := fun hp0 =>
        (Finset.disjoint_left.mp hdisj) (Finset.mem_insert_self p₀ B) hp0
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hnF, hdisjB⟩, hp0_not⟩
    have hsplit : (R.filter (fun n => p₀ ∈ S n)).card + (R.filter (fun n => p₀ ∉ S n)).card = R.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext n; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro n h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hR'nat : R'.card + (R.filter (fun n => p₀ ∈ S n)).card ≤ R.card := by
      have := Finset.card_le_card hsubR'
      omega
    have hR'step : (R'.card : ℝ) ≤ (R.card : ℝ) * (1 - (d : ℝ) / (U.card : ℝ)) := by
      have h1 : (R'.card : ℝ) * (U.card : ℝ) +
          ((R.filter (fun n => p₀ ∈ S n)).card : ℝ) * (U.card : ℝ) ≤
          (R.card : ℝ) * (U.card : ℝ) := by
        have hnat : (R'.card + (R.filter (fun n => p₀ ∈ S n)).card) * U.card ≤ R.card * U.card :=
          Nat.mul_le_mul_right U.card hR'nat
        have hR : ((R'.card : ℝ) + ((R.filter (fun n => p₀ ∈ S n)).card : ℝ)) * (U.card : ℝ) ≤
            (R.card : ℝ) * (U.card : ℝ) := by exact_mod_cast hnat
        linarith
      have h2 : (R.card : ℝ) * (d : ℝ) ≤ ((R.filter (fun n => p₀ ∈ S n)).card : ℝ) * (U.card : ℝ) := by
        have : R.card * d ≤ (R.filter (fun n => p₀ ∈ S n)).card * U.card := by
          simpa [mul_comm] using hp₀hit
        exact_mod_cast this
      have h3 : (R'.card : ℝ) * (U.card : ℝ) ≤ (R.card : ℝ) * ((U.card : ℝ) - (d : ℝ)) := by
        linarith
      have h4 := le_of_mul_le_mul_right (show (R'.card : ℝ) * (U.card : ℝ) ≤
        ((R.card : ℝ) * (1 - (d : ℝ) / (U.card : ℝ))) * (U.card : ℝ) by
        have hrew : ((R.card : ℝ) * (1 - (d : ℝ) / (U.card : ℝ))) * (U.card : ℝ) =
            (R.card : ℝ) * ((U.card : ℝ) - (d : ℝ)) := by field_simp [hUpos.ne']
        linarith) hUpos
      exact h4
    calc
      (R'.card : ℝ) ≤ (R.card : ℝ) * (1 - (d : ℝ) / (U.card : ℝ)) := hR'step
      _ ≤ ((F.card : ℝ) * (1 - (d : ℝ) / (U.card : ℝ)) ^ m) * (1 - (d : ℝ) / (U.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hRle hfac0
      _ = (F.card : ℝ) * (1 - (d : ℝ) / (U.card : ℝ)) ^ (m + 1) := by rw [pow_succ]; ring


end GoldbachCircleToolkit
