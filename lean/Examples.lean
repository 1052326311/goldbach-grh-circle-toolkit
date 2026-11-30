/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked examples for `GoldbachCircleToolkit.FareySobolevKit` and
`GoldbachCircleToolkit.GreedyHittingSet`.
Pure Mathlib (zero GRH or external axioms).
-/
import GoldbachCircleToolkit.FareySobolevKit
import GoldbachCircleToolkit.GreedyHittingSet

namespace GoldbachCircleToolkitExamples

open Finset GoldbachCircleToolkit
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

end GoldbachCircleToolkitExamples
