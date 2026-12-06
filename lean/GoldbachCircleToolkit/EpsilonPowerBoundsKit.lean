/-
Copyright (c) 2026 hongwei-2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongwei-2026
-/
import Mathlib

/-!
# Combining bounds with an arbitrarily small power loss

A fixed finite family of bounds of the form `N ^ (b + δ)` for every
positive `δ` has a sum satisfying the same kind of bound. The starting
point may depend on the finite family and the requested loss, but is
uniform in an arbitrary additional parameter. Applications include
combining exceptional sets after a finite decomposition.
-/

namespace GoldbachCircleToolkit.EpsilonPowerBounds

open Filter
open scoped BigOperators

/-- A positive power eventually dominates any fixed real constant. -/
theorem eventually_const_le_rpow (C δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, C ≤ (N : ℝ) ^ δ := by
  have hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact hlim.eventually (eventually_ge_atTop C)

/-- Absorb a fixed coefficient into a strictly larger power. -/
theorem eventually_mul_rpow_le (C b δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ^ b ≤ (N : ℝ) ^ (b + δ) := by
  filter_upwards [eventually_const_le_rpow C δ hδ, eventually_ge_atTop 1] with N hC hN
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  calc
    C * (N : ℝ) ^ b ≤ (N : ℝ) ^ δ * (N : ℝ) ^ b :=
      mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hn.le _)
    _ = (N : ℝ) ^ (b + δ) := by rw [← Real.rpow_add hn, add_comm δ b]

/-- Finite sums preserve arbitrary positive power losses, uniformly in `a`.
The hypothesis deliberately allows the starting point to depend on `i`.
No finiteness assumption on the parameter type is needed. -/
theorem eventually_uniform_sum_le_rpow {ι α : Type*} (s : Finset ι)
    (F : ι → ℕ → α → ℝ) (b : ℝ)
    (hF : ∀ i ∈ s, ∀ δ : ℝ, 0 < δ →
      ∀ᶠ N : ℕ in atTop, ∀ a : α, F i N a ≤ (N : ℝ) ^ (b + δ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : α, (∑ i ∈ s, F i N a) ≤ (N : ℝ) ^ (b + ε) := by
  have hhalf : 0 < ε / 2 := by positivity
  have hAll : ∀ᶠ N : ℕ in atTop, ∀ i ∈ s, ∀ a : α,
      F i N a ≤ (N : ℝ) ^ (b + ε / 2) :=
    s.eventually_all.mpr (fun i hi => hF i hi (ε / 2) hhalf)
  filter_upwards [hAll, eventually_const_le_rpow (s.card : ℝ) (ε / 2) hhalf,
    eventually_ge_atTop 1] with N hAll hcard hN
  intro a
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  calc
    (∑ i ∈ s, F i N a) ≤ ∑ _i ∈ s, (N : ℝ) ^ (b + ε / 2) :=
      Finset.sum_le_sum (fun i hi => hAll i hi a)
    _ = (s.card : ℝ) * (N : ℝ) ^ (b + ε / 2) := by simp
    _ ≤ (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (b + ε / 2) :=
      mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hn.le _)
    _ = (N : ℝ) ^ (b + ε) := by
      rw [← Real.rpow_add hn]
      congr 1
      ring

/-- The binary version of the finite-sum interface. -/
theorem eventually_uniform_add_le_rpow {α : Type*}
    (F G : ℕ → α → ℝ) (b : ℝ)
    (hF : ∀ δ : ℝ, 0 < δ →
      ∀ᶠ N : ℕ in atTop, ∀ a : α, F N a ≤ (N : ℝ) ^ (b + δ))
    (hG : ∀ δ : ℝ, 0 < δ →
      ∀ᶠ N : ℕ in atTop, ∀ a : α, G N a ≤ (N : ℝ) ^ (b + δ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : α, F N a + G N a ≤ (N : ℝ) ^ (b + ε) := by
  have h := eventually_uniform_sum_le_rpow (Finset.univ : Finset Bool)
    (fun i N a => if i then F N a else G N a) b (by
      intro i _ δ hδ
      cases i
      · exact hG δ hδ
      · exact hF δ hδ) ε hε
  simpa [Fintype.sum_bool, add_comm] using h

/-- Finite unions inherit uniform cardinality bounds with arbitrary power loss.
The sets may overlap and may depend on an unrestricted parameter. -/
theorem eventually_uniform_card_biUnion_le_rpow {ι α β : Type*} [DecidableEq β]
    (s : Finset ι) (S : ι → ℕ → α → Finset β) (b : ℝ)
    (hS : ∀ i ∈ s, ∀ δ : ℝ, 0 < δ →
      ∀ᶠ N : ℕ in atTop, ∀ a : α, ((S i N a).card : ℝ) ≤ (N : ℝ) ^ (b + δ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : α,
      ((s.biUnion (fun i => S i N a)).card : ℝ) ≤ (N : ℝ) ^ (b + ε) := by
  filter_upwards [eventually_uniform_sum_le_rpow s
    (fun i N a => ((S i N a).card : ℝ)) b hS ε hε] with N hN
  intro a
  have hcard : ((s.biUnion (fun i => S i N a)).card : ℝ) ≤
      ∑ i ∈ s, ((S i N a).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s := s) (t := fun i => S i N a))
  exact hcard.trans (hN a)

end GoldbachCircleToolkit.EpsilonPowerBounds
