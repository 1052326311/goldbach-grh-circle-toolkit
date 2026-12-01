/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 toolkit for fiber Gauss sums, q-scaled GRH circle-method
estimates, L² residue-class averaging, and single-modulus Type-II bilinear barriers.
Depends ONLY on Mathlib and GoldbachCircleToolkit modules
(zero external axioms; strictly [propext, Classical.choice, Quot.sound]).
Static-guard clean: no double quotes, no guillemets, no percent operator.
-/
import Mathlib
import GoldbachCircleToolkit.AnalyticTricksKit

section FiberGaussCircleKitSection

open AddCircle Finset
open scoped BigOperators Classical

namespace GoldbachCircleToolkit

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ## Section 1: Unit Fibers `(ZMod (r₁ * q))ˣ → (ZMod q)ˣ` -/

/-- Fiber of units in `(ZMod (r₁ * q))ˣ` reducing to `a : (ZMod q)ˣ` modulo `q`. -/
noncomputable def unitFiber (q r₁ : ℕ) [NeZero q] [NeZero r₁] (a : (ZMod q)ˣ) :
    Finset (ZMod (r₁ * q))ˣ :=
  letI : NeZero (r₁ * q) := ⟨mul_ne_zero (NeZero.ne r₁) (NeZero.ne q)⟩
  Finset.univ.filter (fun x => ZMod.unitsMap (dvd_mul_left q r₁) x = a)

/-- All unit fibers over `(ZMod q)ˣ` have identical cardinality (translation by a preimage). -/
theorem unitFiber_card_eq (q r₁ : ℕ) [NeZero q] [NeZero r₁] (a b : (ZMod q)ˣ) :
    (unitFiber q r₁ a).card = (unitFiber q r₁ b).card := by
  have : NeZero (r₁ * q) := ⟨mul_ne_zero (NeZero.ne r₁) (NeZero.ne q)⟩
  obtain ⟨x₀, hx₀⟩ := ZMod.unitsMap_surjective (dvd_mul_left q r₁) (b * a⁻¹)
  apply Finset.card_bij (fun x _ => x₀ * x)
  · intro x hx
    simp only [unitFiber, mem_filter, mem_univ, true_and] at hx ⊢
    rw [map_mul, hx₀, hx, inv_mul_cancel_right]
  · intro x₁ _ x₂ _ h
    exact mul_left_cancel h
  · intro y hy
    simp only [unitFiber, mem_filter, mem_univ, true_and] at hy
    refine ⟨x₀⁻¹ * y, ?_, mul_inv_cancel_left x₀ y⟩
    simp only [unitFiber, mem_filter, mem_univ, true_and]
    rw [map_mul, map_inv, hx₀, hy, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

/-- Exact fiber-size identity: `φ(q) · |unitFiber q r₁ a| = φ(r₁ * q)` for all `q, r₁ ≥ 1`
(no coprimality assumption between `r₁` and `q` is required). -/
theorem totient_mul_unitFiber_card (q r₁ : ℕ) [NeZero q] [NeZero r₁] (a : (ZMod q)ˣ) :
    q.totient * (unitFiber q r₁ a).card = (r₁ * q).totient := by
  have : NeZero (r₁ * q) := ⟨mul_ne_zero (NeZero.ne r₁) (NeZero.ne q)⟩
  have hpart :
      ∑ b : (ZMod q)ˣ, (unitFiber q r₁ b).card =
        (Finset.univ : Finset (ZMod (r₁ * q))ˣ).card := by
    simpa [unitFiber] using
      (Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (ZMod (r₁ * q))ˣ))
        (t := (Finset.univ : Finset (ZMod q)ˣ))
        (f := ZMod.unitsMap (dvd_mul_left q r₁))
        (fun _ _ => mem_univ _)).symm
  have hconst :
      ∑ b : (ZMod q)ˣ, (unitFiber q r₁ b).card =
        (Finset.univ : Finset (ZMod q)ˣ).card * (unitFiber q r₁ a).card := by
    rw [Finset.sum_congr rfl (fun b _ => unitFiber_card_eq q r₁ b a),
      Finset.sum_const, smul_eq_mul]
  rw [hconst] at hpart
  have hc1 : (Finset.univ : Finset (ZMod q)ˣ).card = q.totient := by
    simp [ZMod.card_units_eq_totient]
  have hc2 : (Finset.univ : Finset (ZMod (r₁ * q))ˣ).card = (r₁ * q).totient := by
    simp [ZMod.card_units_eq_totient]
  rw [hc1, hc2] at hpart
  exact hpart

/-- Elementary upper bound: every unit fiber has cardinality at most `r₁`. -/
theorem unitFiber_card_le (q r₁ : ℕ) [NeZero q] [NeZero r₁] (a : (ZMod q)ˣ) :
    (unitFiber q r₁ a).card ≤ r₁ := by
  have : NeZero (r₁ * q) := ⟨mul_ne_zero (NeZero.ne r₁) (NeZero.ne q)⟩
  have hcard := Finset.card_le_card_of_injOn
    (s := unitFiber q r₁ a) (t := Finset.range r₁)
    (f := fun x : (ZMod (r₁ * q))ˣ => (x : ZMod (r₁ * q)).val / q)
    (fun x _ => by
      dsimp only
      rw [Finset.mem_coe, mem_range]
      exact Nat.div_lt_of_lt_mul ((ZMod.val_lt (x : ZMod (r₁ * q))).trans_eq (mul_comm r₁ q)))
    (fun x hx y hy hdiv => by
      dsimp only at hdiv
      rw [Finset.mem_coe] at hx hy
      simp only [unitFiber, mem_filter, mem_univ, true_and] at hx hy
      have hcast : ((x : ZMod (r₁ * q)).val : ZMod q) = ((y : ZMod (r₁ * q)).val : ZMod q) := by
        have h1 : (((ZMod.unitsMap (dvd_mul_left q r₁) x : (ZMod q)ˣ) : ZMod q)) =
            (((ZMod.unitsMap (dvd_mul_left q r₁) y : (ZMod q)ˣ) : ZMod q)) := by
          rw [hx, hy]
        simpa only [ZMod.unitsMap_val, ZMod.cast_eq_val] using h1
      have hmod := congrArg ZMod.val hcast
      simp only [ZMod.val_natCast] at hmod
      have hval : (x : ZMod (r₁ * q)).val = (y : ZMod (r₁ * q)).val := by
        have hx' := (Nat.div_add_mod (x : ZMod (r₁ * q)).val q).symm
        have hy' := (Nat.div_add_mod (y : ZMod (r₁ * q)).val q).symm
        rw [hx', hy', hdiv, hmod]
      apply Units.ext
      exact ZMod.val_injective (r₁ * q) hval)
  simpa using hcard

/-! ## Section 2: Character Orthogonality & Exact Plancherel on `(ZMod D)ˣ` -/

/-- For a complex Dirichlet character `χ` mod `D` and any unit `x : (ZMod D)ˣ`,
`star (χ x) = χ x⁻¹`. -/
theorem dirichletChar_star_eq_inv {D : ℕ} [NeZero D]
    (χ : DirichletCharacter ℂ D) (x : (ZMod D)ˣ) :
    star (χ (x : ZMod D)) = χ ((x⁻¹ : (ZMod D)ˣ) : ZMod D) := by
  have hmul : χ (x : ZMod D) * χ ((x⁻¹ : (ZMod D)ˣ) : ZMod D) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hle1 : ‖χ (x : ZMod D)‖ ≤ 1 := χ.norm_le_one (x : ZMod D)
  have hle2 : ‖χ ((x⁻¹ : (ZMod D)ˣ) : ZMod D)‖ ≤ 1 := χ.norm_le_one ((x⁻¹ : (ZMod D)ˣ) : ZMod D)
  have hn1 : ‖χ (x : ZMod D)‖ = 1 := by
    have hp : ‖χ (x : ZMod D)‖ * ‖χ ((x⁻¹ : (ZMod D)ˣ) : ZMod D)‖ = 1 := by
      rw [← norm_mul, hmul, norm_one]
    have hnn1 : 0 ≤ ‖χ (x : ZMod D)‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖χ ((x⁻¹ : (ZMod D)ˣ) : ZMod D)‖ := norm_nonneg _
    nlinarith
  have hstar : star (χ (x : ZMod D)) * χ (x : ZMod D) = 1 := by
    rw [RCLike.star_def, Complex.conj_mul', hn1]
    simp
  calc star (χ (x : ZMod D))
      = star (χ (x : ZMod D)) * (χ (x : ZMod D) * χ ((x⁻¹ : (ZMod D)ˣ) : ZMod D)) := by
          rw [hmul, mul_one]
    _ = (star (χ (x : ZMod D)) * χ (x : ZMod D)) * χ ((x⁻¹ : (ZMod D)ˣ) : ZMod D) := by
          ring
    _ = χ ((x⁻¹ : (ZMod D)ˣ) : ZMod D) := by rw [hstar, one_mul]

/-- Character orthogonality over `χ : DirichletCharacter ℂ D` for units `x, y : (ZMod D)ˣ`. -/
theorem sum_dirichletChar_star_mul {D : ℕ} [NeZero D] (x y : (ZMod D)ˣ) :
    (∑ χ : DirichletCharacter ℂ D, star (χ (x : ZMod D)) * χ (y : ZMod D)) =
      if x = y then (D.totient : ℂ) else 0 := by
  have hinv : ∀ χ : DirichletCharacter ℂ D,
      star (χ (x : ZMod D)) * χ (y : ZMod D) = χ ((x : ZMod D)⁻¹) * χ (y : ZMod D) := by
    intro χ
    rw [dirichletChar_star_eq_inv]
    have hEq : ((x⁻¹ : (ZMod D)ˣ) : ZMod D) = (x : ZMod D)⁻¹ := by
      have h2 : (x : ZMod D) * (x : ZMod D)⁻¹ = 1 := ZMod.mul_inv_of_unit _ x.isUnit
      have h4 : ((x⁻¹ : (ZMod D)ˣ) : ZMod D) * (x : ZMod D) = 1 := Units.inv_mul x
      calc ((x⁻¹ : (ZMod D)ˣ) : ZMod D)
          = (((x⁻¹ : (ZMod D)ˣ) : ZMod D) * (x : ZMod D)) * (x : ZMod D)⁻¹ := by
              rw [mul_assoc, h2, mul_one]
        _ = (x : ZMod D)⁻¹ := by rw [h4, one_mul]
    rw [hEq]
  simp_rw [hinv]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ x.isUnit (y : ZMod D)]
  by_cases hxy : x = y
  · simp [hxy]
  · have hne : (x : ZMod D) ≠ (y : ZMod D) := fun h => hxy (Units.ext h)
    simp [hxy, hne]

/-- Dual character orthogonality over units `x : (ZMod D)ˣ` for `χ₁, χ₂ : DirichletCharacter ℂ D`. -/
theorem sum_units_star_mul_dirichletChar {D : ℕ} [NeZero D]
    (χ₁ χ₂ : DirichletCharacter ℂ D) :
    (∑ x : (ZMod D)ˣ, star (χ₁ (x : ZMod D)) * χ₂ (x : ZMod D)) =
      if χ₁ = χ₂ then (D.totient : ℂ) else 0 := by
  by_cases hEq : χ₁ = χ₂
  · subst hEq
    have hterm : ∀ x : (ZMod D)ˣ, star (χ₁ (x : ZMod D)) * χ₁ (x : ZMod D) = 1 := by
      intro x
      rw [dirichletChar_star_eq_inv, ← map_mul, Units.inv_mul, map_one]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ZMod.card_units_eq_totient]
    simp
  · rw [ite_eq_right hEq]
    have hne : ∃ g : (ZMod D)ˣ, star (χ₁ (g : ZMod D)) * χ₂ (g : ZMod D) ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hEq
      apply MulChar.ext
      intro g
      have hg := hall g
      have hmul : χ₁ (g : ZMod D) * (star (χ₁ (g : ZMod D)) * χ₂ (g : ZMod D)) =
          χ₁ (g : ZMod D) := by rw [hg, mul_one]
      have h1 : χ₁ (g : ZMod D) * star (χ₁ (g : ZMod D)) = 1 := by
        rw [dirichletChar_star_eq_inv, ← map_mul, Units.mul_inv, map_one]
      calc χ₁ (g : ZMod D)
          = (χ₁ (g : ZMod D) * star (χ₁ (g : ZMod D))) * χ₂ (g : ZMod D) := by
              rw [mul_assoc, hmul]
        _ = χ₂ (g : ZMod D) := by rw [h1, one_mul]
    obtain ⟨g, hg⟩ := hne
    set c : ℂ := star (χ₁ (g : ZMod D)) * χ₂ (g : ZMod D)
    set S : ℂ := ∑ x : (ZMod D)ˣ, star (χ₁ (x : ZMod D)) * χ₂ (x : ZMod D)
    have hshift : c * S = S := by
      dsimp only [c, S]
      rw [Finset.mul_sum]
      have hterm : ∀ x : (ZMod D)ˣ,
          (star (χ₁ (g : ZMod D)) * χ₂ (g : ZMod D)) * (star (χ₁ (x : ZMod D)) * χ₂ (x : ZMod D)) =
            star (χ₁ (((g * x : (ZMod D)ˣ) : ZMod D))) * χ₂ (((g * x : (ZMod D)ˣ) : ZMod D)) := by
        intro x
        rw [Units.val_mul, map_mul, map_mul, star_mul']
        ring
      simp_rw [hterm]
      exact Fintype.sum_bijective (fun x : (ZMod D)ˣ => g * x)
        (Group.mulLeft_bijective g) _ _ (fun _ => rfl)
    have hzero : (c - 1) * S = 0 := by linear_combination hshift
    rcases mul_eq_zero.mp hzero with hc | hS
    · exact absurd (sub_eq_zero.mp hc) hg
    · exact hS

/-- Exact finite-group Plancherel identity on `(ZMod D)ˣ`:
`∑ χ, ‖∑ x ∈ s, star (χ x) * f x‖² = φ(D) · ∑ x ∈ s, ‖f x‖²`. -/
theorem dirichletChar_plancherel {D : ℕ} [NeZero D]
    (s : Finset (ZMod D)ˣ) (f : (ZMod D)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ D, ‖∑ x ∈ s, star (χ (x : ZMod D)) * f x‖ ^ 2) =
      (D.totient : ℝ) * ∑ x ∈ s, ‖f x‖ ^ 2 := by
  have hC : ((∑ χ : DirichletCharacter ℂ D, ‖∑ x ∈ s, star (χ (x : ZMod D)) * f x‖ ^ 2 : ℝ) : ℂ) =
      (((D.totient : ℝ) * ∑ x ∈ s, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    have hsq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z => by
      rw [RCLike.star_def, Complex.mul_conj']
    push_cast
    simp_rw [hsq, star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ x ∈ s,
        (∑ χ : DirichletCharacter ℂ D,
          ∑ y ∈ s, star (χ (x : ZMod D)) * f x * star (star (χ (y : ZMod D)) * f y)) =
          (D.totient : ℂ) * (f x * star (f x)) := by
      intro x hx
      rw [Finset.sum_comm]
      have hterm : ∀ y ∈ s,
          (∑ χ : DirichletCharacter ℂ D,
            star (χ (x : ZMod D)) * f x * star (star (χ (y : ZMod D)) * f y)) =
            if x = y then (D.totient : ℂ) * (f x * star (f x)) else 0 := by
        intro y _
        have hfac : ∀ χ : DirichletCharacter ℂ D,
            star (χ (x : ZMod D)) * f x * star (star (χ (y : ZMod D)) * f y) =
              (f x * star (f y)) * (star (χ (x : ZMod D)) * χ (y : ZMod D)) := by
          intro χ
          rw [star_mul', star_star]
          ring
        simp_rw [hfac, ← Finset.mul_sum, sum_dirichletChar_star_mul]
        by_cases hxy : x = y
        · subst hxy
          rw [ite_eq_left rfl, ite_eq_left rfl]
          ring
        · rw [ite_eq_right hxy, ite_eq_right hxy, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq s x, ite_eq_left hx]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  exact_mod_cast hC

/-- Dual finite-group Plancherel identity on `(ZMod D)ˣ`:
`∑ x : (ZMod D)ˣ, ‖∑ χ, star (χ x) * E χ‖² = φ(D) · ∑ χ, ‖E χ‖²`. -/
theorem dirichletChar_dual_plancherel {D : ℕ} [NeZero D]
    (E : DirichletCharacter ℂ D → ℂ) :
    (∑ x : (ZMod D)ˣ, ‖∑ χ : DirichletCharacter ℂ D, star (χ (x : ZMod D)) * E χ‖ ^ 2) =
      (D.totient : ℝ) * ∑ χ : DirichletCharacter ℂ D, ‖E χ‖ ^ 2 := by
  have hC : ((∑ x : (ZMod D)ˣ,
        ‖∑ χ : DirichletCharacter ℂ D, star (χ (x : ZMod D)) * E χ‖ ^ 2 : ℝ) : ℂ) =
      (((D.totient : ℝ) * ∑ χ : DirichletCharacter ℂ D, ‖E χ‖ ^ 2 : ℝ) : ℂ) := by
    have hsq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z => by
      rw [RCLike.star_def, Complex.mul_conj']
    push_cast
    simp_rw [hsq, star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ χ₁ : DirichletCharacter ℂ D,
        (∑ x : (ZMod D)ˣ,
          ∑ χ₂ : DirichletCharacter ℂ D,
            star (χ₁ (x : ZMod D)) * E χ₁ * star (star (χ₂ (x : ZMod D)) * E χ₂)) =
          (D.totient : ℂ) * (E χ₁ * star (E χ₁)) := by
      intro χ₁
      rw [Finset.sum_comm]
      have hterm : ∀ χ₂ : DirichletCharacter ℂ D,
          (∑ x : (ZMod D)ˣ,
            star (χ₁ (x : ZMod D)) * E χ₁ * star (star (χ₂ (x : ZMod D)) * E χ₂)) =
            if χ₁ = χ₂ then (D.totient : ℂ) * (E χ₁ * star (E χ₁)) else 0 := by
        intro χ₂
        have hfac : ∀ x : (ZMod D)ˣ,
            star (χ₁ (x : ZMod D)) * E χ₁ * star (star (χ₂ (x : ZMod D)) * E χ₂) =
              (E χ₁ * star (E χ₂)) * (star (χ₁ (x : ZMod D)) * χ₂ (x : ZMod D)) := by
          intro x
          rw [star_mul', star_star]
          ring
        simp_rw [hfac, ← Finset.mul_sum, sum_units_star_mul_dirichletChar]
        by_cases h12 : χ₁ = χ₂
        · subst h12
          rw [ite_eq_left rfl, ite_eq_left rfl]
          ring
        · rw [ite_eq_right h12, ite_eq_right h12, mul_zero]
      rw [Finset.sum_congr rfl (fun χ₂ _ => hterm χ₂), Finset.sum_ite_eq Finset.univ χ₁,
        ite_eq_left (mem_univ χ₁)]
    rw [Finset.sum_congr rfl (fun χ₁ _ => hinner χ₁), ← Finset.mul_sum]
  exact_mod_cast hC

/-! ## Section 3: Fiber Gauss Sums — Exact Plancherel, L¹ Bound & Principal Vanishing -/

/-- Additive phase modulo `D`: `e(u · m.val / D)` on `ZMod D`. -/
noncomputable def modPhase (D : ℕ) (u : ℤ) (m : ZMod D) : ℂ :=
  (fourier (1 : ℤ) ((((u : ℝ) * (m.val : ℝ) / (D : ℝ) : ℝ) : AddCircle (1 : ℝ))) : ℂ)

theorem modPhase_norm (D : ℕ) (u : ℤ) (m : ZMod D) : ‖modPhase D u m‖ = 1 :=
  Circle.norm_coe _

theorem modPhase_natCast {D : ℕ} [NeZero D] (u : ℤ) (k : ℕ) :
    modPhase D u (k : ZMod D) =
      (fourier (1 : ℤ) ((((u : ℝ) * (k : ℝ) / (D : ℝ) : ℝ) : AddCircle (1 : ℝ))) : ℂ) := by
  have hD : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  set qk : ℕ := k / D
  unfold modPhase
  congr 1
  apply eq_of_sub_eq_zero
  rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨-(u * (qk : ℤ)), ?_⟩
  have hdiv : (k : ℝ) = (D : ℝ) * (qk : ℝ) + (((k : ZMod D).val : ℕ) : ℝ) := by
    rw [ZMod.val_natCast]
    exact_mod_cast (Nat.div_add_mod k D).symm
  rw [hdiv]
  simp only [zsmul_eq_mul, mul_one]
  push_cast
  field_simp [hD]
  ring

theorem modPhase_add {D : ℕ} [NeZero D] (u : ℤ) (m₁ m₂ : ZMod D) :
    modPhase D u (m₁ + m₂) = modPhase D u m₁ * modPhase D u m₂ := by
  have h1 : m₁ + m₂ = (((m₁.val + m₂.val : ℕ) : ZMod D)) := by simp
  rw [h1, modPhase_natCast]
  unfold modPhase
  have hsplit : ((((u : ℝ) * ((m₁.val + m₂.val : ℕ) : ℝ) / (D : ℝ) : ℝ) : AddCircle (1 : ℝ))) =
      ((((u : ℝ) * (m₁.val : ℝ) / (D : ℝ) : ℝ) : AddCircle (1 : ℝ))) +
        ((((u : ℝ) * (m₂.val : ℝ) / (D : ℝ) : ℝ) : AddCircle (1 : ℝ))) := by
    rw [← AddCircle.coe_add]
    congr 1
    push_cast
    ring
  rw [hsplit]
  simp only [fourier_apply, smul_add, toCircle_add, Circle.coe_mul]

/-- Fiber Gauss sum `G_{q,a}(χ; u, r₁) = ∑_{x ∈ unitFiber q r₁ a} star(χ x) · e(u x / (r₁ q))`. -/
noncomputable def fiberGaussSum (q r₁ : ℕ) [NeZero q] [NeZero r₁] (u : ℤ) (a : (ZMod q)ˣ)
    (χ : DirichletCharacter ℂ (r₁ * q)) : ℂ :=
  ∑ x ∈ unitFiber q r₁ a, star (χ (x : ZMod (r₁ * q))) * modPhase (r₁ * q) u (x : ZMod (r₁ * q))

/-- Exact Plancherel identity for fiber Gauss sums (works for ALL `q, r₁ ≥ 1`,
with NO coprimality assumption between `r₁` and `q`):
`φ(q) · ∑_{χ mod r₁q} ‖G_{q,a}(χ; u, r₁)‖² = φ(r₁q)²`. -/
theorem fiberGaussSum_sq_sum_eq (q r₁ : ℕ) [NeZero q] [NeZero r₁]
    (u : ℤ) (a : (ZMod q)ˣ) :
    (q.totient : ℝ) * (∑ χ : DirichletCharacter ℂ (r₁ * q), ‖fiberGaussSum q r₁ u a χ‖ ^ 2) =
      ((r₁ * q).totient : ℝ) ^ 2 := by
  have : NeZero (r₁ * q) := ⟨mul_ne_zero (NeZero.ne r₁) (NeZero.ne q)⟩
  have hpl := dirichletChar_plancherel (unitFiber q r₁ a)
    (fun x => modPhase (r₁ * q) u (x : ZMod (r₁ * q)))
  have hnorm : (∑ x ∈ unitFiber q r₁ a, ‖modPhase (r₁ * q) u (x : ZMod (r₁ * q))‖ ^ 2) =
      ((unitFiber q r₁ a).card : ℝ) := by
    simp [modPhase_norm]
  rw [hnorm] at hpl
  rw [show (∑ χ : DirichletCharacter ℂ (r₁ * q), ‖fiberGaussSum q r₁ u a χ‖ ^ 2) =
      ((r₁ * q).totient : ℝ) * ((unitFiber q r₁ a).card : ℝ) from hpl]
  have hcard : (q.totient : ℝ) * ((unitFiber q r₁ a).card : ℝ) = ((r₁ * q).totient : ℝ) := by
    exact_mod_cast totient_mul_unitFiber_card q r₁ a
  nlinarith

/-- Sharp L¹ fiber Gauss-sum bound:
`∑_{χ mod r₁q} ‖G_{q,a}(χ; u, r₁)‖ ≤ φ(r₁q) · √r₁` for ALL `q, r₁ ≥ 1`
(no coprimality assumption between `r₁` and `q`). -/
theorem fiberGaussSum_norm_sum_le (q r₁ : ℕ) [NeZero q] [NeZero r₁]
    (u : ℤ) (a : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ (r₁ * q), ‖fiberGaussSum q r₁ u a χ‖) ≤
      ((r₁ * q).totient : ℝ) * Real.sqrt (r₁ : ℝ) := by
  have : NeZero (r₁ * q) := ⟨mul_ne_zero (NeZero.ne r₁) (NeZero.ne q)⟩
  have hcardχ : (Finset.univ : Finset (DirichletCharacter ℂ (r₁ * q))).card = (r₁ * q).totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ (r₁ * q)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (DirichletCharacter ℂ (r₁ * q)))
    (fun _ => (1 : ℝ)) (fun χ => ‖fiberGaussSum q r₁ u a χ‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcardχ] at hcs
  have hpl := dirichletChar_plancherel (unitFiber q r₁ a)
    (fun x => modPhase (r₁ * q) u (x : ZMod (r₁ * q)))
  have hnorm : (∑ x ∈ unitFiber q r₁ a, ‖modPhase (r₁ * q) u (x : ZMod (r₁ * q))‖ ^ 2) =
      ((unitFiber q r₁ a).card : ℝ) := by
    simp [modPhase_norm]
  rw [hnorm] at hpl
  have hf : ((unitFiber q r₁ a).card : ℝ) ≤ (r₁ : ℝ) := by
    exact_mod_cast unitFiber_card_le q r₁ a
  have hsq : (∑ χ : DirichletCharacter ℂ (r₁ * q), ‖fiberGaussSum q r₁ u a χ‖) ^ 2 ≤
      (((r₁ * q).totient : ℝ) * Real.sqrt (r₁ : ℝ)) ^ 2 := by
    have hDnn : (0 : ℝ) ≤ ((r₁ * q).totient : ℝ) := Nat.cast_nonneg _
    have hrnn : (0 : ℝ) ≤ (r₁ : ℝ) := Nat.cast_nonneg _
    calc (∑ χ : DirichletCharacter ℂ (r₁ * q), ‖fiberGaussSum q r₁ u a χ‖) ^ 2
        ≤ ((r₁ * q).totient : ℝ) *
            (∑ χ : DirichletCharacter ℂ (r₁ * q), ‖fiberGaussSum q r₁ u a χ‖ ^ 2) := hcs
      _ = ((r₁ * q).totient : ℝ) *
            (((r₁ * q).totient : ℝ) * ((unitFiber q r₁ a).card : ℝ)) := by
            congr 1
      _ ≤ ((r₁ * q).totient : ℝ) * (((r₁ * q).totient : ℝ) * (r₁ : ℝ)) := by
            gcongr
      _ = (((r₁ * q).totient : ℝ) * Real.sqrt (r₁ : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hrnn]
            ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- Principal-character fiber sum vanishes identically whenever `gcd(r₁, q) > 1` and
`gcd(u, r₁) = 1`: all non-coprime denominators drop out of the main term of `S_{q,a}`. -/
theorem fiberGaussSum_principal_eq_zero_of_not_coprime (q r₁ : ℕ) [NeZero q] [NeZero r₁]
    {u : ℤ} (hcop : Nat.Coprime u.natAbs r₁) (hg : 1 < Nat.gcd r₁ q)
    (a : (ZMod q)ˣ) :
    fiberGaussSum q r₁ u a (1 : DirichletCharacter ℂ (r₁ * q)) = 0 := by
  have : NeZero (r₁ * q) := ⟨mul_ne_zero (NeZero.ne r₁) (NeZero.ne q)⟩
  set g := Nat.gcd r₁ q
  set p := g.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hpg : p ∣ g := Nat.minFac_dvd g
  have hpr : p ∣ r₁ := hpg.trans (Nat.gcd_dvd_left r₁ q)
  have hpq : p ∣ q := hpg.trans (Nat.gcd_dvd_right r₁ q)
  set r₁' := r₁ / p
  have hr₁eq : p * r₁' = r₁ := Nat.mul_div_cancel' hpr
  have hstepUnit : ∀ x : (ZMod (r₁ * q))ˣ,
      IsUnit ((x : ZMod (r₁ * q)) + ((r₁' * q : ℕ) : ZMod (r₁ * q))) := by
    intro x
    have heq : (x : ZMod (r₁ * q)) + ((r₁' * q : ℕ) : ZMod (r₁ * q)) =
        (((x : ZMod (r₁ * q)).val + r₁' * q : ℕ) : ZMod (r₁ * q)) := by simp
    rw [heq, ZMod.isUnit_iff_coprime]
    apply Nat.coprime_of_dvd
    intro ℓ hℓ hℓ1 hℓ2
    have hℓ_mid : ℓ ∣ r₁' * q := by
      have hfac : r₁ * q = p * (r₁' * q) := by rw [← hr₁eq]; ring
      rw [hfac] at hℓ2
      rcases hℓ.dvd_mul.mp hℓ2 with hℓp | hℓrq
      · have hEq : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ hp).mp hℓp
        rw [hEq]
        exact hpq.trans (dvd_mul_left q r₁')
      · exact hℓrq
    have hℓx : ℓ ∣ (x : ZMod (r₁ * q)).val := (Nat.dvd_add_left hℓ_mid).mp hℓ1
    have hcopx : Nat.Coprime (x : ZMod (r₁ * q)).val (r₁ * q) := ZMod.val_coe_unit_coprime x
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨ℓ, hℓ, hℓx, hℓ2⟩ hcopx
  let τ : (ZMod (r₁ * q))ˣ → (ZMod (r₁ * q))ˣ := fun x => (hstepUnit x).unit
  have hτval : ∀ x, (τ x : ZMod (r₁ * q)) = (x : ZMod (r₁ * q)) + ((r₁' * q : ℕ) : ZMod (r₁ * q)) :=
    fun _ => rfl
  have hτmem : ∀ x ∈ unitFiber q r₁ a, τ x ∈ unitFiber q r₁ a := by
    intro x hx
    simp only [unitFiber, mem_filter, mem_univ, true_and] at hx ⊢
    apply Units.ext
    rw [ZMod.unitsMap_val, hτval, ZMod.cast_add (dvd_mul_left q r₁),
      ZMod.cast_natCast (dvd_mul_left q r₁)]
    have hzero : ((r₁' * q : ℕ) : ZMod q) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact dvd_mul_left q r₁'
    rw [hzero, add_zero]
    have hx' := congrArg (fun z : (ZMod q)ˣ => (z : ZMod q)) hx
    simpa only [ZMod.unitsMap_val] using hx'
  have hτinj : Set.InjOn τ (unitFiber q r₁ a : Set (ZMod (r₁ * q))ˣ) := by
    intro x _ y _ hxy
    have hv := congrArg (fun z : (ZMod (r₁ * q))ˣ => (z : ZMod (r₁ * q))) hxy
    rw [hτval, hτval] at hv
    exact Units.ext (add_right_cancel hv)
  have hτsurj : Set.SurjOn τ (unitFiber q r₁ a : Set (ZMod (r₁ * q))ˣ)
      (unitFiber q r₁ a : Set (ZMod (r₁ * q))ˣ) :=
    Finset.surjOn_of_injOn_of_card_le τ (fun x hx => hτmem x hx) hτinj le_rfl
  set ζ : ℂ := modPhase (r₁ * q) u ((r₁' * q : ℕ) : ZMod (r₁ * q))
  set G : ℂ := fiberGaussSum q r₁ u a (1 : DirichletCharacter ℂ (r₁ * q))
  have hGform : G = ∑ x ∈ unitFiber q r₁ a, modPhase (r₁ * q) u (x : ZMod (r₁ * q)) := by
    unfold G fiberGaussSum
    apply Finset.sum_congr rfl
    intro x _
    rw [MulChar.one_apply x.isUnit, star_one, one_mul]
  have hshift : ζ * G = G := by
    rw [hGform, Finset.mul_sum]
    have hterm : ∀ x ∈ unitFiber q r₁ a,
        ζ * modPhase (r₁ * q) u (x : ZMod (r₁ * q)) =
          modPhase (r₁ * q) u (τ x : ZMod (r₁ * q)) := by
      intro x _
      rw [hτval, modPhase_add, mul_comm]
    rw [Finset.sum_congr rfl hterm]
    exact Finset.sum_nbij τ (fun x hx => hτmem x hx) hτinj hτsurj (fun _ _ => rfl)
  have hζne : ζ ≠ 1 := by
    intro hζ1
    have hstep : ζ = (fourier (1 : ℤ) ((((u : ℝ) / (p : ℝ) : ℝ) : AddCircle (1 : ℝ))) : ℂ) := by
      dsimp only [ζ]
      rw [modPhase_natCast]
      have harg : (u : ℝ) * ((r₁' * q : ℕ) : ℝ) / ((r₁ * q : ℕ) : ℝ) = (u : ℝ) / (p : ℝ) := by
        have hfac : ((r₁ * q : ℕ) : ℝ) = (p : ℝ) * ((r₁' * q : ℕ) : ℝ) := by
          exact_mod_cast (show r₁ * q = p * (r₁' * q) by rw [← hr₁eq]; ring)
        have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hr'0 : ((r₁' * q : ℕ) : ℝ) ≠ 0 := by
          have hne : r₁' * q ≠ 0 := by
            intro h0
            have : r₁ * q = 0 := by rw [← hr₁eq, mul_assoc, h0, mul_zero]
            exact NeZero.ne (r₁ * q) this
          exact Nat.cast_ne_zero.mpr hne
        rw [hfac]
        field_simp [hp0, hr'0]
      rw [harg]
    rw [hstep] at hζ1
    have hgap := fourier_one_sub_norm_ge ((((u : ℝ) / (p : ℝ) : ℝ) : AddCircle (1 : ℝ)))
    rw [hζ1, sub_self, norm_zero] at hgap
    have hn0 : ‖((((u : ℝ) / (p : ℝ) : ℝ) : AddCircle (1 : ℝ)))‖ = 0 :=
      le_antisymm (by linarith) (norm_nonneg _)
    have hc0 : ((((u : ℝ) / (p : ℝ) : ℝ) : AddCircle (1 : ℝ))) = 0 := norm_eq_zero.mp hn0
    rw [AddCircle.coe_eq_zero_iff] at hc0
    obtain ⟨k, hk⟩ := hc0
    simp only [zsmul_eq_mul, mul_one] at hk
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have huR : (u : ℝ) = (k : ℝ) * (p : ℝ) := (div_eq_iff hp0).mp hk.symm
    have huZ : u = k * (p : ℤ) := by exact_mod_cast huR
    have hpu : p ∣ u.natAbs := Int.natCast_dvd.mp ⟨k, by linarith⟩
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpu, hpr⟩ hcop
  have hzero : (ζ - 1) * G = 0 := by linear_combination hshift
  rcases mul_eq_zero.mp hzero with h1 | h2
  · exact absurd (sub_eq_zero.mp h1) hζne
  · exact h2

/-! ## Section 4: L²-in-Residue Orthogonality Saving a Full Factor of `φ(q)` -/

/-- Exact L²-averaging bound over all reduced residues `a : (ZMod q)ˣ`:
for ANY character-error profile `E : DirichletCharacter ℂ (r₁ * q) → ℂ`,
`φ(q) · ∑_{a ∈ (ZMod q)ˣ} ‖(1 / φ(r₁q)) · ∑_{χ mod r₁q} G_{q,a}(χ; u, r₁) E(χ)‖² ≤ ∑_{χ} ‖E(χ)‖²`.
When `‖E(χ)‖ ≤ B` for all `χ`, this saves a full factor of `φ(q)` over the single-residue bound. -/
theorem apCharacterExpansion_sq_sum_over_residues (q r₁ : ℕ) [NeZero q] [NeZero r₁]
    (u : ℤ) (E : DirichletCharacter ℂ (r₁ * q) → ℂ) :
    (q.totient : ℝ) *
      (∑ a : (ZMod q)ˣ,
        ‖((r₁ * q).totient : ℂ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ (r₁ * q), fiberGaussSum q r₁ u a χ * E χ‖ ^ 2) ≤
      ∑ χ : DirichletCharacter ℂ (r₁ * q), ‖E χ‖ ^ 2 := by
  have : NeZero (r₁ * q) := ⟨mul_ne_zero (NeZero.ne r₁) (NeZero.ne q)⟩
  have hDpos : (0 : ℝ) < ((r₁ * q).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (r₁ * q)))
  have hqpos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  let Ehat (x : (ZMod (r₁ * q))ˣ) : ℂ :=
    ((r₁ * q).totient : ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ (r₁ * q), star (χ (x : ZMod (r₁ * q))) * E χ
  have hrew : ∀ a : (ZMod q)ˣ,
      (((r₁ * q).totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ (r₁ * q), fiberGaussSum q r₁ u a χ * E χ) =
        ∑ x ∈ unitFiber q r₁ a, modPhase (r₁ * q) u (x : ZMod (r₁ * q)) * Ehat x := by
    intro a
    unfold fiberGaussSum
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [Ehat]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    ring
  have hcs : ∀ a : (ZMod q)ˣ,
      ‖∑ x ∈ unitFiber q r₁ a, modPhase (r₁ * q) u (x : ZMod (r₁ * q)) * Ehat x‖ ^ 2 ≤
        ((unitFiber q r₁ a).card : ℝ) * ∑ x ∈ unitFiber q r₁ a, ‖Ehat x‖ ^ 2 := by
    intro a
    have htri : ‖∑ x ∈ unitFiber q r₁ a, modPhase (r₁ * q) u (x : ZMod (r₁ * q)) * Ehat x‖ ≤
        ∑ x ∈ unitFiber q r₁ a, ‖Ehat x‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      apply Finset.sum_congr rfl
      intro x _
      rw [norm_mul, modPhase_norm, one_mul]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (unitFiber q r₁ a)
      (fun _ => (1 : ℝ)) (fun x => ‖Ehat x‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hsq
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
  have hdual : (∑ x : (ZMod (r₁ * q))ˣ, ‖Ehat x‖ ^ 2) =
      ((r₁ * q).totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ (r₁ * q), ‖E χ‖ ^ 2 := by
    have hraw := dirichletChar_dual_plancherel E
    have hscale : ∀ x : (ZMod (r₁ * q))ˣ, ‖Ehat x‖ ^ 2 =
        (((r₁ * q).totient : ℝ) ^ 2)⁻¹ *
          ‖∑ χ : DirichletCharacter ℂ (r₁ * q), star (χ (x : ZMod (r₁ * q))) * E χ‖ ^ 2 := by
      intro x
      dsimp only [Ehat]
      rw [norm_mul, mul_pow, norm_inv, Complex.norm_natCast, inv_pow]
    simp_rw [hscale, ← Finset.mul_sum, hraw]
    field_simp [hDpos.ne']
  have hpart :
      ∑ a : (ZMod q)ˣ, ∑ x ∈ unitFiber q r₁ a, ‖Ehat x‖ ^ 2 =
        ∑ x : (ZMod (r₁ * q))ˣ, ‖Ehat x‖ ^ 2 := by
    simpa [unitFiber] using
      (Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (ZMod (r₁ * q))ˣ))
        (t := (Finset.univ : Finset (ZMod q)ˣ))
        (g := ZMod.unitsMap (dvd_mul_left q r₁))
        (f := fun x => ‖Ehat x‖ ^ 2)
        (fun _ _ => mem_univ _))
  calc (q.totient : ℝ) *
        (∑ a : (ZMod q)ˣ,
          ‖(((r₁ * q).totient : ℂ)⁻¹ *
            ∑ χ : DirichletCharacter ℂ (r₁ * q), fiberGaussSum q r₁ u a χ * E χ)‖ ^ 2)
      = ∑ a : (ZMod q)ˣ,
          (q.totient : ℝ) *
            ‖∑ x ∈ unitFiber q r₁ a, modPhase (r₁ * q) u (x : ZMod (r₁ * q)) * Ehat x‖ ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [hrew a]
    _ ≤ ∑ a : (ZMod q)ˣ,
          (q.totient : ℝ) * (((unitFiber q r₁ a).card : ℝ) *
            ∑ x ∈ unitFiber q r₁ a, ‖Ehat x‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro a _
        exact mul_le_mul_of_nonneg_left (hcs a) hqpos.le
    _ = ∑ a : (ZMod q)ˣ,
          ((r₁ * q).totient : ℝ) * ∑ x ∈ unitFiber q r₁ a, ‖Ehat x‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro a _
        have hf : (q.totient : ℝ) * ((unitFiber q r₁ a).card : ℝ) = ((r₁ * q).totient : ℝ) := by
          exact_mod_cast totient_mul_unitFiber_card q r₁ a
        rw [← mul_assoc, hf]
    _ = ((r₁ * q).totient : ℝ) * ∑ a : (ZMod q)ˣ, ∑ x ∈ unitFiber q r₁ a, ‖Ehat x‖ ^ 2 := by
        rw [← Finset.mul_sum]
    _ = ((r₁ * q).totient : ℝ) *
          (((r₁ * q).totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ (r₁ * q), ‖E χ‖ ^ 2) := by
        rw [hpart, hdual]
    _ = ∑ χ : DirichletCharacter ℂ (r₁ * q), ‖E χ‖ ^ 2 := by
        rw [← mul_assoc, mul_inv_cancel₀ hDpos.ne', one_mul]

/-! ## Section 5: q-Scaled Dirichlet Balance (`N^{3/4} / q^{1/4}` and All-Moduli `N^{1/3}` Range) -/

/-- Exact `q`-scaled Dirichlet approximation balance for exponentially smoothed GRH sums:
for every `1 ≤ q ≤ N` and `α : ℝ`, choosing cutoff `Q₁ = ⌊√(N/q)⌋` yields `1 ≤ r₁ ≤ Q₁`
and `u : ℤ` with `Nat.Coprime u.natAbs r₁` such that `β = α - u / (r₁ * q)` satisfies
`√(r₁ · N · (1 + N · |β|)) ≤ 2 · N^{3/4} / q^{1/4}`. -/
theorem qScaled_grh_pointwise_balance {q N : ℕ} (hq : 1 ≤ q) (hqN : q ≤ N) (α : ℝ) :
    ∃ (r₁ : ℕ) (u : ℤ),
      1 ≤ r₁ ∧ r₁ ≤ Nat.sqrt (N / q) ∧ Nat.Coprime u.natAbs r₁ ∧
      let β : ℝ := α - (u : ℝ) / ((r₁ * q : ℕ) : ℝ)
      |β| ≤ 1 / ((r₁ : ℝ) * (q : ℝ) * (Nat.sqrt (N / q) : ℝ)) ∧
      Real.sqrt ((r₁ : ℝ) * (N : ℝ) * (1 + (N : ℝ) * |β|)) ≤
        2 * (N : ℝ) ^ (3 / 4 : ℝ) / (q : ℝ) ^ (1 / 4 : ℝ) := by
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (hq.trans hqN)
  have hdiv1 : 1 ≤ N / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hqN)
  set Q₁ := Nat.sqrt (N / q)
  have hQ₁ : 0 < Q₁ := Nat.sqrt_pos.mpr hdiv1
  have hQ₁R : (0 : ℝ) < (Q₁ : ℝ) := by exact_mod_cast hQ₁
  obtain ⟨r, hrApprox, hrDen⟩ := Real.exists_rat_abs_sub_le_and_den_le ((q : ℝ) * α) hQ₁
  have hrDenPos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hrr : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by exact_mod_cast (Rat.cast_def (K := ℝ) r)
  rw [hrr] at hrApprox
  have hrApprox' : |(q : ℝ) * α - (r.num : ℝ) / (r.den : ℝ)| ≤ 1 / ((r.den : ℝ) * (Q₁ : ℝ)) := by
    refine hrApprox.trans ?_
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith
  set β : ℝ := α - (r.num : ℝ) / ((r.den * q : ℕ) : ℝ)
  have hβ : |β| ≤ 1 / ((r.den : ℝ) * (q : ℝ) * (Q₁ : ℝ)) := by
    have hdivEq : β = ((q : ℝ) * α - (r.num : ℝ) / (r.den : ℝ)) / (q : ℝ) := by
      dsimp only [β]
      push_cast
      field_simp [hqPos.ne', hrDenPos.ne']
    rw [hdivEq, abs_div, abs_of_pos hqPos]
    calc |(q : ℝ) * α - (r.num : ℝ) / (r.den : ℝ)| / (q : ℝ)
        ≤ (1 / ((r.den : ℝ) * (Q₁ : ℝ))) / (q : ℝ) :=
          div_le_div_of_nonneg_right hrApprox' hqPos.le
      _ = 1 / ((r.den : ℝ) * (q : ℝ) * (Q₁ : ℝ)) := by
          field_simp [hqPos.ne', hrDenPos.ne', hQ₁R.ne']
  refine ⟨r.den, r.num, r.den_pos, hrDen, r.reduced, hβ, ?_⟩
  have hQ₁_le : (Q₁ : ℝ) ≤ Real.sqrt ((N : ℝ) / (q : ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    have h1 : Q₁ ^ 2 ≤ N / q := Nat.sqrt_le' (N / q)
    have h2 : (Q₁ : ℝ) ^ 2 ≤ ((N / q : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : ((N / q : ℕ) : ℝ) * (q : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self N q
    exact h2.trans ((le_div_iff₀ hqPos).mpr h3)
  have hQ₁_ge : Real.sqrt ((N : ℝ) / (q : ℝ)) ≤ 2 * (Q₁ : ℝ) := by
    have h1 : N / q < (Q₁ + 1) ^ 2 := Nat.lt_succ_sqrt' (N / q)
    have h2 : N ≤ (Q₁ + 1) ^ 2 * q := by
      have hrem : N < q * (N / q + 1) := by
        have := Nat.div_add_mod N q
        have hmod := Nat.mod_lt N (by omega : 0 < q)
        nlinarith
      have hle : N / q + 1 ≤ (Q₁ + 1) ^ 2 := h1
      have hmul := hrem.trans_le (Nat.mul_le_mul_left q hle)
      rw [mul_comm] at hmul
      exact hmul.le
    have h3 : (N : ℝ) / (q : ℝ) ≤ ((Q₁ : ℝ) + 1) ^ 2 := by
      rw [div_le_iff₀ hqPos]
      exact_mod_cast h2
    have h4 : Real.sqrt ((N : ℝ) / (q : ℝ)) ≤ (Q₁ : ℝ) + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      exact h3
    have hQ₁1 : (1 : ℝ) ≤ (Q₁ : ℝ) := by exact_mod_cast hQ₁
    linarith
  have hsq_id : (Real.sqrt ((N : ℝ) / (q : ℝ))) * (N : ℝ) =
      (N : ℝ) ^ (3 / 2 : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_div hNPos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, div_mul_eq_mul_div]
    congr 1
    calc (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ)
        = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ ((1 / 2 : ℝ) + 1) := (Real.rpow_add hNPos _ _).symm
      _ = (N : ℝ) ^ (3 / 2 : ℝ) := by norm_num
  have hterm1 : (r.den : ℝ) * (N : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) := by
    have hrQ : (r.den : ℝ) ≤ (Q₁ : ℝ) := by exact_mod_cast hrDen
    calc (r.den : ℝ) * (N : ℝ)
        ≤ (Q₁ : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right hrQ hNPos.le
      _ ≤ Real.sqrt ((N : ℝ) / (q : ℝ)) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hQ₁_le hNPos.le
      _ = (N : ℝ) ^ (3 / 2 : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) := hsq_id
  have hterm2 : (r.den : ℝ) * (N : ℝ) * ((N : ℝ) * |β|) ≤
      2 * ((N : ℝ) ^ (3 / 2 : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ)) := by
    have hsqrtPos : 0 < Real.sqrt ((N : ℝ) / (q : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    calc (r.den : ℝ) * (N : ℝ) * ((N : ℝ) * |β|)
        ≤ (r.den : ℝ) * (N : ℝ) * ((N : ℝ) * (1 / ((r.den : ℝ) * (q : ℝ) * (Q₁ : ℝ)))) := by
          gcongr
      _ = (N : ℝ) ^ 2 / ((q : ℝ) * (Q₁ : ℝ)) := by
          field_simp [hrDenPos.ne', hqPos.ne', hQ₁R.ne']
      _ ≤ (N : ℝ) ^ 2 / ((q : ℝ) * (Real.sqrt ((N : ℝ) / (q : ℝ)) / 2)) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          have : Real.sqrt ((N : ℝ) / (q : ℝ)) / 2 ≤ (Q₁ : ℝ) := by linarith
          exact mul_le_mul_of_nonneg_left this hqPos.le
      _ = 2 * ((N : ℝ) ^ 2 / ((q : ℝ) * Real.sqrt ((N : ℝ) / (q : ℝ)))) := by ring
      _ = 2 * ((N : ℝ) ^ (3 / 2 : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ)) := by
          congr 1
          rw [Real.sqrt_div hNPos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
          have hN12 : (N : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hNPos _).ne'
          have hq12 : (q : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hqPos _).ne'
          have hN32 : (N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ 2 := by
            rw [← Real.rpow_add hNPos, show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num, Real.rpow_two]
          have hqsq : (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) = (q : ℝ) := by
            rw [← Real.rpow_add hqPos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
          field_simp [hN12, hq12, hqPos.ne']
          nlinarith [hN32, hqsq]
  have hinside : (r.den : ℝ) * (N : ℝ) * (1 + (N : ℝ) * |β|) ≤
      (2 * (N : ℝ) ^ (3 / 4 : ℝ) / (q : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
    have hpow : (2 * (N : ℝ) ^ (3 / 4 : ℝ) / (q : ℝ) ^ (1 / 4 : ℝ)) ^ 2 =
        4 * ((N : ℝ) ^ (3 / 2 : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ)) := by
      rw [div_pow, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (3 / 4 : ℝ)) 2,
        ← Real.rpow_natCast ((q : ℝ) ^ (1 / 4 : ℝ)) 2,
        ← Real.rpow_mul hNPos.le, ← Real.rpow_mul hqPos.le]
      norm_num
      ring
    rw [hpow, mul_add, mul_one]
    have hnn : (0 : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) := by positivity
    linarith
  rw [Real.sqrt_le_left (by positivity)]
  exact hinside

/-- Cube-root modulus threshold: whenever `q³ · L⁴ ≤ N`, the `q`-scaled GRH pointwise error
`N^{3/4} / q^{1/4}` beats the main-term scale `N / q` by the full margin `L`. -/
theorem qScaled_grh_cubeRoot_margin {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N)
    {L : ℝ} (hL : 0 < L) (hcond : (q : ℝ) ^ 3 * L ^ 4 ≤ (N : ℝ)) :
    (N : ℝ) ^ (3 / 4 : ℝ) / (q : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) / ((q : ℝ) * L) := by
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h4 : ((N : ℝ) ^ (3 / 4 : ℝ) / (q : ℝ) ^ (1 / 4 : ℝ)) ^ 4 ≤
      ((N : ℝ) / ((q : ℝ) * L)) ^ 4 := by
    rw [div_pow, div_pow, ← Real.rpow_natCast ((N : ℝ) ^ (3 / 4 : ℝ)) 4,
      ← Real.rpow_natCast ((q : ℝ) ^ (1 / 4 : ℝ)) 4,
      ← Real.rpow_mul hNPos.le, ← Real.rpow_mul hqPos.le]
    norm_num
    rw [div_le_div_iff₀ hqPos (by positivity)]
    have hmul : (N : ℝ) ^ 3 * ((q : ℝ) ^ 3 * L ^ 4) ≤ (N : ℝ) ^ 3 * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hcond (by positivity)
    nlinarith [mul_pow (q : ℝ) L 4]
  have hnn2 : 0 ≤ (N : ℝ) / ((q : ℝ) * L) := by positivity
  by_contra hlt
  push Not at hlt
  have h4' : ((N : ℝ) / ((q : ℝ) * L)) ^ 4 <
      ((N : ℝ) ^ (3 / 4 : ℝ) / (q : ℝ) ^ (1 / 4 : ℝ)) ^ 4 :=
    pow_lt_pow_left₀ hlt hnn2 (by decide : 4 ≠ 0)
  linarith

/-! ## Section 6: Single-Modulus Type-II Bilinear Barrier (`M < q`) -/

/-- Single-modulus Type-II obstruction: whenever `M < q` and `gcd(a, q) = 1`, for ANY
frequency `α : ℝ` there exist unimodular weights `‖α_coeff m‖ = 1` and `‖β_coeff n‖ = 1`
for which the congruence-restricted bilinear exponential sum equals the EXACT trivial
pair count (zero cancellation). Thus no single-modulus bilinear estimate can cross `M < q`,
formally explaining why single-modulus Vaughan stops at `q ≤ N^{1/3}`. -/
theorem typeII_single_modulus_barrier {q a M L : ℕ} (hq : 1 ≤ q) (hMq : M < q)
    (ha : Nat.Coprime a q) (α : ℝ) :
    ∃ (α_coeff β_coeff : ℕ → ℂ),
      (∀ m, ‖α_coeff m‖ = 1) ∧
      (∀ n, ‖β_coeff n‖ = 1) ∧
      (∑ p ∈ ((Icc 1 M) ×ˢ (Icc 1 L)).filter (fun p => Nat.mod (p.1 * p.2) q = Nat.mod a q),
        α_coeff p.1 * β_coeff p.2 *
          (fourier (((p.1 * p.2 : ℕ) : ℤ)) (α : AddCircle (1 : ℝ)) : ℂ)) =
        ((((Icc 1 M) ×ˢ (Icc 1 L)).filter
          (fun p => Nat.mod (p.1 * p.2) q = Nat.mod a q)).card : ℂ) := by
  have : NeZero q := ⟨by omega⟩
  have huniq : ∀ m₁ m₂ n : ℕ, m₁ ∈ Icc 1 M → m₂ ∈ Icc 1 M →
      Nat.mod (m₁ * n) q = Nat.mod a q → Nat.mod (m₂ * n) q = Nat.mod a q → m₁ = m₂ := by
    intro m₁ m₂ n hm₁ hm₂ h1 h2
    have hcast1 : ((m₁ : ZMod q) * (n : ZMod q)) = (a : ZMod q) := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
      exact h1
    have hcast2 : ((m₂ : ZMod q) * (n : ZMod q)) = (a : ZMod q) := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
      exact h2
    have haUnit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).2 ha
    have hnUnit : IsUnit (n : ZMod q) := by
      rw [← hcast1] at haUnit
      exact isUnit_of_mul_isUnit_right haUnit
    obtain ⟨u, hu⟩ := hnUnit
    have hEqZ : (m₁ : ZMod q) = (m₂ : ZMod q) := by
      have hmul : (m₁ : ZMod q) * (u : ZMod q) = (m₂ : ZMod q) * (u : ZMod q) := by
        rw [hu, hcast1, hcast2]
      calc (m₁ : ZMod q)
          = ((m₁ : ZMod q) * (u : ZMod q)) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := by
              rw [mul_assoc, Units.mul_inv, mul_one]
        _ = ((m₂ : ZMod q) * (u : ZMod q)) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := by rw [hmul]
        _ = (m₂ : ZMod q) := by rw [mul_assoc, Units.mul_inv, mul_one]
    have hm₁lt : m₁ < q := lt_of_le_of_lt (mem_Icc.mp hm₁).2 hMq
    have hm₂lt : m₂ < q := lt_of_le_of_lt (mem_Icc.mp hm₂).2 hMq
    have hv := congrArg ZMod.val hEqZ
    rwa [ZMod.val_natCast_of_lt hm₁lt, ZMod.val_natCast_of_lt hm₂lt] at hv
  let α_coeff : ℕ → ℂ := fun _ => 1
  let β_coeff : ℕ → ℂ := fun n =>
    if h : ∃ m ∈ Icc 1 M, Nat.mod (m * n) q = Nat.mod a q then
      star (fourier (((Classical.choose h * n : ℕ) : ℤ)) (α : AddCircle (1 : ℝ)) : ℂ)
    else 1
  refine ⟨α_coeff, β_coeff, fun _ => by simp [α_coeff], ?_, ?_⟩
  · intro n
    dsimp only [β_coeff]
    split_ifs with h
    · rw [norm_star, fourier_apply]
      exact Circle.norm_coe _
    · simp
  · have hterm : ∀ p ∈ ((Icc 1 M) ×ˢ (Icc 1 L)).filter
        (fun p => Nat.mod (p.1 * p.2) q = Nat.mod a q),
        α_coeff p.1 * β_coeff p.2 *
          (fourier (((p.1 * p.2 : ℕ) : ℤ)) (α : AddCircle (1 : ℝ)) : ℂ) = 1 := by
      intro p hp
      obtain ⟨hprod, hmod⟩ := mem_filter.mp hp
      have hm : p.1 ∈ Icc 1 M := (mem_product.mp hprod).1
      have hex : ∃ m ∈ Icc 1 M, Nat.mod (m * p.2) q = Nat.mod a q := ⟨p.1, hm, hmod⟩
      have hspec := Classical.choose_spec hex
      have hmEq : Classical.choose hex = p.1 := huniq _ _ p.2 hspec.1 hm hspec.2 hmod
      dsimp only [α_coeff, β_coeff]
      rw [dite_eq_left hex, hmEq, one_mul, RCLike.star_def, Complex.conj_mul',
        fourier_apply, Circle.norm_coe]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

end GoldbachCircleToolkit

end FiberGaussCircleKitSection
