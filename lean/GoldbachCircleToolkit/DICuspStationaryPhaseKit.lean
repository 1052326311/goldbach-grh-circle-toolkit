import GoldbachCircleToolkit.DICuspKloostermanKit
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Stationary phase for local cusp Kloosterman sums

At a divisor of the first determinant modulus, admissibility reduces the
local cusp sum to a restricted Kloosterman sum. Separately, over a square
modulus, a restriction pulled back from the square-root modulus allows an
exact sum over the stationary classes.
-/

namespace GoldbachCircleToolkit.DICuspKloosterman

/-- Square-zero translation gives an exact linearization of the Kloosterman phase. -/
theorem kloostermanPhase_add_squareZero {d : ℕ} (u : (ZMod d)ˣ)
    (t m n : ZMod d) (ht : t ^ 2 = 0) :
    m * ((u : ZMod d) + t)⁻¹ + n * ((u : ZMod d) + t) =
      (m * (↑u⁻¹ : ZMod d) + n * (u : ZMod d)) +
        (n - m * (↑u⁻¹ : ZMod d) ^ 2) * t := by
  have hmul : ((u : ZMod d) + t) *
      ((↑u⁻¹ : ZMod d) - (↑u⁻¹ : ZMod d) ^ 2 * t) = 1 := by
    have hv : (u : ZMod d) * (↑u⁻¹ : ZMod d) = 1 := u.mul_inv
    calc
      _ = (u : ZMod d) * (↑u⁻¹ : ZMod d) +
          t * (↑u⁻¹ : ZMod d) * (1 - (u : ZMod d) * (↑u⁻¹ : ZMod d)) -
          (↑u⁻¹ : ZMod d) ^ 2 * t ^ 2 := by ring
      _ = 1 := by rw [hv, ht]; ring
  rw [ZMod.inv_eq_of_mul_eq_one d _ _ hmul]
  ring

/-- A full additive orbit of square-zero shifts cancels unless the linearized
phase is constant on the orbit. -/
theorem sum_kloostermanPhase_eq_zero_of_nonstationary
    {d : ℕ} [NeZero d] {A : Type*} [AddCommGroup A] [Fintype A]
    (f : A →+ ZMod d) (u : (ZMod d)ˣ) (m n : ZMod d)
    (hsq : ∀ a, (f a) ^ 2 = 0)
    (ha : ∃ a, (n - m * (↑u⁻¹ : ZMod d) ^ 2) * f a ≠ 0) :
    ∑ a : A, ZMod.stdAddChar
      (m * ((u : ZMod d) + f a)⁻¹ + n * ((u : ZMod d) + f a)) = 0 := by
  let L := n - m * (↑u⁻¹ : ZMod d) ^ 2
  let linear : A →+ ZMod d := {
    toFun := fun a ↦ L * f a
    map_zero' := by rw [map_zero, mul_zero]
    map_add' := by intro a b; rw [map_add, mul_add] }
  let χ := (ZMod.stdAddChar (N := d)).compAddMonoidHom linear
  have hχ : χ ≠ 0 := by
    obtain ⟨a, h⟩ := ha
    intro hzero
    have he : ZMod.stdAddChar (L * f a) = ZMod.stdAddChar (0 : ZMod d) := by
      change χ a = _
      rw [hzero]
      simp
    exact h (ZMod.injective_stdAddChar he)
  have hterm (a : A) :
      ZMod.stdAddChar (m * ((u : ZMod d) + f a)⁻¹ + n * ((u : ZMod d) + f a)) =
        ZMod.stdAddChar (m * (↑u⁻¹ : ZMod d) + n * (u : ZMod d)) * χ a := by
    rw [kloostermanPhase_add_squareZero u (f a) m n (hsq a), AddChar.map_add_eq_mul]
    rfl
  simp_rw [hterm]
  rw [← Finset.mul_sum, AddChar.sum_eq_zero_iff_ne_zero.mpr hχ, mul_zero]

/-- Lift additive shifts modulo `a` into the multiples of `a` modulo `a * a`. -/
noncomputable def squareModulusShift (a : ℕ) : ZMod a →+ ZMod (a * a) :=
  ZMod.lift a ⟨(AddMonoidHom.mulLeft (a : ZMod (a * a))).comp
    (Int.castAddHom (ZMod (a * a))), by
    change (a : ZMod (a * a)) * ((a : ℤ) : ZMod (a * a)) = 0
    rw [Int.cast_natCast, ← Nat.cast_mul, ZMod.natCast_self]⟩

private theorem squareModulusShift_intCast (a : ℕ) (z : ℤ) :
    squareModulusShift a (z : ZMod a) = (a : ZMod (a * a)) * (z : ZMod (a * a)) := by
  simp [squareModulusShift]

/-- Cancellation on the orbit of an invertible residue modulo a square.
The stationary condition is (n u^2 = m) after reduction modulo `a`. -/
theorem sum_kloostermanPhase_squareModulus_eq_zero
    {a : ℕ} [NeZero a] [NeZero (a * a)] (u : (ZMod (a * a))ˣ)
    (m n : ZMod (a * a))
    (h : ZMod.castHom (dvd_mul_right a a) (ZMod a) (n * (u : ZMod (a * a)) ^ 2 - m) ≠ 0) :
    ∑ t : ZMod a, ZMod.stdAddChar (m * ((u : ZMod (a * a)) + squareModulusShift a t)⁻¹ +
      n * ((u : ZMod (a * a)) + squareModulusShift a t)) = 0 := by
  let F := ZMod.castHom (dvd_mul_right a a) (ZMod a)
  let L := n - m * (↑u⁻¹ : ZMod (a * a)) ^ 2
  have hL : F L ≠ 0 := by
    intro hzero
    have he : L * (u : ZMod (a * a)) ^ 2 = n * (u : ZMod (a * a)) ^ 2 - m := by
      have hu : (↑u⁻¹ : ZMod (a * a)) * (u : ZMod (a * a)) = 1 := u.inv_mul
      calc
        _ = n * (u : ZMod (a * a)) ^ 2 - m *
            ((↑u⁻¹ : ZMod (a * a)) * (u : ZMod (a * a))) ^ 2 := by dsimp [L]; ring
        _ = _ := by rw [hu, one_pow, mul_one]
    apply h
    rw [← he, map_mul, hzero, zero_mul]
  apply sum_kloostermanPhase_eq_zero_of_nonstationary
  · intro t
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective t
    rw [squareModulusShift_intCast, mul_pow, sq, ← Nat.cast_mul, ZMod.natCast_self, zero_mul]
  · refine ⟨1, ?_⟩
    have hshift : squareModulusShift a 1 = (a : ZMod (a * a)) := by
      simpa only [Int.cast_one, mul_one] using squareModulusShift_intCast a 1
    rw [hshift]
    change L * (a : ZMod (a * a)) ≠ 0
    intro hzero
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective L
    rw [← hz, ← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
    have haz : (a : ℤ) ∣ z := by
      rw [Nat.cast_mul] at hzero
      exact (mul_dvd_mul_iff_right (by exact_mod_cast NeZero.ne a)).mp hzero
    apply hL
    rw [← hz, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact haz

/-- Decompose a residue modulo a square into its least representative
modulo the square root and a multiple of the square root. -/
private def squareModulusDigits (a : ℕ) [NeZero a] [NeZero (a * a)] :
    ZMod a × ZMod a ≃ ZMod (a * a) :=
  ((Equiv.prodCongr (ZMod.finEquiv a).symm.toEquiv (ZMod.finEquiv a).symm.toEquiv).trans
    (Equiv.prodComm (Fin a) (Fin a))).trans
    (finProdFinEquiv.trans (ZMod.finEquiv (a * a)).toEquiv)

private theorem squareModulusDigits_apply (a : ℕ) [NeZero a] [NeZero (a * a)]
    (r t : ZMod a) :
    squareModulusDigits a (r, t) = (r.val : ZMod (a * a)) + squareModulusShift a t := by
  have val_fin (b : ℕ) [NeZero b] (x : Fin b) :
      ZMod.finEquiv b x = (x.val : ZMod b) := by
    cases b with
    | zero => exact (Fin.elim0 x)
    | succ b =>
      apply Fin.ext
      exact (Nat.mod_eq_of_lt x.isLt).symm
  have fin_val (x : ZMod a) : ((ZMod.finEquiv a).symm x).val = x.val := by
    obtain ⟨y, rfl⟩ := (ZMod.finEquiv a).surjective x
    rw [RingEquiv.symm_apply_apply, val_fin, ZMod.val_natCast_of_lt y.isLt]
  change ZMod.finEquiv (a * a)
    (finProdFinEquiv ((ZMod.finEquiv a).symm t, (ZMod.finEquiv a).symm r)) = _
  rw [val_fin]
  simp only [finProdFinEquiv_apply_val, fin_val, Nat.cast_add, Nat.cast_mul]
  have hshift : squareModulusShift a t = (a : ZMod (a * a)) * (t.val : ZMod (a * a)) := by
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using squareModulusShift_intCast a t.val
  rw [hshift]

/-- A sum over residues modulo a square separates into additive orbits. -/
theorem sum_squareModulus_eq_sum_orbits {a : ℕ} [NeZero a] [NeZero (a * a)]
    {B : Type*} [AddCommMonoid B] (g : ZMod (a * a) → B) :
    ∑ x : ZMod (a * a), g x =
      ∑ r : ZMod a, ∑ t : ZMod a, g ((r.val : ZMod (a * a)) + squareModulusShift a t) := by
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (squareModulusDigits a).symm
  intro x
  obtain ⟨⟨r, t⟩, rfl⟩ := (squareModulusDigits a).surjective x
  rw [Equiv.symm_apply_apply, squareModulusDigits_apply]

private theorem reduce_square_shift (a : ℕ) [NeZero a] (t : ZMod a) :
    ZMod.castHom (dvd_mul_right a a) (ZMod a) (squareModulusShift a t) = 0 := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective t
  rw [squareModulusShift_intCast, map_mul, map_natCast, ZMod.natCast_self, zero_mul]

private theorem square_shift_sq (a : ℕ) (t : ZMod a) : (squareModulusShift a t) ^ 2 = 0 := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective t
  rw [squareModulusShift_intCast, mul_pow, sq, ← Nat.cast_mul, ZMod.natCast_self, zero_mul]

private theorem mul_square_shift_eq_zero {a : ℕ} (x : ZMod (a * a))
    (hx : ZMod.castHom (dvd_mul_right a a) (ZMod a) x = 0) (t : ZMod a) :
    x * squareModulusShift a t = 0 := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  obtain ⟨k, hk⟩ := hx
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective t
  rw [squareModulusShift_intCast, hk, Int.cast_mul, Int.cast_natCast]
  calc
    _ = ((a : ZMod (a * a)) * a) * ((k : ZMod (a * a)) * j) := by ring
    _ = 0 := by rw [← Nat.cast_mul, ZMod.natCast_self, zero_mul]

private theorem reduce_square_natCast_val (a : ℕ) [NeZero a] (r : ZMod a) :
    ZMod.castHom (dvd_mul_right a a) (ZMod a) (r.val : ZMod (a * a)) = r := by
  rw [map_natCast, ZMod.natCast_zmod_val]

open scoped Classical in
/-- The restricted Kloosterman sum modulo a square is supported on the
stationary residues modulo its square root, provided the restriction also
depends only on reduction modulo that square root. -/
theorem restrictedKloosterman_square_eq_stationary {a : ℕ} [NeZero a] [NeZero (a * a)]
    (W : ZMod a → Prop) (m n : ZMod (a * a)) :
    let F := ZMod.castHom (dvd_mul_right a a) (ZMod a)
    (∑ x : ZMod (a * a), if W (F x) ∧ IsUnit (((F x).val : ℕ) : ZMod (a * a))
      then ZMod.stdAddChar (m * x⁻¹ + n * x) else 0) =
    (a : ℂ) * ∑ r : ZMod a,
      if W r ∧ IsUnit ((r.val : ℕ) : ZMod (a * a)) ∧ F n * r ^ 2 = F m
        then ZMod.stdAddChar (m * (r.val : ZMod (a * a))⁻¹ + n * (r.val : ZMod (a * a)))
        else 0 := by
  dsimp only
  let F := ZMod.castHom (dvd_mul_right a a) (ZMod a)
  rw [sum_squareModulus_eq_sum_orbits, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro r _
  have hF (t : ZMod a) :
      F ((r.val : ZMod (a * a)) + squareModulusShift a t) = r := by
    rw [map_add, reduce_square_natCast_val, reduce_square_shift, add_zero]
  dsimp only [F] at hF
  simp_rw [hF]
  by_cases hw : W r
  · by_cases hu : IsUnit (r.val : ZMod (a * a))
    · obtain ⟨u, hur⟩ := hu
      simp only [hw, true_and, ← hur, u.isUnit]
      have hFu : F (u : ZMod (a * a)) = r := by
        rw [hur, reduce_square_natCast_val]
      have hlinear :
          F (n - m * (↑u⁻¹ : ZMod (a * a)) ^ 2) * r ^ 2 = F n * r ^ 2 - F m := by
        have hu1 : F (↑u⁻¹ : ZMod (a * a)) * r = 1 := by
          rw [← hFu, ← map_mul, u.inv_mul, map_one]
        rw [map_sub, map_mul, map_pow, sub_mul, mul_assoc, ← mul_pow, hu1, one_pow, mul_one]
      by_cases hs : F n * r ^ 2 = F m
      · have hz : F (n - m * (↑u⁻¹ : ZMod (a * a)) ^ 2) = 0 := by
          have hru : IsUnit r := hFu ▸ u.isUnit.map F
          apply (hru.pow 2).mul_left_inj.mp
          rw [hlinear, hs, sub_self, zero_mul]
        have hs' : ZMod.castHom (dvd_mul_right a a) (ZMod a) n * r ^ 2 =
            ZMod.castHom (dvd_mul_right a a) (ZMod a) m := hs
        simp only [hs', ite_true]
        simp_rw [kloostermanPhase_add_squareZero u _ m n (square_shift_sq a _),
          mul_square_shift_eq_zero _ hz, add_zero]
        simp [ZMod.card, nsmul_eq_mul]
      · rw [ite_eq_right hs, mul_zero]
        apply sum_kloostermanPhase_squareModulus_eq_zero
        rw [map_sub, map_mul, map_pow, hFu, sub_ne_zero]
        exact hs
    · simp only [hw, true_and, hu, false_and, ite_false, Finset.sum_const_zero, mul_zero]
  · simp [hw]

namespace CuspParameters

/-- The common local modulus divides the product of the reduced numerator
and the part of the shared width visible at the local modulus. -/
theorem localOverlap_dvd (P : CuspParameters) {d : ℕ} (hd : d ∣ P.modulusOne) :
    P.modulusTwo.gcd d ∣ P.reducedGamma * P.gcdWQ.gcd d := by
  let t := P.modulusTwo.gcd d
  have ht : t ∣ P.reducedGamma * P.gcdWQ := by
    rw [← P.gcd_cusp_moduli]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_right _ _).trans hd) (Nat.gcd_dvd_left _ _)
  have htd : t ∣ d := Nat.gcd_dvd_right _ _
  have hgg : t.gcd P.gcdWQ ∣ P.gcdWQ.gcd d := by
    rw [Nat.gcd_comm t]
    exact Nat.gcd_dvd_gcd_of_dvd_right _ htd
  exact (Nat.dvd_mul_gcd_iff_dvd_mul.mpr ht).trans (Nat.mul_dvd_mul_left _
      hgg)

/-- On the first determinant modulus, the second determinant follows from
the inverse condition and the localized admissibility congruence. -/
theorem localAlphaSpec_iff_inverse_of_dvd_modulusOne (P : CuspParameters)
    {d : ℕ} [NeZero d] (hd : d ∣ P.modulusOne) (δ x : ZMod d)
    (hδ : P.localDeltaAdmissible d δ.val) :
    P.localAlphaSpec d δ.val x.val ↔ δ * x = 1 := by
  let t := P.modulusTwo.gcd d
  let j := P.gcdWQ.gcd d
  let G : ℤ := P.reducedGamma
  let U := P.reducedU
  let V := P.reducedCuspLinear δ.val
  have hfirst :
      Int.ModEq (d : ℤ) ((δ.val : ℤ) * x.val) 1 ↔ δ * x = 1 := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_one, ZMod.natCast_zmod_val]
  rw [localAlphaSpec, Nat.gcd_eq_right hd, hfirst]
  refine ⟨And.left, fun hInv ↦ ⟨hInv, ?_⟩⟩
  have ht : t ∣ d := Nat.gcd_dvd_right _ _
  have hδunit : IsCoprime (t : ℤ) (δ.val : ℤ) := by
    have h := hδ.1
    rw [Nat.gcd_eq_right hd] at h
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
    exact (h.coprime_dvd_right ht).symm
  have hjw : j ∣ P.w := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hu : IsCoprime (j : ℤ) (P.cuspGcd : ℤ) := by
    simpa [Int.isCoprime_iff_nat_coprime] using
      (P.cuspGcd_coprime_w.coprime_dvd_right hjw).symm
  have hrel : (j : ℤ) ∣ (δ.val : ℤ) * V - U := by
    apply hu.dvd_of_dvd_mul_left
    have h := hδ.2.2.symm.dvd
    rw [P.reducedCuspLinear_factorization, P.reducedU_factorization] at h
    convert h using 1
    dsimp [V, U]
    ring
  have hGrel : (t : ℤ) ∣ G * ((δ.val : ℤ) * V - U) := by
    apply dvd_trans (Nat.cast_dvd_cast (P.localOverlap_dvd hd))
    simpa only [Nat.cast_mul] using mul_dvd_mul_left G hrel
  have hxrel : (t : ℤ) ∣ (δ.val : ℤ) * x.val - 1 :=
    ((hfirst.mpr hInv).of_dvd (Nat.cast_dvd_cast ht)).symm.dvd
  apply Int.ModEq.symm
  apply Int.modEq_of_dvd
  apply hδunit.dvd_of_dvd_mul_left
  calc
    (t : ℤ) ∣ U * V * ((δ.val : ℤ) * x.val - 1) - G * ((δ.val : ℤ) * V - U) :=
      dvd_sub (dvd_mul_of_dvd_right hxrel _) hGrel
    _ = (δ.val : ℤ) * ((U * x.val - G) * V - U ^ 2) := by
      dsimp [V, U, G, reducedCuspLinear]
      ring

end CuspParameters

open scoped Classical in
/-- When the full local modulus divides the first determinant modulus, the
local sum is a complete Kloosterman phase restricted by the admissibility
conditions on the unit coordinate. -/
theorem localCuspSum_eq_restrictedKloosterman_of_dvd_modulusOne
    (P : CuspParameters) {d : ℕ} [NeZero d] (hd : d ∣ P.modulusOne) (m n : ZMod d) :
    localCuspSum P d m n =
      ∑ u ∈ Finset.univ.filter (fun u : (ZMod d)ˣ ↦ P.localDeltaAdmissible d
        (u : ZMod d).val), ZMod.stdAddChar (m * (↑u⁻¹ : ZMod d) + n * (u : ZMod d)) := by
  classical
  simp only [localCuspSum, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij
    (fun u : (ZMod d)ˣ ↦ fun _ ↦ ((u : ZMod d), (↑u⁻¹ : ZMod d))) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨hu, (P.localAlphaSpec_iff_inverse_of_dvd_modulusOne hd _ _ hu).mpr u.mul_inv⟩
  · intro u _ v _ h
    exact Units.ext (congrArg Prod.fst h)
  · rintro ⟨δ, x⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    have hmul : δ * x = 1 :=
      (P.localAlphaSpec_iff_inverse_of_dvd_modulusOne hd δ x h.1).mp h.2
    let u : (ZMod d)ˣ := ⟨δ, x, hmul, by rw [mul_comm]; exact hmul⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩, rfl⟩
  · intro u _
    rfl

end GoldbachCircleToolkit.DICuspKloosterman
