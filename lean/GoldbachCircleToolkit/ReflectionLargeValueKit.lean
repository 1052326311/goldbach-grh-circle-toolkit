import Mathlib

/-!
Finite reflection pairing for large values and real-weight exponential sums.
Independently written auxiliary counting lemmas; no prime large-value estimate is assumed.

The new counting input is `card_large_eq_two_mul_upper`. The Fourier symmetry
generalizes `GoldbachCircleToolkit.realWeightedFourierSum_reflect` from
`CenteredBilinearReflectionKit` to arbitrary finite supports. The energy step is
the second-moment/Markov argument of
`GoldbachCircleToolkit.LargeValuesRankinSieve.card_large_le_div_moment` in
`LargeValuesRankinSieveKit`, combined with that pairing count.
-/

open scoped BigOperators

namespace GoldbachCircleToolkit.ReflectionLargeValue

noncomputable def largeResidues (p : ℕ) (F : ℕ → ℝ) (V : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Ioo 0 p).filter (fun a => V < F a)

noncomputable def upperLargeResidues (p : ℕ) (F : ℕ → ℝ) (V : ℝ) : Finset ℕ :=
  (largeResidues p F V).filter (fun a => p < 2 * a)

@[simp] theorem mem_largeResidues (p a : ℕ) (F : ℕ → ℝ) (V : ℝ) :
    a ∈ largeResidues p F V ↔ 0 < a ∧ a < p ∧ V < F a := by
  classical
  simp [largeResidues, and_assoc]

/-- For an odd modulus, reflection pairs each upper-half large value with a lower-half one. -/
theorem card_large_eq_two_mul_upper (p : ℕ) (hp : Odd p) (F : ℕ → ℝ) (V : ℝ)
    (hsym : ∀ a, 0 < a → a < p → F (p - a) = F a) :
    (largeResidues p F V).card = 2 * (upperLargeResidues p F V).card := by
  classical
  obtain ⟨k, hk⟩ := hp
  let s := largeResidues p F V
  let u := s.filter (fun a => p < 2 * a)
  let l := s.filter (fun a => ¬ p < 2 * a)
  have bounds {a : ℕ} (ha : a ∈ s) : 0 < a ∧ a < p :=
    ⟨(mem_largeResidues p a F V).mp ha |>.1,
     (mem_largeResidues p a F V).mp ha |>.2.1⟩
  have reflect_mem (a : ℕ) (ha : a ∈ s) : p - a ∈ s := by
    obtain ⟨ha0, hap, hval⟩ := (mem_largeResidues p a F V).mp ha
    apply (mem_largeResidues p (p - a) F V).mpr
    exact ⟨by omega, by omega, by rwa [hsym a ha0 hap]⟩
  have hhalf : u.card = l.card := by
    refine Finset.card_bij' (fun a _ => p - a) (fun a _ => p - a) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨has, hau⟩ := Finset.mem_filter.mp ha
      have := bounds has
      exact Finset.mem_filter.mpr ⟨reflect_mem a has, by omega⟩
    · intro a ha
      obtain ⟨has, hal⟩ := Finset.mem_filter.mp ha
      have := bounds has
      exact Finset.mem_filter.mpr ⟨reflect_mem a has, by omega⟩
    · intro a ha
      have := bounds (Finset.mem_filter.mp ha).1
      omega
    · intro a ha
      have := bounds (Finset.mem_filter.mp ha).1
      omega
  have hpart := Finset.card_filter_add_card_filter_not (s := s) (fun a => p < 2 * a)
  change u.card + l.card = s.card at hpart
  change s.card = 2 * u.card
  omega

/-- In particular an odd-modulus reflection-invariant large-value set is never a singleton. -/
theorem two_le_card_of_mem (p : ℕ) (hp : Odd p) (F : ℕ → ℝ) (V : ℝ)
    (hsym : ∀ a, 0 < a → a < p → F (p - a) = F a)
    (a : ℕ) (ha : a ∈ largeResidues p F V) :
    2 ≤ (largeResidues p F V).card := by
  have hcard := card_large_eq_two_mul_upper p hp F V hsym
  have hpos := Finset.card_pos.mpr ⟨a, ha⟩
  omega

/-- Pairing supplies the factor two in the second-moment/Markov argument of
`GoldbachCircleToolkit.LargeValuesRankinSieve.card_large_le_div_moment` at `k = 2`.
This division-free strict-level-set form permits `V = 0` and arbitrary real `F`;
only its values on the large-value set need to be nonnegative. -/
theorem upper_card_energy (p : ℕ) (hp : Odd p) (F : ℕ → ℝ) (V : ℝ) (hV : 0 ≤ V)
    (hsym : ∀ a, 0 < a → a < p → F (p - a) = F a) :
    2 * ((upperLargeResidues p F V).card : ℝ) * V ^ 2 ≤
      ∑ a ∈ Finset.Ioo 0 p, (F a) ^ 2 := by
  classical
  have hcard : ((largeResidues p F V).card : ℝ) =
      2 * ((upperLargeResidues p F V).card : ℝ) := by
    exact_mod_cast card_large_eq_two_mul_upper p hp F V hsym
  calc
    _ = ((largeResidues p F V).card : ℝ) * V ^ 2 := by rw [hcard]
    _ = ∑ _a ∈ largeResidues p F V, V ^ 2 := by simp
    _ ≤ ∑ a ∈ largeResidues p F V, (F a) ^ 2 := by
      apply Finset.sum_le_sum
      intro a ha
      exact pow_le_pow_left₀ hV ((mem_largeResidues p a F V).mp ha).2.2.le 2
    _ ≤ ∑ a ∈ Finset.Ioo 0 p, (F a) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro a _ _
      exact sq_nonneg (F a)

noncomputable def weightedExpSum (s : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ m ∈ s, (w m : ℂ) * Complex.exp (((2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I)

/-- Arbitrary-finite-support generalization of
`GoldbachCircleToolkit.realWeightedFourierSum_reflect` in `CenteredBilinearReflectionKit`,
whose support is `Finset.range (n + 1)`. Real coefficients make reflection its conjugate.
The phase computation is the identity `GoldbachCircleToolkit.arcReflectPhase_reflect`. -/
theorem weightedExpSum_reflect (s : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) :
    weightedExpSum s w (1 - t) = star (weightedExpSum s w t) := by
  have hphase (m : ℕ) :
      Complex.exp (((2 * Real.pi * (m : ℝ) * (1 - t) : ℝ) : ℂ) * Complex.I) =
        star (Complex.exp (((2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I)) := by
    have heq : (((2 * Real.pi * (m : ℝ) * (1 - t) : ℝ) : ℂ) * Complex.I) =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) -
          (((2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [heq, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I, one_div,
      ← Complex.exp_neg, Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  unfold weightedExpSum
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [star_mul, hphase]
  simp [mul_comm]

/-- Natural-residue specialization, ready for real arithmetic weights such as von Mangoldt. -/
theorem norm_weightedExpSum_residue_reflect (s : Finset ℕ) (w : ℕ → ℝ)
    (p a : ℕ) (hp : 0 < p) (ha : a < p) :
    ‖weightedExpSum s w (((p - a : ℕ) : ℝ) / p)‖ =
      ‖weightedExpSum s w ((a : ℝ) / p)‖ := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have ht : (((p - a : ℕ) : ℝ) / (p : ℝ)) = 1 - (a : ℝ) / p := by
    rw [Nat.cast_sub ha.le]
    field_simp [hpR.ne']
  rw [ht, weightedExpSum_reflect, norm_star]

/-- The paired second-moment bound for finite exponential sums with arbitrary real weights. -/
theorem weightedExpSum_upper_card_energy (s : Finset ℕ) (w : ℕ → ℝ)
    (p : ℕ) (hp : Odd p) (V : ℝ) (hV : 0 ≤ V) :
    2 * ((upperLargeResidues p
      (fun a => ‖weightedExpSum s w ((a : ℝ) / p)‖) V).card : ℝ) * V ^ 2 ≤
      ∑ a ∈ Finset.Ioo 0 p, ‖weightedExpSum s w ((a : ℝ) / p)‖ ^ 2 := by
  apply upper_card_energy p hp _ V hV
  intro a ha0 hap
  exact norm_weightedExpSum_residue_reflect s w p a (lt_trans ha0 hap) hap

end GoldbachCircleToolkit.ReflectionLargeValue
