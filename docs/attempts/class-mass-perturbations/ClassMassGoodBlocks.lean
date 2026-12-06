import ClassMassBinaryGate

/-!
# Good binary blocks for a cosine gate

Words are encoded as the numerators of closed dyadic cells. Midpoint tests use only
complete windows, while the conclusion holds for every point in the cell.
-/

open Finset
open scoped BigOperators

namespace ClassMassGoodBlocks

open ClassMassBinaryGate

/-- The twelve bits beginning at position `r`, with `r = 0` at the most significant end. -/
def window (b word r : ℕ) : ℕ := word / 2 ^ (b - (r + 12)) % 4096

/-- Sum of the complete midpoint tests in a binary block. -/
noncomputable def midpointSum (b word : ℕ) : ℝ :=
  ∑ r ∈ range (b - 11), midpointCosine (window b word r)

/-- The weight of a word under a fair leading bit and switches of probability `3/16`. -/
noncomputable def wordMass (b word : ℕ) : ℝ :=
  (3 / 16 : ℝ) ^ switches (b - 1) word * (13 / 16 : ℝ) ^ ((b - 1) - switches (b - 1) word) / 2

theorem wordMass_pos (b word : ℕ) : 0 < wordMass b word := by
  unfold wordMass
  positivity

private theorem left_or_right_endpoint {b word : ℕ} {x : ℝ}
    (hleft : (word : ℝ) / (2 : ℝ)^b ≤ x)
    (hright : x ≤ ((word : ℝ) + 1) / (2 : ℝ)^b) (r : ℕ) (hr : r < b - 11) :
    |Real.cos (2 * Real.pi * (2:ℝ)^r * x) - midpointCosine (window b word r)| ≤ 1 / 1250 := by
  let d : ℕ := b - (r + 12)
  let D : ℕ := 2 ^ d
  let q : ℕ := (word / D) / 4096
  let w : ℕ := word / D % 4096
  let u : ℕ := word % D
  have hw : window b word r = w := rfl
  have hD : (0 : ℝ) < D := by dsimp [D]; positivity
  have hw' : word = (q * 4096 + w) * D + u := by
    have h₁ : w + 4096 * q = word / D := Nat.mod_add_div _ _
    have h₂ : u + D * (word / D) = word := Nat.mod_add_div _ _
    rw [← h₁] at h₂
    rw [← h₂]
    ring
  have hu₀ : (0 : ℝ) ≤ u := by positivity
  have hu : u < D := Nat.mod_lt word (by dsimp [D]; positivity)
  have hu₁ : (u : ℝ) + 1 ≤ D := by exact_mod_cast Nat.succ_le_of_lt hu
  have hpow : (2 : ℝ)^b = (2 : ℝ)^r * 4096 * D := by
    have hb : b = r + 12 + d := by dsimp [d]; omega
    rw [hb, pow_add, pow_add]
    norm_num [D]
  have hL := (div_le_iff₀ (by positivity : (0 : ℝ) < (2:ℝ)^b)).mp hleft
  have hR := (le_div_iff₀ (by positivity : (0 : ℝ) < (2:ℝ)^b)).mp hright
  rw [hpow, hw'] at hL hR
  push_cast at hL hR
  let y : ℝ := (2:ℝ)^r * x - q
  have hyL : (w:ℝ) / 4096 ≤ y := by
    rw [div_le_iff₀ (by norm_num)]
    dsimp [y]
    apply le_of_mul_le_mul_right _ hD
    nlinarith only [hL, hu₀]
  have hyR : y ≤ ((w:ℝ) + 1) / 4096 := by
    rw [le_div_iff₀ (by norm_num)]
    dsimp [y]
    apply le_of_mul_le_mul_right _ hD
    nlinarith only [hR, hu₁]
  rw [hw, show 2 * Real.pi * (2:ℝ)^r * x = 2 * Real.pi * y + (q:ℝ) * (2 * Real.pi) by
    dsimp [y]; ring, Real.cos_add_nat_mul_two_pi]
  exact cosine_sub_midpoint_le w y hyL hyR

/-- Incomplete windows cost at most eleven, and each complete midpoint test costs `1/1250`. -/
theorem cosine_sum_sub_midpointSum_le (b word : ℕ) (x : ℝ)
    (hleft : (word : ℝ) / (2 : ℝ)^b ≤ x)
    (hright : x ≤ ((word : ℝ) + 1) / (2 : ℝ)^b) :
    |(∑ r ∈ range b, Real.cos (2 * Real.pi * (2:ℝ)^r * x)) - midpointSum b word| ≤
      (b:ℝ) / 1250 + 11 := by
  let f : ℕ → ℝ := fun r => Real.cos (2 * Real.pi * (2:ℝ)^r * x)
  have hb : b - 11 + min b 11 = b := by omega
  change |(∑ r ∈ range b, f r) - midpointSum b word| ≤ _
  conv_lhs =>
    congr
    lhs
    rw [← hb, sum_range_add]
  have hmain : |∑ r ∈ range (b - 11), (f r - midpointCosine (window b word r))| ≤
      (b:ℝ) / 1250 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _r ∈ range (b - 11), (1 / 1250 : ℝ) :=
        sum_le_sum fun r hr => left_or_right_endpoint hleft hright r (mem_range.mp hr)
      _ ≤ (b:ℝ) / 1250 := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        have : ((b - 11 : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.sub_le b 11
        linarith
  have htail : |∑ r ∈ range (min b 11), f (b - 11 + r)| ≤ 11 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _r ∈ range (min b 11), (1 : ℝ) :=
        sum_le_sum fun r _ => Real.abs_cos_le_one _
      _ ≤ 11 := by
        simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
        exact_mod_cast min_le_right b 11
  rw [midpointSum, add_sub_right_comm, ← sum_sub_distrib]
  exact (abs_add_le _ _).trans (add_le_add hmain htail)

@[irreducible] noncomputable def midpointMean : ℝ :=
  ∑ word ∈ range 4096, probability word * midpointCosine word

private theorem midpointMean_bounds : (501/1000 : ℝ) < midpointMean ∧ midpointMean < (509/1000 : ℝ) := by
  unfold midpointMean
  exact midpoint_expectation_bounds

/-- The complete-window mean condition gives strict room at both gate boundaries. -/
theorem goodWord_uniform {b word : ℕ} (hb : 300000 ≤ b)
    (hword : |midpointSum b word - ((b-11 : ℕ) : ℝ) * midpointMean| ≤ (b:ℝ) / 10000)
    {x : ℝ} (hleft : (word : ℝ) / (2 : ℝ)^b ≤ x)
    (hright : x ≤ ((word : ℝ) + 1) / (2 : ℝ)^b) :
    (50001/100000 : ℝ) * b ≤ ∑ r ∈ range b, Real.cos (2 * Real.pi * (2:ℝ)^r*x) ∧
      (∑ r ∈ range b, Real.cos (2 * Real.pi * (2:ℝ)^r*x)) ≤ (50999/100000 : ℝ) * b := by
  have herr := cosine_sum_sub_midpointSum_le b word x hleft hright
  rcases midpointMean_bounds with ⟨hm₀, hm₁⟩
  rw [abs_le] at hword herr
  rw [Nat.cast_sub (by omega : 11 ≤ b)] at hword
  have hb' : (300000 : ℝ) ≤ b := by exact_mod_cast hb
  have hpos : (0 : ℝ) ≤ (b:ℝ) - 11 := by linarith only [hb']
  have hlo := mul_le_mul_of_nonneg_left hm₀.le hpos
  have hhi := mul_le_mul_of_nonneg_left hm₁.le hpos
  constructor <;> linarith only [hword.1, hword.2, herr.1, herr.2, hb', hlo, hhi]

theorem log_thirteen_div_three_bounds : 0 ≤ Real.log (13 / 3) ∧
    Real.log (13 / 3) ≤ 3 * Real.log 2 := by
  constructor
  · exact Real.log_nonneg (by norm_num)
  · rw [← show Real.log (2^3) = 3*Real.log 2 by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by norm_num) (by norm_num)

/-- A word with a typical number of switches contributes at most half of one
part in `2 ^ (2 * b / 3)` of the total mass. -/
theorem wordMass_bound {b word : ℕ} (hb : 53 ≤ b)
    (hword : |(switches (b-1) word : ℝ) - (3/16 : ℝ) * ((b-1 : ℕ) : ℝ)| ≤
      ((b-1 : ℕ) : ℝ) / 1024) :
    wordMass b word * ((2 : ℝ) ^ (2*b/3)) ≤ 1/2 := by
  let n : ℕ := b - 1
  let k : ℕ := 2*b/3
  let s : ℕ := switches n word
  have hs := switches_le n word
  have hs' : ((n-s : ℕ) : ℝ) = (n:ℝ) - s := Nat.cast_sub hs
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpn : 0 ≤ (n:ℝ) := by positivity
  have hk₀ : (k : ℝ) ≤ (2/3 : ℝ) * b := by
    have : 3 * k ≤ 2*b := by dsimp [k]; omega
    exact (show (k : ℝ) ≤ (2/3 : ℝ) * b by
      have hh : 3 * (k:ℝ) ≤ 2 * (b:ℝ) := by exact_mod_cast this
      linarith)
  have hk : (k:ℝ) ≤ (87/128 : ℝ) * n := by
    have hbn : (b:ℝ) = n + 1 := by dsimp [n]; rw [Nat.cast_sub (by omega)]; norm_num
    have hn : (52 : ℝ) ≤ n := by exact_mod_cast (by dsimp [n]; omega : 52 ≤ n)
    linarith
  have hlogdiff : Real.log (13/16) - Real.log (3/16) = Real.log (13/3) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hlogP : Real.log (wordMass b word) =
      -(n:ℝ) * switchEntropy * Real.log 2 -
        ((s:ℝ) - (3/16 : ℝ) * n) * Real.log (13/3) - Real.log 2 := by
    change Real.log (((3 / 16 : ℝ) ^ s * (13 / 16 : ℝ) ^ (n-s)) / 2) = _
    rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, hs', switchEntropy, ← hlogdiff]
    field_simp [hlog₂.ne']
    ring
  have hδ : -((n:ℝ)/1024) ≤ (s:ℝ) - (3/16 : ℝ) * n := by
    exact neg_le_of_abs_le (show |(s:ℝ) - (3/16 : ℝ) * n| ≤ (n:ℝ)/1024 from hword)
  have hδ' : -((n:ℝ)/1024) * Real.log (13/3) ≤
      ((s:ℝ) - (3/16 : ℝ) * n) * Real.log (13/3) :=
    mul_le_mul_of_nonneg_right hδ log_thirteen_div_three_bounds.1
  have hδ'' : ((n:ℝ)/1024) * Real.log (13/3) ≤ ((n:ℝ)/1024) * (3 * Real.log 2) :=
    mul_le_mul_of_nonneg_left log_thirteen_div_three_bounds.2 (by positivity)
  have hE := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left entropy_gt.le hpn) hlog₂.le
  have hK := mul_le_mul_of_nonneg_right hk hlog₂.le
  apply (Real.log_le_log_iff (mul_pos (wordMass_pos b word) (by positivity))
    (by norm_num : (0:ℝ) < 1/2)).mp
  change Real.log (wordMass b word * ((2 : ℝ) ^ k)) ≤ Real.log (1/2)
  have hlog_half : Real.log (1/2) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  rw [Real.log_mul (wordMass_pos b word).ne' (by positivity), hlogP, Real.log_pow,
    hlog_half]
  nlinarith only [hδ', hδ'', hE, hK, mul_nonneg hpn hlog₂.le]

/-- Finite mass-to-cardinality conversion for the typical switch set. -/
theorem card_bound_of_mass {b : ℕ} (hb : 53 ≤ b) (good : Finset ℕ)
    (hmass : (1/2 : ℝ) ≤ ∑ word ∈ good, wordMass b word)
    (hword : ∀ word ∈ good, |(switches (b-1) word : ℝ) - (3/16 : ℝ) * ((b-1 : ℕ) : ℝ)| ≤
      ((b-1 : ℕ) : ℝ) / 1024) :
    2^(2*b/3) ≤ good.card := by
  have h := sum_le_sum (fun word hmem => wordMass_bound hb (hword word hmem))
  simp only [← sum_mul, sum_const, nsmul_eq_mul] at h
  have hc := (mul_le_mul_of_nonneg_right hmass (by positivity : 0 ≤ (2:ℝ)^(2*b/3))).trans h
  exact_mod_cast (show (2:ℝ)^(2*b/3) ≤ (good.card:ℝ) by linarith)

section FiniteExpectation

variable {Ω : Type*}

private noncomputable def expect (s : Finset Ω) (p : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ w ∈ s, p w * f w

private theorem expect_sum {ι : Type*} (s : Finset Ω) (p : Ω → ℝ) (t : Finset ι)
    (f : ι → Ω → ℝ) :
    expect s p (fun w => ∑ i ∈ t, f i w) = ∑ i ∈ t, expect s p (f i) := by
  simp only [expect, mul_sum]
  exact sum_comm

private theorem expect_congr (s : Finset Ω) (p : Ω → ℝ) {f g : Ω → ℝ}
    (h : ∀ w ∈ s, f w = g w) : expect s p f = expect s p g := by
  exact sum_congr rfl fun w hw => congrArg (p w * ·) (h w hw)

private theorem expect_mono (s : Finset Ω) (p : Ω → ℝ) (hp : ∀ w ∈ s, 0 ≤ p w)
    {f g : Ω → ℝ} (h : ∀ w ∈ s, f w ≤ g w) : expect s p f ≤ expect s p g := by
  exact sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (h w hw) (hp w hw)

private theorem expect_center (s : Finset Ω) (p : Ω → ℝ) (hp : ∑ w ∈ s, p w = 1)
    (f : Ω → ℝ) (m : ℝ) : expect s p (fun w => f w - m) = expect s p f - m := by
  simp only [expect, mul_sub, sum_sub_distrib, ← sum_mul, hp, one_mul]

/-- A finite band of possibly nonzero covariances suffices for a linear second-moment bound. -/
private theorem window_secondMoment (s : Finset Ω) (p : Ω → ℝ) (hp : ∀ w ∈ s, 0 ≤ p w)
    (hprob : ∑ w ∈ s, p w = 1) (t : Finset ℕ) (K : ℕ) (f : ℕ → Ω → ℝ)
    (hbound : ∀ i ∈ t, ∀ w ∈ s, |f i w| ≤ 2)
    (hdisj : ∀ i ∈ t, ∀ j ∈ t, i + K ≤ j ∨ j + K ≤ i →
      expect s p (fun w => f i w * f j w) = 0) :
    expect s p (fun w => (∑ i ∈ t, f i w)^2) ≤ 4 * (2*K : ℕ) * t.card := by
  calc
    _ = ∑ i ∈ t, ∑ j ∈ t, expect s p (fun w => f i w * f j w) := by
      simp_rw [pow_two, sum_mul, mul_sum, expect_sum]
    _ ≤ ∑ _i ∈ t, (4 : ℝ) * (2*K : ℕ) := by
      apply sum_le_sum
      intro i hi
      let u := t.filter fun j => j < i + K ∧ i < j + K
      have hzero : ∀ j ∈ t, j ∉ u → expect s p (fun w => f i w * f j w) = 0 := by
        intro j hj hju
        apply hdisj i hi j hj
        contrapose! hju
        exact mem_filter.mpr ⟨hj, hju⟩
      rw [← sum_subset (filter_subset ..) hzero]
      have huc : u.card ≤ 2*K := by
        calc
          _ ≤ (Finset.Ico (i+1-K) (i+K)).card := by
            apply card_le_card
            intro j hj
            rcases mem_filter.mp hj with ⟨_, h₁, h₂⟩
            exact mem_Ico.mpr ⟨by omega, h₁⟩
          _ ≤ 2*K := by rw [Nat.card_Ico]; omega
      calc
        _ ≤ ∑ _j ∈ u, (4 : ℝ) := by
          apply sum_le_sum
          intro j hj
          have hj' : j ∈ t := (mem_filter.mp hj).1
          calc
            _ ≤ expect s p (fun _ => 4) := by
              refine expect_mono _ _ hp fun w hw => ?_
              have h := mul_le_mul (hbound i hi w hw) (hbound j hj' w hw) (abs_nonneg _) (by norm_num)
              exact (le_abs_self _).trans (by rw [abs_mul]; norm_num at h; exact h)
            _ = 4 := by rw [expect, ← sum_mul, hprob, one_mul]
        _ ≤ _ := by
          simp only [sum_const, nsmul_eq_mul]
          have huc' : (u.card : ℝ) ≤ ↑(2*K) := by exact_mod_cast huc
          linarith
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

private theorem mass_of_two_secondMoments (s : Finset Ω) (p : Ω → ℝ)
    (hp : ∀ w ∈ s, 0 ≤ p w) (hnorm : ∑ w ∈ s, p w = 1)
    (f g : Ω → ℝ) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hf : expect s p (fun w => (f w)^2) ≤ a^2 / 4)
    (hg : expect s p (fun w => (g w)^2) ≤ c^2 / 4) :
    (1/2 : ℝ) ≤ ∑ w ∈ s.filter (fun w => |f w| ≤ a ∧ |g w| ≤ c), p w := by
  let bad : Ω → ℝ := fun w => if |f w| ≤ a ∧ |g w| ≤ c then 0 else 1
  have hbadpoint : ∀ w, bad w ≤ (f w)^2 / a^2 + (g w)^2 / c^2 := by
    intro w
    by_cases h : |f w| ≤ a ∧ |g w| ≤ c
    · simp only [bad, ite_eq_left h]
      positivity
    · simp only [bad, ite_eq_right h]
      push Not at h
      by_cases h' : |f w| ≤ a
      · have h'' := h h'
        have hh : 1 ≤ (g w)^2/c^2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hc), one_mul, ← sq_abs (g w)]
          exact pow_le_pow_left₀ hc.le h''.le 2
        have hnon : 0 ≤ (f w)^2/a^2 := by positivity
        linarith
      · have hh : 1 ≤ (f w)^2/a^2 := by
          rw [le_div_iff₀ (sq_pos_of_pos ha), one_mul, ← sq_abs (f w)]
          exact pow_le_pow_left₀ ha.le (lt_of_not_ge h').le 2
        have hnon : 0 ≤ (g w)^2/c^2 := by positivity
        linarith
  have hbad := expect_mono s p hp (fun w _ => hbadpoint w)
  have hsplit : expect s p bad + ∑ w ∈ s.filter (fun w => |f w| ≤ a ∧ |g w| ≤ c), p w = 1 := by
    rw [expect, sum_filter, ← sum_add_distrib, ← hnorm]
    exact sum_congr rfl fun w _ => by
      by_cases h : |f w| ≤ a ∧ |g w| ≤ c <;> simp [bad, h]
  have hfa := (div_le_div_iff_of_pos_right (sq_pos_of_pos ha)).2 hf
  have hgc := (div_le_div_iff_of_pos_right (sq_pos_of_pos hc)).2 hg
  simp only [expect, mul_add, ← mul_div_assoc, sum_add_distrib, ← sum_div] at hbad
  have ha' : a^2 / 4 / a^2 = 1/4 := by field_simp
  have hc' : c^2 / 4 / c^2 = 1/4 := by field_simp
  rw [ha'] at hfa
  rw [hc'] at hgc
  unfold expect at hsplit hfa hgc
  linarith

end FiniteExpectation

section ProductExpectation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def productExpect (c : ι → Bool → ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ z : ι → Bool, (∏ i, c i (z i)) * f z

private theorem productExpect_one (c : ι → Bool → ℝ) (hc : ∀ i, ∑ z : Bool, c i z = 1) :
    productExpect c (fun _ => 1) = 1 := by
  rw [productExpect]
  simp only [mul_one, ← Fintype.prod_sum, hc, prod_const_one]

private theorem productExpect_split (c : ι → Bool → ℝ)
    (P : ι → Prop) [DecidablePred P]
    (f : ({i // P i} → Bool) → ℝ) (g : ({i // ¬ P i} → Bool) → ℝ) :
    productExpect c (fun z => f (fun i => z i) * g (fun i => z i)) =
      (∑ a : {i // P i} → Bool, (∏ i : {i // P i}, c i (a i)) * f a) *
      (∑ d : {i // ¬ P i} → Bool, (∏ i : {i // ¬P i}, c i (d i)) * g d) := by
  let e := Equiv.piEquivPiSubtypeProd P (fun _ => Bool)
  rw [productExpect]
  calc
    _ = ∑ z : ({i // P i} → Bool) × ({i // ¬ P i} → Bool),
        ((∏ i : {i // P i}, c i (z.1 i)) * f z.1) *
          ((∏ i : {i // ¬P i}, c i (z.2 i)) * g z.2) := by
      apply Fintype.sum_equiv e
      intro z
      rw [← Fintype.prod_subtype_mul_prod_subtype P (fun i => c i (z i))]
      change ((∏ i : {i // P i}, c i (z i)) * (∏ i : {i // ¬P i}, c i (z i))) * _ =
        ((∏ i : {i // P i}, c i (z i)) * f (fun i => z i)) *
          ((∏ i : {i // ¬P i}, c i (z i)) * g (fun i => z i))
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type, sum_mul]
      apply sum_congr rfl
      intro a _
      change (∑ d : {i // ¬P i} → Bool,
        ((∏ i : {i // P i}, c i (a i)) * f a) * ((∏ i : {i // ¬P i}, c i (d i)) * g d)) = _
      exact (mul_sum ..).symm

private theorem productExpect_restrict (c : ι → Bool → ℝ)
    (hc : ∀ i, ∑ z : Bool, c i z = 1) (P : ι → Prop) [DecidablePred P]
    (f : ({i // P i} → Bool) → ℝ) :
    productExpect c (fun z => f (fun i => z i)) =
      ∑ a : {i // P i} → Bool, (∏ i : {i // P i}, c i (a i)) * f a := by
  have h := productExpect_split c P f (fun _ => 1)
  have h₁ := productExpect_one (fun i : {i // ¬ P i} => c i) (fun i => hc i)
  simp only [mul_one] at h
  rw [show (∑ z : {i // ¬P i} → Bool, ∏ i : {i // ¬P i}, c i (z i)) = 1 by
    simpa only [productExpect, mul_one] using h₁, mul_one] at h
  exact h

private theorem productExpect_indep (c : ι → Bool → ℝ) (hc : ∀ i, ∑ z : Bool, c i z = 1)
    (P : ι → Prop) [DecidablePred P] (f g : (ι → Bool) → ℝ)
    (hf : ∀ z z', (∀ i, P i → z i = z' i) → f z = f z')
    (hg : ∀ z z', (∀ i, ¬ P i → z i = z' i) → g z = g z') :
    productExpect c (fun z => f z * g z) = productExpect c f * productExpect c g := by
  classical
  let f₁ (a : {i // P i} → Bool) := f (fun i => if h : P i then a ⟨i,h⟩ else false)
  let g₁ (d : {i // ¬P i} → Bool) := g (fun i => if h : ¬P i then d ⟨i,h⟩ else false)
  have hff (z : ι → Bool) : f z = f₁ (fun i => z i) :=
    hf _ _ (fun i hi => by simp [hi])
  have hgg (z : ι → Bool) : g z = g₁ (fun i => z i) :=
    hg _ _ (fun i hi => by simp [hi])
  conv_lhs =>
    congr
    · skip
    · ext z
      rw [hff z, hgg z]
  rw [productExpect_split]
  rw [show f = (fun z => f₁ (fun i => z i)) by funext z; exact hff z,
    show g = (fun z => g₁ (fun i => z i)) by funext z; exact hgg z]
  rw [productExpect_restrict c hc P, productExpect_restrict c hc (fun i => ¬P i)]

private theorem productExpect_embedding {J : Type*} [Fintype J] [DecidableEq J]
    (c : ι → Bool → ℝ) (hc : ∀ i, ∑ z : Bool, c i z = 1) (e : J ↪ ι) (f : (J → Bool) → ℝ) :
    productExpect c (fun z => f (fun j => z (e j))) = productExpect (fun j => c (e j)) f := by
  classical
  let P := fun i => i ∈ Set.range e
  let _ : Fintype {i // P i} := Subtype.fintype P
  let e₁ : J ≃ {i // P i} := Equiv.ofInjective e e.injective
  change productExpect c (fun z => f (fun j => z (e₁ j))) = _
  rw [productExpect_restrict c hc P (fun a => f (fun j => a (e₁ j))), productExpect]
  apply Fintype.sum_equiv (Equiv.arrowCongr e₁.symm (Equiv.refl Bool))
  intro a
  change (∏ i : {i // P i}, c i (a i)) * f (fun j => a (e₁ j)) =
    (∏ j, c (e j) (a (e₁ j))) * f (fun j => a (e₁ j))
  congr 1
  apply Fintype.prod_equiv e₁.symm
  intro i
  have h : e₁ (e₁.symm i) = i := e₁.apply_symm_apply i
  change c i (a i) = c (↑(e₁ (e₁.symm i))) (a (e₁ (e₁.symm i)))
  rw [h]

end ProductExpectation

section SwitchCoordinates

/-- Switch between bits `i` and `i+1`, counting from the least significant end. -/
def switchAt (word i : ℕ) : Bool := word.testBit i != word.testBit (i+1)

private theorem switchAt_zero (word : ℕ) :
    switchAt word 0 = decide (word % 2 ≠ word / 2 % 2) := by
  unfold switchAt
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  norm_num
  have h₁ : word % 2 < 2 := Nat.mod_lt _ (by decide)
  have h₂ : word / 2 % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases (show word % 2 = 0 ∨ word % 2 = 1 by omega) with h | h <;>
    rcases (show word / 2 % 2 = 0 ∨ word / 2 % 2 = 1 by omega) with h' | h' <;>
    simp [h, h']

private theorem switchAt_div_two (word i : ℕ) : switchAt (word / 2) i = switchAt word (i+1) := by
  simp only [switchAt, Nat.testBit_div_two]

private theorem switchDigits_eq_of_switchAt_eq (n x y : ℕ)
    (h : ∀ i < n, switchAt x i = switchAt y i) : switchDigits n x = switchDigits n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [switchDigits, List.cons.injEq]
    exact ⟨by simpa only [switchAt_zero] using h 0 (by omega),
      ih _ _ fun i hi => by simpa only [switchAt_div_two] using h (i+1) (by omega)⟩

private theorem switches_eq_sum (n word : ℕ) :
    switches n word = ∑ i : Fin n, if switchAt word i then 1 else 0 := by
  induction n generalizing word with
  | zero => simp [switches]
  | succ n ih =>
    rw [Fin.sum_univ_succ, switches, ih]
    simp only [Fin.val_zero, Fin.val_succ, ← switchAt_div_two, switchAt_zero, decide_not,
      Bool.not_eq_true', decide_eq_false_iff_not]
    split <;> simp_all

private def switchKey {b : ℕ} (word : Fin (2^b)) (i : Fin b) : Bool := switchAt word i

private theorem switchKey_injective (b : ℕ) : Function.Injective (@switchKey b) := by
  intro x y hxy
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  have hout (i : ℕ) (hi : b ≤ i) : (x:ℕ).testBit i = (y:ℕ).testBit i := by
    have hpow : 2^b ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) hi
    rw [Nat.testBit_lt_two_pow (x.isLt.trans_le hpow), Nat.testBit_lt_two_pow (y.isLt.trans_le hpow)]
  have hmain : ∀ d i : ℕ, b ≤ i+d → (x:ℕ).testBit i = (y:ℕ).testBit i := by
    intro d
    induction d with
    | zero => simpa using hout
    | succ d ih =>
      intro i hi
      by_cases hi' : b ≤ i
      · exact hout i hi'
      · have hnext := ih (i+1) (by omega)
        have hkey := congrFun hxy (⟨i, by omega⟩ : Fin b)
        change ((x:ℕ).testBit i != (x:ℕ).testBit (i+1)) =
          ((y:ℕ).testBit i != (y:ℕ).testBit (i+1)) at hkey
        rw [hnext] at hkey
        have hcancel : ∀ a b c : Bool, (a != c) = (b != c) → a = b := by decide
        exact hcancel _ _ _ hkey
  intro i
  exact hmain b i (by omega)

private noncomputable def switchEquiv (b : ℕ) : Fin (2^b) ≃ (Fin b → Bool) :=
  Equiv.ofBijective switchKey (by
    exact (Fintype.bijective_iff_injective_and_card _).2 ⟨switchKey_injective b, by simp⟩)

private noncomputable def switchMass (z : Bool) : ℝ := if z then (3/16) else (13/16)

private noncomputable def coordinateMass (b : ℕ) (i : Fin b) (z : Bool) : ℝ :=
  if (i:ℕ)+1 = b then (1/2) else switchMass z

private theorem coordinateMass_sum (b : ℕ) (i : Fin b) : ∑ z : Bool, coordinateMass b i z = 1 := by
  by_cases h : (i:ℕ)+1 = b <;> norm_num [coordinateMass, h, switchMass]

private theorem switchMass_prod (n word : ℕ) :
    (∏ i : Fin n, switchMass (switchAt word i)) =
      (3/16 : ℝ)^switches n word * (13/16 : ℝ)^(n-switches n word) := by
  induction n generalizing word with
  | zero => simp [switches]
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, ← switchAt_div_two]
    rw [ih]
    simp only [switchAt_zero, switchMass,
      decide_not, Bool.not_eq_true', decide_eq_false_iff_not, switches]
    have hn := switches_le n (word / 2)
    by_cases h : word % 2 = word / 2 % 2
    · simp [h, show n+1-switches n (word / 2) = n-switches n (word / 2)+1 by omega, pow_succ]
      ring
    · simp [h, show n+1-(1+switches n (word / 2)) = n-switches n (word / 2) by omega]
      ring

private theorem wordMass_eq_prod (b : ℕ) (hb : 0 < b) (word : Fin (2^b)) :
    wordMass b word = ∏ i : Fin b, coordinateMass b i (switchEquiv b word i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [Fin.prod_univ_castSucc]
  have hlt (i : Fin n) : (i:ℕ)+1 ≠ n+1 := by have := i.isLt; omega
  simp only [coordinateMass, Fin.val_castSucc, Fin.val_last, Nat.add_one_sub_one, wordMass,
    hlt, ite_false, ite_true]
  have hkey (i : Fin n) : switchEquiv (n+1) word i.castSucc = switchAt word i := rfl
  simp only [hkey, switchMass_prod]
  ring

private theorem word_expect_eq_product (b : ℕ) (hb : 0 < b) (f : ℕ → ℝ) :
    expect (range (2^b)) (wordMass b) f =
      productExpect (coordinateMass b) (fun z => f ((switchEquiv b).symm z)) := by
  rw [expect, ← Fin.sum_univ_eq_sum_range, productExpect]
  apply Fintype.sum_equiv (switchEquiv b)
  intro w
  rw [(switchEquiv b).symm_apply_apply, wordMass_eq_prod b hb w]

private theorem wordMass_sum (b : ℕ) (hb : 0 < b) : ∑ w ∈ range (2^b), wordMass b w = 1 := by
  have h := (word_expect_eq_product b hb (fun _ => 1)).trans
    (productExpect_one _ (coordinateMass_sum b))
  simpa only [expect, mul_one] using h

private def windowEmbedding {b r : ℕ} (hr : r < b-11) : Fin 11 ↪ Fin b where
  toFun j := ⟨(j:ℕ) + (b-(r+12)), by have := j.isLt; omega⟩
  inj' i j h := by apply Fin.ext; have h' := congrArg Fin.val h; dsimp at h'; omega

private theorem windowEmbedding_val {b r : ℕ} (hr : r < b-11) (j : Fin 11) :
    ((windowEmbedding hr j : Fin b) : ℕ) = (j:ℕ) + (b-(r+12)) := rfl

private theorem switchAt_window {b r : ℕ} (hr : r < b-11) (word : ℕ) (j : Fin 11) :
    switchAt (window b word r) j = switchAt word (windowEmbedding hr j) := by
  have hj := j.isLt
  have h₀ : (j:ℕ) < 12 := by omega
  have h₁ : (j:ℕ)+1 < 12 := by omega
  simp only [switchAt, window, show (4096:ℕ) = 2^12 by rfl, Nat.testBit_mod_two_pow,
    h₀, h₁, decide_true, Bool.true_and, Nat.testBit_div_two_pow, windowEmbedding_val]
  congr 2
  omega

private noncomputable def windowValue (z : Fin 11 → Bool) : ℝ :=
  midpointCosine ((switchEquiv 12).symm (Fin.snoc z false))

private theorem midpoint_eq_windowValue {word : ℕ} (hw : word < 4096) :
    midpointCosine word = windowValue (fun j => switchAt word j) := by
  let a : Fin 12 → Bool := Fin.snoc (fun j : Fin 11 => switchAt word j) false
  let y := (switchEquiv 12).symm a
  apply midpointCosine_eq_of_switchDigits_eq hw y.isLt
  apply switchDigits_eq_of_switchAt_eq
  intro i hi
  let j : Fin 11 := ⟨i,hi⟩
  have h := congrFun ((switchEquiv 12).apply_symm_apply a) j.castSucc
  change switchAt y i = a j.castSucc at h
  have ha : a j.castSucc = switchAt word i := Fin.snoc_castSucc _ _ _
  exact (h.trans ha).symm

private theorem midpoint_window_eq {b r : ℕ} (hr : r < b-11) (z : Fin b → Bool) :
    midpointCosine (window b ((switchEquiv b).symm z) r) =
      windowValue (fun j => z (windowEmbedding hr j)) := by
  rw [midpoint_eq_windowValue (word := window b ((switchEquiv b).symm z) r)
    (Nat.mod_lt _ (by decide))]
  congr 1
  funext j
  rw [switchAt_window hr]
  exact congrFun ((switchEquiv b).apply_symm_apply z) _

private theorem midpoint_window_expect {b r : ℕ} (hr : r < b-11) :
    expect (range (2^b)) (wordMass b) (fun word => midpointCosine (window b word r)) =
      productExpect (fun _ : Fin 11 => switchMass) windowValue := by
  rw [word_expect_eq_product b (by omega)]
  simp_rw [midpoint_window_eq hr]
  rw [productExpect_embedding _ (coordinateMass_sum b) (windowEmbedding hr)]
  congr 1
  funext j z
  have h : ((windowEmbedding hr j : Fin b):ℕ)+1 ≠ b := by
    have := j.isLt
    rw [windowEmbedding_val]
    omega
  simp [coordinateMass, h]

private theorem midpoint_window_mean {b r : ℕ} (hr : r < b-11) :
    expect (range (2^b)) (wordMass b) (fun word => midpointCosine (window b word r)) = midpointMean := by
  rw [midpoint_window_expect hr, ← midpoint_window_expect (b := 12) (r := 0) (by decide)]
  unfold expect midpointMean
  apply sum_congr rfl
  intro word hw
  have h : window 12 word 0 = word := by
    simp only [window, Nat.reduceAdd, Nat.sub_self, pow_zero, Nat.div_one]
    exact Nat.mod_eq_of_lt (mem_range.mp hw)
  change wordMass 12 word * midpointCosine (window 12 word 0) = probability word * midpointCosine word
  rw [h, probability_formula]
  rfl

private theorem covariance_eq_zero {b : ℕ} (hb : 0 < b) (P : Fin b → Prop) [DecidablePred P]
    (f g : ℕ → ℝ) (m n : ℝ)
    (hm : expect (range (2^b)) (wordMass b) f = m)
    (hn : expect (range (2^b)) (wordMass b) g = n)
    (hf : ∀ z z' : Fin b → Bool, (∀ i, P i → z i = z' i) →
      f ((switchEquiv b).symm z) = f ((switchEquiv b).symm z'))
    (hg : ∀ z z' : Fin b → Bool, (∀ i, ¬ P i → z i = z' i) →
      g ((switchEquiv b).symm z) = g ((switchEquiv b).symm z')) :
    expect (range (2^b)) (wordMass b) (fun w => (f w-m) * (g w-n)) = 0 := by
  have hM : expect (range (2^b)) (wordMass b) (fun w => f w - m) = 0 := by
    rw [expect_center _ _ (wordMass_sum b hb), hm, sub_self]
  have hN : expect (range (2^b)) (wordMass b) (fun w => g w - n) = 0 := by
    rw [expect_center _ _ (wordMass_sum b hb), hn, sub_self]
  rw [word_expect_eq_product b hb] at ⊢ hM hN
  rw [productExpect_indep _ (coordinateMass_sum b) P
      (fun z => f ((switchEquiv b).symm z) - m) (fun z => g ((switchEquiv b).symm z) - n)
      (fun z z' h => congrArg (· - m) (hf z z' h))
      (fun z z' h => congrArg (· - n) (hg z z' h)), hM, hN, mul_zero]

private theorem midpoint_window_covariance {b r s : ℕ} (hr : r < b-11) (hs : s < b-11)
    (hrs : r+11 ≤ s ∨ s+11 ≤ r) :
    expect (range (2^b)) (wordMass b) (fun word =>
      (midpointCosine (window b word r) - midpointMean) *
        (midpointCosine (window b word s) - midpointMean)) = 0 := by
  let P (i : Fin b) : Prop := b-(r+12) ≤ (i:ℕ) ∧ (i:ℕ) < b-(r+12)+11
  have : DecidablePred P := fun i => inferInstanceAs (Decidable (_ ≤ (i:ℕ) ∧ (i:ℕ) < _))
  refine covariance_eq_zero (by omega) P _ _ _ _ (midpoint_window_mean hr) (midpoint_window_mean hs) ?_ ?_
  · intro z z' h
    rw [midpoint_window_eq hr, midpoint_window_eq hr]
    congr 1
    funext j
    apply h
    have hj := j.isLt
    simp only [P, windowEmbedding_val]
    omega
  · intro z z' h
    rw [midpoint_window_eq hs, midpoint_window_eq hs]
    congr 1
    funext j
    apply h
    have hj := j.isLt
    simp only [P, windowEmbedding_val]
    omega

private noncomputable def switchIndicator (i word : ℕ) : ℝ := if switchAt word i then 1 else 0

private theorem switchIndicator_eq {b i : ℕ} (hi : i < b) (z : Fin b → Bool) :
    switchIndicator i ((switchEquiv b).symm z) = (if z ⟨i,hi⟩ then 1 else 0) := by
  have h := congrFun ((switchEquiv b).apply_symm_apply z) ⟨i,hi⟩
  change switchAt ((switchEquiv b).symm z) i = z ⟨i,hi⟩ at h
  rw [switchIndicator, h]

private theorem switchIndicator_mean {b i : ℕ} (hi : i < b-1) :
    expect (range (2^b)) (wordMass b) (switchIndicator i) = 3/16 := by
  let e : Fin 1 ↪ Fin b := ⟨fun _ => ⟨i,by omega⟩, fun a d _ => Subsingleton.elim a d⟩
  let f (z : Fin 1 → Bool) : ℝ := if z 0 then 1 else 0
  rw [word_expect_eq_product b (by omega)]
  simp_rw [switchIndicator_eq (by omega : i < b)]
  change productExpect (coordinateMass b) (fun z => f (fun j => z (e j))) = _
  rw [productExpect_embedding _ (coordinateMass_sum b) e]
  calc
    _ = ∑ z : Bool, switchMass z * (if z then 1 else 0) := by
      unfold productExpect
      apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
      intro z
      have h : ((e 0:Fin b):ℕ)+1 ≠ b := by change i+1 ≠ b; omega
      simp [coordinateMass, h, f]
    _ = _ := by norm_num [switchMass]

private theorem switchIndicator_covariance {b i j : ℕ} (hi : i < b-1) (hj : j < b-1) (hij : i ≠ j) :
    expect (range (2^b)) (wordMass b) (fun word =>
      (switchIndicator i word - 3/16) * (switchIndicator j word - 3/16)) = 0 := by
  let P (k : Fin b) : Prop := (k:ℕ) = i
  have : DecidablePred P := fun k => inferInstanceAs (Decidable ((k:ℕ) = i))
  refine covariance_eq_zero (by omega) P _ _ _ _ (switchIndicator_mean hi) (switchIndicator_mean hj) ?_ ?_
  · intro z z' h
    rw [switchIndicator_eq (by omega : i < b), switchIndicator_eq (by omega : i < b)]
    rw [h ⟨i,by omega⟩ rfl]
  · intro z z' h
    rw [switchIndicator_eq (by omega : j < b), switchIndicator_eq (by omega : j < b)]
    rw [h ⟨j,by omega⟩ hij.symm]

end SwitchCoordinates

private theorem midpoint_secondMoment (b : ℕ) (hb : 0 < b) :
    expect (range (2^b)) (wordMass b) (fun w =>
      (midpointSum b w - ((b-11 : ℕ):ℝ)*midpointMean)^2) ≤ 88 * (b:ℝ) := by
  have h := window_secondMoment (range (2^b)) (wordMass b) (fun w _ => (wordMass_pos b w).le)
    (wordMass_sum b hb) (range (b-11)) 11
    (fun r w => midpointCosine (window b w r) - midpointMean)
    (fun r _ w _ => by
      have hmean : |midpointMean| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith only [midpointMean_bounds.1], by linarith only [midpointMean_bounds.2]⟩
      exact (abs_sub _ _).trans (by
        have hcos : |midpointCosine (window b w r)| ≤ 1 := Real.abs_cos_le_one _
        linarith only [hcos, hmean]))
    (fun r hr s hs hrs => midpoint_window_covariance (mem_range.mp hr) (mem_range.mp hs) hrs)
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at h
  refine h.trans ?_
  norm_num

private theorem switch_secondMoment (b : ℕ) (hb : 0 < b) :
    expect (range (2^b)) (wordMass b) (fun w =>
      ((switches (b-1) w:ℝ) - (3/16 : ℝ)*((b-1 : ℕ):ℝ))^2) ≤ 8 * ((b-1 : ℕ):ℝ) := by
  have h := window_secondMoment (range (2^b)) (wordMass b) (fun w _ => (wordMass_pos b w).le)
    (wordMass_sum b hb) (range (b-1)) 1
    (fun i w => switchIndicator i w - 3/16)
    (fun i _ w _ => by
      unfold switchIndicator
      split <;> norm_num)
    (fun i hi j hj hij => switchIndicator_covariance (mem_range.mp hi) (mem_range.mp hj) (by omega))
  have hsum (w : ℕ) : ∑ i ∈ range (b-1), switchIndicator i w = (switches (b-1) w:ℝ) := by
    rw [switches_eq_sum, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    unfold switchIndicator
    split <;> norm_num
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hsum, mul_comm _ (3/16 : ℝ)] at h
  norm_num at h
  exact h

/-- All sufficiently long words admit a good subfamily of size at least `2^(2*b/3)`.
The test holds at every point of every good cell, including both endpoints. -/
theorem exists_goodBlocks : ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ good : Finset ℕ,
    good ⊆ range (2^b) ∧ 2^(2*b/3) ≤ good.card ∧
    ∀ word ∈ good, ∀ x : ℝ, (word:ℝ)/(2:ℝ)^b ≤ x → x ≤ ((word:ℝ)+1)/(2:ℝ)^b →
      (50001/100000 : ℝ)*b ≤ ∑ r ∈ range b, Real.cos (2*Real.pi*(2:ℝ)^r*x) ∧
      (∑ r ∈ range b, Real.cos (2*Real.pi*(2:ℝ)^r*x)) ≤ (50999/100000 : ℝ)*b := by
  refine ⟨100000000000, fun b hb => ?_⟩
  let f (w : ℕ) := midpointSum b w - ((b-11 : ℕ) : ℝ) * midpointMean
  let g (w : ℕ) := (switches (b-1) w:ℝ) - (3/16 : ℝ) * ((b-1 : ℕ):ℝ)
  let a : ℝ := (b:ℝ)/10000
  let c : ℝ := ((b-1 : ℕ):ℝ)/1024
  let good := (range (2^b)).filter (fun w => |f w| ≤ a ∧ |g w| ≤ c)
  have hb₀ : 0 < b := by omega
  have hb' : (100000000000 : ℝ) ≤ b := by exact_mod_cast hb
  have hb'' : (99999999999 : ℝ) ≤ ((b-1 : ℕ):ℝ) := by exact_mod_cast (by omega : 99999999999 ≤ b-1)
  have hfa : expect (range (2^b)) (wordMass b) (fun w => (f w)^2) ≤ a^2/4 := by
    refine (midpoint_secondMoment b hb₀).trans ?_
    have hh : (35200000000 : ℝ) ≤ b := by linarith only [hb']
    have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ (b:ℝ) by positivity)
    dsimp [a]
    nlinarith only [hh']
  have hgc : expect (range (2^b)) (wordMass b) (fun w => (g w)^2) ≤ c^2/4 := by
    refine (switch_secondMoment b hb₀).trans ?_
    have hh : (33554432 : ℝ) ≤ ((b-1 : ℕ):ℝ) := by linarith only [hb'']
    have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ ((b-1 : ℕ):ℝ) by positivity)
    dsimp [c]
    nlinarith only [hh']
  have ha : 0 < a := div_pos (by exact_mod_cast hb₀) (by norm_num)
  have hc : 0 < c := div_pos (by linarith only [hb'']) (by norm_num)
  have hmass : (1/2 : ℝ) ≤ ∑ word ∈ good, wordMass b word :=
    mass_of_two_secondMoments _ _ (fun w _ => (wordMass_pos b w).le) (wordMass_sum b hb₀)
      f g a c ha hc hfa hgc
  refine ⟨good, filter_subset .., card_bound_of_mass (by omega) good hmass ?_, ?_⟩
  · intro word hw
    exact (mem_filter.mp hw).2.2
  · intro word hw x hleft hright
    exact goodWord_uniform (by omega) (mem_filter.mp hw).2.1 hleft hright

#print axioms exists_goodBlocks

end ClassMassGoodBlocks
