import Mathlib

/-!
# Mahler barrier for cubic fibers

The classical Mahler construction showing that the number of representations of an
integer as a sum of three nonnegative cubes is not bounded by any fixed power of the
logarithm.  For `M = k ^ 4` and `w = k ^ 12` every admissible parameter `1 ≤ t ≤ k / 4`
produces a triple of positive integers at most `k ^ 4` whose cube-sum is `k ^ 12`, and
distinct parameters produce distinct linear sums `∑ i, x i`.

Consequently no pointwise estimate `R(w) ≪ M ^ γ` can hold with `γ < 1 / 4` once the
fiber is counted with multiplicity over the whole admissible range, so the exponent
`1 / 4` appearing in the cubic large-defect programs is optimal rather than generous.

The statement shape follows the pointwise-fiber reduction of the `goldbach-proofs`
exception track (tasks `L-goldbach-blue-cubic-triples-large-linear-defect` and
`L-goldbach-blue-power3-triple-defect-band`).  The construction is due to K. Mahler,
*Note on Hypothesis K of Hardy and Littlewood*, J. London Math. Soc. 11 (1936), 136--138;
every identity and every quantifier below is verified here independently of that source.

All inequalities are stated in multiplication form rather than through integer
division, since `linarith` cannot reason through truncated `ℤ` division.
-/

namespace GoldbachCircleToolkit.MahlerCubicFiber

/-- The three Mahler coordinates `9t⁴`, `k⁴ - 9kt³`, `3k³t - 9t⁴` have cube-sum `k ^ 12`. -/
theorem mahler_identity (k t : ℤ) :
    (9 * t ^ 4) ^ 3 + (k ^ 4 - 9 * k * t ^ 3) ^ 3 + (3 * k ^ 3 * t - 9 * t ^ 4) ^ 3
      = k ^ 12 := by ring

/-- The Mahler triple at parameters `k`, `t`. -/
def mahlerTriple (k t : ℤ) : Fin 3 → ℤ
  | ⟨0, _⟩ => 9 * t ^ 4
  | ⟨1, _⟩ => k ^ 4 - 9 * k * t ^ 3
  | _ => 3 * k ^ 3 * t - 9 * t ^ 4

theorem mahlerTriple_zero (k t : ℤ) : mahlerTriple k t 0 = 9 * t ^ 4 := rfl
theorem mahlerTriple_one (k t : ℤ) : mahlerTriple k t 1 = k ^ 4 - 9 * k * t ^ 3 := rfl
theorem mahlerTriple_two (k t : ℤ) : mahlerTriple k t 2 = 3 * k ^ 3 * t - 9 * t ^ 4 := rfl

/-- The linear sum of the Mahler series. -/
def mahlerLinearSum (k t : ℤ) : ℤ := k ^ 4 + 3 * k ^ 3 * t - 9 * k * t ^ 3

/-- The Mahler linear sum is the sum of the Mahler triple. -/
theorem mahlerLinearSum_eq (k t : ℤ) :
    mahlerLinearSum k t = ∑ i, mahlerTriple k t i := by
  simp only [mahlerLinearSum, Fin.sum_univ_three, mahlerTriple_zero, mahlerTriple_one,
    mahlerTriple_two]
  ring

/-- For `4 ≤ k` and `1 ≤ t ≤ k / 4` the three Mahler coordinates are positive integers
not exceeding `k ^ 4`, and they are strictly increasing. -/
theorem mahler_range {k t : ℤ} (hk : 4 ≤ k) (ht1 : 1 ≤ t) (ht2 : 4 * t ≤ k) :
    1 ≤ mahlerTriple k t 0 ∧
    mahlerTriple k t 0 < mahlerTriple k t 2 ∧
    mahlerTriple k t 2 < mahlerTriple k t 1 ∧
    mahlerTriple k t 1 ≤ k ^ 4 := by
  have hk0 : (0 : ℤ) < k := by linarith
  have ht0 : (0 : ℤ) < t := by linarith
  have ht3pos : (0 : ℤ) < t ^ 3 := by positivity
  have ht4pos : (0 : ℤ) < t ^ 4 := by positivity
  -- cubing and taking fourth powers of 4t ≤ k
  have hcube : 64 * t ^ 3 ≤ k ^ 3 := by
    have h := pow_le_pow_left₀ (by linarith : (0 : ℤ) ≤ 4 * t) ht2 3
    nlinarith [h]
  have hquart : 256 * t ^ 4 ≤ k ^ 4 := by
    have h := pow_le_pow_left₀ (by linarith : (0 : ℤ) ≤ 4 * t) ht2 4
    nlinarith [h]
  have hA : 4 * (3 * k ^ 3 * t) ≤ 3 * k ^ 4 := by nlinarith
  have hB : 64 * (9 * k * t ^ 3) ≤ 9 * k ^ 4 := by nlinarith
  simp only [mahlerTriple_zero, mahlerTriple_one, mahlerTriple_two]
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · nlinarith [hcube, ht3pos]
  · nlinarith [hA, hB, ht4pos, hk0]
  · nlinarith [ht3pos, hk0]

/-- Distinct admissible parameters give distinct Mahler linear sums. -/
theorem mahlerLinearSum_injective {k : ℤ} (hk : 4 ≤ k) {a b : ℤ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (ha4 : 4 * a ≤ k) (hb4 : 4 * b ≤ k)
    (h : mahlerLinearSum k a = mahlerLinearSum k b) : a = b := by
  have hk0 : (0 : ℤ) < k := by linarith
  have hcube : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  have hfac : (a - b) * (k ^ 2 - 3 * (a ^ 2 + a * b + b ^ 2)) = 0 := by
    simp only [mahlerLinearSum] at h
    nlinarith [h, hcube, hk0]
  rcases mul_eq_zero.mp hfac with hzero | hquad
  · linarith
  · -- each of 16a², 16ab, 16b² is at most k², so 16(a²+ab+b²) ≤ 3k²
    have ha2 : 16 * a ^ 2 ≤ k ^ 2 := by
      have h := pow_le_pow_left₀ (by linarith : (0 : ℤ) ≤ 4 * a) ha4 2
      nlinarith [h]
    have hb2 : 16 * b ^ 2 ≤ k ^ 2 := by
      have h := pow_le_pow_left₀ (by linarith : (0 : ℤ) ≤ 4 * b) hb4 2
      nlinarith [h]
    have hab : 16 * a * b ≤ k ^ 2 := by
      have h1 : 4 * a ≤ (4 : ℤ) * b + (k - 4 * b) := by linarith
      nlinarith [ha4, hb4, mul_le_mul ha4 hb4 (by linarith : (0 : ℤ) ≤ 4 * b)
        (by linarith : (0 : ℤ) ≤ k)]
    have hsq : 16 * (a ^ 2 + a * b + b ^ 2) ≤ 3 * k ^ 2 := by nlinarith [ha2, hb2, hab]
    -- combine with k² = 3(a²+ab+b²)
    have h16 : 16 * k ^ 2 ≤ 9 * k ^ 2 := by nlinarith [hsq, hquad]
    nlinarith

/-- **Barrier.**  For every `k ≥ 4` and every admissible parameter `t` with `1 ≤ t` and
`4t ≤ k`, the Mahler triple is a triple of positive integers at most `k ^ 4` whose
cube-sum is `k ^ 12`; and `t ↦ mahlerLinearSum k t` is injective on the admissible range.
With `M = k ^ 4` the admissible range has `k / 4` elements, i.e. `M ^ (1/4) / 4` of them,
so the fiber over `k ^ 12` carries `Ω(M ^ (1/4))` distinct representations with pairwise
distinct linear sums. -/
theorem mahler_fiber_barrier (k : ℤ) (hk : 4 ≤ k) :
    (∀ t : ℤ, 1 ≤ t → 4 * t ≤ k →
      1 ≤ 9 * t ^ 4 ∧ 9 * t ^ 4 ≤ k ^ 4 ∧
      1 ≤ k ^ 4 - 9 * k * t ^ 3 ∧ k ^ 4 - 9 * k * t ^ 3 ≤ k ^ 4 ∧
      1 ≤ 3 * k ^ 3 * t - 9 * t ^ 4 ∧ 3 * k ^ 3 * t - 9 * t ^ 4 ≤ k ^ 4 ∧
      (9 * t ^ 4) ^ 3 + (k ^ 4 - 9 * k * t ^ 3) ^ 3 + (3 * k ^ 3 * t - 9 * t ^ 4) ^ 3
        = k ^ 12) ∧
    (∀ t t' : ℤ, 1 ≤ t → 1 ≤ t' → 4 * t ≤ k → 4 * t' ≤ k →
      mahlerLinearSum k t = mahlerLinearSum k t' → t = t') := by
  refine ⟨?_, ?_⟩
  · intro t ht1 ht2
    have hr := mahler_range hk ht1 ht2
    have h0 : mahlerTriple k t 0 = 9 * t ^ 4 := mahlerTriple_zero k t
    have h1 : mahlerTriple k t 1 = k ^ 4 - 9 * k * t ^ 3 := mahlerTriple_one k t
    have h2 : mahlerTriple k t 2 = 3 * k ^ 3 * t - 9 * t ^ 4 := mahlerTriple_two k t
    have hb1 := hr.1
    have hb2 := hr.2.1
    have hb3 := hr.2.2.1
    have hb4 := hr.2.2.2
    rw [h0] at hb1
    rw [h0, h2] at hb2
    rw [h2, h1] at hb3
    rw [h1] at hb4
    exact ⟨hb1,
      by linarith [hb2, hb3, hb4],
      by linarith [hb1, hb2, hb3],
      by linarith [hb3, hb4],
      by linarith [hb1, hb2],
      by linarith [hb2, hb3, hb4],
      mahler_identity k t⟩
  · intro t t' ht1 ht1' ht2 ht2' heq
    exact mahlerLinearSum_injective hk ht1 ht1' ht2 ht2' heq

end GoldbachCircleToolkit.MahlerCubicFiber
