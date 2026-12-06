import Mathlib

/-!
# Integers omitted by finitely many translates of the primes

The Chinese remainder theorem gives one candidate per period. A candidate can
lie in a translate only when the prime summand equals its assigned divisor.
Removing those exceptional values gives a finite cardinality bound.
-/

namespace PrimeTranslateOmissions

/-- Work in the progression of residue `b` for the first modulus. Each of the
remaining moduli is a prime assigned to one translate. Every interval of `K`
full periods contains at least `K - k` elements outside all prime translates. -/
theorem omissions {k : ℕ} (d : Fin (k+1) → ℕ) (q : Fin k → ℕ) (b x K : ℕ)
    (hn : ∀ i, 0 < d i) (hc : ∀ i j, i ≠ j → Nat.Coprime (d i) (d j))
    (hp : ∀ i : Fin k, Nat.Prime (d i.succ)) :
    ∃ S : Finset ℕ, K-k ≤ S.card ∧ ∀ n ∈ S,
      x < n ∧ n ≤ x + K*(∏ i, d i) ∧ Nat.ModEq (d 0) n b ∧
      ∀ i p, Nat.Prime p → n ≠ q i + p := by
  classical
  let M := ∏ i, d i
  have hM : 0 < M := Finset.prod_pos fun i _ => hn i
  let res : Fin (k+1) → ℕ := Fin.cons b q
  let u := Nat.chineseRemainderOfFinset res d Finset.univ
    (fun i _ => (hn i).ne') (fun i _ j _ h => hc i j h)
  let v := (x / M) * M + (u.val % M)
  have hv : Nat.ModEq M v u.val := by simp [Nat.ModEq,v]
  let first := if x < v then v else v+M
  have bounds : x < first ∧ first ≤ x+M := by
    have hd := Nat.div_add_mod x M
    rw [Nat.mul_comm] at hd
    have hx := Nat.mod_lt x hM
    have hu := Nat.mod_lt u.val hM
    dsimp only [first]
    split_ifs <;> dsimp only [v] at * <;> omega
  have hf : Nat.ModEq M first u.val := by
    dsimp only [first]
    split_ifs
    · exact hv
    · simpa only [Nat.ModEq,Nat.add_mod_right] using hv
  let pts := (Finset.range K).image (fun t => first+t*M)
  let exc := Finset.univ.image (fun i : Fin k => q i+d i.succ)
  have hpts : pts.card = K := by
    unfold pts
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j hij
    have he : i*M = j*M := Nat.add_left_cancel hij
    exact Nat.eq_of_mul_eq_mul_right hM he
  have hexc : exc.card ≤ k := Finset.card_image_le.trans (by simp)
  refine ⟨pts \ exc,?_,?_⟩
  · have h := Finset.le_card_sdiff exc pts
    omega
  intro n hn'
  obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp hn'
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hin
  have ht' := Finset.mem_range.mp ht
  have upper := Nat.mul_le_mul_right M (show t+1 ≤ K by omega)
  rw [Nat.succ_mul] at upper
  have hstep : Nat.ModEq M (first+t*M) u.val := by simpa [Nat.ModEq] using hf
  have hall (i) : Nat.ModEq (d i) (first+t*M) (res i) :=
    (hstep.of_dvd (Finset.dvd_prod_of_mem d (Finset.mem_univ i))).trans (u.property i (Finset.mem_univ _))
  change _ ≤ K*M at upper
  refine ⟨by omega, show first+t*M ≤ x+K*M by omega,hall 0,?_⟩
  intro i p hprime eqn
  have hcong : Nat.ModEq (d i.succ) (first+t*M) (q i) := hall i.succ
  rw [eqn] at hcong
  have hzero : Nat.ModEq (d i.succ) p 0 := Nat.ModEq.add_left_cancel' (q i) (by simpa using hcong)
  have he := (Nat.prime_dvd_prime_iff_eq (hp i) hprime).mp (Nat.modEq_zero_iff_dvd.mp hzero)
  exact hout (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by simpa [he] using eqn.symm⟩)

end PrimeTranslateOmissions
