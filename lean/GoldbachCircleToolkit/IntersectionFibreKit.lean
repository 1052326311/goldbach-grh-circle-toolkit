/-
Copyright (c) 2026 YuanZ1949. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Exact intersection fibres of a powerset layer

For a finite set `s`, a subset `A ⊆ s` and `t ≤ k`, the number of `k`-element
subsets `B ⊆ s` meeting `A` in exactly `t` points is

  `C(#A, t) * C(#s - #A, k - t)`.

Equivalently, every fibre of `B ↦ #(A ∩ B)` over the layer `s.powersetCard k`
has that binomial size. The proof is the explicit bijection
`B ↦ (A ∩ B, B \ A)` with inverse `(S, C) ↦ S ∪ C`, which identifies the
filtered layer with

  `A.powersetCard t ×ˢ (s \ A).powersetCard (k - t)`.

Mathlib contains the superset count
`Finset.card_filter_powersetCard_subset`
(`#((s.powersetCard k).filter (S ⊆ ·)) = C(#s - #S, k - #S)`), but not the
exact-intersection count above.

Independently authored; Apache-2.0; Mathlib only.
-/
import Mathlib

namespace GoldbachCircleToolkit.IntersectionFibre

open Finset

/-- **Exact intersection fibre count.** For `A ⊆ s` and `t ≤ k`, the number of
`k`-element subsets `B ⊆ s` with `#(A ∩ B) = t` is
`C(#A, t) * C(#s - #A, k - t)`.

The map `B ↦ (A ∩ B, B \ A)` is a bijection onto
`A.powersetCard t ×ˢ (s \ A).powersetCard (k - t)`, with inverse
`(S, C) ↦ S ∪ C`. -/
theorem card_filter_powersetCard_inter_eq {α : Type*} [DecidableEq α]
    (s A : Finset α) (k t : ℕ) (hA : A ⊆ s) (ht : t ≤ k) :
    ((s.powersetCard k).filter (fun B => (A ∩ B).card = t)).card
      = Nat.choose A.card t * Nat.choose (s.card - A.card) (k - t) := by
  classical
  have hcard : (A.powersetCard t).card * ((s \ A).powersetCard (k - t)).card
      = Nat.choose A.card t * Nat.choose (s.card - A.card) (k - t) := by
    rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hA]
  rw [← hcard, ← Finset.card_product]
  refine Finset.card_bij (fun B _ => (A ∩ B, B \ A)) ?_ ?_ ?_
  · intro B hB
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_product] at hB ⊢
    obtain ⟨⟨hBs, hBcard⟩, hBinter⟩ := hB
    exact ⟨⟨Finset.inter_subset_left, hBinter⟩,
      ⟨Finset.sdiff_subset_sdiff hBs (le_refl A), by
        rw [Finset.card_sdiff, hBcard, hBinter]⟩⟩
  · intro B₁ hB₁ B₂ hB₂ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    calc B₁ = A ∩ B₁ ∪ B₁ \ A := by
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          tauto
      _ = A ∩ B₂ ∪ B₂ \ A := by rw [h1, h2]
      _ = B₂ := by
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          tauto
  · rintro ⟨S, C⟩ hP
    simp only [Finset.mem_product, Finset.mem_powersetCard] at hP
    obtain ⟨⟨hSA, hScard⟩, hCsub, hCcard⟩ := hP
    have hCdisj : Disjoint S C := by
      rw [Finset.disjoint_left]
      intro x hxS hxC
      exact (Finset.mem_sdiff.mp (hCsub hxC)).2 (hSA hxS)
    have hinter : A ∩ (S ∪ C) = S := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hxA, hxS | hxC⟩
        · exact hxS
        · exact absurd hxA (Finset.mem_sdiff.mp (hCsub hxC)).2
      · exact fun hxS => ⟨hSA hxS, Or.inl hxS⟩
    refine ⟨S ∪ C, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact Finset.union_subset (hSA.trans hA) (hCsub.trans Finset.sdiff_subset)
      · rw [Finset.card_union_of_disjoint hCdisj, hScard, hCcard]
        omega
      · rw [hinter]
        exact hScard
    · refine Prod.ext ?_ ?_
      · exact hinter
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxS | hxC, hxA⟩
          · exact absurd (hSA hxS) hxA
          · exact hxC
        · intro hxC
          exact ⟨Or.inr hxC, (Finset.mem_sdiff.mp (hCsub hxC)).2⟩

/-- **Universe form.** For `A : Finset α` in a finite type `α`, the number of
`k`-element subsets `B` of the whole universe with `#(A ∩ B) = t` is
`C(#A, t) * C(Fintype.card α - #A, k - t)`. -/
theorem card_filter_powersetCard_inter_eq_univ {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (k t : ℕ) (ht : t ≤ k) :
    (((Finset.univ : Finset α).powersetCard k).filter
        (fun B => (A ∩ B).card = t)).card
      = Nat.choose A.card t * Nat.choose (Fintype.card α - A.card) (k - t) := by
  simpa using
    card_filter_powersetCard_inter_eq (Finset.univ : Finset α) A k t
      (Finset.subset_univ A) ht

end GoldbachCircleToolkit.IntersectionFibre
