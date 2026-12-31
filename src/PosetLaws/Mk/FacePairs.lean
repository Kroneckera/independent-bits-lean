/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.PairCode

/-!
# Gladkov's inequality on the star `Mₖ`, counted

Statement in words, for every number `k` of colors (`card_filter_color_pair_le`): let `f` be an
increasing map from the subsets of a finite set to `Mₖ`. On every face of the cube, that is, among
the pairs `(X, Y)` with given `X ∩ Y` and `X ∪ Y`, there are at most as many pairs with two colors
in increasing order as pairs with values `(⊤, ⊥)`.

The surplus of a face is the dimension of a space of polynomials (`finrank_pairSpace`), hence
nonnegative (`pairCoeff_nonneg`). Since all pairs of a face have the same probability for two
independent copies of the bits, the count implies Gladkov's inequality `H ≥ 0` for laws; that
inequality is `H_nonneg_of_mem_closure` in `Mk/Gladkov`, with another proof and a remainder.
The mathematics is in *Monotone Functions of Independent Bits*, the chapter on proofs by counting.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset

variable {k : ℕ}

variable {C : Type*} [DecidableEq C]

/-- The surplus of the pairs `(⊥, ⊤)` over the pairs of two colors in increasing order is
nonnegative: it is the dimension of `pairSpace`. -/
theorem pairCoeff_nonneg (F : Finset C → Mk k) (hF : Monotone F) (U : Finset C) :
    0 ≤ pairCoeff F U :=
  finrank_pairSpace F hF U ▸ Nat.cast_nonneg _

/-- The pairs of the face between `D` and `E` with values `(a, b)` are the ordered partitions of
`E \ D` with these values. -/
theorem card_filter_face_pair [Fintype C] {P : Type*} [DecidableEq P] (f : Finset C → P)
    {D E : Finset C} (hDE : D ⊆ E) (a b : P) :
    #{q : Finset C × Finset C | q.1 ∩ q.2 = D ∧ q.1 ∪ q.2 = E ∧ f q.1 = a ∧ f q.2 = b} =
      wordCount (fun S => f (D ∪ S)) [a, b] (E \ D) := by
  rw [wordCount_pair]
  refine card_nbij' (fun q => q.1 \ D) (fun X => (D ∪ X, D ∪ (E \ D) \ X)) ?_ ?_ ?_ ?_
  · rintro ⟨X, Y⟩ h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_powerset] at h ⊢
    obtain ⟨rfl, rfl, h1, h2⟩ := h
    have e1 : X ∩ Y ∪ X \ (X ∩ Y) = X := union_sdiff_of_subset inter_subset_left
    have e2 : X ∩ Y ∪ ((X ∪ Y) \ (X ∩ Y)) \ (X \ (X ∩ Y)) = Y := by
      ext x
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
    exact ⟨sdiff_subset_sdiff subset_union_left subset_rfl, by rwa [e1], by rwa [e2]⟩
  · intro X h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_powerset] at h ⊢
    refine ⟨?_, ?_, h.2.1, h.2.2⟩ <;> ext x <;> have h1 := @h.1 x <;> have h2 := @hDE x <;>
      simp only [mem_union, mem_inter, mem_sdiff] at h1 ⊢ <;> tauto
  · rintro ⟨X, Y⟩ h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    ext x <;> simp only [mem_union, mem_inter, mem_sdiff] <;> tauto
  · intro X h
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powerset] at h
    ext x
    have h1 := @h.1 x
    simp only [mem_union, mem_sdiff] at h1 ⊢
    tauto

/-- **Gladkov's inequality, counted.** Let `f` be increasing from the subsets of a finite set to
`Mₖ`. Among the pairs `(X, Y)` with `X ∩ Y = D` and `X ∪ Y = E` there are at most as many with
colors `f X = i < j = f Y` as with `f X = ⊤` and `f Y = ⊥`. -/
theorem card_filter_color_pair_le [Fintype C] {f : Finset C → Mk k} (hf : Monotone f)
    (D E : Finset C) :
    #{q : Finset C × Finset C | q.1 ∩ q.2 = D ∧ q.1 ∪ q.2 = E ∧
        ∃ i j, i < j ∧ f q.1 = .atom i ∧ f q.2 = .atom j} ≤
      #{q : Finset C × Finset C | q.1 ∩ q.2 = D ∧ q.1 ∪ q.2 = E ∧ f q.1 = .top ∧ f q.2 = .bot} := by
  by_cases hDE : D ⊆ E
  · have hF : Monotone fun S => f (D ∪ S) := fun S T h => hf (union_subset_union_right h)
    have key := pairCoeff_nonneg _ hF (E \ D)
    rw [pairCoeff, sub_nonneg, ← Nat.cast_sum, Nat.cast_le,
      wordCount_perm _ (List.Perm.swap ..)] at key
    rw [card_filter_face_pair f hDE]
    refine le_trans ?_ key
    simp only [← card_filter_face_pair f hDE]
    refine le_trans (card_le_card fun q hq => ?_) card_biUnion_le
    obtain ⟨h1, h2, i, j, hij, h3⟩ := (mem_filter.1 hq).2
    exact mem_biUnion.2 ⟨(i, j), by simpa using hij, by simpa using ⟨h1, h2, h3⟩⟩
  · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun q _ h => hDE ?_)]
    · exact Nat.zero_le _
    · exact h.1 ▸ h.2.1 ▸ inter_subset_left.trans subset_union_left

end PosetLaws.Mk
