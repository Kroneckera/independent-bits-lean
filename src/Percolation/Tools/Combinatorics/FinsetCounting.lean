/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting the points of a union of finite sets

Outline: `GUIDE.md` §10.4 (one arm per terminal of a block: the arm sets are disjoint).

* `Finset.pairwiseDisjoint_of_card_biUnion_eq`: if the union of finitely many finite sets has as
  many points as the sum of their sizes, the sets are pairwise disjoint (the converse of
  `Finset.card_biUnion`).
* `Finset.exists_eq_pair_of_mem`: a set with at most two elements that contains `a` is a pair
  `{a, b}`.
* `Function.Embedding.nonempty_fin_of_le_natCard`: a finite type with at least `n` elements contains
  `n` distinct points.
-/

@[expose] public section

namespace Finset

variable {ι α : Type*} [DecidableEq α]

/-- **Equality in the union bound**: if `#(⋃ i ∈ s, t i) = ∑ i ∈ s, #(t i)`, the sets `t i`,
`i ∈ s`, are pairwise disjoint. -/
theorem pairwiseDisjoint_of_card_biUnion_eq {s : Finset ι} {t : ι → Finset α}
    (h : (s.biUnion t).card = ∑ i ∈ s, (t i).card) : (s : Set ι).PairwiseDisjoint t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha] at h
    have h₁ := card_union_add_card_inter (t a) (s.biUnion t)
    have h₂ : (s.biUnion t).card ≤ ∑ i ∈ s, (t i).card := card_biUnion_le
    have hI : Disjoint (t a) (s.biUnion t) :=
      disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 (by omega))
    rw [coe_insert, Set.pairwiseDisjoint_insert]
    exact ⟨ih (by omega), fun j hj _ => hI.mono_right (subset_biUnion_of_mem t hj)⟩

/-- A member of a set with at most two elements has a partner. -/
theorem exists_eq_pair_of_mem {s : Finset α} {a : α} (ha : a ∈ s) (hs : s.card ≤ 2) :
    ∃ b, s = {a, b} := by
  have h1 : (s.erase a).card ≤ 1 := by
    rw [card_erase_of_mem ha]
    omega
  rcases (s.erase a).eq_empty_or_nonempty with h | ⟨b, hb⟩
  · exact ⟨a, by rw [← insert_erase ha, h, pair_eq_singleton, insert_empty_eq]⟩
  · refine ⟨b, ?_⟩
    rw [← insert_erase ha, eq_singleton_iff_unique_mem.2
      ⟨hb, fun c hc => card_le_one.1 h1 c hc b hb⟩]

end Finset

/-- A finite type with at least `n` elements contains `n` distinct points. -/
theorem Function.Embedding.nonempty_fin_of_le_natCard {T : Type*} [Finite T] {n : ℕ}
    (h : n ≤ Nat.card T) : Nonempty (Fin n ↪ T) := by
  have := Fintype.ofFinite T
  exact Function.Embedding.nonempty_of_card_le
    (by rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card])
