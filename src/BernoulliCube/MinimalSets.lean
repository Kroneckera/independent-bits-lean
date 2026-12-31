/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.OpenWeight
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Minimal members of an increasing event

Outline: `GUIDE.md` §15.

A configuration is its set of open coordinates. `minimalSets A` is the finite set of the minimal
sets `U` such that the event `A` occurs when exactly the coordinates in `U` are open, and
`minimalWeight l A` is the sum of their weights `∏ i ∈ U, l i`, that is, the part of the generating
function `openWeight l A` that belongs to the minimal members. Every member of an increasing event
contains a minimal one (`exists_minimalSets_subset`). So the other members, `nonminimalSets A`, are
a minimal set and at least one more coordinate, and for nonnegative weights they weigh at most
`minimalWeight l A * (∏ i, (1 + l i) - 1)` (`sum_nonminimalSets_le`). The members with exactly one
more coordinate, `coverSets A`, are counted separately in `sum_nonminimalSets_le_add`: the others
weigh at most `minimalWeight l A * (∏ i, (1 + l i) - 1 - ∑ i, l i)`.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Set (ι → Bool)} {U : Finset ι} {l : ι → ℝ}

open Classical in
/-- The minimal sets `U` of coordinates such that `A` occurs when exactly the coordinates in `U`
are open. -/
noncomputable def minimalSets (A : Set (ι → Bool)) : Finset (Finset ι) :=
  {U | Minimal (fun V => onesPoint V ∈ A) U}

/-- Membership in the minimal sets of an event. -/
theorem mem_minimalSets : U ∈ minimalSets A ↔ Minimal (fun V => onesPoint V ∈ A) U := by
  classical
  rw [minimalSets, mem_filter_univ]

open Classical in
/-- The sets `U` of coordinates such that `A` occurs when exactly the coordinates in `U` are open,
but which are not minimal with this property. -/
noncomputable def nonminimalSets (A : Set (ι → Bool)) : Finset (Finset ι) :=
  {U | onesPoint U ∈ A ∧ U ∉ minimalSets A}

/-- Membership in the sets that are not minimal. -/
theorem mem_nonminimalSets : U ∈ nonminimalSets A ↔ onesPoint U ∈ A ∧ U ∉ minimalSets A := by
  classical
  rw [nonminimalSets, mem_filter_univ]

/-- The sets that consist of a minimal set of `A` and one more coordinate. -/
noncomputable def coverSets (A : Set (ι → Bool)) : Finset (Finset ι) :=
  (minimalSets A).biUnion fun U => Uᶜ.image fun i => insert i U

/-- Membership in the sets with one coordinate more than a minimal set. -/
theorem mem_coverSets {W : Finset ι} :
    W ∈ coverSets A ↔ ∃ U ∈ minimalSets A, ∃ i ∉ U, insert i U = W := by
  simp [coverSets]

/-- The sum of the weights `∏ i ∈ U, l i` of the minimal sets of an event. -/
noncomputable def minimalWeight (l : ι → ℝ) (A : Set (ι → Bool)) : ℝ :=
  ∑ U ∈ minimalSets A, ∏ i ∈ U, l i

/-- Unfolding of `minimalWeight`. -/
theorem minimalWeight_def (l : ι → ℝ) (A : Set (ι → Bool)) :
    minimalWeight l A = ∑ U ∈ minimalSets A, ∏ i ∈ U, l i :=
  rfl

/-- The weight of the minimal sets is nonnegative for nonnegative weights. -/
theorem minimalWeight_nonneg (hl : ∀ i, 0 ≤ l i) (A : Set (ι → Bool)) : 0 ≤ minimalWeight l A :=
  sum_nonneg fun _ _ => prod_nonneg fun i _ => hl i

/-- Every member of an event contains a minimal one. -/
theorem exists_minimalSets_subset (hU : onesPoint U ∈ A) : ∃ V ∈ minimalSets A, V ⊆ U := by
  obtain ⟨V, hVU, hV⟩ := (Set.toFinite {V : Finset ι | onesPoint V ∈ A}).exists_le_minimal hU
  exact ⟨V, mem_minimalSets.2 hV, hVU⟩

/-- The minimal sets of a nonempty event have a positive weight, for positive weights of the
coordinates. -/
theorem minimalWeight_pos (hl : ∀ i, 0 < l i) (hA : A.Nonempty) : 0 < minimalWeight l A := by
  obtain ⟨x, hx⟩ := hA
  rw [← (openSetEquiv ι).symm_apply_apply x, openSetEquiv_symm_apply] at hx
  obtain ⟨V, hV, -⟩ := exists_minimalSets_subset hx
  exact sum_pos (fun U _ => prod_pos fun i _ => hl i) ⟨V, hV⟩

/-- The generating function of an event is the weight of the minimal sets and the weight of the
others. -/
theorem openWeight_eq_minimalWeight_add (l : ι → ℝ) (A : Set (ι → Bool)) :
    openWeight l A = minimalWeight l A + ∑ U ∈ nonminimalSets A, ∏ i ∈ U, l i := by
  classical
  rw [openWeight_eq_sum_finset, ← sum_filter_add_sum_filter_not _ (· ∈ minimalSets A),
    minimalWeight, filter_filter, filter_filter, nonminimalSets]
  congr 1
  refine sum_congr (ext fun U => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  exact fun hU => (mem_minimalSets.1 hU).prop

/-- A bound for the weight of members of an event: if every set of `S` is the disjoint union of a
minimal set and a set in `R`, then `S` weighs at most as much as the minimal sets times the weight
of `R`. -/
theorem sum_le_minimalWeight_mul (hl : ∀ i, 0 ≤ l i) {S R : Finset (Finset ι)}
    (h : ∀ U ∈ S, ∃ V ∈ minimalSets A, V ⊆ U ∧ U \ V ∈ R) :
    ∑ U ∈ S, ∏ i ∈ U, l i ≤ minimalWeight l A * ∑ V ∈ R, ∏ i ∈ V, l i := by
  choose! V hV hVU hR using h
  rw [minimalWeight, sum_mul_sum, ← sum_product']
  refine sum_le_sum_of_injOn (fun U => (V U, U \ V U)) (fun U hU U' hU' h => ?_)
    (image_subset_iff.2 fun U hU => mem_product.2 ⟨hV U hU, hR U hU⟩) (fun U hU => ?_)
    fun p _ _ => mul_nonneg (prod_nonneg fun i _ => hl i) (prod_nonneg fun i _ => hl i)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [← union_sdiff_of_subset (hVU U hU), h2, h1, union_sdiff_of_subset (hVU U' hU')]
  · exact ((prod_sdiff (hVU U hU)).symm.trans (mul_comm _ _)).le

/-- The sets that are not minimal weigh at most `∏ i, (1 + l i) - 1` times as much as the minimal
sets. -/
theorem sum_nonminimalSets_le (hl : ∀ i, 0 ≤ l i) (A : Set (ι → Bool)) :
    ∑ U ∈ nonminimalSets A, ∏ i ∈ U, l i ≤ minimalWeight l A * (∏ i, (1 + l i) - 1) := by
  have h : ∏ i, (1 + l i) - 1 = ∑ V ∈ (univ : Finset (Finset ι)).erase ∅, ∏ i ∈ V, l i := by
    rw [prod_one_add, powerset_univ, ← sum_erase_add _ _ (mem_univ ∅), prod_empty,
      add_sub_cancel_right]
  rw [h]
  refine sum_le_minimalWeight_mul hl fun U hU => ?_
  obtain ⟨hU, hU'⟩ := mem_nonminimalSets.1 hU
  obtain ⟨V, hV, hVU⟩ := exists_minimalSets_subset hU
  refine ⟨V, hV, hVU, mem_erase.2 ⟨fun h => hU' ?_, mem_univ _⟩⟩
  rwa [subset_antisymm (sdiff_eq_empty_iff_subset.1 h) hVU]

/-- The sets that are neither minimal nor consist of a minimal set and one more coordinate weigh at
most `∏ i, (1 + l i) - 1 - ∑ i, l i` times as much as the minimal sets. -/
theorem sum_nonminimalSets_le_add (hl : ∀ i, 0 ≤ l i) (A : Set (ι → Bool)) :
    ∑ U ∈ nonminimalSets A, ∏ i ∈ U, l i ≤ ∑ U ∈ coverSets A, ∏ i ∈ U, l i +
      minimalWeight l A * (∏ i, (1 + l i) - 1 - ∑ i, l i) := by
  have h : ∏ i, (1 + l i) - 1 - ∑ i, l i =
      ∑ V : Finset ι with 2 ≤ #V, ∏ i ∈ V, l i := by
    have h1 : ({V : Finset ι | ¬2 ≤ #V} : Finset _) = insert ∅ (univ.image singleton) := by
      ext V
      rw [mem_filter_univ, not_le, Nat.lt_succ_iff, Nat.le_one_iff_eq_zero_or_eq_one, card_eq_zero,
        card_eq_one]
      simp [eq_comm]
    rw [prod_one_add, powerset_univ, ← sum_filter_add_sum_filter_not univ (2 ≤ #·), h1,
      sum_insert (by simp), sum_image fun i _ j _ h => singleton_injective h]
    simp only [prod_empty, prod_singleton]
    ring
  rw [h, ← sum_filter_add_sum_filter_not (nonminimalSets A) (· ∈ coverSets A)]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg (fun U hU => (mem_filter.1 hU).2)
    fun U _ _ => prod_nonneg fun i _ => hl i) (sum_le_minimalWeight_mul hl fun U hU => ?_)
  obtain ⟨hU, hU'⟩ := mem_filter.1 hU
  obtain ⟨hU, hUm⟩ := mem_nonminimalSets.1 hU
  obtain ⟨V, hV, hVU⟩ := exists_minimalSets_subset hU
  refine ⟨V, hV, hVU, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
  by_contra! hlt
  obtain h0 | h1 : #(U \ V) = 0 ∨ #(U \ V) = 1 := by lia
  · refine hUm ?_
    rwa [subset_antisymm (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h0)) hVU]
  · obtain ⟨i, hi⟩ := card_eq_one.1 h1
    have hi' : i ∈ U \ V := hi ▸ mem_singleton_self i
    refine hU' (mem_coverSets.2 ⟨V, hV, i, (mem_sdiff.1 hi').2, ?_⟩)
    rw [← sdiff_union_of_subset hVU, hi, insert_eq]

end BernoulliCube
