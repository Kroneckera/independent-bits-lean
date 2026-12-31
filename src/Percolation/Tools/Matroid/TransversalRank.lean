/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Combinatorics.Hall.Basic
public import Percolation.Tools.Matroid.RankFunction

/-!
# The transversal rank of a family of finite sets

Mathlib-only tool. Outline: `GUIDE.md` §1.7.

For a family `N : E → Finset R` of finite sets, the transversal rank of a finite set `A` of indices
is the largest number of indices in `A` that have distinct representatives.

* `transversalRank N A` is defined by the formula of König and Ore, as the minimum of
  `#(⋃ e ∈ J, N e) + #(A \ J)` over `J ⊆ A`.
* `RankFunction.transversal N` is the transversal rank as a rank function of a matroid.
* `le_transversalRank_iff`: by Hall's theorem, `n ≤ transversalRank N A` exactly when `n` elements
  of `A` have distinct representatives.
* `le_transversalRank_image_iff`: the same for the family of the sets `S i`, `i : ι`, in which equal
  sets with different indices count as different.
* `exists_transversalRank_image_eq`: for such a family the minimum in the formula of König and Ore
  is attained at a set of indices.
-/

@[expose] public section

open Finset

namespace Percolation

variable {E R : Type*} [DecidableEq E] [DecidableEq R]

/-- The transversal rank of the finite set `A` of indices of the family `N` of finite sets: the
minimum of `#(⋃ e ∈ J, N e) + #(A \ J)` over `J ⊆ A`. By `le_transversalRank_iff` it is the largest
number of indices in `A` that have distinct representatives. -/
def transversalRank (N : E → Finset R) (A : Finset E) : ℕ :=
  A.powerset.inf' (powerset_nonempty A) fun J => #(J.biUnion N) + #(A \ J)

/-- The transversal rank is at least `n` when all terms of the minimum are. -/
theorem le_transversalRank_iff_forall {N : E → Finset R} {A : Finset E} {n : ℕ} :
    n ≤ transversalRank N A ↔ ∀ J ⊆ A, n ≤ #(J.biUnion N) + #(A \ J) := by
  rw [transversalRank, le_inf'_iff]
  simp only [mem_powerset]

/-- The transversal rank is at most every term of the minimum. -/
theorem transversalRank_le (N : E → Finset R) {A J : Finset E} (h : J ⊆ A) :
    transversalRank N A ≤ #(J.biUnion N) + #(A \ J) :=
  le_transversalRank_iff_forall.1 le_rfl J h

/-- The minimum that defines the transversal rank is attained. -/
theorem exists_transversalRank_eq (N : E → Finset R) (A : Finset E) :
    ∃ J ⊆ A, transversalRank N A = #(J.biUnion N) + #(A \ J) := by
  obtain ⟨J, hJ, h⟩ := A.powerset.exists_mem_eq_inf' (powerset_nonempty A)
    fun J => #(J.biUnion N) + #(A \ J)
  exact ⟨J, mem_powerset.1 hJ, h⟩

/-- **The transversal rank is the rank function of a matroid.** -/
def RankFunction.transversal (N : E → Finset R) : RankFunction E where
  rk := transversalRank N
  rk_empty := Nat.le_zero.1 (transversalRank_le N subset_rfl)
  mono A B hAB := by
    obtain ⟨J, -, h⟩ := exists_transversalRank_eq N B
    rw [h]
    refine (transversalRank_le N (inter_subset_right (s₁ := J))).trans ?_
    refine Nat.add_le_add (card_le_card (biUnion_subset_biUnion_of_subset_left _ inter_subset_left))
      (card_le_card fun e he => ?_)
    rw [mem_sdiff, mem_inter] at he
    exact mem_sdiff.2 ⟨hAB he.1, fun hJ => he.2 ⟨hJ, he.1⟩⟩
  rk_insert_le e A := by
    obtain ⟨J, hJ, h⟩ := exists_transversalRank_eq N A
    rw [h, add_assoc]
    refine (transversalRank_le N (hJ.trans (subset_insert e A))).trans ?_
    gcongr
    refine (card_le_card fun x hx => ?_).trans (card_insert_le e (A \ J))
    rw [mem_sdiff, mem_insert] at hx
    exact mem_insert.2 (hx.1.imp_right fun h => mem_sdiff.2 ⟨h, hx.2⟩)
  submodular A B := by
    obtain ⟨J, hJ, hA⟩ := exists_transversalRank_eq N A
    obtain ⟨K, hK, hB⟩ := exists_transversalRank_eq N B
    have h1 := transversalRank_le N (union_subset_union hJ hK)
    have h2 := transversalRank_le N (inter_subset_inter hJ hK)
    have h3 : #((J ∪ K).biUnion N) + #((J ∩ K).biUnion N) ≤ #(J.biUnion N) + #(K.biUnion N) := by
      rw [← card_union_add_card_inter (J.biUnion N), union_biUnion]
      gcongr
      exact subset_inter (biUnion_subset_biUnion_of_subset_left _ inter_subset_left)
        (biUnion_subset_biUnion_of_subset_left _ inter_subset_right)
    have h4 := card_union_add_card_inter A B
    have h5 := card_union_add_card_inter J K
    rw [card_sdiff_of_subset (union_subset_union hJ hK)] at h1
    rw [card_sdiff_of_subset (inter_subset_inter hJ hK)] at h2
    rw [card_sdiff_of_subset hJ] at hA
    rw [card_sdiff_of_subset hK] at hB
    have := card_le_card hJ
    have := card_le_card hK
    have := card_le_card (union_subset_union hJ hK)
    have := card_le_card (inter_subset_inter hJ hK)
    omega

/-- The value of `RankFunction.transversal`. -/
@[simp]
theorem RankFunction.transversal_rk (N : E → Finset R) (A : Finset E) :
    (RankFunction.transversal N).rk A = transversalRank N A :=
  rfl

/-- A family of distinct representatives of elements of `A` is not larger than the transversal rank
of `A`. -/
theorem card_le_transversalRank {N : E → Finset R} {A : Finset E} {J : Type*} [Fintype J]
    (e : J ↪ E) (r : J ↪ R) (h : ∀ j, e j ∈ A ∧ r j ∈ N (e j)) :
    Fintype.card J ≤ transversalRank N A := by
  classical
  refine le_transversalRank_iff_forall.2 fun K _ => ?_
  rw [← card_univ, ← card_filter_add_card_filter_not fun j => e j ∈ K]
  refine Nat.add_le_add (card_le_card_of_injOn r (fun j hj => ?_) r.injective.injOn)
    (card_le_card_of_injOn e (fun j hj => ?_) e.injective.injOn)
  · exact mem_biUnion.2 ⟨e j, (mem_filter.1 hj).2, (h j).2⟩
  · exact mem_sdiff.2 ⟨(h j).1, (mem_filter.1 hj).2⟩

/-- If the transversal rank of `A` is at least `n`, then the elements of `A` have distinct
representatives once `#A - n` additional elements are allowed as representatives of every one of
them. This is Hall's theorem for the enlarged family. -/
theorem exists_injective_disjSum_of_le_transversalRank {N : E → Finset R} {A : Finset E} {n : ℕ}
    (h : n ≤ transversalRank N A) :
    ∃ f : A → R ⊕ Fin (#A - n), Function.Injective f ∧ ∀ a : A, f a ∈ (N a).disjSum univ := by
  rw [le_transversalRank_iff_forall] at h
  refine (all_card_le_biUnion_card_iff_exists_injective
    fun a : A => (N a).disjSum (univ : Finset (Fin (#A - n)))).1 fun K => ?_
  rcases K.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  have hK : K.map (.subtype _) ⊆ A := map_subtype_subset K
  have h1 := h _ hK
  rw [card_sdiff_of_subset hK, card_map] at h1
  have h2 : #K ≤ #A := by simpa using card_le_card hK
  have h3 : ((K.map (.subtype _)).biUnion N).disjSum (univ : Finset (Fin (#A - n))) ⊆
      K.biUnion fun a : A => (N a).disjSum univ := by
    rintro (r | d) hx
    · obtain ⟨x, hx, hr⟩ := mem_biUnion.1 (inl_mem_disjSum.1 hx)
      obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
      exact mem_biUnion.2 ⟨y, hy, inl_mem_disjSum.2 hr⟩
    · exact mem_biUnion.2 ⟨a, ha, inr_mem_disjSum.2 (mem_univ d)⟩
  have h4 := card_le_card h3
  rw [card_disjSum, card_univ, Fintype.card_fin] at h4
  omega

/-- **Hall's theorem with deficiency**: the transversal rank of `A` is at least `n` exactly when
`n` elements of `A` have distinct representatives in their sets. -/
theorem le_transversalRank_iff {N : E → Finset R} {A : Finset E} {n : ℕ} :
    n ≤ transversalRank N A ↔
      ∃ (e : Fin n ↪ E) (r : Fin n ↪ R), ∀ j, e j ∈ A ∧ r j ∈ N (e j) := by
  refine ⟨fun h => ?_, fun ⟨e, r, h⟩ => by simpa using card_le_transversalRank e r h⟩
  obtain ⟨f, hf, hfN⟩ := exists_injective_disjSum_of_le_transversalRank h
  -- at least `n` elements of `A` are not represented by one of the additional elements
  have h1 : Fintype.card {a : A // ¬(f a).isLeft} ≤ #A - n := by
    refine (Fintype.card_le_of_injective (fun a => (f a.val).getRight (by simpa using a.property))
      fun a b hab => Subtype.ext (hf ?_)).trans_eq (Fintype.card_fin _)
    exact (Sum.inr_getRight _ _).symm.trans ((congrArg Sum.inr hab).trans (Sum.inr_getRight _ _))
  have h2 : Fintype.card (Fin n) ≤ Fintype.card {a : A // (f a).isLeft} := by
    have h3 := Fintype.card_subtype_compl fun a : A => (f a).isLeft = true
    have h4 := h.trans (transversalRank_le N (empty_subset A))
    rw [Fintype.card_coe] at h3
    rw [biUnion_empty, card_empty, sdiff_empty, zero_add] at h4
    rw [Fintype.card_fin]
    omega
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le h2
  choose r hr using fun j => Sum.isLeft_iff.1 (c j).property
  refine ⟨⟨fun j => (c j).val, fun i j hij => c.injective (Subtype.ext (Subtype.ext hij))⟩,
    ⟨r, fun i j hij => c.injective (Subtype.ext (hf ?_))⟩, fun j => ⟨(c j).val.property, ?_⟩⟩
  · rw [hr, hr, hij]
  · have h3 := hfN (c j).val
    rw [hr] at h3
    exact inl_mem_disjSum.1 h3

/-- The transversal rank of the family of the sets `S i`, in which equal sets with different indices
count as different: it is at least `n` exactly when `n` indices have distinct representatives. -/
theorem le_transversalRank_image_iff {ι : Type*} [DecidableEq ι] [Fintype ι] {S : ι → Finset R}
    {n : ℕ} : n ≤ transversalRank Prod.snd (univ.image fun i => (i, S i)) ↔
      ∃ (i : Fin n ↪ ι) (r : Fin n ↪ R), ∀ j, r j ∈ S (i j) := by
  have hS : ∀ {x : ι × Finset R}, x ∈ univ.image (fun i => (i, S i)) → S x.1 = x.2 := by
    rintro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    rfl
  rw [le_transversalRank_iff]
  constructor
  · rintro ⟨e, r, h⟩
    refine ⟨⟨fun j => (e j).1, fun i j hij => e.injective (Prod.ext hij ?_)⟩, r, fun j => ?_⟩
    · rw [← hS (h i).1, ← hS (h j).1]
      exact congrArg S hij
    · exact (hS (h j).1).symm ▸ (h j).2
  · rintro ⟨i, r, h⟩
    exact ⟨⟨fun j => (i j, S (i j)), fun a b hab => i.injective (congrArg Prod.fst hab)⟩, r,
      fun j => ⟨mem_image_of_mem _ (mem_univ _), h j⟩⟩

/-! ### The minimum formula for families indexed by a finite type -/

/-- The minimum in the formula of König and Ore is attained, for the family of the sets `S i`
indexed by a finite type. -/
theorem exists_transversalRank_image_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ι → Finset R) :
    ∃ D : Finset ι,
      transversalRank Prod.snd (univ.image fun i => (i, S i)) = #(D.biUnion S) + #(univ \ D) := by
  obtain ⟨J, hJ, heq⟩ := exists_transversalRank_eq Prod.snd (univ.image fun i => (i, S i))
  have hmem : ∀ x ∈ J, x.2 = S x.1 := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 (hJ hx)
    rfl
  have hB : J.biUnion Prod.snd = (J.image Prod.fst).biUnion S := by
    ext r
    simp only [mem_biUnion, mem_image]
    constructor
    · rintro ⟨x, hx, hr⟩
      exact ⟨x.1, ⟨x, hx, rfl⟩, by rwa [← hmem x hx]⟩
    · rintro ⟨i, ⟨x, hx, rfl⟩, hr⟩
      exact ⟨x, hx, by rwa [hmem x hx]⟩
  have hc : #(univ \ J.image Prod.fst) = #((univ.image fun i => (i, S i)) \ J) := by
    refine card_bij (fun i _ => (i, S i)) ?_ ?_ ?_
    · intro i hi
      have hi' : i ∉ J.image Prod.fst := by simpa using hi
      rw [mem_sdiff]
      exact ⟨mem_image_of_mem _ (mem_univ i), fun hJi => hi' (mem_image_of_mem _ hJi)⟩
    · intro i _ j _ h
      exact congrArg Prod.fst h
    · intro x hx
      rw [mem_sdiff] at hx
      obtain ⟨hx1, hxJ⟩ := hx
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx1
      refine ⟨i, ?_, rfl⟩
      rw [mem_sdiff]
      refine ⟨mem_univ i, fun hiD => hxJ ?_⟩
      obtain ⟨y, hy, hyi⟩ := mem_image.1 hiD
      have hyeq : (i, S i) = y := by
        rw [← hyi]
        exact Prod.ext rfl (hmem y hy).symm
      rw [hyeq]
      exact hy
  refine ⟨J.image Prod.fst, ?_⟩
  rw [heq, hB, hc]

end Percolation
