/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Basic.Real.Basic
public import Percolation.Tools.Order.SetoidLattice

/-!
# Free classes of a partition

Outline: `GUIDE.md` §5.6.

Let `r` be a partition of a type, and let `S` (the *marked* points) and `A` (the *red* points) be
finite sets.

* `Setoid.Apart r U T`: no point of `U` is equivalent to a point of `T`.
* `Setoid.freeClasses r S A`: the classes that meet `S` and do not meet `A`.
* `Setoid.freeWeight r S A = 2 ^ b`, where `b` is the number of free classes. It counts the
  colourings of `S` by red and blue for which `A` is red and every class has one colour
  (`Setoid.freeWeight_eq_card`; Edwards and Sokal's coupling is the source of this weight).

The other lemmas say how the weight changes when a point is added to `S` or to `A`
(`Setoid.freeWeight_insert_left`, `Setoid.freeWeight_insert_right_of_rel`), and when a block that
meets `A` is joined (`Setoid.freeWeight_sup_block`): joining a block to `A` has the same effect as
the addition of its points to `A`.
-/

@[expose] public section

open Finset

namespace Setoid

variable {α : Type*} {r : Setoid α} {S T U A B : Finset α} {x y : α}

/-! ### Separated sets -/

/-- The sets `U` and `T` are apart in the partition `r`: no point of `U` is equivalent to a point
of `T`. -/
def Apart (r : Setoid α) (U T : Finset α) : Prop :=
  ∀ u ∈ U, ∀ t ∈ T, ¬r u t

/-- Unfolding of `Setoid.Apart`. -/
theorem apart_def : r.Apart U T ↔ ∀ u ∈ U, ∀ t ∈ T, ¬r u t :=
  Iff.rfl

/-- To be apart is a symmetric relation. -/
theorem apart_comm : r.Apart U T ↔ r.Apart T U :=
  ⟨fun h t ht u hu hr => h u hu t ht (r.symm' hr), fun h u hu t ht hr => h t ht u hu (r.symm' hr)⟩

/-- Smaller sets are apart when larger ones are. -/
theorem Apart.mono (h : r.Apart U T) (hS : S ⊆ U) (hA : A ⊆ T) : r.Apart S A :=
  fun s hs a ha => h s (hS hs) a (hA ha)

/-- The empty set is apart from every set. -/
@[simp]
theorem apart_empty_left : r.Apart ∅ T :=
  fun _ hu => absurd hu (notMem_empty _)

variable [DecidableEq α]

/-- `insert x U` and `T` are apart when `{x}` and `T` are, and `U` and `T` are. -/
theorem apart_insert_left : r.Apart (insert x U) T ↔ (∀ t ∈ T, ¬r x t) ∧ r.Apart U T :=
  forall_mem_insert _ _ _

/-- `U` and `insert x T` are apart when `U` and `{x}` are, and `U` and `T` are. -/
theorem apart_insert_right : r.Apart U (insert x T) ↔ (∀ u ∈ U, ¬r u x) ∧ r.Apart U T := by
  simp only [Apart, forall_mem_insert, forall_and]

/-- `U ∪ B` and `T` are apart when `U` and `T` are, and `B` and `T` are. -/
theorem apart_union_left : r.Apart (U ∪ B) T ↔ r.Apart U T ∧ r.Apart B T := by
  simp only [Apart, mem_union, or_imp, forall_and]

/-- `U` and `T ∪ B` are apart when `U` and `T` are, and `U` and `B` are. -/
theorem apart_union_right : r.Apart U (T ∪ B) ↔ r.Apart U T ∧ r.Apart U B := by
  simp only [Apart, mem_union, or_imp, forall_and]

/-- **A block joined to `U`** acts on `U` as the addition of its points. -/
theorem apart_sup_block (hU : ¬Disjoint B U) :
    (r ⊔ block (B : Set α)).Apart U T ↔ r.Apart (U ∪ B) T := by
  obtain ⟨z, hzB, hzU⟩ := not_disjoint_iff.1 hU
  simp only [Apart, sup_block_iff, mem_coe]
  refine ⟨fun h u hu t ht hr => ?_, fun h u hu t ht hr => ?_⟩
  · rcases mem_union.1 hu with hu | hu
    · exact h u hu t ht (.inl hr)
    · exact h z hzU t ht (.inr ⟨⟨z, hzB, r.refl' z⟩, u, hu, hr⟩)
  · rcases hr with hr | ⟨-, b, hb, hbt⟩
    · exact h u (mem_union_left _ hu) t ht hr
    · exact h b (mem_union_right _ hb) t ht hbt

omit [DecidableEq α] in
/-- A point that is equivalent only to itself is apart from a set that does not contain it. -/
theorem forall_not_rel_of_notMem (hx : ∀ z, r x z → x = z) (hT : x ∉ T) : ∀ t ∈ T, ¬r x t :=
  fun _ ht h => hT (hx _ h ▸ ht)

/-! ### Free classes -/

omit [DecidableEq α] in
open Classical in
/-- The free classes: the classes of `r` that meet `S` and do not meet `A`. -/
noncomputable def freeClasses (r : Setoid α) (S A : Finset α) : Finset (Set α) :=
  {s ∈ S | ∀ a ∈ A, ¬r s a}.image fun s => {v | r s v}

omit [DecidableEq α] in
/-- A set is a free class when it is the class of a point of `S` that is apart from `A`. -/
theorem mem_freeClasses {C : Set α} :
    C ∈ r.freeClasses S A ↔ ∃ s ∈ S, (∀ a ∈ A, ¬r s a) ∧ {v | r s v} = C := by
  classical
  simp only [freeClasses, mem_image, mem_filter, and_assoc]

omit [DecidableEq α] in
/-- Equivalent points have the same class. -/
theorem setOf_rel_eq_iff : {v | r x v} = {v | r y v} ↔ r x y :=
  ⟨fun h => h.symm.subset (r.refl' y), fun h => Set.ext fun _ =>
    ⟨r.trans' (r.symm' h), r.trans' h⟩⟩

omit [DecidableEq α] in
/-- The weight `2 ^ b`, where `b` is the number of the classes of `r` that meet `S` and do not
meet `A`. -/
noncomputable def freeWeight (r : Setoid α) (S A : Finset α) : ℝ :=
  2 ^ #(r.freeClasses S A)

omit [DecidableEq α] in
/-- Unfolding of `Setoid.freeWeight`. -/
theorem freeWeight_def : r.freeWeight S A = 2 ^ #(r.freeClasses S A) :=
  rfl

omit [DecidableEq α] in
/-- The weight is at least one. -/
theorem one_le_freeWeight : 1 ≤ r.freeWeight S A :=
  one_le_pow₀ one_le_two

omit [DecidableEq α] in
/-- The weight is positive. -/
theorem freeWeight_pos : 0 < r.freeWeight S A :=
  one_pos.trans_le one_le_freeWeight

omit [DecidableEq α] in
/-- Without marked points the weight is one. -/
@[simp]
theorem freeWeight_empty_left : r.freeWeight ∅ A = 1 := by
  simp [freeWeight, freeClasses]

omit [DecidableEq α] in
/-- The weight does not increase when red points are added. -/
theorem freeWeight_anti_right (h : A ⊆ B) : r.freeWeight S B ≤ r.freeWeight S A :=
  pow_le_pow_right₀ one_le_two <| card_le_card fun _ hC =>
    let ⟨s, hs, hsB, hsC⟩ := mem_freeClasses.1 hC
    mem_freeClasses.2 ⟨s, hs, fun a ha => hsB a (h ha), hsC⟩

omit [DecidableEq α] in
/-- The weight depends only on which marked points are apart from the red set. -/
theorem freeWeight_congr_right (h : ∀ s ∈ S, (∀ a ∈ A, ¬r s a) ↔ ∀ b ∈ B, ¬r s b) :
    r.freeWeight S A = r.freeWeight S B := by
  classical
  rw [freeWeight, freeWeight, freeClasses, freeClasses, filter_congr h]

/-- Red points that are apart from `S` do not change the weight. -/
theorem freeWeight_union_right_of_apart (h : r.Apart S B) :
    r.freeWeight S (A ∪ B) = r.freeWeight S A :=
  freeWeight_congr_right fun s hs => by
    simp only [mem_union, or_imp, forall_and, and_iff_left_iff_imp]
    exact fun _ => h s hs

/-- A new red point that is apart from `S` does not change the weight. -/
theorem freeWeight_insert_right_of_apart (h : ∀ s ∈ S, ¬r s x) :
    r.freeWeight S (insert x A) = r.freeWeight S A :=
  freeWeight_congr_right fun s hs => by
    rw [forall_mem_insert, and_iff_right (h s hs)]

/-- A new red point that is equivalent to a red point does not change the weight. -/
theorem freeWeight_insert_right_of_rel (hy : y ∈ A) (h : r x y) :
    r.freeWeight S (insert x A) = r.freeWeight S A :=
  freeWeight_congr_right fun s _ => by
    rw [forall_mem_insert, and_iff_right_of_imp]
    exact fun hs hsx => hs y hy (r.trans' hsx h)

/-- A new marked point that is equivalent to a red point does not change the weight. -/
theorem freeWeight_insert_left_of_rel (hy : y ∈ A) (h : r x y) :
    r.freeWeight (insert x S) A = r.freeWeight S A := by
  classical
  rw [freeWeight, freeWeight, freeClasses, freeClasses, filter_insert,
    ite_eq_right fun hx => hx y hy h]

/-- **A new marked point that is apart from the red set.** Its class is free, so the weight is
twice the weight in which the new point is red. -/
theorem freeWeight_insert_left (h : ∀ a ∈ A, ¬r x a) :
    r.freeWeight (insert x S) A = 2 * r.freeWeight S (insert x A) := by
  classical
  have hx : {v | r x v} ∉ r.freeClasses S (insert x A) := fun hC => by
    obtain ⟨s, -, hsA, hsC⟩ := mem_freeClasses.1 hC
    exact hsA x (mem_insert_self x A) (setOf_rel_eq_iff.1 hsC)
  have hC : r.freeClasses (insert x S) A = insert {v | r x v} (r.freeClasses S (insert x A)) := by
    ext C
    simp only [mem_insert, mem_freeClasses]
    constructor
    · rintro ⟨s, rfl | hs, hsA, rfl⟩
      · exact .inl rfl
      · by_cases hsx : r s x
        · exact .inl (setOf_rel_eq_iff.2 hsx)
        · exact .inr ⟨s, hs, by simpa [hsx] using hsA, rfl⟩
    · rintro (rfl | ⟨s, hs, hsA, rfl⟩)
      · exact ⟨x, .inl rfl, h, rfl⟩
      · exact ⟨s, .inr hs, fun a ha => hsA a (.inr ha), rfl⟩
  rw [freeWeight, freeWeight, hC, card_insert_of_notMem hx, pow_succ']

/-- One new red point at most halves the weight. -/
theorem freeWeight_le_two_mul : r.freeWeight S A ≤ 2 * r.freeWeight S (insert x A) := by
  by_cases h : ∀ a ∈ A, ¬r x a
  · rw [← freeWeight_insert_left h]
    refine pow_le_pow_right₀ one_le_two (card_le_card fun C hC => ?_)
    obtain ⟨s, hs, hsA⟩ := mem_freeClasses.1 hC
    exact mem_freeClasses.2 ⟨s, mem_insert_of_mem hs, hsA⟩
  · push Not at h
    obtain ⟨a, ha, hxa⟩ := h
    rw [freeWeight_insert_right_of_rel ha hxa]
    exact le_mul_of_one_le_left freeWeight_pos.le one_le_two

/-- **A block joined to the red set** acts on the weight as the addition of its points to the red
set. -/
theorem freeWeight_sup_block (hA : ¬Disjoint B A) :
    (r ⊔ block (B : Set α)).freeWeight S A = r.freeWeight S (A ∪ B) := by
  classical
  have hiff : ∀ s, (∀ a ∈ A, ¬(r ⊔ block (B : Set α)) s a) ↔ ∀ a ∈ A ∪ B, ¬r s a := fun s => by
    have h := apart_sup_block (r := r) (T := {s}) hA
    simp only [apart_comm (T := {s})] at h
    simpa only [Apart, mem_singleton, forall_eq] using h
  rw [freeWeight, freeWeight, freeClasses, freeClasses, filter_congr fun s _ => hiff s]
  refine congrArg (2 ^ #·) (image_congr fun s hs => Set.ext fun v => ?_)
  have hs' := (mem_filter.1 hs).2
  refine sup_block_iff.trans (or_iff_left ?_)
  rintro ⟨⟨b, hb, hsb⟩, -⟩
  exact hs' b (mem_union_right _ hb) hsb

/-! ### Colourings -/

/-- **The weight counts colourings.** A colouring of `S` is given by its blue part `B`. The weight
is the number of colourings for which no blue point is equivalent to a red point, where `A` is red
as well. -/
theorem freeWeight_eq_card (r : Setoid α) (S A : Finset α) [DecidablePred fun B : Finset α =>
    r.Apart B (S \ B ∪ A)] :
    r.freeWeight S A = #{B ∈ S.powerset | r.Apart B (S \ B ∪ A)} := by
  classical
  rw [freeWeight, ← Nat.cast_two, ← Nat.cast_pow, ← card_powerset, Nat.cast_inj]
  -- a set of free classes corresponds to the marked points in these classes
  refine (card_nbij' (fun B => B.image fun s => {v | r s v})
    (fun 𝒞 => {s ∈ S | {v | r s v} ∈ 𝒞}) ?_ ?_ ?_ ?_).symm
  · intro B hB
    obtain ⟨hBS, hB⟩ := mem_filter.1 hB
    refine mem_powerset.2 fun C hC => ?_
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hC
    exact mem_freeClasses.2 ⟨b, mem_powerset.1 hBS hb,
      fun a ha => hB b hb a (mem_union_right _ ha), rfl⟩
  · intro 𝒞 h𝒞
    have h𝒞 := mem_powerset.1 h𝒞
    refine mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), fun b hb c hc hbc => ?_⟩
    have hb := (mem_filter.1 hb).2
    rcases mem_union.1 hc with hc | hc
    · obtain ⟨hcS, hc⟩ := mem_sdiff.1 hc
      exact hc (mem_filter.2 ⟨hcS, by rwa [← setOf_rel_eq_iff.2 hbc]⟩)
    · obtain ⟨s, -, hsA, hs⟩ := mem_freeClasses.1 (h𝒞 hb)
      exact hsA c hc (r.trans' (setOf_rel_eq_iff.1 hs) hbc)
  · intro B hB
    obtain ⟨hBS, hB⟩ := mem_filter.1 hB
    ext s
    simp only [mem_filter, mem_image]
    refine ⟨fun ⟨hs, b, hb, hbs⟩ => ?_, fun hs => ⟨mem_powerset.1 hBS hs, s, hs, rfl⟩⟩
    by_contra hsB
    exact hB b hb s (mem_union_left _ (mem_sdiff.2 ⟨hs, hsB⟩)) (setOf_rel_eq_iff.1 hbs)
  · intro 𝒞 h𝒞
    ext C
    simp only [mem_filter, mem_image]
    refine ⟨fun ⟨s, ⟨_, hs⟩, hsC⟩ => hsC ▸ hs, fun hC => ?_⟩
    obtain ⟨s, hs, -, rfl⟩ := mem_freeClasses.1 (mem_powerset.1 h𝒞 hC)
    exact ⟨s, ⟨hs, hC⟩, rfl⟩

end Setoid
