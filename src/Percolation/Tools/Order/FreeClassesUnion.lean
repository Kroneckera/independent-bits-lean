/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Order.FreeClasses

/-!
# Free classes of a union and of an image

Outline: `GUIDE.md` §5.6. The weight `Setoid.freeWeight r S A = 2 ^ b` counts the classes of `r`
that meet `S` and do not meet `A`.

* `Setoid.freeWeight_union_left`: the weight of a union is the product of the weights if points of
  the two parts are equivalent only through `A`.
* `Setoid.freeWeight_image`: the weight of an image, for a map that keeps the relation.
* `Setoid.freeWeight_eq_two_mul_of_exists`: a class that meets `S` gives a factor `2` when its red
  point is removed.
-/

@[expose] public section

open Finset

namespace Setoid

variable {α β : Type*} {r : Setoid α} {S S' A : Finset α}

/-- If a point of `S` and a point of `S'` are equivalent only when they are equivalent to a red
point, the free classes of `S ∪ S'` are those of `S` and those of `S'`, without a common one. -/
theorem freeWeight_union_left [DecidableEq α]
    (h : ∀ s ∈ S, ∀ s' ∈ S', r s s' → ∃ a ∈ A, r s a) :
    r.freeWeight (S ∪ S') A = r.freeWeight S A * r.freeWeight S' A := by
  classical
  have hdisj : Disjoint (r.freeClasses S A) (r.freeClasses S' A) := by
    refine disjoint_left.2 fun C h1 h2 => ?_
    obtain ⟨s, hs, hsA, rfl⟩ := mem_freeClasses.1 h1
    obtain ⟨s', hs', -, he⟩ := mem_freeClasses.1 h2
    obtain ⟨a, ha, hsa⟩ := h s hs s' hs' (setOf_rel_eq_iff.1 he.symm)
    exact hsA a ha hsa
  rw [freeWeight_def, freeWeight_def, freeWeight_def, ← pow_add, ← card_union_of_disjoint hdisj]
  congr 2
  ext C
  simp only [mem_union, mem_freeClasses, or_and_right, exists_or]

/-- A map that keeps the relation keeps the free classes. -/
theorem freeWeight_image [DecidableEq β] {r' : Setoid β} {f : α → β} {A' : Finset β}
    (h : ∀ s ∈ S, ∀ s' ∈ S, r' (f s) (f s') ↔ r s s')
    (hA : ∀ s ∈ S, (∀ a ∈ A', ¬r' (f s) a) ↔ ∀ a ∈ A, ¬r s a) :
    r'.freeWeight (S.image f) A' = r.freeWeight S A := by
  classical
  rw [freeWeight_def, freeWeight_def]
  congr 1
  symm
  refine card_bij (fun C _ => {v | ∃ s ∈ S, s ∈ C ∧ r' (f s) v}) (fun C hC => ?_)
    (fun C hC D hD hCD => ?_) (fun C hC => ?_)
  · obtain ⟨s, hs, hsA, rfl⟩ := mem_freeClasses.1 hC
    refine mem_freeClasses.2 ⟨f s, mem_image_of_mem f hs, (hA s hs).2 hsA, Set.ext fun v => ?_⟩
    exact ⟨fun hv => ⟨s, hs, r.refl' s, hv⟩, fun ⟨s', hs', hss', hv⟩ =>
      r'.trans' ((h s hs s' hs').2 hss') hv⟩
  · obtain ⟨s, hs, -, rfl⟩ := mem_freeClasses.1 hC
    obtain ⟨t, ht, -, rfl⟩ := mem_freeClasses.1 hD
    have hs' : f s ∈ {v | ∃ s' ∈ S, s' ∈ {v | r t v} ∧ r' (f s') v} :=
      hCD ▸ ⟨s, hs, r.refl' s, r'.refl' _⟩
    obtain ⟨s', hs', hts', h'⟩ := hs'
    exact setOf_rel_eq_iff.2 (r.symm' (r.trans' hts' ((h s' hs' s hs).1 h')))
  · obtain ⟨_, hs', hsA, rfl⟩ := mem_freeClasses.1 hC
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hs'
    refine ⟨{v | r s v}, mem_freeClasses.2 ⟨s, hs, (hA s hs).1 hsA, rfl⟩, Set.ext fun v => ?_⟩
    exact ⟨fun ⟨s', hs', hss', hv⟩ => r'.trans' ((h s hs s' hs').2 hss') hv,
      fun hv => ⟨s, hs, r.refl' s, hv⟩⟩

/-- If `x` is equivalent to a point of `S`, one more class of `S` is free when `x` is not red. -/
theorem freeWeight_eq_two_mul_of_exists {x : α} (hx : ∃ s ∈ S, r x s) :
    r.freeWeight S ∅ = 2 * r.freeWeight S {x} := by
  classical
  obtain ⟨s, hs, hxs⟩ := hx
  rw [← insert_empty_eq x, ← freeWeight_insert_left (by simp), freeWeight_def, freeWeight_def]
  congr 2
  ext C
  simp only [mem_freeClasses, mem_insert, notMem_empty, IsEmpty.forall_iff, implies_true, true_and,
    exists_eq_or_imp, iff_or_self]
  rintro rfl
  exact ⟨s, hs, (setOf_rel_eq_iff.2 hxs).symm⟩

/-- If `x` is not equivalent to a point of `S`, it does not matter whether it is red. -/
theorem freeWeight_singleton_of_not_exists {x : α} (hx : ¬∃ s ∈ S, r x s) :
    r.freeWeight S {x} = r.freeWeight S ∅ := by
  classical
  rw [← insert_empty_eq x]
  exact freeWeight_insert_right_of_apart fun s hs h => hx ⟨s, hs, r.symm' h⟩

end Setoid
