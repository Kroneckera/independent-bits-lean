/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.GetD
public import Mathlib.Algebra.Order.Group.Nat

/-!
# Lists by their indices

Facts for programs that run through a list by the indices of its entries, or through a finite set in
increasing order: mapping the indices is mapping the list (`List.map_range_getD`), the entry `j` of
the piece of `l[m]` in `l.flatMap f` has the index `j` plus the total length of the earlier pieces
(`List.getD_flatMap_offset`), a product over the list `List.range n` is a product over
`Finset.range n` (`List.prod_map_range`), and the product over the sorted list of a finite set is
the product over the set (`Finset.prod_map_sort`). In contrast to `Finset.toList`, the sorted list
is computed without choice.
-/

@[expose] public section

namespace List

variable {α β : Type*}

/-- Mapping the indices of a list by `g ∘ getD` is mapping the list by `g`. -/
theorem map_range_getD (l : List α) (d : α) (g : α → β) :
    (range l.length).map (fun r => g (l.getD r d)) = l.map g :=
  ext_getElem (by simp) fun k h _ => by
    simp only [getElem_map, getElem_range]
    rw [getD_eq_getElem _ _ (by simpa using h)]

/-- A product over the list `List.range n` is a product over `Finset.range n`. -/
@[to_additive /-- A sum over the list `List.range n` is a sum over `Finset.range n`. -/]
theorem prod_map_range {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  rw [Finset.prod_eq_multiset_prod, Finset.range_val, Multiset.range, Multiset.map_coe,
    Multiset.prod_coe]

/-- The entry `j` of the piece of `l[m]` in `l.flatMap f` has the index `j` plus the total length of
the earlier pieces. -/
theorem getD_flatMap_offset (f : α → List β) (d : β) {l : List α} {m j : ℕ} (hm : m < l.length)
    (hj : j < (f l[m]).length) :
    ((l.take m).map fun a => (f a).length).sum + j < (l.flatMap f).length ∧
      (l.flatMap f).getD (((l.take m).map fun a => (f a).length).sum + j) d =
        (f l[m]).getD j d := by
  have hsplit : l.flatMap f = (l.take m).flatMap f ++ (f l[m] ++ (l.drop (m + 1)).flatMap f) := by
    rw [← flatMap_cons, ← drop_eq_getElem_cons hm, ← flatMap_append, take_append_drop]
  rw [hsplit, ← length_flatMap, length_append, length_append, getD_append_right _ _ _ _ (by omega),
    Nat.add_sub_cancel_left, getD_append _ _ _ _ hj]
  exact ⟨by omega, rfl⟩

end List

namespace Finset

variable {α M : Type*} [LinearOrder α] [CommMonoid M]

/-- The product over the sorted list of a finite set is the product over the set. -/
@[to_additive /-- The sum over the sorted list of a finite set is the sum over the set. -/]
theorem prod_map_sort (s : Finset α) (f : α → M) : (s.sort.map f).prod = ∏ i ∈ s, f i := by
  rw [((s.sort_perm_toList (· ≤ ·)).map f).prod_eq, prod_map_toList]

end Finset
