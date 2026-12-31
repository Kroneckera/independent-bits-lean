/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.PathComparison.CubeBound

/-!
# The weight of a path from a vertex to a set

Outline: `GUIDE.md` §5.6.

A path from a vertex to a set `A` is explored one edge at a time. The state of the exploration is
the current vertex `x`, the set `S` of the points that have been visited, and the partition `r` into
the clusters of the unexplored edges. Its weight `Setoid.arrivalWeight` is the weight `2 ^ b` of the
free clusters (`Setoid.freeWeight`), on the event that `x` is joined to `A` and that no visited
point is joined to `T`.

* `Setoid.arrivalWeight_sup_block_pair`: when an open edge `{x, y}` is added, the weight is the mean
  of two weights without this edge: the path takes the edge and continues from `y`, with `x` marked
  as visited, or it does not take the edge and stays at `x`, with `y` marked.
* `Setoid.arrivalWeight_insert_of_isolated`, `Setoid.arrivalWeight_sup_block_isolated`: the weight
  when an edge is detached from `x` and attached to a new vertex, which is marked.
-/

@[expose] public section

open Finset

namespace Setoid

variable {α : Type*} {r : Setoid α} {S A T : Finset α} {x y z : α}

open Classical in
/-- The weight of a state of the exploration: `2 ^ b`, where `b` is the number of the classes that
meet `S` and do not meet `A`, when `x` is equivalent to a point of `A` and no point of
`insert x S` is equivalent to a point of `T`, and `0` otherwise. -/
noncomputable def arrivalWeight (r : Setoid α) (S A T : Finset α) (x : α) : ℝ :=
  if (∃ a ∈ A, r x a) ∧ r.Apart (insert x S) T then r.freeWeight S A else 0

/-- The weight of a state in which `x` is not equivalent to a point of `A` is zero. -/
theorem arrivalWeight_of_not_exists (h : ¬∃ a ∈ A, r x a) : r.arrivalWeight S A T x = 0 :=
  ite_eq_right fun h' => h h'.1

/-- The weight of a state in which a visited point is equivalent to a point of `T` is zero. -/
theorem arrivalWeight_of_not_apart [DecidableEq α] (h : ¬r.Apart (insert x S) T) :
    r.arrivalWeight S A T x = 0 :=
  ite_eq_right fun h' => h (by convert h'.2)

/-- The weight of a state in which `x` is equivalent to a point of `A` and no visited point is
equivalent to a point of `T`. -/
theorem arrivalWeight_of_exists [DecidableEq α] (h : ∃ a ∈ A, r x a)
    (hT : r.Apart (insert x S) T) : r.arrivalWeight S A T x = r.freeWeight S A :=
  ite_eq_left ⟨h, by convert hT⟩

/-- Joining `x` to a point `y` that is equivalent to a red point has the same effect on the weight
of the free classes as the colour red for `x`. -/
theorem freeWeight_sup_block_pair [DecidableEq α] (hy : ∃ a ∈ A, r y a) :
    (r ⊔ block {x, y}).freeWeight S A = r.freeWeight S (insert x A) := by
  obtain ⟨a, ha, hya⟩ := hy
  have h1 : (r ⊔ block {x, y}).freeWeight S (insert y A) =
      r.freeWeight S (insert y A ∪ {x, y}) := by
    rw [← freeWeight_sup_block (B := {x, y}) (not_disjoint_iff.2
      ⟨y, by simp, mem_insert_self y A⟩), coe_pair]
  have h2 : insert y A ∪ {x, y} = insert y (insert x A) := by grind
  rw [← freeWeight_insert_right_of_rel ha ((le_sup_left : r ≤ r ⊔ block {x, y}) hya), h1, h2,
    freeWeight_insert_right_of_rel (mem_insert_of_mem ha) hya]

/-- **The step along an open edge `{x, y}`.** The weight is the mean of the weights of two states
without this edge: the path goes to `y`, or it stays at `x` and `y` is marked. -/
theorem arrivalWeight_sup_block_pair [DecidableEq α] :
    (r ⊔ block {x, y}).arrivalWeight S A T x =
      (r.arrivalWeight (insert x S) A T y + r.arrivalWeight (insert y S) A T x) / 2 := by
  have hsep : (r ⊔ block {x, y}).Apart (insert x S) T ↔ r.Apart (insert x (insert y S)) T := by
    rw [← coe_pair, apart_sup_block (not_disjoint_iff.2 ⟨x, by simp, mem_insert_self x S⟩)]
    exact iff_of_eq (congrArg (r.Apart · T) (by grind))
  by_cases hT : r.Apart (insert x (insert y S)) T
  swap
  · rw [arrivalWeight_of_not_apart (hsep.not.2 hT), arrivalWeight_of_not_apart hT,
      arrivalWeight_of_not_apart (by rwa [insert_comm])]
    simp
  have hT' : r.Apart (insert y (insert x S)) T := by rwa [insert_comm]
  have hle : r ≤ r ⊔ block {x, y} := le_sup_left
  have hxy : (r ⊔ block {x, y}) x y := sup_block_pair_iff.2 (.inr ⟨.inl (r.refl' x),
    .inr (r.refl' y)⟩)
  by_cases hx : ∃ a ∈ A, r x a <;> by_cases hy : ∃ a ∈ A, r y a
  · obtain ⟨a, ha, hxa⟩ := id hx
    obtain ⟨b, hb, hyb⟩ := id hy
    rw [arrivalWeight_of_exists ⟨a, ha, hle hxa⟩ (hsep.2 hT), arrivalWeight_of_exists hy hT',
      arrivalWeight_of_exists hx hT, freeWeight_sup_block_pair hy,
      freeWeight_insert_right_of_rel ha hxa, freeWeight_insert_left_of_rel ha hxa,
      freeWeight_insert_left_of_rel hb hyb, add_self_div_two]
  · obtain ⟨a, ha, hxa⟩ := id hx
    rw [arrivalWeight_of_exists ⟨a, ha, hle hxa⟩ (hsep.2 hT), arrivalWeight_of_not_exists hy,
      arrivalWeight_of_exists hx hT, Set.pair_comm, freeWeight_sup_block_pair hx,
      freeWeight_insert_left (by simpa using hy)]
    ring
  · obtain ⟨b, hb, hyb⟩ := id hy
    rw [arrivalWeight_of_exists ⟨b, hb, (r ⊔ block {x, y}).trans' hxy (hle hyb)⟩ (hsep.2 hT),
      arrivalWeight_of_exists hy hT', arrivalWeight_of_not_exists hx, freeWeight_sup_block_pair hy,
      freeWeight_insert_left (by simpa using hx)]
    ring
  · rw [arrivalWeight_of_not_exists hx, arrivalWeight_of_not_exists hy, arrivalWeight_of_not_exists]
    · simp
    · rintro ⟨a, ha, h⟩
      rcases sup_block_pair_iff.1 h with h | ⟨-, h | h⟩
      exacts [hx ⟨a, ha, h⟩, hx ⟨a, ha, r.symm' h⟩, hy ⟨a, ha, r.symm' h⟩]

/-- A new isolated marked point doubles the weight. -/
theorem arrivalWeight_insert_of_isolated [DecidableEq α] (hz : ∀ u, r z u → z = u) (hzS : z ∉ S)
    (hzA : z ∉ A) (hzT : z ∉ T) :
    r.arrivalWeight (insert z S) A T x = 2 * r.arrivalWeight S A T x := by
  have hsep : r.Apart (insert x (insert z S)) T ↔ r.Apart (insert x S) T := by
    rw [insert_comm, apart_insert_left, and_iff_right (forall_not_rel_of_notMem hz hzT)]
  have hw : r.freeWeight (insert z S) A = 2 * r.freeWeight S A := by
    rw [freeWeight_insert_left (forall_not_rel_of_notMem hz hzA), freeWeight_insert_right_of_apart
      fun s hs h => forall_not_rel_of_notMem hz hzS s hs (r.symm' h)]
  by_cases h : (∃ a ∈ A, r x a) ∧ r.Apart (insert x S) T
  · rw [arrivalWeight_of_exists h.1 (hsep.2 h.2), arrivalWeight_of_exists h.1 h.2, hw]
  · rcases not_and_or.1 h with h | h
    · simp only [arrivalWeight_of_not_exists h, mul_zero]
    · rw [arrivalWeight_of_not_apart (hsep.not.2 h), arrivalWeight_of_not_apart h, mul_zero]

/-- An isolated marked point that is joined to `y` has the same effect as the mark on `y`. -/
theorem arrivalWeight_sup_block_isolated [DecidableEq α] (hz : ∀ u, r z u → z = u) (hzS : z ∉ S)
    (hzA : z ∉ A) (hzT : z ∉ T) (hzx : z ≠ x) :
    (r ⊔ block {y, z}).arrivalWeight (insert z S) A T x = r.arrivalWeight (insert y S) A T x := by
  have hz' : ∀ {u}, r u z → z = u := fun h => hz _ (r.symm' h)
  have hSz : ∀ s ∈ S, ¬r s z := fun s hs h => hzS (hz' h ▸ hs)
  -- the point `z` is joined to `A` or to `T` only through `y`
  have hrel : ∀ u ≠ z, ∀ a ∈ A, (r ⊔ block {y, z}) u a ↔ r u a := fun u hu a ha => by
    refine sup_block_pair_iff.trans (or_iff_left_of_imp ?_)
    rintro ⟨huy | huz, hay | haz⟩
    · exact r.trans' huy (r.symm' hay)
    · exact absurd (hz' haz ▸ ha) hzA
    · exact absurd (hz' huz) hu.symm
    · exact absurd (hz' huz) hu.symm
  have hexists : (∃ a ∈ A, (r ⊔ block {y, z}) x a) ↔ ∃ a ∈ A, r x a :=
    exists_congr fun a => and_congr_right fun ha => hrel x hzx.symm a ha
  have hsep : (r ⊔ block {y, z}).Apart (insert x (insert z S)) T ↔
      r.Apart (insert x (insert y S)) T := by
    rw [← coe_pair, apart_sup_block (not_disjoint_iff.2 ⟨z, by simp, by simp⟩)]
    have : insert x (insert z S) ∪ {y, z} = insert z (insert x (insert y S)) := by grind
    rw [this, apart_insert_left, and_iff_right (forall_not_rel_of_notMem hz hzT)]
  have hw : (r ⊔ block {y, z}).freeWeight (insert z S) A = r.freeWeight (insert y S) A := by
    by_cases hy : ∃ a ∈ A, r y a
    · obtain ⟨a, ha, hya⟩ := id hy
      rw [Set.pair_comm, freeWeight_sup_block_pair hy, freeWeight_insert_left_of_rel
        (mem_insert_self z A) (r.refl' z), freeWeight_insert_right_of_apart hSz,
        freeWeight_insert_left_of_rel ha hya]
    · have hzA' : ∀ a ∈ A, ¬(r ⊔ block {y, z}) z a := fun a ha h => by
        rcases sup_block_pair_iff.1 h with h | ⟨-, h | h⟩
        exacts [hzA (hz _ h ▸ ha), hy ⟨a, ha, r.symm' h⟩, hzA (hz' h ▸ ha)]
      have h2 : insert z A ∪ {y, z} = insert z (insert y A) := by grind
      rw [freeWeight_insert_left hzA', freeWeight_insert_left (by simpa using hy), ← coe_pair,
        freeWeight_sup_block (not_disjoint_iff.2 ⟨z, by simp, by simp⟩), h2,
        freeWeight_insert_right_of_apart hSz]
  by_cases h : (∃ a ∈ A, r x a) ∧ r.Apart (insert x (insert y S)) T
  · rw [arrivalWeight_of_exists (hexists.2 h.1) (hsep.2 h.2), arrivalWeight_of_exists h.1 h.2, hw]
  · rcases not_and_or.1 h with h | h
    · rw [arrivalWeight_of_not_exists h, arrivalWeight_of_not_exists (hexists.not.2 h)]
    · rw [arrivalWeight_of_not_apart (hsep.not.2 h), arrivalWeight_of_not_apart h]

end Setoid
