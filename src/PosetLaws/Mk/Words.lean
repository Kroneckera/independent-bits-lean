/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Combinatorics.OrderedPartitionSum
public import Mathlib.Topology.UnitInterval

/-!
# Word counts (valid for every poset, in particular every `Mₖ`)

Outline: GUIDE.md §3.4. The word count of a word on a support `U` is the coefficient of the monomial
`x^U` in the product of the fibre polynomials of its letters, with `x_e² = 0`: it counts ordered
partitions of `U` with prescribed labels.

* `wordCount F w U`: the number of ordered partitions `(X₁, …, X_k)` of `U` (empty parts
  allowed) with `F Xⱼ = wⱼ`.  Concatenation of words is subset convolution
  (`wordCount_append`), and the count is invariant under permuting the word (`wordCount_perm`).
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset

variable {C P : Type*} [DecidableEq C] [DecidableEq P]

/-- `wordCount F w U`: ordered partitions of `U` into `w.length` labelled parts. -/
def wordCount (F : Finset C → P) : List P → Finset C → ℕ
  | [], U => if U = ∅ then 1 else 0
  | ℓ :: w, U => ∑ X ∈ U.powerset.filter (fun X => F X = ℓ), wordCount F w (U \ X)

@[simp] theorem wordCount_nil (F : Finset C → P) (U : Finset C) :
    wordCount F [] U = if U = ∅ then 1 else 0 := rfl

theorem wordCount_cons (F : Finset C → P) (ℓ : P) (w : List P) (U : Finset C) :
    wordCount F (ℓ :: w) U =
      ∑ X ∈ U.powerset.filter (fun X => F X = ℓ), wordCount F w (U \ X) := rfl

/-- One letter: `wordCount F [ℓ] U = [F U = ℓ]`. -/
theorem wordCount_singleton (F : Finset C → P) (ℓ : P) (U : Finset C) :
    wordCount F [ℓ] U = if F U = ℓ then 1 else 0 := by
  rw [wordCount_cons]
  by_cases hF : F U = ℓ
  · rw [ite_eq_left hF, Finset.sum_eq_single U]
    · simp
    · intro X hX hne
      rw [Finset.mem_filter, Finset.mem_powerset] at hX
      rw [wordCount_nil, ite_eq_right]
      intro h
      exact hne (Finset.Subset.antisymm hX.1 (Finset.sdiff_eq_empty_iff_subset.1 h))
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_powerset_self U, hF⟩) h
  · rw [ite_eq_right hF]
    apply Finset.sum_eq_zero
    intro X hX
    rw [Finset.mem_filter, Finset.mem_powerset] at hX
    rw [wordCount_nil]
    split_ifs with h
    · exfalso
      apply hF
      rw [← Finset.Subset.antisymm hX.1 (Finset.sdiff_eq_empty_iff_subset.1 h)]
      exact hX.2
    · rfl

/-- Two letters: ordered pairs `(X, U \ X)` with labels `(ℓ₁, ℓ₂)`. -/
theorem wordCount_pair (F : Finset C → P) (ℓ₁ ℓ₂ : P) (U : Finset C) :
    wordCount F [ℓ₁, ℓ₂] U = (U.powerset.filter (fun X => F X = ℓ₁ ∧ F (U \ X) = ℓ₂)).card := by
  rw [wordCount_cons]
  simp only [wordCount_singleton, Finset.sum_boole, Nat.cast_id, Finset.filter_filter]

/-- Concatenation is subset convolution. -/
theorem wordCount_append (F : Finset C → P) (w v : List P) (U : Finset C) :
    wordCount F (w ++ v) U = ∑ X ∈ U.powerset, wordCount F w X * wordCount F v (U \ X) := by
  induction w generalizing U with
  | nil => simp
  | cons ℓ w ih =>
    simp only [List.cons_append, wordCount_cons, ih, sum_filter, sum_mul, ite_mul, zero_mul]
    rw [sum_powerset_powerset U
      fun Y X Z => if F Y = ℓ then wordCount F w X * wordCount F v Z else 0]
    refine sum_congr rfl fun Y _ => ?_
    split_ifs <;> simp

/-- Word counts do not depend on the order of the letters. -/
theorem wordCount_perm (F : Finset C → P) {w w' : List P} (h : w.Perm w') (U : Finset C) :
    wordCount F w U = wordCount F w' U := by
  induction h generalizing U with
  | nil => rfl
  | cons x _ ih =>
    rw [wordCount_cons, wordCount_cons]
    exact Finset.sum_congr rfl fun X _ => ih _
  | swap x y l =>
    simp only [wordCount_cons]
    rw [Finset.sum_comm' (t' := U.powerset.filter (fun B => F B = x))
      (s' := fun B => (U \ B).powerset.filter (fun A => F A = y))]
    · refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun A _ => ?_
      rw [sdiff_right_comm]
    · intro A B
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff, disjoint_comm]
      tauto
  | trans _ _ ih1 ih2 => exact (ih1 U).trans (ih2 U)

/-- Peeling the last letter. -/
theorem wordCount_append_singleton (F : Finset C → P) (w : List P) (ℓ : P) (U : Finset C) :
    wordCount F (w ++ [ℓ]) U =
      ∑ Y ∈ U.powerset.filter (fun Y => F Y = ℓ), wordCount F w (U \ Y) := by
  rw [wordCount_perm F (List.perm_append_singleton ℓ w) U, wordCount_cons]

end PosetLaws.Mk
