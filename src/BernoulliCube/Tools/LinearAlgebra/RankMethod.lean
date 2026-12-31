/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Counting by rank

Mathlib-only tool.

To compare two finite sets `S` and `T`, attach to every `s ∈ S` a vector with one coordinate for
each `t ∈ T`. If the vectors are linearly independent, then `S` has at most as many elements as `T`.
Moreover there is an injective map from `S` to `T` that respects the supports of the vectors
(`exists_injective_apply_ne_zero`): by Hall's marriage theorem it is enough that every finite subset
of `S` has at most as many elements as the union of the supports of its vectors, and this is the
count for the subset.

`linearIndependent_row_of_isUnit_mul` is the usual way to see the independence: the rows of `U` are
linearly independent if `U * V` is invertible for some matrix `V`.
-/

@[expose] public section

open Matrix

namespace BernoulliCube

variable {S T K : Type*} [Field K]

/-- **Counting by rank.** If the vectors `U s`, with coordinates in a finite type `T`, are linearly
independent, then there is an injective map `α : S → T` with `U s (α s) ≠ 0` for all `s`. -/
theorem exists_injective_apply_ne_zero [Finite T] {U : S → T → K} (hU : LinearIndependent K U) :
    ∃ α : S → T, Function.Injective α ∧ ∀ s, U s (α s) ≠ 0 := by
  classical
  cases nonempty_fintype T
  obtain ⟨α, hα, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    fun s => ({t | U s t ≠ 0} : Finset T)).1 fun s => by
      set N := s.biUnion fun s => ({t | U s t ≠ 0} : Finset T) with hN
      -- the vectors of `s` vanish outside `N`, so their restrictions to `N` are independent
      have hli : LinearIndependent K fun (x : s) (t : N) => U x t := by
        have h := hU.comp (Subtype.val : s → S) Subtype.val_injective
        rw [linearIndependent_iff'] at h ⊢
        refine fun F c hc => h F c (funext fun t => ?_)
        by_cases ht : t ∈ N
        · simpa using congrFun hc ⟨t, ht⟩
        · rw [Finset.sum_apply, Pi.zero_apply]
          refine Finset.sum_eq_zero fun x _ => ?_
          have : U x t = 0 := by
            by_contra hne
            exact ht (Finset.mem_biUnion.2 ⟨x, x.property, by simpa using hne⟩)
          simp [this]
      simpa using hli.fintype_card_le_finrank
  exact ⟨α, hα, fun s => by simpa using hmem s⟩

/-- The rows of a matrix `U` are linearly independent if `U * V` is invertible for some `V`. -/
theorem linearIndependent_row_of_isUnit_mul [Fintype S] [DecidableEq S] [Fintype T]
    {U : Matrix S T K} {V : Matrix T S K} (h : IsUnit (U * V)) : LinearIndependent K U.row := by
  rw [← Matrix.vecMul_injective_iff]
  refine Function.Injective.of_comp (f := fun v => v ᵥ* V) ?_
  simpa only [Function.comp_def, Matrix.vecMul_vecMul] using
    Matrix.vecMul_injective_of_isUnit h

end BernoulliCube
