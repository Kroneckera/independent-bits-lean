/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Half-dimensional subspaces and orthogonality

The seven conditions of `IsHalfSpaceSystem` are invariant under passage to the family of
orthogonal complements. See `GUIDE.md` §3.5.
-/

@[expose] public section

namespace PosetLaws.Tools

open Module

/-- A family `F` of `2 * d`-dimensional subspaces of a `4 * d`-dimensional space with a
nondegenerate symmetric bilinear form `B` is a *half-space system* if `F i` meets its orthogonal
complement and every other `F j` only in `0`, and the intersection of `F i` with the orthogonal
complement of `F j` has dimension `d` for `i ≠ j`. -/
structure IsHalfSpaceSystem {ι K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (B : LinearMap.BilinForm K L) (F : ι → Submodule K L) (d : ℕ) : Prop where
  /-- The bilinear form is symmetric. -/
  isSymm : B.IsSymm
  /-- The bilinear form is nondegenerate. -/
  nondegenerate : B.Nondegenerate
  /-- The dimension of the space is `4 * d`. -/
  finrank_eq : finrank K L = 4 * d
  /-- Each subspace is half-dimensional. -/
  finrank_F : ∀ i, finrank K (F i) = 2 * d
  /-- Each subspace meets its orthogonal complement only in `0`. -/
  disjoint_orthogonal : ∀ i, Disjoint (F i) (B.orthogonal (F i))
  /-- Different subspaces meet only in `0`. -/
  disjoint : ∀ i j, i ≠ j → Disjoint (F i) (F j)
  /-- A subspace meets the orthogonal complement of another one in a quarter of the dimension. -/
  finrank_inf : ∀ i j, i ≠ j → finrank K ↥(F i ⊓ B.orthogonal (F j)) = d

namespace IsHalfSpaceSystem

variable {ι K L : Type*} [Field K] [AddCommGroup L] [Module K L] [FiniteDimensional K L]
  {B : LinearMap.BilinForm K L} {F : ι → Submodule K L} {d : ℕ}

/-- Orthogonal complements of the subspaces of a half-space system are half-dimensional. -/
theorem finrank_orthogonal (h : IsHalfSpaceSystem B F d) (i : ι) :
    finrank K (B.orthogonal (F i)) = 2 * d := by
  rw [LinearMap.BilinForm.finrank_orthogonal h.nondegenerate, h.finrank_eq, h.finrank_F]
  omega

/-- Each subspace of a half-space system is the orthogonal complement of its complement. -/
theorem orthogonal_orthogonal (h : IsHalfSpaceSystem B F d) (i : ι) :
    B.orthogonal (B.orthogonal (F i)) = F i :=
  LinearMap.BilinForm.orthogonal_orthogonal h.nondegenerate h.isSymm.isRefl _

/-- Orthogonal complements of different subspaces of a half-space system meet only in `0`. -/
theorem disjoint_orthogonal_orthogonal (h : IsHalfSpaceSystem B F d) {i j : ι} (hij : i ≠ j) :
    Disjoint (B.orthogonal (F i)) (B.orthogonal (F j)) := by
  have hsup : F i ⊔ F j = ⊤ := Submodule.eq_top_of_disjoint _ _
    (by rw [h.finrank_eq, h.finrank_F, h.finrank_F]; omega) (h.disjoint i j hij)
  rw [disjoint_iff, ← LinearMap.BilinForm.orthogonal_top_eq_bot h.nondegenerate, ← hsup]
  exact (Submodule.orthogonalBilin_sup ..).symm

/-- The orthogonal complements of the subspaces of a half-space system form a half-space
system. -/
theorem orthogonal (h : IsHalfSpaceSystem B F d) :
    IsHalfSpaceSystem B (fun i => B.orthogonal (F i)) d where
  isSymm := h.isSymm
  nondegenerate := h.nondegenerate
  finrank_eq := h.finrank_eq
  finrank_F := h.finrank_orthogonal
  disjoint_orthogonal i := by
    rw [h.orthogonal_orthogonal]
    exact (h.disjoint_orthogonal i).symm
  disjoint _ _ := h.disjoint_orthogonal_orthogonal
  finrank_inf i j hij := by
    rw [h.orthogonal_orthogonal, inf_comm]
    exact h.finrank_inf j i hij.symm

end IsHalfSpaceSystem

end PosetLaws.Tools
