/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Order.Extension.Linear

/-!
# Triangular tests for linear independence

Mathlib-only tool.

Statements in words:
* functionals `vᵢ` are linearly independent if there are test vectors `wⱼ` and a ranking `ρ` into a
  linear order with `vᵢ wᵢ ≠ 0`, and `vᵢ wⱼ ≠ 0`, `i ≠ j` only when `ρ i < ρ j`
  (`linearIndependent_of_triangular`);
* if a matrix is triangular for a partial order of its finite index set, then the rows with a
  nonzero diagonal entry are linearly independent (`linearIndepOn_of_triangular`).
-/

@[expose] public section

namespace PosetLaws.Tools

/-- **The triangular test** for linear independence of functionals. -/
theorem linearIndependent_of_triangular {K V ι α : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Finite ι] [LinearOrder α] (v : ι → Module.Dual K V) (w : ι → V) (ρ : ι → α)
    (hdiag : ∀ i, v i (w i) ≠ 0) (htri : ∀ i j, i ≠ j → v i (w j) ≠ 0 → ρ i < ρ j) :
    LinearIndependent K v := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hcon
  obtain ⟨j, hj⟩ := not_forall.mp hcon
  set S := Finset.univ.filter (fun i => g i ≠ 0) with hSdef
  have hSne : S.Nonempty := ⟨j, by simp [hSdef, hj]⟩
  obtain ⟨i0, hi0S, hmin⟩ := Finset.exists_min_image S ρ hSne
  have hi0 : g i0 ≠ 0 := by simpa [hSdef] using hi0S
  have key : ∑ i, g i * v i (w i0) = 0 := by
    have := congrArg (fun f : Module.Dual K V => f (w i0)) hg
    simpa [LinearMap.sum_apply, smul_eq_mul] using this
  rw [Finset.sum_eq_single i0] at key
  · exact mul_ne_zero hi0 (hdiag i0) key
  · intro i _ hne
    by_cases hgi : g i = 0
    · simp [hgi]
    · by_cases hv : v i (w i0) = 0
      · simp [hv]
      · exfalso
        have hiS : i ∈ S := by simp [hSdef, hgi]
        have h1 : ρ i0 ≤ ρ i := hmin i hiS
        have h2 : ρ i < ρ i0 := htri i i0 hne hv
        exact absurd h2 (not_lt.mpr h1)
  · intro h
    exact absurd (Finset.mem_univ i0) h

/-- **Triangular matrices**: let the rows and the columns of a matrix `v` be indexed by a finite
partial order, and let `v z x ≠ 0` only if `z ≤ x`. Then the rows with a nonzero diagonal entry are
linearly independent. -/
theorem linearIndepOn_of_triangular {K α : Type*} [Field K] [Finite α] [PartialOrder α]
    {v : α → α → K} {R : Set α} (hdiag : ∀ x ∈ R, v x x ≠ 0)
    (htri : ∀ z x, v z x ≠ 0 → z ≤ x) : LinearIndepOn K v R := by
  classical
  cases nonempty_fintype α
  refine LinearIndependent.of_comp (dotProductEquiv K α).toLinearMap
    (linearIndependent_of_triangular _ (fun x : R => Pi.single x.val 1)
      (fun x => toLinearExtension x.val) (fun x => by simpa using hdiag x x.property)
      fun z x hzx h => ?_)
  exact (toLinearExtension.monotone (htri z x (by simpa using h))).lt_of_ne fun h' =>
    hzx (Subtype.ext h')

end PosetLaws.Tools
