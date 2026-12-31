/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Criteria for linear independence of functions

Mathlib-only tool. Outline: `GUIDE.md` §14.

* `linearIndependent_restrict_of_posDef`: if `G` is positive definite, the functions `G φₛ` are
  linearly independent, and all products `(G φₛ) φₛ'` vanish outside `P`, then the restrictions of
  the functions `φₛ` to `P` are linearly independent.
* `linearIndependent_intCast_of_minor_eq_one`: integer vectors with a square minor that becomes the
  identity matrix in some nontrivial commutative ring, for example modulo two, are linearly
  independent over every field of characteristic zero.
-/

@[expose] public section

open Matrix

namespace BernoulliCube

/-- If `G` is positive definite, the vectors `G φₛ` are linearly independent, and all products
`(G φₛ) φₛ'` vanish outside `P`, then the restrictions of the vectors `φₛ` to `P` are linearly
independent. -/
theorem linearIndependent_restrict_of_posDef {V S : Type*} [Fintype V] {G : Matrix V V ℝ}
    (hG : G.PosDef) {φ : S → V → ℝ} (hφ : LinearIndependent ℝ fun s => G *ᵥ φ s) {P : Set V}
    (hP : ∀ s s', ∀ x ∉ P, φ s x * (G *ᵥ φ s') x = 0) :
    LinearIndependent ℝ fun s => P.domRestrict (φ s) := by
  rw [linearIndependent_iff'] at hφ ⊢
  intro T c hc
  set ψ : V → ℝ := ∑ s ∈ T, c s • φ s with hψ
  have hGψ : G *ᵥ ψ = ∑ s ∈ T, c s • G *ᵥ φ s := by
    simp only [hψ, Matrix.mulVec_sum, Matrix.mulVec_smul]
  have h0 : ψ ⬝ᵥ G *ᵥ ψ = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ P
    · have : ψ x = 0 := by simpa [hψ] using congrFun hc ⟨x, hx⟩
      rw [this, zero_mul]
    · rw [hGψ, hψ, Finset.sum_apply, Finset.sum_apply, Finset.sum_mul_sum]
      refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun s' _ => ?_
      rw [Pi.smul_apply, Pi.smul_apply, smul_mul_smul_comm, hP s s' x hx, smul_zero]
  have hψ0 : ψ = 0 := by
    by_contra h
    exact (hG.dotProduct_mulVec_pos h).ne' h0
  exact hφ T c (by rw [← hGψ, hψ0, Matrix.mulVec_zero])

/-- Integer vectors whose square minor on the points `e s` becomes the identity matrix in some
nontrivial commutative ring `R`, for example modulo two, are linearly independent over every field
of characteristic zero. -/
theorem linearIndependent_intCast_of_minor_eq_one {R K V S : Type*} [CommRing R] [Nontrivial R]
    [Field K] [CharZero K] [Finite S] [DecidableEq S] {m : S → V → ℤ} (e : S → V)
    (hm : ∀ s s', (m s (e s') : R) = if s = s' then 1 else 0) :
    LinearIndependent K fun s x => (m s x : K) := by
  cases nonempty_fintype S
  let M : Matrix S S ℤ := .of fun s s' => m s (e s')
  have hM : M.det ≠ 0 := by
    intro h
    have h1 : M.map (Int.castRingHom R) = 1 := by
      ext s s'
      exact (hm s s').trans Matrix.one_apply.symm
    have h2 := (Int.castRingHom R).map_det M
    rw [RingHom.mapMatrix_apply, h1, h, map_zero, Matrix.det_one] at h2
    exact zero_ne_one h2
  have hM' : (M.map (Int.castRingHom K)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact Int.cast_ne_zero.2 hM
  exact .of_comp (LinearMap.funLeft K K e) (Matrix.linearIndependent_rows_of_det_ne_zero hM')

end BernoulliCube
