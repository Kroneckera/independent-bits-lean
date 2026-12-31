/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.LinearAlgebra.TriangularIndependent
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Linear independence of rows in blocks

Mathlib-only tool. The rows `U i` have their coordinates in a finite type `T`.

Statements in words:
* let the rows in `A` be linearly independent, and give every row in `B` a test, a vector `V b`. If
  all rows in `A` read `0` from these tests, and the readings of the rows in `B` form a triangular
  matrix with a nonzero diagonal, then the rows in `A ∪ B` are linearly independent
  (`linearIndepOn_union_of_tests`);
* if the rows and the coordinates are divided into blocks and a row vanishes outside of its block,
  then the rows are linearly independent as soon as the rows of each block are
  (`linearIndepOn_of_blocks`);
* each of several linearly independent rows has its own test: it reads `1`, and the other rows read
  `0` (`exists_dotProduct_eq_one`).
-/

@[expose] public section

namespace PosetLaws.Tools

open Finset
open scoped Matrix

variable {K ι T : Type*} [Field K] {U : ι → T → K}

/-- **Independent rows and rows with triangular tests** are linearly independent together, if the
independent rows read `0` from the tests. -/
theorem linearIndepOn_union_of_tests [Finite ι] [Fintype T] {α : Type*} [LinearOrder α]
    {A B : Set ι} (hA : LinearIndepOn K U A) (V : ι → T → K) (ρ : ι → α)
    (h0 : ∀ a ∈ A, ∀ b ∈ B, U a ⬝ᵥ V b = 0) (hdiag : ∀ b ∈ B, U b ⬝ᵥ V b ≠ 0)
    (htri : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → U b ⬝ᵥ V b' ≠ 0 → ρ b < ρ b') :
    LinearIndepOn K U (A ∪ B) := by
  classical
  have := Fintype.ofFinite ι
  -- the readings from all tests, as a linear map
  let L : (T → K) →ₗ[K] B → K := LinearMap.pi fun b => dotProductEquiv K T (V b)
  have hL : ∀ x b, L x b = x ⬝ᵥ V b := fun x b => dotProduct_comm _ _
  have hLB : LinearIndependent K fun b : B => L (U b) := by
    refine LinearIndependent.of_comp (dotProductEquiv K B).toLinearMap
      (linearIndependent_of_triangular _ (fun b => Pi.single b 1) (fun b : B => ρ b)
        (fun b => ?_) fun b b' hne h => htri b b.2 b' b'.2 (fun h' => hne (Subtype.ext h')) ?_)
    · simpa [hL] using hdiag b b.2
    · simpa [hL] using h
  refine hA.union (LinearIndependent.of_comp L hLB) (Submodule.disjoint_def.2 fun x hxA hxB => ?_)
  have hx : L x = 0 := by
    refine (Submodule.span_le.2 ?_ : Submodule.span K (U '' A) ≤ LinearMap.ker L) hxA
    rintro _ ⟨a, ha, rfl⟩
    exact funext fun b => (hL _ _).trans (h0 a ha b b.2)
  rw [Set.image_eq_range] at hxB
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hxB
  rw [map_sum] at hx
  simp only [map_smul] at hx
  exact sum_eq_zero fun b _ => by rw [Fintype.linearIndependent_iff.1 hLB c hx b, zero_smul]

/-- **Independence in blocks**: let `a i` be the block of the row `i` and `b t` that of the
coordinate `t`, and let `U i t ≠ 0` only if `a i = b t`. If in every block the rows of `A` are
linearly independent, then all rows of `A` are. -/
theorem linearIndepOn_of_blocks {β : Type*} {a : ι → β} {b : T → β}
    (hab : ∀ i t, U i t ≠ 0 → a i = b t) {A : Set ι}
    (h : ∀ i ∈ A, LinearIndepOn K U {j ∈ A | a j = a i}) : LinearIndepOn K U A := by
  classical
  refine linearIndepOn_iff'.2 fun s g hs hg i hi => ?_
  refine linearIndepOn_iff'.1 (h i (hs hi)) {j ∈ s | a j = a i} g (fun j hj => ?_)
    (funext fun t => ?_) i (by simpa using hi)
  · have hj := mem_filter.1 hj
    exact ⟨hs hj.1, hj.2⟩
  · have ht := congrFun hg t
    rw [Finset.sum_apply] at ht ⊢
    by_cases hbt : b t = a i
    · rw [← ht]
      refine sum_subset (filter_subset _ _) fun j hj hj' => ?_
      by_contra hne
      exact hj' (mem_filter.2 ⟨hj, (hab j t fun h0 => hne (by simp [h0])).trans hbt⟩)
    · refine sum_eq_zero fun j hj => ?_
      by_contra hne
      exact hbt ((hab j t fun h0 => hne (by simp [h0])).symm.trans (mem_filter.1 hj).2)

/-- **Dual tests**: if the rows in `A` are linearly independent, then every one of them has a test
from which it reads `1` and all other rows in `A` read `0`. -/
theorem exists_dotProduct_eq_one [Fintype T] {A : Set ι} (hA : LinearIndepOn K U A) {i : ι}
    (hi : i ∈ A) : ∃ w : T → K, U i ⬝ᵥ w = 1 ∧ ∀ j ∈ A, j ≠ i → U j ⬝ᵥ w = 0 := by
  classical
  obtain ⟨φ, hφ, hφ'⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem (hA.notMem_span hi) inferInstance
  have h : ∀ x : T → K, x ⬝ᵥ (dotProductEquiv K T).symm φ = φ x := fun x => by
    rw [dotProduct_comm]
    exact LinearMap.congr_fun ((dotProductEquiv K T).apply_symm_apply φ) x
  refine ⟨(φ (U i))⁻¹ • (dotProductEquiv K T).symm φ, ?_, fun j hj hne => ?_⟩
  · rw [dotProduct_smul, h, smul_eq_mul, inv_mul_cancel₀ hφ]
  · have h' := Submodule.mem_map_of_mem (f := φ) (Submodule.subset_span
      (Set.mem_image_of_mem U ⟨hj, hne⟩) : U j ∈ Submodule.span K (U '' (A \ {i})))
    rw [hφ', Submodule.mem_bot] at h'
    rw [dotProduct_smul, h, h', smul_zero]

end PosetLaws.Tools
