/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.LinearAlgebra.CliffordOperators
public import Mathlib.Algebra.Field.ZMod
public import PosetLaws.Tools.LinearAlgebra.HalfSpaceSystem
public import Mathlib.LinearAlgebra.QuadraticForm.Dual

/-!
# Half-space systems

A *half-space system* (`IsHalfSpaceSystem B F d`) is a family of `2 * d`-dimensional subspaces
`F i` of a `4 * d`-dimensional space with a nondegenerate symmetric bilinear form `B` such that
`F i` meets its orthogonal complement `(F i)ᗮ` and every other `F j` only in `0`, while
`F i ⊓ (F j)ᗮ` has dimension `d` for `i ≠ j`. The orthogonal complements again form such a system
(`IsHalfSpaceSystem.orthogonal`).

Half-space systems with any finite number of subspaces and `d > 0` exist over every field
(`exists_isHalfSpaceSystem_of_field`), in particular over `ZMod 2` (`exists_isHalfSpaceSystem`).
For the construction, take operators `A i`, `B i` on a space `V` as in
`exists_ker_sub_eq_bot_and_finrank_ker_sub`. The graphs `P i` of `A i` and `Q i` of `B i` are
half-dimensional subspaces of `H = V × V`, and `P i ⊓ Q j` has dimension `0` or `dim V / 2`
according to whether `i = j`. In `Dual H × H` with the pairing `⟪(f, x), (g, y)⟫ = f y + g x`
the subspaces `(Q i)⁰ × P i`, where `U⁰` is the annihilator of `U`, form a half-space system with
orthogonal complements `(P i)⁰ × Q i` (`isHalfSpaceSystem_dualProd`).

See `GUIDE.md` §3.5.
-/

@[expose] public section

namespace PosetLaws.Tools

open Module

universe u

/-! ### Graphs and annihilators -/

section Construction

variable {K V H : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup H] [Module K H]

/-- The dimension of the graph of a linear map is the dimension of its domain. -/
theorem finrank_graph (T : V →ₗ[K] H) : finrank K T.graph = finrank K V := by
  rw [T.graph_eq_range_prod]
  exact LinearMap.finrank_range_of_inj fun _ _ h => congrArg Prod.fst h

/-- The graphs of `S` and `T` meet in the graph of their restriction to the kernel of `S - T`. -/
theorem finrank_graph_inf_graph (S T : V →ₗ[K] H) :
    finrank K ↥(S.graph ⊓ T.graph) = finrank K (LinearMap.ker (S - T)) := by
  have h : S.graph ⊓ T.graph = (LinearMap.ker (S - T)).map (LinearMap.id.prod S) := by
    ext ⟨v, w⟩
    constructor
    · rintro ⟨h₁ : w = S v, h₂ : w = T v⟩
      exact ⟨v, sub_eq_zero.2 (h₁.symm.trans h₂), Prod.ext rfl h₁.symm⟩
    · rintro ⟨v, hv, rfl, rfl⟩
      exact ⟨rfl, sub_eq_zero.1 hv⟩
  rw [h]
  exact (Submodule.equivMapOfInjective _ (fun _ _ h => congrArg Prod.fst h) _).finrank_eq.symm

/-- The dimension of a product of subspaces is the sum of their dimensions. -/
theorem finrank_submodule_prod [FiniteDimensional K V] [FiniteDimensional K H]
    (U : Submodule K V) (W : Submodule K H) :
    finrank K (U.prod W) = finrank K U + finrank K W := by
  rw [(U.prodEquiv W).finrank_eq, finrank_prod]

/-- Two subspaces whose dimensions add up to the dimension of the space meet in the same dimension
as their annihilators. -/
theorem finrank_dualAnnihilator_inf_dualAnnihilator [FiniteDimensional K H] {U W : Submodule K H}
    (h : finrank K U + finrank K W = finrank K H) :
    finrank K ↥(U.dualAnnihilator ⊓ W.dualAnnihilator) = finrank K ↥(U ⊓ W) := by
  rw [← Submodule.dualAnnihilator_sup_eq]
  have h₁ := Subspace.finrank_add_finrank_dualAnnihilator_eq (U ⊔ W)
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq U W
  omega

/-- The canonical pairing on `Dual K H × H` is nondegenerate. -/
theorem nondegenerate_dualProd : (LinearMap.dualProd K H).Nondegenerate :=
  (LinearMap.isSymm_dualProd K H).isRefl.nondegenerate_iff_separatingLeft.2 <|
    (LinearMap.separatingLeft_dualProd K H).2 (Module.eval_apply_injective K)

/-- Let `U⁰` be the annihilator of `U`. The orthogonal complement of `U⁰ × W` for the canonical
pairing on `Dual K H × H` is `W⁰ × U`. -/
theorem orthogonal_dualProd_dualAnnihilator_prod (U W : Submodule K H) :
    (LinearMap.dualProd K H).orthogonal (U.dualAnnihilator.prod W) =
      W.dualAnnihilator.prod U := by
  ext ⟨g, y⟩
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, Prod.forall, Submodule.mem_prod,
    LinearMap.dualProd_apply_apply, and_imp]
  refine ⟨fun h => ⟨(Submodule.mem_dualAnnihilator g).2 fun x hx => ?_, ?_⟩, ?_⟩
  · simpa using h 0 x (zero_mem _) hx
  · exact (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U y).1 fun f hf => by
      simpa using h f 0 hf (zero_mem _)
  · rintro ⟨hg, hy⟩ f x hf hx
    rw [(Submodule.mem_dualAnnihilator f).1 hf y hy, (Submodule.mem_dualAnnihilator g).1 hg x hx,
      add_zero]

/-- Let `P i` and `Q i` be `d`-dimensional subspaces of a `2 * d`-dimensional space `H`. If
different `P i`, different `Q i`, and `P i` and `Q i` meet only in `0`, and `P i ⊓ Q j` has
dimension `d / 2` for `i ≠ j`, then the subspaces `(Q i)⁰ × P i` of `Dual K H × H` form a
half-space system, where `U⁰` is the annihilator of `U`. -/
theorem isHalfSpaceSystem_dualProd [FiniteDimensional K H] {ι : Type*} {P Q : ι → Submodule K H}
    {d : ℕ} (hH : finrank K H = 2 * d) (hP : ∀ i, finrank K (P i) = d)
    (hQ : ∀ i, finrank K (Q i) = d) (hPP : ∀ i j, i ≠ j → finrank K ↥(P i ⊓ P j) = 0)
    (hQQ : ∀ i j, i ≠ j → finrank K ↥(Q i ⊓ Q j) = 0) (hPQ : ∀ i, finrank K ↥(P i ⊓ Q i) = 0)
    (hPQ' : ∀ i j, i ≠ j → 2 * finrank K ↥(P i ⊓ Q j) = d) :
    IsHalfSpaceSystem (LinearMap.dualProd K H) (fun i => (Q i).dualAnnihilator.prod (P i)) d where
  isSymm := LinearMap.BilinForm.isSymm_iff.2 (LinearMap.isSymm_dualProd K H)
  nondegenerate := nondegenerate_dualProd
  finrank_eq := by
    rw [finrank_prod, Subspace.dual_finrank_eq, hH]
    omega
  finrank_F i := by
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq (Q i)
    rw [finrank_submodule_prod, hP]
    rw [hQ, hH] at this
    omega
  disjoint_orthogonal i := by
    rw [orthogonal_dualProd_dualAnnihilator_prod, disjoint_iff, Submodule.prod_inf_prod,
      ← Submodule.finrank_eq_zero (R := K), finrank_submodule_prod,
      finrank_dualAnnihilator_inf_dualAnnihilator (by rw [hP, hQ, hH, two_mul]),
      inf_comm (Q i), hPQ]
  disjoint i j hij := by
    rw [disjoint_iff, Submodule.prod_inf_prod, ← Submodule.finrank_eq_zero (R := K),
      finrank_submodule_prod,
      finrank_dualAnnihilator_inf_dualAnnihilator (by rw [hQ, hQ, hH, two_mul]), hQQ i j hij,
      hPP i j hij]
  finrank_inf i j hij := by
    rw [orthogonal_dualProd_dualAnnihilator_prod, Submodule.prod_inf_prod, finrank_submodule_prod,
      finrank_dualAnnihilator_inf_dualAnnihilator (by rw [hP, hQ, hH, two_mul]), inf_comm (Q i)]
    have h₁ := hPQ' i j hij
    have h₂ := hPQ' j i hij.symm
    omega

end Construction

/-! ### Existence -/

/-- **Half-space systems exist** over every field, with any finite number of subspaces. -/
theorem exists_isHalfSpaceSystem_of_field (K : Type u) [Field K] (ι : Type*) [Finite ι] :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L) (_ : FiniteDimensional K L)
      (B : LinearMap.BilinForm K L) (F : ι → Submodule K L) (d : ℕ),
      0 < d ∧ IsHalfSpaceSystem B F d := by
  obtain ⟨V, _, _, _, _, A, B, hAA, hBB, hAB, hAB'⟩ :=
    exists_ker_sub_eq_bot_and_finrank_ker_sub K ι
  refine ⟨Dual K (V × V) × (V × V), _, _, inferInstance, _, _, finrank K V, finrank_pos,
    isHalfSpaceSystem_dualProd (P := fun i => (A i).graph) (Q := fun i => (B i).graph)
      ?_ (fun i => finrank_graph _) (fun i => finrank_graph _) ?_ ?_ ?_ ?_⟩
  · rw [finrank_prod, two_mul]
  · intro i j hij
    rw [finrank_graph_inf_graph, hAA i j hij, finrank_bot]
  · intro i j hij
    rw [finrank_graph_inf_graph, hBB i j hij, finrank_bot]
  · intro i
    rw [finrank_graph_inf_graph, hAB, finrank_bot]
  · intro i j hij
    rw [finrank_graph_inf_graph, hAB' i j hij]

/-- **Half-space systems exist** over `ZMod 2`, with any finite number of subspaces of a finite
space. -/
theorem exists_isHalfSpaceSystem (ι : Type*) [Finite ι] :
    ∃ (L : Type) (_ : AddCommGroup L) (_ : Module (ZMod 2) L) (_ : Finite L)
      (B : LinearMap.BilinForm (ZMod 2) L) (F : ι → Submodule (ZMod 2) L) (d : ℕ),
      0 < d ∧ IsHalfSpaceSystem B F d := by
  obtain ⟨L, _, _, _, h⟩ := exists_isHalfSpaceSystem_of_field (ZMod 2) ι
  exact ⟨L, _, _, Module.finite_of_finite (ZMod 2), h⟩

end PosetLaws.Tools
