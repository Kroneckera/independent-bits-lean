/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Moments.Bounded
public import PosetLaws.Undecidability.Moments.Incidence
public import PosetLaws.Undecidability.QuadValidity.Lift

/-!
# From quadratic forms in a law to quadratics in the moments

An instance `e = (L, Z)` of quadratic validity on `U(B n)` (GUIDE.md §6) becomes the quadratic
`quadPoly e = ∑ⱼ (Lⱼ ∘ mobius)² - (Z ∘ mobius)²` in the squarefree moments of `n` increasing
functions with values in `[0, 1]` (GUIDE.md §10). Here `mobius` writes the masses of a law on
`Cube n` as integer linear forms in its upper masses (`mobiusPoly`). Every monomial of
`quadPoly e` has two factors (`isHomogeneous_quadPoly`), and the value at the upper masses of `ν` is
`oneNegSquare e ν` (`eval_quadPoly`, Möbius inversion). The bounded moment vectors are the upper
masses of the finite image laws (`Moments/Bounded`), so `quadPoly e` is valid on them exactly if `e`
is valid on `U(B n)` (`quadValid_iff_valid_quadPoly`). The map is primitive recursive
(`primrec_quadPoly`).
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset

variable {n : ℕ}

/-! ### The Möbius forms as moment polynomials -/

/-- The Möbius transform at `v` as a linear moment polynomial. -/
def mobiusPoly (v : Cube n) : MomentPoly n :=
  (cubeList n).map fun y => (Cube.mobiusCoeff v y, [y])

theorem eval_mobiusPoly (v : Cube n) (k : Cube n → ℝ) :
    (mobiusPoly v).eval k = Cube.mobius k v := by
  unfold mobiusPoly PolyList.eval Cube.mobius
  rw [List.map_map, ← sum_cubeList_map]
  congr 1
  refine List.map_congr_left fun y _ => ?_
  simp

theorem isHomogeneous_mobiusPoly (v : Cube n) : (mobiusPoly v).IsHomogeneous 1 := by
  intro t ht
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 ht
  rfl

/-! ### The quadratic of an instance -/

/-- The moment quadratic of an instance `(L, Z)`: `∑ⱼ (Lⱼ ∘ mobius)² - (Z ∘ mobius)²`, the
quadratic of the instance with the Möbius forms in the place of the masses. -/
def quadPoly (e : List (LinForm (Cube n)) × LinForm (Cube n)) : MomentPoly n :=
  (oneNegSquarePoly e).subst mobiusPoly

theorem eval_quadPoly (e : List (LinForm (Cube n)) × LinForm (Cube n)) (k : Cube n → ℝ) :
    (quadPoly e).eval k = oneNegSquare e (Cube.mobius k) := by
  simp only [quadPoly, PolyList.eval_subst, eval_mobiusPoly, eval_oneNegSquarePoly]

theorem isHomogeneous_quadPoly (e : List (LinForm (Cube n)) × LinForm (Cube n)) :
    (quadPoly e).IsHomogeneous 2 :=
  (isHomogeneous_oneNegSquarePoly e).subst isHomogeneous_mobiusPoly

theorem primrec_quadPoly :
    Primrec (quadPoly : List (LinForm (Cube n)) × LinForm (Cube n) → MomentPoly n) :=
  PolyList.primrec_subst ((Primrec.dom_finite mobiusPoly).comp Primrec.snd)
    primrec_oneNegSquarePoly

/-! ### Validity -/

/-- An instance is valid on `U(B n)` iff its moment quadratic is valid on `C_n`. -/
theorem quadValid_iff_valid_quadPoly (e : List (LinForm (Cube n)) × LinForm (Cube n)) :
    QuadValid n e ↔ (quadPoly e).Valid (boundedMomentSet n) := by
  rw [quadraticValidityFinite]
  refine ⟨fun h k hk => ?_, fun h ν hν => ?_⟩
  · obtain ⟨ν, hν, rfl⟩ := exists_upperMass_eq_of_mem_boundedMomentSet hk
    rw [eval_quadPoly, Cube.mobius_upperMass]
    exact h ν hν
  · have := h _ (indicatorMomentSet_subset_boundedMomentSet (upperMass_mem_indicatorMomentSet hν))
    rwa [eval_quadPoly, Cube.mobius_upperMass] at this

end PosetLaws.Undecidability
