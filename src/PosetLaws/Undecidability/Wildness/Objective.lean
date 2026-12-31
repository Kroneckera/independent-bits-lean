/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.FourPortPrice.Defs
public import PosetLaws.Undecidability.Wildness.Setting
public import Mrdp.NumberTheory.Dioph.PolyMvPolynomial

/-!
# The objective of the dilated cap sampler

From a polynomial `Q(t, μ)` in the parameter and the atom masses of `B_m`, a dyadic `τ > 0` and a
constant `c`, the objective `f(μ) = μ_top + c Q(μ_top / τ, μ)`, a polynomial in the atom masses
alone (`samplerObjective`); it is quadratic when `Q` is.

Outline: GUIDE.md §11.8.
-/

@[expose] public section

namespace PosetLaws.Undecidability.Wildness

open MvPolynomial FourPortPrice

variable {m : ℕ}

/-- The substitution `t ↦ μ_top / τ`, `μ_a ↦ μ_a` of the parameter and the atom masses. -/
noncomputable def samplerSubst (τ : ℚ) : Option (Cube m) → MvPolynomial (Cube m) ℚ :=
  fun o => o.elim (C τ⁻¹ * X ⊤) X

/-- The objective `f(μ) = μ_top + c Q(μ_top / τ, μ)`. -/
noncomputable def samplerObjective (Q : MvPolynomial (Option (Cube m)) ℚ) (τ c : ℚ) :
    MvPolynomial (Cube m) ℚ :=
  X ⊤ + C c * aeval (samplerSubst τ) Q

/-- The value of the objective: `f(μ) = μ_top + c Q(μ_top / τ, μ)`. -/
theorem aeval_samplerObjective (Q : MvPolynomial (Option (Cube m)) ℚ) (τ c : ℚ)
    (μ : Cube m → ℝ) :
    aeval μ (samplerObjective Q τ c) = μ ⊤ + c * priceEval Q (μ ⊤ / τ) μ := by
  have hfun : (fun o : Option (Cube m) => aeval μ (samplerSubst τ o)) =
      fun o : Option (Cube m) => o.elim (μ ⊤ / (τ : ℝ)) μ := by
    funext o
    cases o with
    | none =>
      change aeval μ (C τ⁻¹ * X ⊤ : MvPolynomial (Cube m) ℚ) = μ ⊤ / (τ : ℝ)
      rw [map_mul, aeval_C, aeval_X]
      simp [div_eq_inv_mul]
    | some i =>
      change aeval μ (X i : MvPolynomial (Cube m) ℚ) = μ i
      exact aeval_X μ i
  unfold samplerObjective priceEval
  rw [map_add, map_mul, aeval_X, aeval_C, MvPolynomial.comp_aeval_apply, hfun]
  simp

/-- The objective is quadratic when `Q` is. -/
theorem totalDegree_samplerObjective_le {Q : MvPolynomial (Option (Cube m)) ℚ}
    (hQ : Q.totalDegree ≤ 2) (τ c : ℚ) : (samplerObjective Q τ c).totalDegree ≤ 2 := by
  have hg : ∀ o : Option (Cube m), (samplerSubst τ o).totalDegree ≤ 1 := by
    intro o
    cases o with
    | none =>
      change (C τ⁻¹ * X ⊤ : MvPolynomial (Cube m) ℚ).totalDegree ≤ 1
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, totalDegree_X]
    | some i =>
      change (X i : MvPolynomial (Cube m) ℚ).totalDegree ≤ 1
      rw [totalDegree_X]
  have hS := totalDegree_aeval_le_of_le_one _ hg Q
  unfold samplerObjective
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_X]
    norm_num
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact hS.trans hQ

end PosetLaws.Undecidability.Wildness
