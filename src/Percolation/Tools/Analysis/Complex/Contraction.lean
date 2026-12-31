/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Contractions of a ball and perturbations of the identity

Outline: `GUIDE.md` §12.14a.

Two consequences of the Banach fixed point theorem and of the geometric series, in the form in which
the quantitative implicit function theorem uses them.

* `Percolation.Expansion.exists_fixedPoint_closedBall`: a contraction of a closed ball with factor
  `1 / 2` has a unique fixed point, which lies in every invariant closed set through the centre.
* `Percolation.Expansion.exists_clEquiv_of_norm_comp_sub_id_le`: an operator `A` with
  `‖L ∘ A - id‖ ≤ 1 / 2` for an invertible `L` is invertible, and `‖A⁻¹‖ ≤ 2 ‖L‖`.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace Percolation.Expansion

/-- **Fixed point of a contraction of a ball.** Let `T` contract distances in `closedBall 0 r` by
the factor `1 / 2`, and let `‖T 0‖ ≤ r / 2`. Then `T` has a unique fixed point in the ball. It
belongs to every closed set that contains `0` and is invariant under `T` inside the ball. -/
theorem exists_fixedPoint_closedBall {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {T : E → E} {r : ℝ} (hr : 0 ≤ r)
    (hT : ∀ z₁ ∈ closedBall (0 : E) r, ∀ z₂ ∈ closedBall (0 : E) r,
      ‖T z₁ - T z₂‖ ≤ 1 / 2 * ‖z₁ - z₂‖) (hT0 : ‖T 0‖ ≤ r / 2) :
    ∃ z ∈ closedBall (0 : E) r, T z = z ∧ (∀ z' ∈ closedBall (0 : E) r, T z' = z' → z' = z) ∧
      ∀ S : Set E, IsClosed S → (0 : E) ∈ S → (∀ x ∈ S ∩ closedBall 0 r, T x ∈ S) → z ∈ S := by
  have h0 : (0 : E) ∈ closedBall (0 : E) r := mem_closedBall_self hr
  have hmaps : MapsTo T (closedBall 0 r) (closedBall 0 r) := fun z hz => by
    have h := hT z hz 0 h0
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [sub_zero] at h
    linarith [norm_le_insert' (T z) (T 0)]
  have hcontr : ContractingWith (1 / 2) (hmaps.restrict T _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_⟩
    simpa [Subtype.dist_eq, dist_eq_norm] using hT z₁ z₁.property z₂ z₂.property
  obtain ⟨z, hz, hfix, hlim, -⟩ :=
    hcontr.exists_fixedPoint' isClosed_closedBall.isComplete hmaps h0 (edist_ne_top _ _)
  refine ⟨z, hz, hfix, fun z' hz' hfix' => ?_, fun S hS h0S hinv => ?_⟩
  · have h := hT z' hz' z hz
    rw [hfix', hfix] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  · have hiter : ∀ n, T^[n] 0 ∈ S ∩ closedBall 0 r := fun n => by
      induction n with
      | zero => exact ⟨h0S, h0⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨hinv _ ih, hmaps ih.2⟩
    exact hS.mem_of_tendsto hlim (Eventually.of_forall fun n => (hiter n).1)

/-- **Perturbation of the identity.** If `‖L ∘ A - id‖ ≤ 1 / 2` for an invertible `L` with
`‖L‖ ≤ M`, then `A` is invertible with `‖A⁻¹‖ ≤ 2 * M`. -/
theorem exists_clEquiv_of_norm_comp_sub_id_le {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {A L : E →L[𝕜] E} {M : ℝ}
    (hL : ‖L‖ ≤ M) (hcomp : ‖L.comp A - ContinuousLinearMap.id 𝕜 E‖ ≤ 1 / 2)
    (hLunit : IsUnit L) :
    ∃ e : E ≃L[𝕜] E, (e : E →L[𝕜] E) = A ∧ ‖(e.symm : E →L[𝕜] E)‖ ≤ 2 * M := by
  have hLA : IsUnit (L * A) := by
    have h : ‖1 - L * A‖ < 1 := by
      rw [norm_sub_rev]
      exact hcomp.trans_lt (by norm_num)
    simpa using isUnit_one_sub_of_norm_lt_one h
  obtain ⟨u, rfl⟩ : IsUnit A := (hLunit.unit.isUnit_units_mul A).1 hLA
  refine ⟨ContinuousLinearEquiv.unitsEquiv 𝕜 E u, rfl, ?_⟩
  set e := ContinuousLinearEquiv.unitsEquiv 𝕜 E u
  have hM : 0 ≤ M := (norm_nonneg L).trans hL
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  set x := e.symm y
  have hy : (u : E →L[𝕜] E) x = y := e.apply_symm_apply y
  have h1 : ‖L y - x‖ ≤ 1 / 2 * ‖x‖ := by
    have h := (L.comp (u : E →L[𝕜] E) - ContinuousLinearMap.id 𝕜 E).le_of_opNorm_le hcomp x
    simpa [hy] using h
  have h2 : ‖L y‖ ≤ M * ‖y‖ := L.le_of_opNorm_le hL y
  change ‖x‖ ≤ 2 * M * ‖y‖
  linarith [norm_sub_norm_le x (L y), norm_sub_rev x (L y)]

end Percolation.Expansion
