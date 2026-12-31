/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.ChildNode
public import Percolation.Tools.Analysis.LogSum

/-!
# Public and hidden potentials of the operational clock

The log-sum inequality bounds the public potential in terms of the total intensity.
The hidden potential is the mean of two nonnegative conditional surprises.
See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset ProbabilityTheory

namespace Percolation.Influence.Clock.ClockNode

variable {L V E T : Type*} [Fintype L] [DecidableEq L] [Fintype V] [Fintype E] [DecidableEq E]
  {M : ClockModel L V E T} {G : Network V E} {a b : V} (n : ClockNode M G a b)

/-- The posterior mass of a label is nonnegative. -/
theorem post_nonneg (j : L) : 0 ≤ n.post j :=
  mul_nonneg (n.density_nonneg j) (bernProb_nonneg (isBias_rateBias n.rate_nonneg) _)

/-- Positive mass requires a label of positive intensity. -/
theorem intensity_pos {j : L} (hj : 0 < n.post j) : 0 < M.intensity G n.state j :=
  mul_pos (n.support j hj) (pos_of_mul_pos_right hj (n.density_nonneg j))

/-- The total intensity of the labelled events is positive. -/
theorem sum_intensity_pos : 0 < ∑ j, M.intensity G n.state j := by
  have h : (∑ j, n.post j) ≠ 0 := n.post_sum.trans_ne one_ne_zero
  obtain ⟨j, hj, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  exact sum_pos' (fun i _ => mul_nonneg (n.rate_nonneg _) (bernProb_nonneg
    (isBias_rateBias n.rate_nonneg) _))
    ⟨j, hj, n.intensity_pos ((n.post_nonneg j).lt_of_ne hne.symm)⟩

/-- The label potential is maximal at the normalized intensities. -/
theorem potF_le_log_sum : M.potF G n.state n.post ≤ Real.log (∑ j, M.intensity G n.state j) := by
  have h := Real.mul_log_sum_div_le univ (a := n.post) (b := M.intensity G n.state)
    (fun i _ => n.post_nonneg i) (fun i _ => mul_nonneg (n.rate_nonneg _)
      (bernProb_nonneg (isBias_rateBias n.rate_nonneg) _)) fun i _ hz =>
        (n.post_nonneg i).eq_or_lt.elim Eq.symm fun hp => absurd hz (n.intensity_pos hp).ne'
  rw [post_sum, one_mul, one_div, Real.log_inv] at h
  have eq (j) : Real.log (n.post j / M.intensity G n.state j) =
      -Real.log (M.intensity G n.state j / n.post j) := by rw [← Real.log_inv, inv_div]
  simp only [eq, mul_neg, sum_neg_distrib, neg_le_neg_iff] at h
  exact h

/-- A label's contribution can be calculated without dividing by its event probability. -/
theorem potF_eq_sum_density : M.potF G n.state n.post =
    ∑ j, n.post j * Real.log (n.state.rate (M.edge j) / n.density j) := by
  refine sum_congr rfl fun j _ => ?_
  rcases (n.post_nonneg j).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul]
  · have hq : 0 < M.labelProb G n.state j := pos_of_mul_pos_right hp (n.density_nonneg j)
    rw [ClockModel.intensity_apply, post_apply, mul_div_mul_right _ _ hq.ne']

/-- The weight of each hidden history is nonnegative. -/
theorem armWeight_nonneg (arm : Bool) (γ : ArmState L V E) : 0 ≤ n.armWeight arm γ :=
  mul_nonneg (n.armDensity_nonneg _ _) (mul_nonneg
    (bernProb_nonneg (isBias_rateBias n.rate_nonneg) _)
    (bernProb_nonneg (isBias_rateBias n.rate_nonneg) _))

/-- Each arm posterior has mass one. -/
@[simp] theorem armWeight_sum (arm : Bool) : ∑ γ, n.armWeight arm γ = 1 := by
  rw [← sum_fiberwise univ ArmState.label]
  simp only [n.armWeight_marginal, n.post_sum]

/-- At a history of positive weight the exterior event has positive probability. -/
theorem successProb_pos {arm : Bool} {γ : ArmState L V E} (h : 0 < n.armWeight arm γ) :
    0 < γ.successProb G n.state (if arm then b else a) :=
  pos_of_mul_pos_right (pos_of_mul_pos_right h (n.armDensity_nonneg _ _))
    (bernProb_nonneg (isBias_rateBias n.rate_nonneg) _)

/-- The mean arm surprise is nonnegative. -/
theorem hbar_nonneg : 0 ≤ n.hbar := by
  refine div_nonneg (sum_nonneg fun arm _ => sum_nonneg fun γ _ => ?_) zero_le_two
  rcases (n.armWeight_nonneg arm γ).eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
  exact mul_nonneg hp.le (neg_nonneg.mpr (Real.log_nonpos (n.successProb_pos hp).le
    (bernProb_le_one (isBias_rateBias n.rate_nonneg) _)))

end Percolation.Influence.Clock.ClockNode
