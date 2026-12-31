/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Percolation.Influence.Clock.Step.Potential

/-!
# Terminal estimates for connection clocks

A square-root bound on the total label intensity controls the public potential at a stop.
At the root, a bound on the logarithmic derivative gives a power bound on fair influence.
See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset ProbabilityTheory Real

namespace Percolation.Influence.Clock

variable {V E L T : Type*} [Fintype E]

/-- The total intensity of the fair rates is bounded by the number of coordinates. -/
theorem sum_log_two_le_card (E : Type*) [Fintype E] :
    (∑ _ : E, log 2) ≤ (Fintype.card E : ℝ) := by
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (log_two_lt_d9.le.trans (by norm_num))

/-- A square-root budget is positive on a normalized node and bounds its log potential. -/
theorem ClockNode.potF_le_half_log [Fintype V] [Fintype L] [DecidableEq L] [DecidableEq E]
    {M : ClockModel L V E T} {G : Network V E} {a b : V} (nd : ClockNode M G a b) {Z : ℝ}
    (h : ∑ j, M.intensity G nd.state j ≤ √Z / 2) :
    0 < Z ∧ M.potF G nd.state nd.post ≤ log Z / 2 := by
  have hs := h.trans (half_le_self (sqrt_nonneg _))
  have hz := sqrt_pos.mp (nd.sum_intensity_pos.trans_le hs)
  exact ⟨hz, nd.potF_le_log_sum.trans ((log_le_log nd.sum_intensity_pos hs).trans_eq
    (log_sqrt hz.le))⟩

/-- Passing from a fair rate derivative to fair influence costs at most two log units.
The derivative bound need only be proved when it is positive and the cube is nonempty. -/
theorem sum_influence_le_of_log_rateDeriv_le [DecidableEq E] (f : (E → Bool) → ℝ) {A p : ℝ}
    (h : 1 ≤ Fintype.card E →
      let I := rateDeriv (fun _ : E => log 2) f
      0 < I → log I ≤ A - 2 + log (Fintype.card E) * p) :
    ∑ i, influence (fun _ => 1 / 2) f i ≤ exp A * (Fintype.card E : ℝ) ^ p := by
  rcases le_or_gt (∑ i, influence (fun _ => 1 / 2) f i) 0 with hs | hs
  · exact hs.trans (by positivity)
  obtain ⟨e, _, _⟩ := exists_ne_zero_of_sum_ne_zero hs.ne'
  have hm : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e⟩
  have hp := half_pos (log_pos one_lt_two)
  have hd := h hm (by rw [rateDeriv_const_log_two]; exact mul_pos hp hs)
  rw [rateDeriv_const_log_two, log_mul hp.ne' hs.ne'] at hd
  have hc : -2 ≤ log (log 2 / 2) := by
    refine le_trans ?_ (log_le_log (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹) ?_)
    · rw [log_inv, log_four_eq]; linarith only [log_two_lt_d9]
    · linarith only [log_two_gt_d9]
  rw [rpow_def_of_pos (Nat.cast_pos.mpr hm), ← exp_add, ← log_le_iff_le_exp hs]
  linarith only [hd, hc]

end Percolation.Influence.Clock
