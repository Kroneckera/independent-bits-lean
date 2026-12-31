/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Percolation.Influence.HyperedgeClock.Scalar.Constants
public import Percolation.Influence.HyperedgeClock.Scalar.Mellin

/-!
# Mellin comparison for the hyperedge clock

The two branches of the mass kernel agree with the piecewise comparison weight. The dilation
by `200` takes the smallest admissible endpoint to `6`. See `GUIDE.md` §11.6.
-/

@[expose] public section

open Real

namespace Percolation.Influence.HyperedgeClock

private theorem cutoff_le : exp (-12) ≤ 1 / 162000 := by
  have h := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 12
  rw [← exp_natCast_mul] at h
  norm_num at h
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) h)

private theorem crossover_le : (41 / 20 : ℝ) * 3 ^ hAlpha ≤ 1027 / 500 := by
  have h : log 3 * hAlpha ≤ 17 / 10000 := by
    unfold hAlpha
    linarith only [log_three_lt_d9]
  rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
  have he := (exp_le_exp.mpr h).trans
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 41 / 20)).trans (by norm_num)

private theorem kernel_bounds (x : ℝ) :
    0 ≤ hKernel x ∧ hKernel x ≤ pieceWeight (9 / 200) (1 / 20) (41 / 20) 0 x := by
  rw [hKernel_apply, show hThresh = 9 / 200 by norm_num [hThresh]]
  rcases lt_or_ge x (9 / 200) with h | h
  · rw [pieceWeight_of_lt h, max_eq_left h.le, ite_eq_right h.not_ge]
    norm_num
  rw [pieceWeight_of_le h, max_eq_right h, ite_eq_left h]
  exact ⟨by positivity, le_of_eq (by ring)⟩

/-- Above the mass cutoff, the positive likelihood excess is paid for by the likelihood at
`200` times the thinning parameter. The exposure `B` is arbitrary. -/
theorem hyperedge_mellin_le {y : ℕ} (hy : 0 < y) (B : ℝ)
    (hu : 3 / 100 ≤ exp (-12) * √y) :
    (∫ L in Set.Ioi (12 : ℝ), hDens L * hKernel (exp (-L) * √y) *
      max (exp (exp (-L) * B) * (1 - exp (-L)) ^ y - 1) 0) ≤
      hC0 * (200 : ℝ) ^ hAlpha * ∫ L in Set.Ioi (12 : ℝ),
        hDens L * (exp (200 * exp (-L) * B) * (1 - 200 * exp (-L)) ^ y) := by
  unfold hDens hC0
  refine mellin_likelihood_change hy (T := 200) (by norm_num) (by unfold hAlpha; positivity)
    hKernel (fun t => max (t - 1) 0) ?_
  refine mellin_likelihood_le hy (δ := 13 / 10000) (d := 5 / 10000) (h := 9 / 200)
    (A₀ := 1 / 20) (A₁ := 41 / 20) (A₂ := 1027 / 500) (r := 3) (by positivity) (by norm_num)
    (by linarith only [hu]) (by norm_num) ?_ (by norm_num) (by norm_num)
    (by norm_num [hAlpha]) (by norm_num [hAlpha]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [Set.mem_Icc]) (by norm_num) crossover_le ?_ ?_
    (fun x _ => kernel_bounds x) (fun _ _ => le_rfl)
  · have hp : 0 < √(y : ℝ) := by positivity
    rw [div_le_iff₀ hp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [cutoff_le]) hp.le
  · rw [integral_pieceWeight (by norm_num) (by norm_num)]
    norm_num [hAlpha]
  · intro z _
    have hj := hc_mellinJ_le_202 z
    norm_num [hAlpha] at hj ⊢
    exact hj

end Percolation.Influence.HyperedgeClock
