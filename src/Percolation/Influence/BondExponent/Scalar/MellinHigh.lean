/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Percolation.Influence.BondExponent.Scalar.Constants
public import Percolation.Influence.BondExponent.Scalar.Mellin

/-!
# Mellin comparison for the bond clock

The constant-core rank kernel has crossover radius at most `9 / 4`. Enlarging the thinning
parameter by `120` ensures that the comparison interval reaches `6`. See `GUIDE.md` §11.6.
-/

@[expose] public section

open Real

namespace Percolation.Influence.BondExponent

private theorem cutoff_le : exp (-10) ≤ 1 / 22000 := by
  have h := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 10
  rw [← exp_natCast_mul] at h
  norm_num at h
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) h)

private theorem crossover_le : (9 / 4 : ℝ) ^ bAlpha ≤ 1003 / 1000 := by
  have h : log (9 / 4) * bAlpha ≤ 29 / 10000 := by
    rw [show (9 / 4 : ℝ) = 3 ^ 2 / 2 ^ 2 by norm_num,
      log_div (by positivity) (by positivity), log_pow, log_pow]
    unfold bAlpha
    push_cast
    linarith only [log_three_lt_d9, log_two_gt_d9]
  rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 9 / 4)]
  exact (exp_le_exp.mpr h).trans
    ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))

private theorem kernel_bounds (x : ℝ) :
    0 ≤ bKernel x ∧ bKernel x ≤ pieceWeight (3 / 25) 1 1 0 x := by
  rw [bKernel_apply, show bThresh = 3 / 25 by norm_num [bThresh]]
  refine ⟨by positivity, ?_⟩
  rcases lt_or_ge x (3 / 25) with h | h
  · rw [pieceWeight_of_lt h, max_eq_left h.le, sub_zero]
  rw [pieceWeight_of_le h, max_eq_right h, sub_zero]

/-- Above the rank cutoff, the signed likelihood excess is paid for by the likelihood at
`120` times the thinning parameter. The exposure `B` is arbitrary. -/
theorem bond_mellin_le {y : ℕ} (hy : 0 < y) (B : ℝ)
    (hu : 5 / 100 ≤ exp (-10) * √y) :
    (∫ L in Set.Ioi bL0, bDens L * bKernel (exp (-L) * √y) *
      (exp (exp (-L) * B) * (1 - exp (-L)) ^ y - 1)) ≤
      bC * (120 : ℝ) ^ bAlpha * ∫ L in Set.Ioi bL0,
        bDens L * (exp (120 * exp (-L) * B) * (1 - 120 * exp (-L)) ^ y) := by
  unfold bDens bL0
  rw [show bC = 427 / 2000 by norm_num [bC]]
  refine mellin_likelihood_change hy (T := 120) (by norm_num) (by unfold bAlpha; positivity)
    bKernel (fun t => t - 1) ?_
  refine mellin_likelihood_le hy (δ := 55 / 10000) (d := 2 / 1000) (h := 3 / 25)
    (A₀ := 1) (A₁ := 1) (A₂ := 1003 / 1000) (r := 9 / 4) (by positivity) (by norm_num)
    (by linarith only [hu]) (by norm_num) ?_ (by norm_num) (by norm_num)
    (by norm_num [bAlpha]) (by norm_num [bAlpha]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [Set.mem_Icc]) (by norm_num)
    (by rw [one_mul]; exact crossover_le) ?_ ?_ (fun x _ => kernel_bounds x)
    (fun _ _ => le_max_left _ _)
  · have hp : 0 < √(y : ℝ) := by positivity
    rw [div_le_iff₀ hp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [cutoff_le]) hp.le
  · rw [integral_pieceWeight (by norm_num) (by norm_num)]
    norm_num [bAlpha]
  · intro z _
    have hj := be_mellinJ_le_61 z
    norm_num [bAlpha] at hj ⊢
    exact hj

end Percolation.Influence.BondExponent
