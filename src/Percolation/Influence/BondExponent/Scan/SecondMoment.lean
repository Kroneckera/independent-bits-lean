/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.Scan.CappedMoments
public import Percolation.Influence.BondExponent.Scalar.Constants
public import Percolation.Tools.Analysis.ExpEstimates

/-!
# The small-component second moment on the ordinary clock

At ages above the minimum, the ceiling in the rank cutoff still permits the factor `1.01`
in front of the quadratic error. See `GUIDE.md` §11.6, rank payment on the ordinary clock.
-/

@[expose] public section

open ProbabilityTheory

namespace Percolation.Influence.BondExponent

/-- Numerical upper bound on the maximum thinning fraction. -/
theorem exp_neg_bL0_le : Real.exp (-bL0) ≤ 1 / 20000 := by
  rw [Real.exp_neg, one_div]
  apply inv_anti₀ (by norm_num)
  have h := Real.pow_le_exp_natCast 10
  rw [show ((10 : ℕ) : ℝ) = bL0 by unfold bL0; norm_num] at h
  exact le_trans (by norm_num) h

/-- The rounded threshold times the square of the thinning fraction is at most `0.0026`. -/
theorem bKStar_mul_sq_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ Real.exp (-bL0)) :
    (bKStar : ℝ) * t ^ 2 ≤ 26 / 10000 := by
  have he : Real.exp (-bL0) ^ 2 = Real.exp (-20) := by
    rw [sq, ← Real.exp_add]
    congr 1
    unfold bL0
    norm_num
  have hs := pow_le_pow_left₀ ht0 ht 2
  have hu := pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_bL0_le 2
  rw [he] at hs hu
  calc
    _ ≤ ((5 / 100 : ℝ) ^ 2 * Real.exp 20 + 1) * Real.exp (-20) :=
      mul_le_mul bKStar_lt.le hs (sq_nonneg t) (by positivity)
    _ = (5 / 100 : ℝ) ^ 2 + Real.exp (-20) := by
      rw [add_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, one_mul]
    _ ≤ _ := by linarith only [hu]

private theorem exp_div_sub_one_le {y d : ℝ} (hy : 0 ≤ y) (hd : 995 / 1000 ≤ d - y) :
    Real.exp (y / d) - 1 ≤ 101 / 100 * y := by
  have hd' : 0 < d - y := by linarith only [hd]
  have hd0 : 0 < d := by linarith only [hd', hy]
  have hu : y / d < 1 := (div_lt_one hd0).mpr (sub_pos.mp hd')
  calc
    _ ≤ 1 / (1 - y / d) - 1 :=
      sub_le_sub (Real.exp_bound_div_one_sub_of_interval (div_nonneg hy hd0.le) hu) le_rfl
    _ = y / (d - y) := by
      rw [one_sub_div hd0.ne', div_div_eq_mul_div, one_mul, div_sub_one hd'.ne',
        sub_sub_cancel]
    _ ≤ _ := by
      rw [div_le_iff₀ hd', mul_comm (101 / 100 : ℝ), mul_assoc]
      exact le_mul_of_one_le_right hy (by linarith only [hd])

/-- The stopped second-moment multiplier is quadratic in the tilt throughout the short range. -/
theorem ratio_pow_bKStar_sub_one_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ Real.exp (-bL0)) :
    ((1 - t) ^ 2 / (1 - 2 * t)) ^ bKStar - 1 ≤ 101 / 100 * (bKStar : ℝ) * t ^ 2 := by
  have ht' := ht.trans exp_neg_bL0_le
  have hd : 0 < 1 - 2 * t := by linarith only [ht']
  have ha : (1 - t) ^ 2 / (1 - 2 * t) = t ^ 2 / (1 - 2 * t) + 1 := by
    rw [div_add_one hd.ne']
    congr 1
    ring
  have hb : 995 / 1000 ≤ 1 - 2 * t - (bKStar : ℝ) * t ^ 2 := by
    linarith only [ht', bKStar_mul_sq_le ht0 ht]
  rw [ha, mul_assoc (101 / 100 : ℝ)]
  refine le_trans ?_ (exp_div_sub_one_le (by positivity) hb)
  rw [mul_div_assoc, Real.exp_natCast_mul]
  exact sub_le_sub (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _) le_rfl

/-- Small components pay at most `1.01 k_* t²` times the probability that the initial class
is not isolated. This is a bound per starting class, with no positive-rate assumption. -/
theorem markedPoissonExp_bondScanLikelihood_sq_le {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq E] {G : Network V E} (hG : G.IsBond) (eqv : Setoid V) (v : V)
    {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ Real.exp (-bL0)) :
    markedPoissonExp r (fun _ π s _ =>
        if 1 ≤ bondCompRank G eqv π v ∧ bondCompRank G eqv π v < bKStar then
          (bondScanLikelihood G eqv r π s v t - 1) ^ 2 else 0) ≤
      (101 / 100 : ℝ) * (bKStar : ℝ) * t ^ 2 *
        markedPoissonExp r (fun _ π _ _ => if 1 ≤ bondCompRank G eqv π v then (1 : ℝ) else 0) := by
  have ht2 : 2 * t < 1 := by linarith only [ht.trans exp_neg_bL0_le]
  refine (markedPoissonExp_bondScanLikelihood_sq_le_of_cap hG eqv v hr bKStar ht0.le ht2).trans
    (mul_le_mul_of_nonneg_right (ratio_pow_bKStar_sub_one_le ht0.le ht) ?_)
  exact markedPoissonExp_nonneg hr fun _ _ _ _ => by split <;> simp

end Percolation.Influence.BondExponent
