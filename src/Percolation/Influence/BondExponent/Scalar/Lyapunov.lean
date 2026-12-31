/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.Scalar.Constants
public import Percolation.Tools.Analysis.AlternatingExp
public import Mathlib.Tactic.LinearCombination

/-!
# The bond Lyapunov potential

The coefficients eliminate the mean duration and pay for the information term in the
one-step bounds. At the initial state the resulting inequality gives a finite-size estimate.
See `GUIDE.md` §11.6.
-/

@[expose] public section

open Real Finset

namespace Percolation.Influence.BondExponent

private theorem log_six_le : log 6 ≤ (1792 / 1000 : ℝ) := by
  rw [log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1792 / 1000) 9)
  norm_num [sum_range_succ, Nat.factorial]

private theorem entropy_offset_le : -1 - log (bAlpha * bW) ≤ -(2576 / 10000 : ℝ) := by
  have h : -(7424 / 10000 : ℝ) ≤ log (bAlpha * bW) := by
    rw [le_log_iff_exp_le (by norm_num [bAlpha, bW])]
    refine le_trans (alternating_exp_neg_bounds 4 (by norm_num : (0 : ℝ) ≤ 7424 / 10000)).2 ?_
    norm_num [sum_range_succ, Nat.factorial, bAlpha, bW]
  linear_combination h

private theorem ordinary_gain_ge : (7616 / 10000 : ℝ) ≤ -(1 / 2 : ℝ) * log bC0 := by
  have h : log bC0 ≤ -(15232 / 10000 : ℝ) := by
    rw [log_le_iff_le_exp (by norm_num [bC0])]
    refine le_trans ?_ (alternating_exp_neg_bounds 6 (by norm_num : (0 : ℝ) ≤ 15232 / 10000)).1
    norm_num [sum_range_succ, Nat.factorial, bC0]
  linear_combination h / 2

/-- Weight of the logarithmic influence in the bond potential. -/
noncomputable def bondLyapCF : ℝ := 2762 / 1000000

/-- Weight of the information account in the bond potential. -/
noncomputable def bondLyapCH : ℝ := 742 / 1000000

/-- Bond potential in terms of logarithmic influence, normalized value and information. -/
noncomputable def bondLyapPsi (F V Hbar : ℝ) : ℝ :=
  bondLyapCF * F + V - bondLyapCH * Hbar

/-- Formula for the bond potential. -/
theorem bondLyapPsi_apply (F V Hbar : ℝ) :
    bondLyapPsi F V Hbar = bondLyapCF * F + V - bondLyapCH * Hbar := rfl

/-- Eliminating the mean duration and the information cost gives nonnegative drift. -/
theorem bond_lyapPsi_step_algebra {F F' V V' Hbar Hbar' vBar Jbar : ℝ}
    (hJ : 0 ≤ Jbar)
    (hF : F - F' ≤ (10 + (-1 - Real.log (bAlpha * bW)) + 1 / 1000) + (1 + bAlpha) * vBar)
    (hV : V' - V ≥ -(-1 - Real.log (bAlpha * bW)) + (-(1 / 2 : ℝ) * Real.log bC0) - bAlpha * vBar)
    (hH : Hbar - Hbar' = Jbar)
    (hv : vBar ≤ bW + (315 / 10000 : ℝ) * vBar +
      (1017 / 10000 : ℝ) * ((1052 / 1000 + 1 / bW) * vBar + Jbar + Real.log 6)) :
    bondLyapPsi F V Hbar ≤ bondLyapPsi F' V' Hbar' := by
  have hd := entropy_offset_le
  unfold bAlpha bW at hF hV hd
  unfold bW at hv
  unfold bondLyapPsi bondLyapCF bondLyapCH
  -- The duration multiplier is the ratio of its coefficients in the drift and delay bounds.
  linear_combination (norm := (rw [← neg_nonneg]; ring_nf; positivity))
    2762 / 1000000 * hF + hV - 742 / 1000000 * hH + 1002762 / 1000000 * hd +
    ordinary_gain_ge + 106618339 / 14632984700 * (hv + 1017 / 10000 * log_six_le)

/-- The initial potential bound implies the finite-size influence exponent `499 / 1000`. -/
theorem bond_lyapPsi_closing {m I Z Hbar : ℝ} (hm : 1 ≤ m) (hZ : 0 < Z)
    (hZm : Z ≤ m) (hHbar : Hbar ≤ Real.log (2 * m) - Real.log I)
    (hPsi : bondLyapPsi (Real.log I) (Real.log I - (1 / 2 : ℝ) * Real.log Z) Hbar ≤
      bondLyapCF * 20000) :
    Real.log I ≤ (499 / 1000 : ℝ) * Real.log m + 56 := by
  have hm₀ := zero_lt_one.trans_le hm
  have hlog := log_nonneg hm
  have hlZ := log_le_log hZ hZm
  have hl₂ := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  rw [log_mul (by norm_num) hm₀.ne'] at hHbar
  unfold bondLyapPsi bondLyapCF bondLyapCH at hPsi
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 1003504 / 1000000)
  linear_combination (norm := (rw [← neg_nonneg]; ring_nf; positivity))
    hPsi + hlZ / 2 + 742 / 1000000 * (hHbar + hl₂)

end Percolation.Influence.BondExponent
