/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.Scalar.Constants
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Lower bounds on the bond transfer factor

Integrate the linear lower bound for the exponential on a tail of the waiting time.
The full interval and the tail starting at the log-score give the two estimates used in
`GUIDE.md` §11.6.
-/

@[expose] public section

open Real MeasureTheory Set Filter

namespace Percolation.Influence.BondExponent

private noncomputable def waitDensity (y : ℝ) : ℝ := 1 / bW * exp (-y / bW)

private theorem waitDensity_pos (y : ℝ) : 0 < waitDensity y := by
  unfold waitDensity bW
  positivity

private theorem tail_moment (Y : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    IntegrableOn (fun y => waitDensity y * exp (-k * y)) (Ioi Y) ∧
      (∫ y in Ioi Y, waitDensity y * exp (-k * y)) =
        exp (-Y / bW) * exp (-k * Y) / (1 + k * bW) := by
  have hw : 0 < bW := by norm_num [bW]
  have hn : -(1 / bW + k) < 0 := neg_lt_zero.mpr (by positivity)
  have he (y : ℝ) : -(1 / bW + k) * y = -y / bW + -k * y := by ring
  have h (y : ℝ) : waitDensity y * exp (-k * y) = 1 / bW * exp (-(1 / bW + k) * y) := by
    rw [waitDensity, mul_assoc, ← exp_add, he]
  simp only [h]
  refine ⟨(integrableOn_exp_mul_Ioi hn Y).const_mul _, ?_⟩
  rw [integral_const_mul, integral_exp_mul_Ioi hn, he, exp_add]
  field_simp

private theorem integrable_transfer {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun y => waitDensity y *
      exp (-bAParam * x * exp (-y) - bC1Param * exp (-2 * y))) (Ioi (0 : ℝ)) := by
  have hd := (tail_moment 0 (le_refl 0)).1
  simp only [neg_zero, zero_mul, exp_zero, mul_one] at hd
  refine Integrable.mono' hd (by unfold waitDensity; fun_prop) (ae_of_all _ fun y => ?_)
  have hy := waitDensity_pos y
  rw [Real.norm_of_nonneg (by positivity)]
  apply mul_le_of_le_one_right hy.le
  apply exp_le_one_iff.mpr
  rw [neg_mul, neg_mul, ← neg_add']
  unfold bAParam bC1Param
  exact neg_nonpos.mpr (by positivity)

private theorem transfer_tail {x Y : ℝ} (hx : 0 ≤ x) (hY : 0 ≤ Y) :
    exp (-Y / bW) * (1 - bAParam * x * exp (-Y) / (1 + bW) -
      bC1Param * exp (-2 * Y) / (1 + 2 * bW)) ≤ bTransA x := by
  obtain ⟨hi₀, e₀⟩ := tail_moment Y (le_refl 0)
  obtain ⟨hi₁, e₁⟩ := tail_moment Y (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨hi₂, e₂⟩ := tail_moment Y (by norm_num : (0 : ℝ) ≤ 2)
  simp only [neg_zero, zero_mul, exp_zero, mul_one, add_zero, div_one] at hi₀ e₀
  simp only [neg_one_mul, one_mul] at hi₁ e₁
  have hi := integrable_transfer hx
  have hs := Ioi_subset_Ioi hY
  refine le_trans ?_ (setIntegral_mono_set hi (ae_of_all _ fun y =>
    mul_nonneg (waitDensity_pos y).le (exp_pos _).le) (Eventually.of_forall hs))
  have h₁ := hi₁.const_mul (bAParam * x)
  have h₂ := hi₂.const_mul bC1Param
  calc
    _ = ∫ y in Ioi Y, waitDensity y - bAParam * x * (waitDensity y * exp (-y)) -
        bC1Param * (waitDensity y * exp (-2 * y)) := by
      rw [integral_sub (hi₀.integrable.sub' h₁) h₂, integral_sub hi₀ h₁,
        integral_const_mul, integral_const_mul, e₀, e₁, e₂]
      ring
    _ ≤ _ := by
      refine setIntegral_mono_on ((hi₀.sub h₁).sub h₂) (hi.mono_set hs) measurableSet_Ioi
        (fun y _ => ?_)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (waitDensity_pos y).le)
      exact le_of_eq (by unfold waitDensity; ring)

/-- The two Laplace moments bound the loss on the full residual waiting interval. -/
theorem bTransA_lower {x : ℝ} (hx : 0 ≤ x) :
    1 - bAParam * x / (1 + bW) - bC1Param / (1 + 2 * bW) ≤ bTransA x := by
  simpa only [neg_zero, zero_div, mul_zero, exp_zero, mul_one, one_mul] using
    transfer_tail hx (le_refl 0)

/-- Restricting to the tail starting at the log-score gives a power lower bound. -/
theorem bTransA_lower_tail {x : ℝ} (hx : 1 ≤ bAParam * x) :
    (bAParam * x) ^ (-(1 / bW)) *
      (1 - 1 / (1 + bW) - bC1Param / (1 + 2 * bW)) ≤ bTransA x := by
  have ha := lt_of_lt_of_le zero_lt_one hx
  have hx0 : 0 ≤ x := by unfold bAParam at hx; linarith only [hx]
  have hY := log_nonneg hx
  refine le_trans ?_ (transfer_tail hx0 hY)
  rw [rpow_def_of_pos ha, show log (bAParam * x) * -(1 / bW) =
      -log (bAParam * x) / bW by ring, exp_neg (log _), exp_log ha, mul_inv_cancel₀ ha.ne']
  have h₂ : exp (-2 * log (bAParam * x)) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hY)
  have hc : 0 ≤ bC1Param := by norm_num [bC1Param]
  have hw : 0 ≤ bW := by norm_num [bW]
  gcongr
  exact mul_le_of_le_one_right hc h₂

end Percolation.Influence.BondExponent
