/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The integral of a power over its exponent

Mathlib-only tool. `Real.div_le_integral_rpow`: for `0 < z ≤ 1` the integral of `z ^ (1 + 2 t)` over
`0 ≤ t ≤ 1 / 2` is at least `z / (2 (1 + log (1 / z)))`.
-/

@[expose] public section

namespace Real

/-- For `0 < z ≤ 1` the integral of `z ^ (1 + 2 t)` over `0 ≤ t ≤ 1 / 2` is at least
`z / (2 (1 + log (1 / z)))`. -/
theorem div_le_integral_rpow {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    z / (2 * (1 - log z)) ≤ ∫ t in (0 : ℝ)..(1 / 2), z ^ (1 + 2 * t) := by
  rcases hz1.eq_or_lt with rfl | hz1
  · norm_num
  have hL : log z < 0 := log_neg hz0 hz1
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t => z ^ (1 + 2 * t) / (2 * log z)) (z ^ (1 + 2 * t)) t :=
    fun t => by
      have h1 : HasDerivAt (fun t : ℝ => 1 + 2 * t) 2 t := by
        simpa using ((hasDerivAt_id t).const_mul 2).const_add 1
      have h2 := (h1.const_rpow hz0).div_const (2 * log z)
      have e : log z * 2 * z ^ (1 + 2 * t) / (2 * log z) = z ^ (1 + 2 * t) := by
        rw [mul_comm (log z), mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hL.ne)]
      rwa [e] at h2
  have hcont : Continuous fun t : ℝ => z ^ (1 + 2 * t) :=
    continuous_const.rpow (by fun_prop) fun _ => .inl hz0.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable 0 (1 / 2))]
  -- `1 - z ≥ (-log z) / (1 - log z)`, since `1 - log z ≤ 1 / z`
  have hlog : z * (1 - log z) ≤ 1 := by
    have h := add_one_le_exp (-log z)
    rw [exp_neg, exp_log hz0] at h
    calc z * (1 - log z) = z * (-log z + 1) := by ring
      _ ≤ z * z⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hz0.ne'
  have e : z ^ (1 + 2 * (1 / 2 : ℝ)) / (2 * log z) - z ^ (1 + 2 * (0 : ℝ)) / (2 * log z) =
      z * (1 - z) / (2 * -log z) := by
    have h2 : z ^ (1 + 2 * (1 / 2 : ℝ)) = z * z := by
      rw [mul_one_div_cancel two_ne_zero, rpow_add hz0, rpow_one]
    rw [h2, mul_zero, add_zero, rpow_one, ← sub_div, mul_neg, div_neg, ← neg_div]
    ring
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  have := mul_le_mul_of_nonneg_left hlog hz0.le
  linarith

end Real
