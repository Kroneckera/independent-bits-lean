/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The relative excess as an integral

The relative excess `(y - s)₊ / y` of a number `y` over a threshold `s > 0` is a mean of the
indicators of `t ≤ y` with the weight `s t⁻²` on `(s, ∞)`. So a bound for the indicators at all
thresholds `t` passes to the excess.

* `max_sub_div_eq_integral`: `(y - s)₊ / y = ∫_s^∞ s t⁻² 1_{t ≤ y} dt`.
* `integrableOn_div_sq_mul_of_abs_le`: the weight against a bounded function is integrable.
* `integrableOn_mul_sqrt`, `integral_mul_sqrt_le`: the weight against `√(t + 1)` has an integral of
  at most `2 √2 √s` for `s ≥ 1`.
-/

@[expose] public section

open MeasureTheory

namespace Percolation

/-- **Layer cake**: `(y - s)₊ / y = ∫_s^∞ s t⁻² 1_{t ≤ y} dt` for `s > 0`. -/
theorem max_sub_div_eq_integral {s y : ℝ} (hs : 0 < s) :
    max (y - s) 0 / y = ∫ t in Set.Ioi s, s / t ^ 2 * (Set.Iic y).indicator 1 t := by
  rcases le_or_gt y s with hys | hys
  · have h0 : ∫ t in Set.Ioi s, s / t ^ 2 * (Set.Iic y).indicator 1 t = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
        rw [Set.indicator_of_notMem (show t ∉ Set.Iic y from (lt_of_le_of_lt hys ht).not_ge),
          mul_zero]
    rw [h0, max_eq_right (by linarith), zero_div]
  · have hpt : ∀ t ∈ Set.Ioi s, s / t ^ 2 * (Set.Iic y).indicator 1 t
        = (Set.Ioc s y).indicator (fun t => s / t ^ 2) t := by
      intro t ht
      by_cases h : t ≤ y <;> simp [h, show s < t from ht]
    have hne : ∀ x ∈ Set.uIcc s y, x ≠ 0 := fun x hx => by
      rw [Set.uIcc_of_le hys.le] at hx
      exact (hs.trans_le hx.1).ne'
    have hd : ∀ x ∈ Set.uIcc s y, HasDerivAt (fun t => -s / t) (s / x ^ 2) x := fun x hx => by
      convert (hasDerivAt_const x (-s)).div (hasDerivAt_id' x) (hne x hx) using 1
      ring
    have hc : ContinuousOn (fun t : ℝ => s / t ^ 2) (Set.uIcc s y) :=
      ContinuousOn.div continuousOn_const (continuousOn_id.pow 2)
        fun x hx => pow_ne_zero 2 (hne x hx)
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self, ← intervalIntegral.integral_of_le hys.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)]
    have hy0 : y ≠ 0 := (hs.trans hys).ne'
    rw [max_eq_left (by linarith)]
    field_simp
    ring

/-- Pointwise: `s t⁻² √(t + 1) ≤ √2 s t^(-3/2)` for `1 ≤ s < t`. -/
private theorem mul_sqrt_le_rpow {s t : ℝ} (hs : 1 ≤ s) (ht : s < t) :
    s / t ^ 2 * √(t + 1) ≤ √2 * s * t ^ (-3 / 2 : ℝ) := by
  have ht0 : 0 < t := by linarith
  have hsq : √(t + 1) ≤ √2 * √t := by
    rw [← Real.sqrt_mul zero_le_two]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrpow : t ^ (-3 / 2 : ℝ) = (t ^ 2)⁻¹ * √t := by
    rw [Real.sqrt_eq_rpow, show (-3 / 2 : ℝ) = -2 + 1 / 2 by norm_num, Real.rpow_add ht0,
      Real.rpow_neg ht0.le, Real.rpow_two]
  rw [hrpow]
  calc s / t ^ 2 * √(t + 1) ≤ s / t ^ 2 * (√2 * √t) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = √2 * s * ((t ^ 2)⁻¹ * √t) := by ring

/-- The majorant `√2 s t^(-3/2)` is integrable on `(s, ∞)` for `s > 0`. -/
private theorem integrableOn_const_mul_rpow {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => √2 * s * t ^ (-3 / 2 : ℝ)) (Set.Ioi s) :=
  (integrableOn_Ioi_rpow_of_lt (by norm_num) hs).const_mul _

/-- The weight `s t⁻²` against `√(t + 1)` is integrable on `(s, ∞)` for `s ≥ 1`. -/
theorem integrableOn_mul_sqrt {s : ℝ} (hs : 1 ≤ s) :
    IntegrableOn (fun t => s / t ^ 2 * √(t + 1)) (Set.Ioi s) := by
  refine Integrable.mono' (integrableOn_const_mul_rpow (by linarith)) (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
  have ht' : s < t := ht
  rw [Real.norm_of_nonneg (by have := (by linarith : (0 : ℝ) < s).trans ht'; positivity)]
  exact mul_sqrt_le_rpow hs ht'

/-- The weight `s t⁻²` against `√(t + 1)`: `∫_s^∞ s t⁻² √(t + 1) dt ≤ 2 √2 √s` for `s ≥ 1`. -/
theorem integral_mul_sqrt_le {s : ℝ} (hs : 1 ≤ s) :
    ∫ t in Set.Ioi s, s / t ^ 2 * √(t + 1) ≤ 2 * √2 * √s := by
  have hs0 : 0 < s := by linarith
  have hpos : 0 < √s := Real.sqrt_pos.2 hs0
  have hss : √s * √s = s := Real.mul_self_sqrt hs0.le
  have hsd : s / √s = √s := by rw [div_eq_iff hpos.ne', hss]
  calc ∫ t in Set.Ioi s, s / t ^ 2 * √(t + 1)
      ≤ ∫ t in Set.Ioi s, √2 * s * t ^ (-3 / 2 : ℝ) :=
        setIntegral_mono_on (integrableOn_mul_sqrt hs) (integrableOn_const_mul_rpow hs0)
          measurableSet_Ioi fun t ht => mul_sqrt_le_rpow hs ht
    _ = √2 * s * (2 / √s) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hs0,
          show (-3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num, Real.rpow_neg hs0.le,
          ← Real.sqrt_eq_rpow]
        field_simp
    _ = 2 * √2 * √s := by
        rw [show √2 * s * (2 / √s) = 2 * √2 * (s / √s) by ring, hsd]

/-- A kernel `s t⁻² φ(t)` with `|φ| ≤ C` is integrable on `(s, ∞)`, for `s > 0`. -/
theorem integrableOn_div_sq_mul_of_abs_le {s C : ℝ} (hs : 0 < s) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hb : ∀ t, |φ t| ≤ C) : IntegrableOn (fun t => s / t ^ 2 * φ t) (Set.Ioi s) := by
  have hinv : IntegrableOn (fun t : ℝ => s / t ^ 2) (Set.Ioi s) := by
    have hpow := (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hs).const_mul s
    refine IntegrableOn.congr_fun hpow (fun t ht => ?_) measurableSet_Ioi
    change s * t ^ (-2 : ℝ) = s / t ^ 2
    rw [Real.rpow_neg (hs.trans ht).le, Real.rpow_two, div_eq_mul_inv]
  exact hinv.mul_bdd hφ.aestronglyMeasurable
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hb t)

end Percolation
