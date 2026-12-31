/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Percolation.Giant.CrossingRate.Basic

/-!
# A bounded reserve for the merger Poincaré inequality

The reserve is the normalized primitive of a positive density. Above its logarithmic
cutoff use `v = poincareLevel t`, so the weight `poincareU v` becomes `exp t`.
A tangent bound on the Jacobian then reduces normalization to the first two moments
of the exponential density. See `GUIDE.md` §8.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace Percolation

/-- Weight on the logarithmic crossing rate. -/
noncomputable def poincareU (v : ℝ) : ℝ :=
  Real.exp (5 / 2 * max ((v / 9800) ^ (3 / 5 : ℝ) - 1.3) 0)

/-- The reserve density is flat up to one and has logarithmic weight `poincareU` above one. -/
noncomputable def poincareG (r : ℝ) : ℝ :=
  if r ≤ 1 then 1 else 1 / (r * poincareU (Real.log r))

/-- Total mass of the reserve density on the positive half-line. -/
noncomputable def poincareC : ℝ := ∫ r in Ioi (0 : ℝ), poincareG r

/-- Fraction of the mass spent up to crossing rate `x`. -/
noncomputable def poincareF (x : ℝ) : ℝ :=
  poincareC⁻¹ * ∫ r in (0 : ℝ)..x, poincareG r

/-- The weight never discounts a crossing. -/
theorem one_le_poincareU (v : ℝ) : 1 ≤ poincareU v :=
  Real.one_le_exp (mul_nonneg (by norm_num) (le_max_right _ _))

/-- The weight at logarithmic rate zero is one. -/
@[simp] theorem poincareU_zero : poincareU 0 = 1 := by
  rw [poincareU, zero_div, Real.zero_rpow (by norm_num : (3 / 5 : ℝ) ≠ 0),
    max_eq_right (by norm_num : (0 : ℝ) - 1.3 ≤ 0), mul_zero, Real.exp_zero]

/-- Continuity of the weight, including at the cutoff. -/
theorem continuous_poincareU : Continuous poincareU := by
  unfold poincareU
  have h := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 5)).comp
    (continuous_id.div_const 9800)
  exact Real.continuous_exp.comp
    (continuous_const.mul ((h.sub continuous_const).max continuous_const))

/-- The density is constant up to rate one. -/
theorem poincareG_of_le_one {r : ℝ} (hr : r ≤ 1) : poincareG r = 1 := ite_eq_left hr

/-- Formula for the density on the logarithmic scale. -/
theorem poincareG_of_one_lt {r : ℝ} (hr : 1 < r) :
    poincareG r = 1 / (r * poincareU (Real.log r)) := ite_eq_right hr.not_ge

/-- The reserve density is everywhere positive. -/
theorem poincareG_pos (r : ℝ) : 0 < poincareG r := by
  rcases le_or_gt r 1 with h | h
  · rw [poincareG_of_le_one h]; exact one_pos
  rw [poincareG_of_one_lt h]
  exact one_div_pos.2 (mul_pos (zero_lt_one.trans h) (zero_lt_one.trans_le (one_le_poincareU _)))

/-- The two formulas for the density agree at one. -/
theorem continuous_poincareG : Continuous poincareG := by
  unfold poincareG
  refine continuous_if_le continuous_id continuous_const continuousOn_const ?_ ?_
  · intro r hr
    have hr' : r ≠ 0 := (zero_lt_one.trans_le (show 1 ≤ r from hr)).ne'
    have hu := continuous_poincareU.continuousAt.comp (Real.continuousAt_log hr')
    exact (continuousAt_const.div (continuousAt_id.mul hu)
      (mul_ne_zero hr' (zero_lt_one.trans_le (one_le_poincareU _)).ne')).continuousWithinAt
  · intro r hr
    change r = 1 at hr
    simp only [hr, Real.log_one, poincareU_zero, mul_one, div_one]

/-! ### The common change of variables for the density and the square tail -/

/-- Logarithmic rate at which the weight reaches `exp t`, for `t ≥ 0`. -/
noncomputable def poincareLevel (t : ℝ) : ℝ :=
  9800 * (1.3 + 2 / 5 * t) ^ (5 / 3 : ℝ)

/-- Every level used in the tail integral is positive. -/
theorem poincareLevel_pos {t : ℝ} (ht : 0 ≤ t) : 0 < poincareLevel t := by
  unfold poincareLevel
  positivity

/-- Undo the power in the logarithmic threshold. -/
theorem rpow_poincareLevel_div {t : ℝ} (ht : 0 ≤ t) :
    (poincareLevel t / 9800) ^ (3 / 5 : ℝ) = 1.3 + 2 / 5 * t := by
  rw [poincareLevel, mul_div_cancel_left₀ _ (by norm_num : (9800 : ℝ) ≠ 0),
    ← Real.rpow_mul (by positivity : 0 ≤ (1.3 : ℝ) + 2 / 5 * t),
    show (5 / 3 : ℝ) * (3 / 5) = 1 by norm_num, Real.rpow_one]

/-- The weight in the new variable is just the exponential. -/
theorem poincareU_poincareLevel {t : ℝ} (ht : 0 ≤ t) :
    poincareU (poincareLevel t) = Real.exp t := by
  rw [poincareU, rpow_poincareLevel_div ht, add_sub_cancel_left, max_eq_left (by positivity)]
  congr 1
  ring

private noncomputable def levelSlope (t : ℝ) : ℝ :=
  9800 * (2 / 3) * (1.3 + 2 / 5 * t) ^ (2 / 3 : ℝ)

private theorem hasDerivAt_poincareLevel (t : ℝ) :
    HasDerivAt poincareLevel (levelSlope t) t := by
  have h := ((hasDerivAt_id' t).const_mul (2 / 5)).const_add 1.3
  refine ((h.rpow_const (Or.inr (by norm_num : (1 : ℝ) ≤ 5 / 3))).const_mul 9800).congr_deriv ?_
  rw [show (5 / 3 : ℝ) - 1 = 2 / 3 by norm_num, levelSlope]
  ring

private theorem derivWithin_poincareLevel : ∀ t ∈ Ioi (0 : ℝ),
    HasDerivWithinAt poincareLevel (levelSlope t) (Ioi 0) t :=
  fun t _ => (hasDerivAt_poincareLevel t).hasDerivWithinAt

private theorem strictMonoOn_poincareLevel : StrictMonoOn poincareLevel (Ici 0) := by
  intro x hx y _ hxy
  have hx' : 0 ≤ x := hx
  unfold poincareLevel
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (by positivity)
    (add_lt_add_right (mul_lt_mul_of_pos_left hxy (by norm_num : (0 : ℝ) < 2 / 5)) _)
    (by norm_num)) (by norm_num)

private theorem image_poincareLevel : poincareLevel '' Ioi 0 = Ioi (poincareLevel 0) := by
  have hc : Continuous poincareLevel := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_poincareLevel t).continuousAt
  refine hc.continuousOn.image_Ioi_of_strictMonoOn strictMonoOn_poincareLevel ?_
  have ha : Tendsto (fun t : ℝ => 1.3 + 2 / 5 * t) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (by norm_num))
  exact ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 3)).comp ha).const_mul_atTop
    (by norm_num)

/-! ### An affine majorant for the Jacobian -/

-- The tangent at `(11 / 10)³` has rational coefficients. Its error factors as a
-- square times a positive affine function of the cube root.
private theorem two_thirds_le_tangent {z : ℝ} (hz : 0 ≤ z) :
    z ^ (2 / 3 : ℝ) ≤ 121 / 300 + 20 / 33 * z := by
  let u := z ^ (1 / 3 : ℝ)
  have hu : 0 ≤ u := Real.rpow_nonneg hz _
  have hu₂ : u ^ 2 = z ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_mul_natCast hz]
    norm_num
  have hu₃ : u ^ 3 = z := by
    rw [← Real.rpow_mul_natCast hz]
    norm_num
  rw [← hu₂, ← hu₃]
  linear_combination (20 / 33) * mul_nonneg (show 0 ≤ u + 11 / 20 by positivity)
    (sq_nonneg (u - 11 / 10))

private theorem poincareLevel_zero_le : poincareLevel 0 ≤ 15200 := by
  rw [poincareLevel, mul_zero, add_zero, show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num,
    Real.rpow_add_one (by norm_num : (1.3 : ℝ) ≠ 0)]
  linarith only [two_thirds_le_tangent (by norm_num : (0 : ℝ) ≤ 1.3)]

private theorem levelSlope_le {t : ℝ} (ht : 0 ≤ t) : levelSlope t ≤ 7800 + 1600 * t := by
  unfold levelSlope
  linarith only [ht, two_thirds_le_tangent (by positivity : (0 : ℝ) ≤ 1.3 + 2 / 5 * t)]

private theorem integral_mul_exp_neg :
    ∫ t : ℝ in Ioi 0, t * Real.exp (-t) = 1 := by
  have hg : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, one_mul]
  have hi := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) one_pos
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, one_mul, div_one,
    Real.one_rpow, hg] using hi

private noncomputable def slopeMajorant (t : ℝ) : ℝ :=
  7800 * Real.exp (-t) + 1600 * (t * Real.exp (-t))

private theorem integrableOn_slopeMajorant : IntegrableOn slopeMajorant (Ioi 0) :=
  ((integrableOn_exp_neg_Ioi 0).const_mul _).add
    ((integrable_of_integral_eq_one integral_mul_exp_neg).const_mul _)

private theorem integral_slopeMajorant : ∫ t in Ioi (0 : ℝ), slopeMajorant t = 9400 := by
  unfold slopeMajorant
  rw [integral_add ((integrableOn_exp_neg_Ioi 0).const_mul 7800)
    ((integrable_of_integral_eq_one integral_mul_exp_neg).const_mul 1600),
    integral_const_mul, integral_const_mul, integral_exp_neg_Ioi_zero, integral_mul_exp_neg]
  norm_num

private theorem levelSlope_mul_exp_neg_le {t : ℝ} (ht : 0 ≤ t) :
    levelSlope t * Real.exp (-t) ≤ slopeMajorant t := by
  simpa only [slopeMajorant, add_mul, mul_assoc] using
    mul_le_mul_of_nonneg_right (levelSlope_le ht) (Real.exp_pos (-t)).le

private theorem pullback_inv_poincareU :
    EqOn (fun t => levelSlope t • (poincareU (poincareLevel t))⁻¹)
      (fun t => levelSlope t * Real.exp (-t)) (Ioi 0) := by
  intro t ht
  dsimp only
  rw [smul_eq_mul, poincareU_poincareLevel (le_of_lt ht), Real.exp_neg]

private theorem integrableOn_inv_poincareU_tail :
    IntegrableOn (fun v => (poincareU v)⁻¹) (Ioi (poincareLevel 0)) := by
  rw [← image_poincareLevel, integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    measurableSet_Ioi derivWithin_poincareLevel
    (strictMonoOn_poincareLevel.monotoneOn.mono Ioi_subset_Ici_self)]
  refine IntegrableOn.congr_fun ?_ pullback_inv_poincareU.symm measurableSet_Ioi
  have hc : Continuous fun t => levelSlope t * Real.exp (-t) := by
    unfold levelSlope
    fun_prop (disch := norm_num)
  refine Integrable.mono' integrableOn_slopeMajorant hc.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  have ht' : 0 ≤ t := le_of_lt ht
  rw [Real.norm_of_nonneg (by unfold levelSlope; positivity)]
  exact levelSlope_mul_exp_neg_le ht'

private theorem integral_inv_poincareU_tail_le :
    ∫ v in Ioi (poincareLevel 0), (poincareU v)⁻¹ ≤ 9400 := by
  rw [← image_poincareLevel, integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Ioi derivWithin_poincareLevel
    (strictMonoOn_poincareLevel.monotoneOn.mono Ioi_subset_Ici_self),
    setIntegral_congr_fun measurableSet_Ioi pullback_inv_poincareU, ← integral_slopeMajorant]
  refine integral_mono_of_nonneg ?_ integrableOn_slopeMajorant
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht =>
      levelSlope_mul_exp_neg_le (le_of_lt ht))
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
  have ht' : 0 ≤ t := le_of_lt ht
  change 0 ≤ levelSlope t * Real.exp (-t)
  unfold levelSlope
  positivity

/-! ### Normalization and the primitive -/

private theorem integrableOn_inv_poincareU : IntegrableOn (fun v => (poincareU v)⁻¹) (Ioi 0) := by
  have hc := continuous_poincareU.inv₀ fun v => (zero_lt_one.trans_le (one_le_poincareU v)).ne'
  rw [← Ioc_union_Ioi_eq_Ioi (poincareLevel_pos le_rfl).le]
  exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union integrableOn_inv_poincareU_tail

private theorem pullback_poincareG :
    EqOn (fun v => Real.exp v • poincareG (Real.exp v)) (fun v => (poincareU v)⁻¹) (Ioi 0) := by
  intro v hv
  dsimp only
  rw [smul_eq_mul, poincareG_of_one_lt (Real.one_lt_exp_iff.2 hv), Real.log_exp,
    one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.exp_pos v).ne', one_mul]

private theorem integrableOn_poincareG_above_one : IntegrableOn poincareG (Ioi 1) := by
  rw [← Real.exp_zero, ← integrableOn_comp_exp_Ioi]
  exact integrableOn_inv_poincareU.congr_fun pullback_poincareG.symm measurableSet_Ioi

/-- The reserve density is integrable on the positive half-line. -/
theorem integrableOn_poincareG : IntegrableOn poincareG (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact (continuous_poincareG.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union
    integrableOn_poincareG_above_one

private theorem poincareC_eq_one_add_integral :
    poincareC = 1 + ∫ v in Ioi (0 : ℝ), (poincareU v)⁻¹ := by
  have h : ∫ r in (0 : ℝ)..1, poincareG r = 1 := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_fun measurableSet_Ioc (fun _ hr => poincareG_of_le_one hr.2)]
    simp
  rw [poincareC, ← intervalIntegral.integral_interval_add_Ioi integrableOn_poincareG
    integrableOn_poincareG_above_one, h, ← setIntegral_congr_fun measurableSet_Ioi
    pullback_poincareG, integral_comp_exp_Ioi, Real.exp_zero]

/-- The mass used to normalize the reserve is strictly positive. -/
theorem poincareC_pos : 0 < poincareC := by
  rw [poincareC_eq_one_add_integral]
  exact add_pos_of_pos_of_nonneg one_pos (setIntegral_nonneg measurableSet_Ioi fun v _ =>
    inv_nonneg.2 (zero_le_one.trans (one_le_poincareU v)))

/-- Numerical upper bound on the normalizing mass. -/
theorem poincareC_lt : poincareC < 24700 := by
  have hv := (poincareLevel_pos (t := 0) le_rfl).le
  have hi : ∫ v in (0 : ℝ)..poincareLevel 0, (poincareU v)⁻¹ ≤ poincareLevel 0 := by
    have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hv).2
      (integrableOn_inv_poincareU.mono_set Ioc_subset_Ioi_self)
    have h := intervalIntegral.integral_mono_on hv hint (intervalIntegrable_const (c := (1 : ℝ)))
      fun v _ => inv_le_one_of_one_le₀ (one_le_poincareU v)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using h
  rw [poincareC_eq_one_add_integral, ← intervalIntegral.integral_interval_add_Ioi
    integrableOn_inv_poincareU integrableOn_inv_poincareU_tail]
  exact lt_of_le_of_lt (add_le_add le_rfl (add_le_add (hi.trans poincareLevel_zero_le)
    integral_inv_poincareU_tail_le)) (by norm_num)

/-- No reserve has been spent at rate zero. -/
@[simp] theorem poincareF_zero : poincareF 0 = 0 := by
  rw [poincareF, intervalIntegral.integral_same, mul_zero]

/-- The reserve stays in the unit interval at nonnegative rates. -/
theorem poincareF_mem {x : ℝ} (hx : 0 ≤ x) : poincareF x ∈ Icc 0 1 := by
  rw [poincareF, intervalIntegral.integral_of_le hx]
  have hle : ∫ r in Ioc 0 x, poincareG r ≤ poincareC :=
    setIntegral_mono_set integrableOn_poincareG
      (Eventually.of_forall fun r => (poincareG_pos r).le)
      (Eventually.of_forall fun _ hr => hr.1)
  exact ⟨mul_nonneg (inv_nonneg.2 poincareC_pos.le)
    (setIntegral_nonneg measurableSet_Ioc fun r _ => (poincareG_pos r).le),
    (mul_le_mul_of_nonneg_left hle (inv_nonneg.2 poincareC_pos.le)).trans_eq
      (inv_mul_cancel₀ poincareC_pos.ne')⟩

/-- Continuity of the reserve, including at the origin. -/
theorem continuous_poincareF : Continuous poincareF := by
  exact continuous_iff_continuousAt.2 fun x =>
    ((continuous_poincareG.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul
      poincareC⁻¹).continuousAt

/-- Marginal reserve spent at a positive crossing rate. -/
theorem hasDerivAt_poincareF {x : ℝ} (hx : 0 < x) :
    HasDerivAt poincareF (poincareC⁻¹ * poincareG x) x := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).2
    (integrableOn_poincareG.mono_set Ioc_subset_Ioi_self)
  exact (intervalIntegral.integral_hasDerivAt_right hi
    continuous_poincareG.stronglyMeasurable.stronglyMeasurableAtFilter
    continuous_poincareG.continuousAt).const_mul _

end Percolation
