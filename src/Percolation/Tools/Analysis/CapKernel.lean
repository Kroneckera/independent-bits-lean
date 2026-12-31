/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrating the squared exponential deficit

Outline: `GUIDE.md` §8. For `B(v) = (1 - exp (-v))²`, the integral of `B(z / s)` over all
positive scales is `2 z log 2`. The identity `B(v) = 2 (1 - exp (-v)) - (1 - exp (-2 v))`
reduces this to a single integral over a dyadic interval.

`mul_le_capKernel_add_integral` replaces all scales above `a / 2` by an atom of mass
`5 a / 4` at the cutoff, uniformly for `0 ≤ z ≤ a`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Real

/-- The squared exponential deficit at intensity `v`. -/
noncomputable def capKernel (v : ℝ) : ℝ := (1 - exp (-v)) ^ 2

/-- Formula for the squared exponential deficit. -/
theorem capKernel_def (v : ℝ) : capKernel v = (1 - exp (-v)) ^ 2 := rfl

/-- At zero intensity the deficit vanishes. -/
@[simp] theorem capKernel_zero : capKernel 0 = 0 := by simp [capKernel]

/-- The kernel is nonnegative. -/
theorem capKernel_nonneg (v : ℝ) : 0 ≤ capKernel v := sq_nonneg _

/-- Positive intensity gives a positive kernel. -/
theorem capKernel_pos {v : ℝ} (hv : 0 < v) : 0 < capKernel v :=
  pow_pos (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hv))) 2

/-- The exponential deficit of a nonnegative mass is integrable down to scale zero. -/
theorem intervalIntegrable_one_sub_exp_neg_div {z M : ℝ} (hz : 0 ≤ z) (hM : 0 ≤ M) :
    IntervalIntegrable (fun s => 1 - exp (-(z / s))) volume 0 M := by
  refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  rw [uIoc_of_le hM] at hs
  have h := exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hz hs.1.le))
  rw [norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h)]
  exact sub_le_self _ (exp_pos _).le

private theorem capKernel_div_eq (z s : ℝ) :
    capKernel (z / s) = 2 * (1 - exp (-(z / s))) - (1 - exp (-(z * 2 / s))) := by
  rw [capKernel, mul_two, add_div, neg_add, exp_add]
  ring

/-- Integrability of the kernel as a function of the scale. -/
theorem intervalIntegrable_capKernel_div {z M : ℝ} (hz : 0 ≤ z) (hM : 0 ≤ M) :
    IntervalIntegrable (fun s => capKernel (z / s)) volume 0 M := by
  simp_rw [capKernel_div_eq]
  exact ((intervalIntegrable_one_sub_exp_neg_div hz hM).const_mul 2).sub
    (intervalIntegrable_one_sub_exp_neg_div (by positivity) hM)

/-- At a finite upper limit the two scales cancel except on the last dyadic interval. -/
theorem integral_capKernel_div {z M : ℝ} (hz : 0 ≤ z) (hM : 0 ≤ M) :
    ∫ s in 0..M, capKernel (z / s) = 2 * ∫ s in M / 2..M, 1 - exp (-(z / s)) := by
  have h := intervalIntegrable_one_sub_exp_neg_div hz hM
  have hscale := intervalIntegral.integral_comp_div (a := 0) (b := M)
    (f := fun s => 1 - exp (-(z / s))) two_ne_zero
  simp only [div_div_eq_mul_div, zero_div, smul_eq_mul] at hscale
  simp_rw [capKernel_div_eq]
  rw [intervalIntegral.integral_sub (h.const_mul 2)
    (intervalIntegrable_one_sub_exp_neg_div (by positivity) hM),
    intervalIntegral.integral_const_mul, hscale, ← mul_sub,
    intervalIntegral.integral_interval_sub_left h
      (intervalIntegrable_one_sub_exp_neg_div hz (by positivity))]

private theorem tendsto_mul_one_sub_exp_neg_div (z : ℝ) :
    Tendsto (fun s : ℝ => s * (1 - exp (-(z / s)))) atTop (𝓝 z) := by
  have hd : HasDerivAt (fun t : ℝ => 1 - exp (-(z * t))) z 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul z).neg.exp.const_sub 1)
  have hi : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsWithin_mono _ fun _ hx => ne_of_gt hx)
  refine (hd.tendsto_slope.comp hi).congr fun s => ?_
  simp [slope_def_field, div_eq_mul_inv, mul_comm]

/-- The integral of the kernel over all positive scales has limit `2 z log 2`. -/
theorem tendsto_integral_capKernel_div {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun M : ℝ => ∫ s in 0..M, capKernel (z / s)) atTop (𝓝 (2 * log 2 * z)) := by
  have hc : ContinuousOn (fun s : ℝ => s * (1 - exp (-(z / s)))) (Ioi 0) := by
    fun_prop (disch := exact fun x hx => ne_of_gt hx)
  have h := (Frullani.tendsto_integral_inv_smul_atTop
    (hc.locallyIntegrableOn measurableSet_Ioi) one_half_pos zero_lt_one
    (tendsto_mul_one_sub_exp_neg_div z)).const_mul 2
  rw [one_div_div, div_one, smul_eq_mul, ← mul_assoc] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  rw [integral_capKernel_div hz hM.le, one_mul, one_div, inv_mul_eq_div]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le (half_le_self hM.le)] at hs
  rw [smul_eq_mul, inv_mul_cancel_left₀ (ne_of_gt ((half_pos hM).trans_le hs.1))]

/-! ### Comparison of scales -/

private theorem deficit_ratio_mono {θ x y : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hx : 0 < x) (hxy : x ≤ y) :
    (1 - exp (-(x * θ))) / (1 - exp (-x)) ≤ (1 - exp (-(y * θ))) / (1 - exp (-y)) := by
  have h := (concaveOn_rpow hθ hθ').antitoneOn_slope_lt (mem_Ici.mpr zero_le_one)
    (a := exp (-y)) (b := exp (-x))
    ⟨(exp_pos _).le, exp_lt_one_iff.mpr (neg_neg_of_pos (hx.trans_le hxy))⟩
    ⟨(exp_pos _).le, exp_lt_one_iff.mpr (neg_neg_of_pos hx)⟩ (exp_le_exp.mpr (neg_le_neg hxy))
  rw [slope_comm, slope_comm _ 1, slope_def_field, slope_def_field] at h
  simpa only [one_rpow, ← exp_mul, neg_mul] using h

private theorem capKernel_div_le {z a s : ℝ} (hz : 0 < z) (hza : z ≤ a) (hs : a / 2 ≤ s) :
    capKernel (z / s) ≤ capKernel (z / (a / 2)) / capKernel 2 * capKernel (a / s) := by
  have ha := hz.trans_le hza
  have hs' := (half_pos ha).trans_le hs
  have hx : 0 < z / (a / 2) := by positivity
  have hxy : z / (a / 2) ≤ 2 :=
    (div_le_iff₀ (half_pos ha)).mpr (by rwa [mul_div_cancel₀ _ two_ne_zero])
  have h := deficit_ratio_mono (div_nonneg (half_pos ha).le hs'.le) ((div_le_one hs').mpr hs)
    hx hxy
  have h₂ : 0 < 1 - exp (-2) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  have hx' := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  rw [div_mul_div_cancel₀ (half_pos ha).ne', ← mul_div_assoc, mul_div_cancel₀ _ two_ne_zero,
    div_le_div_iff₀ hx' h₂] at h
  have h₀ := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (div_pos hz hs').le))
  rw [div_mul_eq_mul_div, le_div_iff₀ (capKernel_pos zero_lt_two),
    mul_comm (capKernel (z / (a / 2)))]
  simpa only [capKernel, mul_pow] using pow_le_pow_left₀ (mul_nonneg h₀ h₂.le) h 2

private theorem integral_capKernel_sub_le {z a : ℝ} (hz : 0 < z) (hza : z ≤ a) :
    2 * log 2 * z - (∫ s in 0..a / 2, capKernel (z / s)) ≤
      capKernel (z / (a / 2)) / capKernel 2 *
        (2 * log 2 * a - ∫ s in 0..a / 2, capKernel (a / s)) := by
  have ha := hz.trans_le hza
  have hhalf := (half_pos ha).le
  refine le_of_tendsto_of_tendsto ((tendsto_integral_capKernel_div hz.le).sub_const _)
    (((tendsto_integral_capKernel_div ha.le).sub_const _).const_mul _) ?_
  filter_upwards [eventually_ge_atTop (a / 2)] with M hM
  have h₀ := hhalf.trans hM
  have hz' := intervalIntegrable_capKernel_div hz.le hhalf
  have ha' := intervalIntegrable_capKernel_div ha.le hhalf
  have hzM := intervalIntegrable_capKernel_div hz.le h₀
  have haM := intervalIntegrable_capKernel_div ha.le h₀
  rw [intervalIntegral.integral_interval_sub_left hzM hz',
    intervalIntegral.integral_interval_sub_left haM ha', ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hM (hz'.symm.trans hzM)
    ((ha'.symm.trans haM).const_mul _) fun s hs => capKernel_div_le hz hza hs.1

/-! ### The atom at the cutoff -/

private theorem exp_neg_two_le : exp (-2) ≤ 17 / 125 := by
  have h : exp (-1) ≤ 46 / 125 := exp_neg_one_lt_d9.le.trans (by norm_num)
  calc exp (-2) = exp (-1) ^ 2 := by rw [sq, ← exp_add]; norm_num
    _ ≤ (46 / 125 : ℝ) ^ 2 := pow_le_pow_left₀ (exp_pos _).le h 2
    _ ≤ 17 / 125 := by norm_num

-- Squaring the tangent bound at `1` gives a quadratic error, not just a linear one.
private theorem capKernel_inv_lower {s : ℝ} (hs : 0 < s) :
    1 - 8 * exp (-2) * s ^ 2 ≤ capKernel (1 / s) := by
  have h : exp (-(1 / (2 * s))) ≤ 2 * s * exp (-1) := by
    rw [← div_le_iff₀' (by positivity : 0 < 2 * s), div_eq_inv_mul, ← one_div]
    exact mul_exp_neg_le_exp_neg_one _
  have hsq := pow_le_pow_left₀ (exp_pos _).le h 2
  rw [sq, ← exp_add, show -(1 / (2 * s)) + -(1 / (2 * s)) = -(1 / s) by ring,
    mul_pow, sq (exp _), ← exp_add, show (-1 : ℝ) + -1 = -2 by norm_num] at hsq
  rw [capKernel]
  linarith only [hsq, sq_nonneg (exp (-(1 / s)))]

private theorem integral_half_lower :
    1 / 2 - exp (-2) / 3 ≤ ∫ s in (0 : ℝ)..1 / 2, capKernel (1 / s) := by
  have h : IntervalIntegrable (fun s : ℝ => s ^ 2) volume 0 (1 / 2) :=
    (continuous_id'.pow 2).intervalIntegrable _ _
  calc _ = ∫ s in (0 : ℝ)..1 / 2, 1 - 8 * exp (-2) * s ^ 2 := by
          rw [intervalIntegral.integral_sub intervalIntegrable_const (h.const_mul _),
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
          norm_num
          ring
    _ ≤ _ := intervalIntegral.integral_mono_on_of_le_Ioo one_half_pos.le
      (intervalIntegrable_const.sub (h.const_mul _))
      (intervalIntegrable_capKernel_div zero_le_one one_half_pos.le) fun _ hs =>
        capKernel_inv_lower hs.1

private theorem capKernel_tail_le :
    2 * log 2 - (∫ s in (0 : ℝ)..1 / 2, capKernel (1 / s)) ≤ 5 / 4 * capKernel 2 := by
  have hl : log 2 ≤ 1387 / 2000 := log_two_lt_d9.le.trans (by norm_num)
  have he : (108 / 125 : ℝ) ≤ 1 - exp (-2) := by linarith only [exp_neg_two_le]
  have hB : (108 / 125 : ℝ) ^ 2 ≤ capKernel 2 := pow_le_pow_left₀ (by norm_num) he 2
  linarith only [integral_half_lower, hl, exp_neg_two_le, hB]

/-- The kernel integrated up to `a / 2`, with an atom at the upper endpoint, dominates a
linear function on `[0, a]`. The atom accounts for all the omitted scales. -/
theorem mul_le_capKernel_add_integral {z a : ℝ} (hz : 0 ≤ z) (hza : z ≤ a) :
    11 / 8 * z ≤ 5 / 4 * a * capKernel (z / (a / 2)) +
      ∫ s in 0..a / 2, capKernel (z / s) := by
  rcases hz.eq_or_lt with rfl | hz
  · simp
  have ha := hz.trans_le hza
  have hB := capKernel_pos (v := 2) zero_lt_two
  have hscale := intervalIntegral.integral_comp_div (a := 0) (b := a / 2)
    (f := fun s => capKernel (1 / s)) ha.ne'
  simp only [one_div_div, zero_div, smul_eq_mul, show a / 2 / a = 1 / 2 by field_simp] at hscale
  have hl : (11 / 8 : ℝ) ≤ 2 * log 2 := by linarith only [log_two_gt_d9]
  refine (mul_le_mul_of_nonneg_right hl hz.le).trans (sub_le_iff_le_add.mp ?_)
  refine (integral_capKernel_sub_le hz hza).trans ?_
  rw [hscale, mul_comm a, ← sub_mul]
  calc _ ≤ capKernel (z / (a / 2)) / capKernel 2 * (5 / 4 * capKernel 2 * a) := by
          gcongr
          · exact div_nonneg (capKernel_nonneg _) hB.le
          · exact capKernel_tail_le
    _ = _ := by field_simp

end Real
