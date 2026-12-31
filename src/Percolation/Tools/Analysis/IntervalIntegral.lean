/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Elementary interval integrals and exponential substitution

See `GUIDE.md` §§1.9 and 11 for the elementary integrals and the Mellin comparison.

`Real.integral_exp_neg_mul_comp` changes from log-age to a bounded interval.

* `integral_inv_sqrt`, `intervalIntegrable_inv_sqrt`: `∫₀ᵀ u^{-1/2} du = 2 √T`, and `u ↦ 1 / √u` is
  integrable on bounded intervals (its junk value at `0` is `0`).
* `integral_mul_one_sub_exp_neg_mul`: `∫₀ᵀ m (1 - exp (-u m)) du = m T - (1 - exp (-m T))`.
-/

@[expose] public section

open MeasureTheory

namespace Percolation

/-- The integral of `u ↦ 1 / √u` from `0`: `∫₀ᵀ u^{-1/2} du = 2 √T`. -/
theorem integral_inv_sqrt {T : ℝ} (hT : 0 ≤ T) : ∫ u in 0..T, (√u)⁻¹ = 2 * √T := by
  have h : ∫ u in 0..T, (√u)⁻¹ = ∫ u in 0..T, u ^ (-(1 / 2 : ℝ)) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hT] at hu
    rcases hu.1.eq_or_lt with h0 | hpos
    · rw [← h0, Real.sqrt_zero, inv_zero, Real.zero_rpow (by norm_num)]
    · rw [Real.sqrt_eq_rpow, Real.rpow_neg hpos.le]
  rw [h, integral_rpow (Or.inl (by norm_num)),
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num),
    Real.sqrt_eq_rpow]
  ring

/-- The function `u ↦ 1 / √u` is integrable on bounded intervals. -/
theorem intervalIntegrable_inv_sqrt (a b : ℝ) :
    IntervalIntegrable (fun u => (√u)⁻¹) volume a b := by
  have h : ∀ c : ℝ, IntervalIntegrable (fun u => (√u)⁻¹) volume 0 c := by
    intro c
    rcases le_total 0 c with hc | hc
    · have hr : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 0 c :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      refine hr.congr ?_
      intro u hu
      have hu0 : 0 < u := by
        rw [Set.uIoc_of_le hc] at hu
        exact hu.1
      simp only
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hu0.le]
    · refine (intervalIntegrable_const (c := (0 : ℝ))).congr ?_
      intro u hu
      rw [Set.uIoc_of_ge hc] at hu
      simp only
      rw [Real.sqrt_eq_zero'.2 hu.2, inv_zero]
  exact (h a).symm.trans (h b)

/-- `∫₀ᵀ m (1 - exp (-u m)) du = m T - (1 - exp (-m T))`. -/
theorem integral_mul_one_sub_exp_neg_mul (m T : ℝ) :
    ∫ u in 0..T, m * (1 - Real.exp (-(u * m))) = m * T - (1 - Real.exp (-(m * T))) := by
  have hderiv : ∀ u ∈ Set.uIcc 0 T, HasDerivAt (fun u => m * u + Real.exp (-(u * m)))
      (m * (1 - Real.exp (-(u * m)))) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => -(u * m)) (-(1 * m)) u :=
      ((hasDerivAt_id' u).mul_const m).neg
    have h3 := ((hasDerivAt_id' u).const_mul m).add h1.exp
    convert h3 using 1
    ring
  have hint : IntervalIntegrable (fun u => m * (1 - Real.exp (-(u * m)))) volume 0 T := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [zero_mul, mul_zero, neg_zero, Real.exp_zero]
  rw [mul_comm T m]
  ring

end Percolation

namespace Real

/-- A bounded measurable multiplier preserves integrability of a Mellin weight at zero. -/
theorem intervalIntegrable_mul_rpow_of_bounded {α b C : ℝ} (hα : 0 < α) (hb : 0 ≤ b)
    {g : ℝ → ℝ} (hg : Measurable g) (hC : ∀ x ∈ Set.Ioc 0 b, |g x| ≤ C) :
    IntervalIntegrable (fun x => g x * x ^ (α - 1)) volume 0 b := by
  have hi : IntervalIntegrable (fun x : ℝ => x ^ (α - 1)) volume 0 b :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb] at hi ⊢
  refine (hi.const_mul C).mono' (hg.mul (measurable_id.pow_const _)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [norm_eq_abs, abs_mul, abs_of_nonneg (rpow_nonneg hx.1.le _)]
  exact mul_le_mul_of_nonneg_right (hC x hx) (rpow_nonneg hx.1.le _)

/-- Exponential substitution `x = c exp (-L)` in a Mellin integral, with arbitrary integrand. -/
theorem integral_exp_neg_mul_comp {c : ℝ} (hc : 0 < c) (α L₀ : ℝ) (f : ℝ → ℝ) :
    c ^ α * ∫ L in Set.Ioi L₀, exp (-α * L) * f (c * exp (-L)) =
      ∫ x in (0 : ℝ)..(c * exp (-L₀)), f x * x ^ (α - 1) := by
  let g (L : ℝ) := c * exp (-L)
  have hanti : StrictAnti g :=
    fun _ _ h => mul_lt_mul_of_pos_left (exp_lt_exp.mpr (neg_lt_neg h)) hc
  have hd (L : ℝ) (_ : L ∈ Set.Ioi L₀) : HasDerivWithinAt g (-g L) (Set.Ioi L₀) L := by
    simpa [g] using ((hasDerivAt_neg L).exp.const_mul c).hasDerivWithinAt (s := Set.Ioi L₀)
  have him : g '' Set.Ioi L₀ = Set.Ioo 0 (g L₀) := by
    ext x
    constructor
    · rintro ⟨L, hL, rfl⟩
      exact ⟨mul_pos hc (exp_pos _), hanti hL⟩
    · rintro ⟨hx, hx'⟩
      have he : g (-log (x / c)) = x := by
        simp only [g, neg_neg, exp_log (div_pos hx hc), mul_div_cancel₀ _ hc.ne']
      exact ⟨_, hanti.lt_iff_gt.mp (he.trans_lt hx'), he⟩
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hanti.injective.injOn
    (fun x => f x * x ^ (α - 1))
  rw [him] at h
  rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo, h,
    ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun L _ => ?_
  have hg : 0 < g L := mul_pos hc (exp_pos _)
  have he : g L ^ α = c ^ α * exp (-α * L) := by
    unfold g
    rw [mul_rpow hc.le (exp_pos _).le, ← exp_mul, neg_mul, neg_mul, mul_comm L]
  rw [smul_eq_mul, abs_neg, abs_of_pos hg, rpow_sub_one hg.ne', he]
  change _ * (_ * f (g L)) = _
  field_simp

private theorem integral_exp_density {s C α L₀ : ℝ} (hs : 0 < s) (f : ℝ → ℝ) :
    s ^ α * ∫ L in Set.Ioi L₀, C * exp (-α * (L - L₀)) * f (exp (-L) * s) =
      (C * exp (α * L₀)) * ∫ x in (0 : ℝ)..(exp (-L₀) * s), f x * x ^ (α - 1) := by
  rw [mul_comm (exp (-L₀)), ← integral_exp_neg_mul_comp hs, mul_left_comm (C * _)]
  apply congrArg (s ^ α * ·)
  rw [← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun L _ => ?_
  rw [mul_comm (exp (-L)), show -α * (L - L₀) = α * L₀ + -α * L by ring, exp_add]
  ring

/-- Transfer a comparison on two bounded intervals to log-age integrals with a shared
exponential density. The dilation `T` contributes exactly `T ^ α`. -/
theorem mellin_change_of_variables {s T C α L₀ c : ℝ} (hs : 0 < s) (hT : 0 < T) (hC : 0 ≤ C)
    (f g : ℝ → ℝ) (h : (∫ x in (0 : ℝ)..(exp (-L₀) * s), f x * x ^ (α - 1)) ≤
      c * ∫ x in (0 : ℝ)..(T * (exp (-L₀) * s)), g x * x ^ (α - 1)) :
    (∫ L in Set.Ioi L₀, C * exp (-α * (L - L₀)) * f (exp (-L) * s)) ≤
      c * T ^ α * ∫ L in Set.Ioi L₀, C * exp (-α * (L - L₀)) * g (T * exp (-L) * s) := by
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hs α)
  have hr := integral_exp_density (α := α) (C := C) (L₀ := L₀) (mul_pos hT hs) g
  have hscale (L : ℝ) : exp (-L) * (T * s) = T * exp (-L) * s := by ring
  simp only [hscale, mul_rpow hT.le hs.le] at hr
  rw [mul_assoc T (exp (-L₀)) s] at hr
  rw [integral_exp_density hs, mul_assoc c, mul_left_comm _ c, ← mul_assoc (s ^ α),
    mul_comm (s ^ α), hr, mul_left_comm c]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg hC (exp_pos _).le)

end Real
