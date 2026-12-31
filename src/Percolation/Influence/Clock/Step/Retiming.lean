/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.ResidualTime

/-!
# Retiming a two-term exponential penalty

Apply Jensen's inequality after an optional shift of an exponential wait. For a large first
coefficient, shifting by its logarithm replaces it by one. Clipping the shifted wait incurs
only the original terminal penalty, even when the shift exceeds the remaining time.
See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {A C a b l err : ℝ} {cut : Option ℝ}

/-- Retiming factor at residual age `z`, with linear and quadratic penalties in `exp (-z)`. -/
noncomputable def retimingTest (A C z : ℝ) : ℝ := exp (-A * exp (-z) - C * exp (-2 * z))

/-- Explicit form of the retiming factor. -/
theorem retimingTest_apply (A C z : ℝ) :
    retimingTest A C z = exp (-A * exp (-z) - C * exp (-2 * z)) := rfl

/-- The retiming factor is positive. -/
theorem retimingTest_pos (A C z : ℝ) : 0 < retimingTest A C z := exp_pos _

/-- Nonnegative penalties give a factor at most one. -/
theorem retimingTest_le_one (hA : 0 ≤ A) (hC : 0 ≤ C) (z : ℝ) : retimingTest A C z ≤ 1 :=
  exp_le_one_iff.mpr (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA)
    (exp_pos _).le).trans (mul_nonneg hC (exp_pos _).le)))

/-- A longer wait improves the factor. -/
theorem monotone_retimingTest (hA : 0 ≤ A) (hC : 0 ≤ C) : Monotone (retimingTest A C) := by
  intro x y hxy
  exact exp_le_exp.mpr (sub_le_sub
    (mul_le_mul_of_nonpos_left (exp_le_exp.mpr (neg_le_neg hxy)) (neg_nonpos.mpr hA))
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hxy (by norm_num : (-2 : ℝ) ≤ 0))) hC))

/-- Worst-case loss in the exponent when the age is clipped at the deadline. -/
noncomputable def retimingError (cut : Option ℝ) (b l A C : ℝ) : ℝ :=
  match cut with
  | none => 0
  | some H => A * exp (l - b - H) + C * exp (2 * (l - b - H))

/-- There is no clipping loss on an infinite horizon. -/
@[simp] theorem retimingError_none (b l A C : ℝ) : retimingError none b l A C = 0 := rfl

/-- The clipping loss is the penalty evaluated at the censoring age. -/
@[simp] theorem retimingError_some (H b l A C : ℝ) : retimingError (some H) b l A C =
    A * exp (l - b - H) + C * exp (2 * (l - b - H)) := rfl

private theorem retimingTest_mul_exp_le (hA : 0 ≤ A) (hC : 0 ≤ C)
    (herr : retimingError cut b l A C ≤ err) (z : ℝ) :
    retimingTest A C z * exp (-err) ≤ retimingTest A C (residualTime cut b l z) := by
  have he : 0 ≤ err := by
    refine le_trans ?_ herr
    cases cut with
    | none => exact le_rfl
    | some H => rw [retimingError_some]; positivity
  have hle := mul_le_of_le_one_right (retimingTest_pos A C z).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr he))
  cases cut with
  | none => exact hle
  | some H =>
    rw [residualTime_some]
    rcases le_total z (b + H - l) with hz | hz
    · rwa [min_eq_left hz]
    rw [min_eq_right hz]
    refine (mul_le_of_le_one_left (exp_pos _).le (retimingTest_le_one hA hC z)).trans ?_
    rw [retimingError_some] at herr
    rw [retimingTest, show -(b + H - l) = l - b - H by ring,
      show -2 * (b + H - l) = 2 * (l - b - H) by ring, neg_mul, ← neg_add']
    exact exp_le_exp.mpr (neg_le_neg herr)

private theorem retimingTest_shift_le {d : ℝ} (hd : 0 ≤ d) (hC : 0 ≤ C) (y : ℝ) :
    retimingTest (A * exp (-d)) C y ≤ retimingTest A C (y + d) := by
  have he : -(A * exp (-d)) * exp (-y) = -A * exp (-(y + d)) := by
    rw [neg_add_rev, exp_add, ← mul_assoc, neg_mul A]
  rw [retimingTest, retimingTest, he]
  exact exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (le_add_of_nonneg_right hd) (by norm_num : (-2 : ℝ) ≤ 0))) hC) _)

private theorem integral_exp_neg_mul {k : ℝ} (ha : 0 < a) (hk : 0 ≤ k) :
    (∫ y, exp (-k * y) ∂expMeasure (1 / a)) = 1 / (k * a + 1) := by
  have hneg : -(1 / a + k) < 0 := neg_lt_zero.mpr (by positivity)
  have he (y : ℝ) : 1 / a * exp (-y / a) * exp (-k * y) =
      1 / a * exp (-(1 / a + k) * y) := by
    rw [mul_assoc, ← exp_add, show -y / a + -k * y = -(1 / a + k) * y by ring]
  rw [integral_expMeasure_budget ha]
  simp_rw [he]
  rw [integral_const_mul, integral_exp_mul_Ioi hneg, mul_zero, exp_zero]
  field_simp
  ring

private theorem integrable_exp_neg_mul {k : ℝ} (ha : 0 < a) (hk : 0 ≤ k) :
    Integrable (fun y => exp (-k * y)) (expMeasure (1 / a)) := by
  have hp := isProbabilityMeasure_expMeasure (one_div_pos.mpr ha)
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [ae_expMeasure_pos (one_div_pos.mpr ha)] with y hy
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) hy.le)

private theorem integrable_retimingTest {g : ℝ → ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hg : Measurable g) : Integrable (fun y => retimingTest A C (g y)) (expMeasure (1 / a)) := by
  have hp := isProbabilityMeasure_expMeasure (one_div_pos.mpr ha)
  refine (integrable_const (1 : ℝ)).mono'
    (((monotone_retimingTest hA hC).measurable.comp hg).aestronglyMeasurable) ?_
  exact ae_of_all _ fun _ => by
    rw [Real.norm_of_nonneg (retimingTest_pos _ _ _).le]
    exact retimingTest_le_one hA hC _

private theorem retiming_jensen (ha : 0 < a) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    exp (-A / (a + 1) - C / (2 * a + 1)) ≤ ∫ y, retimingTest A C y ∂expMeasure (1 / a) := by
  have hp := isProbabilityMeasure_expMeasure (one_div_pos.mpr ha)
  have hi := (integrable_exp_neg_mul ha zero_le_one).const_mul (-A)
  have hj := (integrable_exp_neg_mul ha (by norm_num : (0 : ℝ) ≤ 2)).const_mul C
  have hg : Integrable (fun y => exp (-A * exp (-1 * y) - C * exp (-2 * y)))
      (expMeasure (1 / a)) := by
    simp only [neg_one_mul]
    exact integrable_retimingTest ha hA hC measurable_id
  have h := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => mem_univ _) (hi.sub hj) hg
  simp only [Pi.sub_apply] at h
  rw [integral_sub hi hj, integral_const_mul, integral_const_mul,
    integral_exp_neg_mul ha zero_le_one, integral_exp_neg_mul ha (by norm_num : (0 : ℝ) ≤ 2),
    one_mul, ← mul_div_assoc, ← mul_div_assoc, mul_one, mul_one] at h
  simpa only [neg_one_mul, retimingTest] using h

private theorem exp_mul_integral_le_of_shift {v d : ℝ} (hd : 0 ≤ d) {f g : ℝ → ℝ}
    (hf : Measurable f) (hfi : Integrable f (expMeasure v)) (hgi : Integrable g (expMeasure v))
    (hf₀ : ∀ y, 0 ≤ f y) (hg₀ : ∀ y, 0 ≤ g y) (hle : ∀ y, f y ≤ g (y + d)) :
    exp (-(v * d)) * (∫ y, f y ∂expMeasure v) ≤ ∫ y, g y ∂expMeasure v := by
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg hg₀), ENNReal.ofReal_mul (exp_pos _).le,
    ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf₀),
    ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg₀),
    ← lintegral_expMeasure_indicator_sub hd _ hf.ennreal_ofReal]
  refine lintegral_mono fun y => (indicator_le_self _ _ y).trans (ENNReal.ofReal_le_ofReal ?_)
  simpa only [sub_add_cancel] using hle (y - d)

/-- Shifted exponential comparison. The error uses the original coefficients and the original
horizon; there is no requirement that the shift `d` fit inside that horizon. -/
theorem retiming_shift_le_integral {d : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hd : 0 ≤ d) (herr : retimingError cut b l A C ≤ err) :
    exp (-d / a) * exp (-(A * exp (-d)) / (a + 1) - C / (2 * a + 1) - err) ≤
      ∫ y in Ioi 0, 1 / a * exp (-y / a) * retimingTest A C (residualTime cut b l y) := by
  have hB := mul_nonneg hA (exp_pos (-d)).le
  have hm := (monotone_retimingTest hB hC).measurable.mul_const (exp (-err))
  have hi := (integrable_retimingTest ha hB hC measurable_id).mul_const (exp (-err))
  have hj := integrable_retimingTest ha hA hC (continuous_residualTime cut b l).measurable
  have he := exp_mul_integral_le_of_shift hd hm hi hj
    (fun y => mul_nonneg (retimingTest_pos _ _ _).le (exp_pos _).le)
    (fun y => (retimingTest_pos _ _ _).le) (fun y =>
      (mul_le_mul_of_nonneg_right (retimingTest_shift_le hd hC y) (exp_pos _).le).trans
        (retimingTest_mul_exp_le hA hC herr (y + d)))
  rw [show -(1 / a * d) = -d / a by ring, integral_mul_const, integral_expMeasure_budget ha
    (fun y => retimingTest A C (residualTime cut b l y))] at he
  rw [sub_eq_add_neg _ err, exp_add]
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (retiming_jensen ha hB hC) (exp_pos _).le) (exp_pos _).le) he

/-- Jensen's bound on the retiming factor for a fresh, possibly clipped exponential wait. -/
theorem retiming_le_integral (ha : 0 < a) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (herr : retimingError cut b l A C ≤ err) :
    exp (-A / (a + 1) - C / (2 * a + 1) - err) ≤
      ∫ y in Ioi 0, 1 / a * exp (-y / a) * retimingTest A C (residualTime cut b l y) := by
  simpa only [neg_zero, zero_div, exp_zero, one_mul, mul_one] using
    retiming_shift_le_integral ha hA hC le_rfl herr

/-- Shifting by `log A` gives a power-law lower bound when `A ≥ 1`. -/
theorem retiming_large_le_integral (ha : 0 < a) (hA : 1 ≤ A) (hC : 0 ≤ C)
    (herr : retimingError cut b l A C ≤ err) :
    A ^ (-1 / a) * exp (-1 / (a + 1) - C / (2 * a + 1) - err) ≤
      ∫ y in Ioi 0, 1 / a * exp (-y / a) * retimingTest A C (residualTime cut b l y) := by
  have hA₀ := zero_lt_one.trans_le hA
  have he := retiming_shift_le_integral ha hA₀.le hC (log_nonneg hA) herr
  rw [exp_neg (log A), exp_log hA₀, mul_inv_cancel₀ hA₀.ne'] at he
  rwa [rpow_def_of_pos hA₀, show log A * (-1 / a) = -log A / a by ring]

namespace RegularSpeed

variable {E : Type*} {t : Timing} {U : Speed E} {w : List (E × ℝ)} (h : RegularSpeed t U w)
include h

/-- Jensen lower bound for the retimed endpoint, including the censoring atom. -/
theorem retiming_le_endpoint (hbl : b ≤ l) (hcut : ∀ H, t.cut = some H → l ≤ b + H)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (herr : retimingError t.cut b l A C ≤ err) :
    survival t U w b l * exp (-A / (t.budget + 1) - C / (2 * t.budget + 1) - err) ≤
      ∫ x, endpointWeight t U (b, x) w *
        (if l ≤ b + x.1 then retimingTest A C (b + x.1 - l) else 0) ∂durationBase t.cut := by
  exact (mul_le_mul_of_nonneg_left (retiming_le_integral h.budget_pos hA hC herr)
    (show 0 ≤ survival t U w b l from (exp_pos _).le)).trans
      (h.integral_residualTime_le hbl hcut (monotone_retimingTest hA hC)
        (fun z => (retimingTest_pos A C z).le) (retimingTest_le_one hA hC))

/-- Power-law lower bound for the retimed endpoint when the first penalty is large. -/
theorem retiming_large_le_endpoint (hbl : b ≤ l) (hcut : ∀ H, t.cut = some H → l ≤ b + H)
    (hA : 1 ≤ A) (hC : 0 ≤ C) (herr : retimingError t.cut b l A C ≤ err) :
    survival t U w b l * (A ^ (-1 / t.budget) *
      exp (-1 / (t.budget + 1) - C / (2 * t.budget + 1) - err)) ≤
      ∫ x, endpointWeight t U (b, x) w *
        (if l ≤ b + x.1 then retimingTest A C (b + x.1 - l) else 0) ∂durationBase t.cut := by
  have hA₀ := zero_le_one.trans hA
  exact (mul_le_mul_of_nonneg_left (retiming_large_le_integral h.budget_pos hA hC herr)
    (show 0 ≤ survival t U w b l from (exp_pos _).le)).trans
      (h.integral_residualTime_le hbl hcut (monotone_retimingTest hA₀ hC)
        (fun z => (retimingTest_pos A C z).le) (retimingTest_le_one hA₀ hC))

end RegularSpeed

end Percolation.Influence.Clock
