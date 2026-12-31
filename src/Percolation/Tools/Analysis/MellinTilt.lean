/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Percolation.Tools.Analysis.IntervalIntegral

/-!
# Gaussian envelopes and comparison at a single tilt

`mellinLikelihood_bounds` and `mellin_likelihood_change` use the same normalization for
both clocks. `mellin_likelihood_le` treats all three tilt ranges, for both signed and positive
excess. `mellin_single_tilt_le` compares the signed integral at arbitrary tilt with
two integrals at a fixed tilt, by convexity of the exponential. See `GUIDE.md` §11.
-/

@[expose] public section

open MeasureTheory Set

namespace Real

/-- Gaussian envelope at tilt `z`. -/
noncomputable def mellinF (z x : ℝ) : ℝ := exp (z * x - x ^ 2 / 2)

/-- The unit value at the origin cancels in the unit-interval integral. -/
@[simp] theorem mellinF_zero (z : ℝ) : mellinF z 0 = 1 := by simp [mellinF]

/-- Complete the square to center the Gaussian at the tilt. -/
theorem mellinF_eq_exp_mul (z x : ℝ) :
    mellinF z x = exp (z ^ 2 / 2) * exp (-((x - z) ^ 2 / 2)) := by
  rw [mellinF, ← exp_add]
  congr 1
  ring

/-- Likelihood after rescaling the thinning probability by `√y`. -/
noncomputable def mellinLikelihood (y : ℕ) (B x : ℝ) : ℝ :=
  exp (x / √y * B) * (1 - x / √y) ^ y

/-- At zero thinning the likelihood is one, including when `y = 0`. -/
@[simp] theorem mellinLikelihood_zero (y : ℕ) (B : ℝ) : mellinLikelihood y B 0 = 1 := by
  simp [mellinLikelihood]

/-- Undo the rescaling of the likelihood. -/
@[simp] theorem mellinLikelihood_mul_sqrt {y : ℕ} (hy : 0 < y) (B u : ℝ) :
    mellinLikelihood y B (u * √y) = exp (u * B) * (1 - u) ^ y := by
  rw [mellinLikelihood, mul_div_cancel_right₀ _ (by positivity : √(y : ℝ) ≠ 0)]

/-- Control the logarithmic remainder by majorizing the terms from degree three on
by a geometric series with leading coefficient `1 / 3`. -/
theorem log_one_sub_quadratic_bounds {v δ d : ℝ} (hv : 0 ≤ v) (hvδ : v ≤ δ) (hδ : δ < 1)
    (hd : δ / (3 * (1 - δ)) ≤ d) :
    -v - (1 / 2 + d) * v ^ 2 ≤ log (1 - v) ∧ log (1 - v) ≤ -v - v ^ 2 / 2 := by
  have hv1 := hvδ.trans_lt hδ
  have h := (hasSum_nat_add_iff' 2).mpr
    (hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hv]))
  have h0 := h.nonneg (fun n => by positivity)
  have hg := (hasSum_geometric_of_lt_one hv hv1).mul_left (v ^ 3 / 3)
  have ht := hasSum_le (fun n => by
    change v ^ (n + 2 + 1) / ((↑(n + 2 : ℕ) : ℝ) + 1) ≤ v ^ 3 / 3 * v ^ n
    rw [show n + 2 + 1 = 3 + n by omega, pow_add, div_mul_eq_mul_div]
    gcongr
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]) h hg
  have hcoef : v / (3 * (1 - v)) ≤ d := by
    refine le_trans ?_ hd
    have := sub_pos.mpr hδ
    have := hv.trans hvδ
    gcongr
  have he : v ^ 3 / 3 * (1 - v)⁻¹ ≤ d * v ^ 2 := by
    convert mul_le_mul_of_nonneg_right hcoef (sq_nonneg v) using 1
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  norm_num [Finset.sum_range_succ] at h0 ht
  constructor <;> linarith only [h0, ht, he]

/-- Uniform likelihood envelope for `0 ≤ x / √y ≤ δ < 1`. The error coefficient `d`
may be rounded upwards, independently of the tilt or the exponent of the Mellin weight. -/
theorem mellinLikelihood_bounds {y : ℕ} (hy : 0 < y) {B x δ d : ℝ} (hx : 0 ≤ x)
    (hv : x / √y ≤ δ) (hδ : δ < 1) (hd : δ / (3 * (1 - δ)) ≤ d) :
    exp ((B - y) / √y * x - (1 / 2 + d) * x ^ 2) ≤ mellinLikelihood y B x ∧
      mellinLikelihood y B x ≤ mellinF ((B - y) / √y) x := by
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hpos := sub_pos.mpr (hv.trans_lt hδ)
  have hs : (y : ℝ) * (x / √y) ^ 2 = x ^ 2 := by
    rw [div_pow, sq_sqrt hy'.le, mul_div_cancel₀ _ hy'.ne']
  have he : (1 - x / √y) ^ y = exp (y * log (1 - x / √y)) := by
    rw [← log_pow, exp_log (pow_pos hpos _)]
  rw [mellinLikelihood, he, ← exp_add, mellinF, exp_le_exp, exp_le_exp, ← hs]
  obtain ⟨hl, hu⟩ := log_one_sub_quadratic_bounds (by positivity) hv hδ hd
  constructor
  · linear_combination (y : ℝ) * hl
  · linear_combination (y : ℝ) * hu

/-- Transfer a likelihood comparison to the original age variable. The transform `φ` can
be the signed excess or its positive part, and `C` absorbs any density prefactor. -/
theorem mellin_likelihood_change {y : ℕ} (hy : 0 < y) {B T C α L₀ c : ℝ} (hT : 0 < T)
    (hC : 0 ≤ C) (K φ : ℝ → ℝ)
    (h : (∫ x in (0 : ℝ)..(exp (-L₀) * √y), K x * φ (mellinLikelihood y B x) * x ^ (α - 1)) ≤
      c * ∫ x in (0 : ℝ)..(T * (exp (-L₀) * √y)), mellinLikelihood y B x * x ^ (α - 1)) :
    (∫ L in Ioi L₀, C * exp (-α * (L - L₀)) * K (exp (-L) * √y) *
      φ (exp (exp (-L) * B) * (1 - exp (-L)) ^ y)) ≤
      c * T ^ α * ∫ L in Ioi L₀, C * exp (-α * (L - L₀)) *
        (exp (T * exp (-L) * B) * (1 - T * exp (-L)) ^ y) := by
  simpa only [mellinLikelihood_mul_sqrt hy, ← mul_assoc] using
    mellin_change_of_variables (by positivity : 0 < √(y : ℝ)) hT hC
      (fun x => K x * φ (mellinLikelihood y B x)) (mellinLikelihood y B) h

/-- Weight with a constant core of radius `h` and an inverse-square outer part. -/
noncomputable def pieceWeight (h A₀ A₁ B x : ℝ) : ℝ :=
  if x < h then A₀ / h ^ 2 - B else A₁ / x ^ 2 - B

/-- The constant branch of the unit weight. -/
theorem pieceWeight_of_lt {h x : ℝ} (hx : x < h) (A₀ A₁ B : ℝ) :
    pieceWeight h A₀ A₁ B x = A₀ / h ^ 2 - B := ite_eq_left hx

/-- The inverse-square branch of the unit weight. -/
theorem pieceWeight_of_le {h x : ℝ} (hx : h ≤ x) (A₀ A₁ B : ℝ) :
    pieceWeight h A₀ A₁ B x = A₁ / x ^ 2 - B := ite_eq_right hx.not_gt

/-- Weight of the Gaussian tail on `[1, 6]`. -/
noncomputable def tailWeight (A B C x : ℝ) : ℝ := A / x ^ 2 + B + C * x ^ 2

/-- Continuity away from the pole. -/
theorem continuousOn_tailWeight (A B C : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (tailWeight A B C) (Icc a b) := by
  unfold tailWeight
  exact ((continuousOn_const.div (by fun_prop) fun _ (hx : _ ∈ Icc a b) =>
    pow_ne_zero _ (ha.trans_le hx.1).ne').add continuousOn_const).add (by fun_prop)

/-- Signed Mellin integral with the constant term removed at zero. -/
noncomputable def mellinJ (h A₀ A₁ B A₂ B₂ C₂ z : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, pieceWeight h A₀ A₁ B x * ((mellinF z x - 1) / x)) +
    ∫ x in (1 : ℝ)..6, tailWeight A₂ B₂ C₂ x * (mellinF z x / x)

/-- First moment used in the single-tilt comparison. -/
noncomputable def mellinJDeriv (h A₀ A₁ B A₂ B₂ C₂ z : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, pieceWeight h A₀ A₁ B x * mellinF z x) +
    ∫ x in (1 : ℝ)..6, tailWeight A₂ B₂ C₂ x * mellinF z x

/-- A continuous multiplier of the unit weight is integrable across its jump. -/
theorem intervalIntegrable_pieceWeight_mul {h A₀ A₁ B : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1)
    {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun x => pieceWeight h A₀ A₁ B x * f x) volume 0 1 := by
  have ho : ContinuousOn (fun x => (A₁ / x ^ 2 - B) * f x) (Icc h 1) :=
    ((continuousOn_const.div (by fun_prop) fun _ (hx : _ ∈ Icc h 1) =>
      pow_ne_zero _ (hh.trans_le hx.1).ne').sub continuousOn_const).mul hf.continuousOn
  apply IntervalIntegrable.trans (b := h)
  · refine ((hf.intervalIntegrable _ _).const_mul (A₀ / h ^ 2 - B)).congr_uIoo ?_
    rw [uIoo_of_le hh.le]
    exact fun x hx => congrArg (· * f x) (pieceWeight_of_lt hx.2 _ _ _).symm
  · refine (ho.intervalIntegrable_of_Icc hh₁).congr_uIoo ?_
    rw [uIoo_of_le hh₁]
    exact fun x hx => congrArg (· * f x) (pieceWeight_of_le hx.1.le _ _ _).symm

/-- The quotient at the origin is integrable because its singularity is removable. -/
theorem intervalIntegrable_pieceWeight_mellinF_sub_one {h A₀ A₁ B : ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (z : ℝ) :
    IntervalIntegrable (fun x => pieceWeight h A₀ A₁ B x * ((mellinF z x - 1) / x))
      volume 0 1 := by
  have hd : Differentiable ℝ (mellinF z) := by unfold mellinF; fun_prop
  have hc : Continuous (dslope (mellinF z) 0) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x = 0
    · subst x; exact continuousAt_dslope_same.mpr (hd _)
    exact (continuousAt_dslope_of_ne hx).mpr (hd.continuous.continuousAt)
  refine (intervalIntegrable_pieceWeight_mul (A₀ := A₀) (A₁ := A₁) (B := B) hh hh₁ hc).congr ?_
  rw [uIoc_of_le zero_le_one]
  intro x hx
  simp only [dslope_of_ne _ hx.1.ne', slope_def_field, sub_zero, mellinF_zero]

/-- A sufficient coefficient condition for a single sign change of the tail. -/
theorem exists_root_tailWeight {A B C : ℝ} (hC : 0 ≤ C) (hdec : C * 6 ^ 4 ≤ A)
    (h₂ : 0 ≤ tailWeight A B C 2) (h₃ : tailWeight A B C 3 ≤ 0) :
    ∃ r ∈ Icc (2 : ℝ) 3, (∀ x ∈ Icc (1 : ℝ) r, 0 ≤ tailWeight A B C x) ∧
      (∀ x ∈ Icc r 6, tailWeight A B C x ≤ 0) := by
  have hm : AntitoneOn (tailWeight A B C) (Icc 1 6) := by
    intro x hx y hy hxy
    have hx0 := zero_lt_one.trans_le hx.1
    have hy0 := hx0.trans_le hxy
    have hp : C * (x ^ 2 * y ^ 2) ≤ A := by
      refine le_trans ?_ hdec
      rw [show (6 : ℝ) ^ 4 = 6 ^ 2 * 6 ^ 2 by norm_num]
      gcongr <;> first | exact hx.2 | exact hy.2
    have hs : x ^ 2 ≤ y ^ 2 := by gcongr
    unfold tailWeight
    field_simp
    linear_combination (y ^ 2 - x ^ 2) * hp
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 3)
    (continuousOn_tailWeight A B C (by norm_num)) (show (0 : ℝ) ∈ Icc _ _ from ⟨h₃, h₂⟩)
  have hr' : r ∈ Icc (1 : ℝ) 6 := Icc_subset_Icc (by norm_num) (by norm_num) hr
  refine ⟨r, hr, fun x hx => he.symm.le.trans (hm ?_ hr' hx.2),
    fun x hx => (hm hr' ?_ hx.1).trans he.le⟩
  · exact ⟨hx.1, hx.2.trans hr'.2⟩
  · exact ⟨hr'.1.trans hx.1, hx.2⟩

/-- Slopes of the exponential along a ray increase, for either sign of the tilt. -/
theorem mellin_tilt_kernel_mono (v : ℝ) :
    MonotoneOn (fun x : ℝ => (exp (v * x) - 1) / x) (Ioi 0) := by
  have hc : ConvexOn ℝ univ (fun x : ℝ => exp (v * x)) :=
    convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ v)
  intro x hx y hy hxy
  have h := hc.slope_mono (mem_univ 0) ⟨mem_univ x, hx.ne'⟩ ⟨mem_univ y, hy.ne'⟩ hxy
  simpa only [slope_def_field, mul_zero, exp_zero, sub_zero] using h

private theorem tilt_pointwise {x r w : ℝ} (hx : 0 < x) (hr : 0 < r)
    (hp : x ≤ r → 0 ≤ w) (hn : r < x → w ≤ 0) (z z₀ a : ℝ) :
    w * ((mellinF z x - a) / x) - w * ((mellinF z₀ x - a) / x) ≤
      (exp ((z - z₀) * r) - 1) / r * (w * mellinF z₀ x) := by
  have he : mellinF z x = exp ((z - z₀) * x) * mellinF z₀ x := by
    rw [mellinF, mellinF, ← exp_add]; congr 1; ring
  have hm := mellin_tilt_kernel_mono (z - z₀)
  rw [he]
  calc
    _ = (exp ((z - z₀) * x) - 1) / x * (w * mellinF z₀ x) := by ring
    _ ≤ _ := by
      rcases le_or_gt x r with h | h
      · exact mul_le_mul_of_nonneg_right (hm hx hr h) (mul_nonneg (hp h) (exp_pos _).le)
      · exact mul_le_mul_of_nonpos_right (hm hr hx h.le)
          (mul_nonpos_of_nonpos_of_nonneg (hn h) (exp_pos _).le)

/-- Compare every tilt with the value and first moment at `z₀`. The only information used
about the tail weight is a sign change at `r ≥ 2`. -/
theorem mellin_single_tilt_le {h A₀ A₁ B A₂ B₂ C₂ z₀ r : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1)
    (hr : 2 ≤ r) (hw : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ pieceWeight h A₀ A₁ B x)
    (hp : ∀ x ∈ Icc (1 : ℝ) r, 0 ≤ tailWeight A₂ B₂ C₂ x)
    (hn : ∀ x ∈ Icc r 6, tailWeight A₂ B₂ C₂ x ≤ 0)
    (hJ : mellinJDeriv h A₀ A₁ B A₂ B₂ C₂ z₀ ≤ 0) (z : ℝ) :
    mellinJ h A₀ A₁ B A₂ B₂ C₂ z ≤
      mellinJ h A₀ A₁ B A₂ B₂ C₂ z₀ - 1 / 2 * mellinJDeriv h A₀ A₁ B A₂ B₂ C₂ z₀ := by
  let k := (exp ((z - z₀) * r) - 1) / r
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hk : -(1 / 2) ≤ k := by
    refine le_trans (b := -(1 / r)) (neg_le_neg (by gcongr)) ?_
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by linarith [exp_pos ((z - z₀) * r)]) hr0.le
  have hc (t : ℝ) : Continuous (mellinF t) := by unfold mellinF; fun_prop
  have hu (t : ℝ) := intervalIntegrable_pieceWeight_mellinF_sub_one
    (A₀ := A₀) (A₁ := A₁) (B := B) hh hh₁ t
  have ht := continuousOn_tailWeight A₂ B₂ C₂ (b := 6) zero_lt_one
  have hi (t : ℝ) : IntervalIntegrable
      (fun x => tailWeight A₂ B₂ C₂ x * (mellinF t x / x)) volume 1 6 :=
    (ht.mul ((hc t).continuousOn.div continuousOn_id
    (fun _ hx => (zero_lt_one.trans_le hx.1).ne'))).intervalIntegrable_of_Icc (by norm_num)
  have h₁ := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one ((hu z).sub (hu z₀))
    ((intervalIntegrable_pieceWeight_mul (A₀ := A₀) (A₁ := A₁) (B := B) hh hh₁ (hc z₀)).const_mul k)
    (fun x hx => tilt_pointwise hx.1 hr0 (fun _ => hw x hx)
      (fun h => False.elim ((hx.2.trans_le (one_le_two.trans hr)).not_ge h.le)) z z₀ 1)
  have hplain : IntervalIntegrable (fun x => tailWeight A₂ B₂ C₂ x * mellinF z₀ x)
      volume 1 6 := (ht.mul (hc z₀).continuousOn).intervalIntegrable_of_Icc (by norm_num)
  have h₂ := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (1 : ℝ) ≤ 6)
    ((hi z).sub (hi z₀))
    (hplain.const_mul k)
    (fun x hx => by
      simpa only [k, sub_zero] using tilt_pointwise (zero_lt_one.trans hx.1) hr0
        (fun h => hp x ⟨hx.1.le, h⟩) (fun h => hn x ⟨h.le, hx.2.le⟩) z z₀ 0)
  rw [intervalIntegral.integral_sub (hu z) (hu z₀), intervalIntegral.integral_const_mul] at h₁
  rw [intervalIntegral.integral_sub (hi z) (hi z₀), intervalIntegral.integral_const_mul] at h₂
  have h₃ := mul_le_mul_of_nonpos_right hk hJ
  unfold mellinJDeriv at h₃
  unfold mellinJ mellinJDeriv
  linear_combination h₁ + h₂ + h₃

/-! ## A common comparison for the two clock kernels -/

private theorem mellinF_le_one_add {x z : ℝ} (hx : 0 ≤ x) (hz : z ≤ 1) :
    mellinF z x ≤ 1 + x := by
  rw [mellinF, ← le_log_iff_exp_le (by positivity)]
  refine le_trans ?_ (le_log_one_add_of_nonneg hx)
  refine le_trans (sub_le_sub (mul_le_of_le_one_left hx hz) le_rfl) ?_
  rw [le_div_iff₀ (by positivity)]
  linarith only [pow_nonneg hx 3]

private theorem unit_high_le {K Λ z c d α x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hz : 1 ≤ z) (hd : d ≤ 1 / 2) (hα : 0 ≤ α) (hk : c ≤ K)
    (hl : exp (z * x - (1 / 2 + d) * x ^ 2) ≤ Λ) (hu : Λ ≤ mellinF z x) :
    K * max (Λ - 1) 0 * x ^ (α - 1) - c * (Λ * x ^ (α - 1)) ≤
      (K - c) * ((mellinF z x - 1) / x) - c * x ^ (α - 1) := by
  have h₁ : 1 ≤ Λ := by
    refine le_trans (one_le_exp_iff.mpr (sub_nonneg.mpr ?_)) hl
    calc
      _ ≤ 1 * x ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hd]) (sq_nonneg _)
      _ ≤ z * x := mul_le_mul hz (by simpa [sq] using mul_le_of_le_one_right hx.1.le hx.2.le)
        (sq_nonneg x) (zero_le_one.trans hz)
  have he := mul_le_of_le_one_right (sub_nonneg.mpr h₁) (rpow_le_one hx.1.le hx.2.le hα)
  have hh := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (he.trans (sub_le_sub hu le_rfl)) hx.1.le) (sub_nonneg.mpr hk)
  rw [max_eq_left (sub_nonneg.mpr h₁), rpow_sub_one hx.1.ne']
  linear_combination hh

private theorem tail_high_le {x Λ z c A A' d α r : ℝ} (hx : 1 ≤ x) (hc : 0 ≤ c)
    (hA : 0 ≤ A) (hd : 0 ≤ d) (hα : 0 ≤ α) (hr : 1 ≤ r) (hrc : A ≤ c * r ^ 2)
    (hrA : A * r ^ α ≤ A') (hl : exp (z * x - (1 / 2 + d) * x ^ 2) ≤ Λ)
    (hu : Λ ≤ mellinF z x) :
    A / x ^ 2 * max (Λ - 1) 0 * x ^ (α - 1) - c * (Λ * x ^ (α - 1)) ≤
      tailWeight A' (-c) (c * d) x * (mellinF z x / x) := by
  have hx0 := zero_lt_one.trans_le hx
  have hl₀ := (exp_pos _).le.trans hl
  have hf : 0 ≤ mellinF z x := (exp_pos _).le
  have hp := one_le_rpow hx hα
  have hcoef : A / x ^ 2 ≤ A' / x ^ 2 := by
    have ha := (le_mul_of_one_le_right hA (one_le_rpow hr hα)).trans hrA
    gcongr
  have hd' : 0 ≤ c * d * x ^ 2 := by positivity
  have hf' : (1 - d * x ^ 2) * mellinF z x ≤ Λ := by
    refine le_trans ?_ hl
    rw [show z * x - (1 / 2 + d) * x ^ 2 = -(d * x ^ 2) + (z * x - x ^ 2 / 2) by ring,
      exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (-(d * x ^ 2))]) hf
  suffices hh : (A / x ^ 2 - c) * Λ * x ^ α ≤ tailWeight A' (-c) (c * d) x * mellinF z x by
    have hm : max (Λ - 1) 0 ≤ Λ := max_le (sub_le_self _ zero_le_one) hl₀
    rw [rpow_sub_one hx0.ne']
    refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ A / x ^ 2)) (by positivity)) le_rfl) ?_
    convert div_le_div_of_nonneg_right hh hx0.le using 1 <;> ring
  unfold tailWeight
  rcases le_or_gt (A / x ^ 2) c with h | h
  · have hm := mul_le_mul_of_nonpos_left hp
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hl₀)
    rw [mul_one] at hm
    refine hm.trans ?_
    have h₁ := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ A / x ^ 2)
    linear_combination h₁ + c * hf' + mellinF z x * hcoef
  · have hxr : x ≤ r := by
      by_contra! hlt
      exact h.not_ge ((div_le_iff₀ (by positivity)).mpr (hrc.trans (by gcongr)))
    have he : (A / x ^ 2 - c) * x ^ α ≤ A' / x ^ 2 + -c + c * d * x ^ 2 := by
      have ha := (mul_le_mul_of_nonneg_left (rpow_le_rpow hx0.le hxr hα) hA).trans hrA
      have hh := div_le_div_of_nonneg_right ha (sq_nonneg x)
      linear_combination hh + c * hp + hd'
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_left hu (mul_nonneg (sub_nonneg.mpr h.le)
      (rpow_nonneg hx0.le _))).trans (mul_le_mul_of_nonneg_right he hf)

private theorem mellin_split_le {U : ℝ} (hU : 6 ≤ U) {D f g : ℝ → ℝ}
    (hi : IntervalIntegrable D volume 0 U) (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 1 6)
    (hu : ∀ x ∈ Ioo (0 : ℝ) 1, D x ≤ f x) (ht : ∀ x ∈ Ioo (1 : ℝ) 6, D x ≤ g x)
    (he : ∀ x ∈ Ioo 6 U, D x ≤ 0) :
    (∫ x in (0 : ℝ)..U, D x) ≤ (∫ x in (0 : ℝ)..1, f x) + ∫ x in (1 : ℝ)..6, g x := by
  have h₁ := mem_uIcc_of_le zero_le_one (show 1 ≤ U by linarith)
  have h₆ := mem_uIcc_of_le (show (0 : ℝ) ≤ 6 by norm_num) hU
  have h01 := hi.mono_set (uIcc_subset_uIcc left_mem_uIcc h₁)
  have h16 := hi.mono_set (uIcc_subset_uIcc h₁ h₆)
  have h6U := hi.mono_set (uIcc_subset_uIcc h₆ right_mem_uIcc)
  have hlast := intervalIntegral.integral_mono_on_of_le_Ioo hU h6U intervalIntegrable_const he
  rw [intervalIntegral.integral_zero] at hlast
  rw [← intervalIntegral.integral_add_adjacent_intervals (h01.trans h16) h6U,
    ← intervalIntegral.integral_add_adjacent_intervals h01 h16]
  exact (add_le_of_nonpos_right hlast).trans (add_le_add
    (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one h01 hf hu)
    (intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) h16 hg ht))

private theorem integral_mellin_weight {α : ℝ} (hα : 0 < α) (b : ℝ) :
    (∫ x in (0 : ℝ)..1, b * x ^ (α - 1)) = b / α := by
  rw [intervalIntegral.integral_const_mul, integral_rpow (.inl (by linarith)), sub_add_cancel,
    one_rpow, zero_rpow hα.ne', sub_zero, mul_one_div]

/-- A common finite Mellin comparison. `K` is bounded by the constant-core inverse-square
kernel. Only the unit mass, the crossover radius `r` and a bound for `mellinJ` remain to
be checked numerically. The transform can be `t - 1` or `max (t - 1) 0`. -/
theorem mellin_likelihood_le {y : ℕ} (hy : 0 < y) {B T u δ d α c h A₀ A₁ A₂ r : ℝ}
    (hu : 0 ≤ u) (hT : 1 ≤ T) (hU : 6 ≤ T * u) (hδ : δ < 1) (hv : T * u / √y ≤ δ)
    (hd : δ / (3 * (1 - δ)) ≤ d) (hd₁ : d ≤ 1 / 2) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hc : 0 ≤ c) (hh : 0 < h) (hh₁ : h ≤ 1) (h₀ : c ≤ A₀ / h ^ 2) (h₁ : c ≤ A₁)
    (hr : r ∈ Icc (1 : ℝ) 6) (hrc : A₁ ≤ c * r ^ 2) (hrA : A₁ * r ^ α ≤ A₂)
    (hmid : (∫ x in (0 : ℝ)..1, pieceWeight h A₀ A₁ 0 x) + 5 * A₁ ≤ c * (1 / 2 - d) / α)
    (hJ : ∀ z : ℝ, 1 < z → mellinJ h A₀ A₁ c A₂ (-c) (c * d) z ≤ c / α)
    {K φ : ℝ → ℝ} (hK : ∀ x > 0, 0 ≤ K x ∧ K x ≤ pieceWeight h A₀ A₁ 0 x)
    (hφ : ∀ t > 0, φ t ≤ max (t - 1) 0) :
    (∫ x in (0 : ℝ)..u, K x * φ (mellinLikelihood y B x) * x ^ (α - 1)) ≤
      c * ∫ x in (0 : ℝ)..(T * u), mellinLikelihood y B x * x ^ (α - 1) := by
  let U := T * u
  let z := (B - y) / √y
  let Λ := mellinLikelihood y B
  let W := pieceWeight h A₀ A₁ 0
  let f := Set.indicator {x | x ≤ u} (fun x => K x * φ (Λ x) * x ^ (α - 1))
  let g (x : ℝ) := Λ x * x ^ (α - 1)
  have hU₀ : 0 ≤ U := by unfold U; linarith only [hU]
  have hδ₀ : 0 ≤ δ := (div_nonneg hU₀ (sqrt_nonneg _)).trans hv
  have hd₀ : 0 ≤ d := (div_nonneg hδ₀ (by have := sub_pos.mpr hδ; positivity)).trans hd
  have henv (x : ℝ) (hx : x ∈ Icc 0 U) :
      exp (z * x - (1 / 2 + d) * x ^ 2) ≤ Λ x ∧ Λ x ≤ mellinF z x :=
    mellinLikelihood_bounds hy hx.1
      ((div_le_div_of_nonneg_right hx.2 (sqrt_nonneg _)).trans hv) hδ hd
  have hpos (x : ℝ) (hx : x ∈ Icc 0 U) := (exp_pos _).trans_le (henv x hx).1
  have hgn : 0 ≤ c * ∫ x in (0 : ℝ)..U, g x := mul_nonneg hc
    (intervalIntegral.integral_nonneg hU₀ fun x hx =>
      mul_nonneg (hpos x hx).le (rpow_nonneg hx.1 _))
  rw [← intervalIntegral.integral_indicator (show u ∈ Icc 0 U from
    ⟨hu, le_mul_of_one_le_left hu hT⟩)]
  change (∫ x in (0 : ℝ)..U, f x) ≤ c * ∫ x in (0 : ℝ)..U, g x
  by_cases hi : IntervalIntegrable f volume 0 U
  swap
  · rw [intervalIntegral.integral_undef hi]; exact hgn
  have hf (x : ℝ) (hx : x ∈ Ioo 0 U) :
      f x ≤ W x * max (Λ x - 1) 0 * x ^ (α - 1) := by
    have hk := hK x hx.1
    have hp := rpow_nonneg hx.1.le (α - 1)
    unfold f
    rw [indicator]
    split
    · exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
        (hφ _ (hpos x (Ioo_subset_Icc_self hx))) hk.1).trans
        (mul_le_mul_of_nonneg_right hk.2 (le_max_right _ _))) hp
    exact mul_nonneg (mul_nonneg (hk.1.trans hk.2) (le_max_right _ _)) hp
  by_cases hz : z ≤ 0
  · refine le_trans ?_ hgn
    have hn := intervalIntegral.integral_mono_on_of_le_Ioo hU₀ hi
      (intervalIntegrable_const (c := (0 : ℝ))) fun x hx => by
        have he : Λ x ≤ 1 := (henv x (Ioo_subset_Icc_self hx)).2.trans
          (exp_le_one_iff.mpr (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg hz hx.1.le).trans
            (by positivity))))
        simpa only [max_eq_right (sub_nonpos.mpr he), mul_zero, zero_mul] using hf x hx
    rwa [intervalIntegral.integral_zero] at hn
  have hrpow : IntervalIntegrable (fun x : ℝ => x ^ (α - 1)) volume 0 U :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith only [hα])
  have hg : IntervalIntegrable g volume 0 U := hrpow.continuousOn_mul
    (by unfold Λ mellinLikelihood; fun_prop)
  let D (x : ℝ) := f x - c * g x
  have hiD : IntervalIntegrable D volume 0 U := hi.sub (hg.const_mul c)
  rw [← intervalIntegral.integral_const_mul, ← sub_nonpos, ← intervalIntegral.integral_sub hi
    (hg.const_mul c)]
  change (∫ x in (0 : ℝ)..U, D x) ≤ 0
  have hW (x : ℝ) (hx : 1 ≤ x) : W x = A₁ / x ^ 2 := by
    unfold W
    rw [pieceWeight_of_le (hh₁.trans hx), sub_zero]
  have hfar (x : ℝ) (hx : x ∈ Ioo 6 U) : D x ≤ 0 := by
    have hx₁ := (by norm_num : (1 : ℝ) < 6).trans hx.1
    have hx₀ := zero_lt_one.trans hx₁
    have hl := hpos x ⟨hx₀.le, hx.2.le⟩
    have hk : W x ≤ c := by
      rw [hW x hx₁.le, div_le_iff₀ (by positivity)]
      exact hrc.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans hr.1) (hr.2.trans hx.1.le) _) hc)
    apply sub_nonpos.mpr
    refine (hf x ⟨hx₀, hx.2⟩).trans ?_
    unfold g
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hk
      (max_le (sub_le_self _ zero_le_one) hl.le) (le_max_right _ _) hc) (rpow_nonneg hx₀.le _)
  have h01 (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : x ∈ Ioo 0 U :=
    ⟨hx.1, hx.2.trans_le (show 1 ≤ U by unfold U; linarith only [hU])⟩
  have h16 (x : ℝ) (hx : x ∈ Ioo (1 : ℝ) 6) : x ∈ Ioo 0 U :=
    ⟨zero_lt_one.trans hx.1, hx.2.trans_le hU⟩
  have hw : IntervalIntegrable (fun x : ℝ => x ^ (α - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith only [hα])
  rcases le_or_gt z 1 with hz₁ | hz₁
  · have hwi : IntervalIntegrable W volume 0 1 := by
      simpa only [mul_one] using intervalIntegrable_pieceWeight_mul (A₀ := A₀)
        (A₁ := A₁) (B := 0) hh hh₁ (continuous_const (y := (1 : ℝ)))
    have hmid' (x : ℝ) (hx : x ∈ Ioo 0 U) : f x ≤ W x * x ^ α := by
      have he := (henv x (Ioo_subset_Icc_self hx)).2.trans (mellinF_le_one_add hx.1.le hz₁)
      have hm : max (Λ x - 1) 0 ≤ x := max_le (by linarith only [he]) hx.1.le
      refine (hf x hx).trans ?_
      rw [rpow_sub_one hx.1.ne']
      have hx₀ := hx.1
      have hk := (hK x hx.1).1.trans (hK x hx.1).2
      calc
        _ ≤ W x * x * (x ^ α / x) := by gcongr
        _ = W x * x ^ α := by field_simp
    refine le_trans (mellin_split_le hU hiD (hwi.sub (hw.const_mul (c * (1 / 2 - d))))
      (intervalIntegrable_const (c := A₁)) ?_ ?_ hfar) ?_
    · intro x hx
      have hi' := h01 x hx
      have hlow : 1 / 2 - d ≤ Λ x := by
        refine le_trans (b := z * x - (1 / 2 + d) * x ^ 2 + 1) ?_
          ((add_one_le_exp _).trans (henv x (Ioo_subset_Icc_self hi')).1)
        linarith only [mul_nonneg (not_le.mp hz).le hx.1.le,
          mul_le_of_le_one_right (by positivity : 0 ≤ 1 / 2 + d)
            (pow_le_one₀ (n := 2) hx.1.le hx.2.le)]
      unfold D g
      rw [← mul_assoc c]
      exact sub_le_sub ((hmid' x hi').trans (mul_le_of_le_one_right
        ((hK x hx.1).1.trans (hK x hx.1).2) (rpow_le_one hx.1.le hx.2.le hα.le)))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow hc) (rpow_nonneg hx.1.le _))
    · intro x hx
      have hi' := h16 x hx
      refine (sub_le_self _ (mul_nonneg hc (mul_nonneg
        (hpos x (Ioo_subset_Icc_self hi')).le (rpow_nonneg hi'.1.le _)))).trans ?_
      refine (hmid' x hi').trans ?_
      rw [hW x hx.1.le, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hi'.1)]
      apply mul_le_mul_of_nonneg_left _ (hc.trans h₁)
      exact (rpow_le_rpow_of_exponent_le hx.1.le hα₁).trans
        (by rw [rpow_one, sq]; exact le_mul_of_one_le_left hi'.1.le hx.1.le)
    · rw [intervalIntegral.integral_sub hwi (hw.const_mul _), integral_mellin_weight hα,
        intervalIntegral.integral_const, smul_eq_mul]
      unfold W
      linarith only [hmid]
  · have ht := continuousOn_tailWeight A₂ (-c) (c * d) (b := 6) zero_lt_one
    have hti : IntervalIntegrable
        (fun x => tailWeight A₂ (-c) (c * d) x * (mellinF z x / x)) volume 1 6 :=
      (ht.mul (ContinuousOn.div (by unfold mellinF; fun_prop) continuousOn_id
        (fun _ hx => (zero_lt_one.trans_le hx.1).ne'))).intervalIntegrable_of_Icc (by norm_num)
    have hui := intervalIntegrable_pieceWeight_mellinF_sub_one (A₀ := A₀) (A₁ := A₁)
      (B := c) hh hh₁ z
    refine le_trans (mellin_split_le hU hiD (hui.sub (hw.const_mul c)) hti ?_ ?_ hfar) ?_
    · intro x hx
      have hi' := h01 x hx
      obtain ⟨hl, hu'⟩ := henv x (Ioo_subset_Icc_self hi')
      have hk : c ≤ W x := by
        unfold W pieceWeight
        split
        · simpa only [sub_zero] using h₀
        rw [sub_zero, le_div_iff₀ (sq_pos_of_pos hx.1)]
        exact (mul_le_of_le_one_right hc (pow_le_one₀ hx.1.le hx.2.le)).trans h₁
      have he : pieceWeight h A₀ A₁ c x = W x - c := by
        unfold W pieceWeight
        split <;> rw [sub_zero]
      rw [he]
      exact (sub_le_sub (hf x hi') le_rfl).trans
        (unit_high_le hx hz₁.le hd₁ hα.le hk hl hu')
    · intro x hx
      have hi' := h16 x hx
      have hfx := hf x hi'
      rw [hW x hx.1.le] at hfx
      obtain ⟨hl, hu'⟩ := henv x (Ioo_subset_Icc_self hi')
      exact (sub_le_sub hfx le_rfl).trans
        (tail_high_le hx.1.le hc (hc.trans h₁) hd₀ hα.le hr.1 hrc hrA hl hu')
    · rw [intervalIntegral.integral_sub hui (hw.const_mul _), integral_mellin_weight hα,
        sub_add_eq_add_sub, sub_nonpos]
      exact hJ z hz₁

end Real
