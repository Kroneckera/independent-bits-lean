/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Real.Sqrt

/-!
# The entropy variational inequality and conditional bounds

Integration of the entropy conjugate inequality controls a tilted mean by relative
entropy and an exponential moment. We derive conditional mean and tail estimates.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- Young's inequality for the entropy conjugate: for `a ≥ 0` and any `b : ℝ`,
`a * b ≤ a * Real.log a - a + Real.exp b`. -/
theorem mul_le_mul_log_sub_add_exp {a b : ℝ} (ha : 0 ≤ a) :
    a * b ≤ a * Real.log a - a + Real.exp b := by
  have he := Real.exp_pos b
  have hk := InformationTheory.klFun_nonneg (div_nonneg ha he.le)
  rw [InformationTheory.klFun_apply] at hk
  rcases ha.eq_or_lt with rfl | ha
  · simpa using he.le
  rw [Real.log_div ha.ne' he.ne', Real.log_exp] at hk
  field_simp at hk
  linarith only [hk]

/-- **Donsker–Varadhan variational inequality**: for a probability measure `μ`, a nonnegative
density `D` with `∫ D ∂μ = 1`, and `X : α → ℝ` with finite exponential moment,
`∫ D * X ∂μ ≤ ∫ D * log D ∂μ + log (∫ exp X ∂μ)`. -/
theorem donsker_varadhan_integral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {D X : α → ℝ}
    (hD0 : ∀ x, 0 ≤ D x) (hDint : Integrable D μ) (hD1 : ∫ x, D x ∂μ = 1)
    (hDX : Integrable (fun x => D x * X x) μ)
    (hDlog : Integrable (fun x => D x * Real.log (D x)) μ)
    (hExp : Integrable (fun x => Real.exp (X x)) μ) :
    ∫ x, D x * X x ∂μ ≤
      (∫ x, D x * Real.log (D x) ∂μ) + Real.log (∫ x, Real.exp (X x) ∂μ) := by
  set Z := ∫ x, Real.exp (X x) ∂μ
  have hZpos : 0 < Z := integral_exp_pos hExp
  have hpt : ∀ x, D x * (X x - Real.log Z) ≤
      D x * Real.log (D x) - D x + Real.exp (X x) / Z := fun x => by
    have h := mul_le_mul_log_sub_add_exp (hD0 x) (b := X x - Real.log Z)
    rw [Real.exp_sub, Real.exp_log hZpos] at h
    exact h
  have hL : Integrable (fun x => D x * (X x - Real.log Z)) μ := by
    have heq : (fun x => D x * (X x - Real.log Z)) =
        fun x => D x * X x - Real.log Z * D x := by funext x; ring
    rw [heq]; exact hDX.sub (hDint.const_mul _)
  have hR : Integrable (fun x => D x * Real.log (D x) - D x + Real.exp (X x) / Z) μ :=
    (hDlog.sub hDint).add (hExp.div_const Z)
  have hint := integral_mono hL hR hpt
  have hLeq : ∫ x, D x * (X x - Real.log Z) ∂μ = (∫ x, D x * X x ∂μ) - Real.log Z := by
    have heq : (fun x => D x * (X x - Real.log Z)) =
        fun x => D x * X x - Real.log Z * D x := by funext x; ring
    rw [heq, integral_sub hDX (hDint.const_mul _), integral_const_mul, hD1, mul_one]
  have hReq : ∫ x, (D x * Real.log (D x) - D x + Real.exp (X x) / Z) ∂μ =
      ∫ x, D x * Real.log (D x) ∂μ := by
    have h1 : Integrable (fun x => D x * Real.log (D x) - D x) μ := hDlog.sub hDint
    have h2 : Integrable (fun x => Real.exp (X x) / Z) μ := hExp.div_const Z
    rw [integral_add h1 h2, integral_sub hDlog hDint,
      integral_div, hD1, div_self hZpos.ne']
    ring
  rw [hLeq, hReq] at hint
  linarith

/-- **Conditional mean bound under subgaussian MGF**: if `μ` is a probability measure, `S` is a
measurable event with probability `p = μ.real S > 0` (surprise `h = -Real.log p`), and
`∫ exp (z * X) ∂μ ≤ exp (z² / 2)` for all `z ≥ 0`, then `(1 / p) ∫_S X ∂μ ≤ √(2 h)`. -/
theorem subgaussian_cond_mean_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {S : Set α} (hSm : MeasurableSet S) (hp : 0 < μ.real S)
    {X : α → ℝ} (hXint : Integrable X μ)
    (hmgf : ∀ z : ℝ, 0 ≤ z → Integrable (fun x => Real.exp (z * X x)) μ ∧
      ∫ x, Real.exp (z * X x) ∂μ ≤ Real.exp (z ^ 2 / 2)) :
    (1 / μ.real S) * ∫ x in S, X x ∂μ ≤ Real.sqrt (2 * (-Real.log (μ.real S))) := by
  set p := μ.real S
  set h := -Real.log p
  have hp1 : p ≤ 1 := by
    have : μ S ≤ μ Set.univ := measure_mono (Set.subset_univ S)
    rw [measure_univ] at this
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  have hh0 : 0 ≤ h := by
    change 0 ≤ -Real.log p
    linarith [Real.log_nonpos hp.le hp1]
  have hDV : ∀ z : ℝ, 0 ≤ z → z * ((1 / p) * ∫ x in S, X x ∂μ) ≤ h + z ^ 2 / 2 := by
    intro z hz
    set D : α → ℝ := S.indicator (fun _ => 1 / p)
    have hD0 : ∀ x, 0 ≤ D x := fun x => by
      dsimp only [D]; by_cases hx : x ∈ S <;> simp [hx, hp.le]
    have hDint : Integrable D μ := (integrable_const (1 / p)).indicator hSm
    have hD1 : ∫ x, D x ∂μ = 1 := by
      dsimp only [D]
      rw [integral_indicator hSm, setIntegral_const, smul_eq_mul, mul_one_div, div_self hp.ne']
    have hDX_eq : (fun x => D x * (z * X x)) = S.indicator (fun x => (z / p) * X x) := by
      funext x; dsimp only [D]; by_cases hx : x ∈ S <;> simp [hx]; ring
    have hDX : Integrable (fun x => D x * (z * X x)) μ := by
      rw [hDX_eq]; exact (hXint.const_mul (z / p)).indicator hSm
    have hDlog_eq : (fun x => D x * Real.log (D x)) = S.indicator (fun _ => h / p) := by
      funext x; dsimp only [D]
      by_cases hx : x ∈ S
      · simp only [Set.indicator_of_mem hx, one_div, Real.log_inv, h]; ring
      · simp [hx]
    have hDlog : Integrable (fun x => D x * Real.log (D x)) μ := by
      rw [hDlog_eq]; exact (integrable_const (h / p)).indicator hSm
    have hdv := donsker_varadhan_integral μ hD0 hDint hD1 hDX hDlog (hmgf z hz).1
    have hLHS : ∫ x, D x * (z * X x) ∂μ = z * ((1 / p) * ∫ x in S, X x ∂μ) := by
      rw [hDX_eq, integral_indicator hSm, integral_const_mul]; ring
    have hKL : ∫ x, D x * Real.log (D x) ∂μ = h := by
      rw [hDlog_eq, integral_indicator hSm, setIntegral_const, smul_eq_mul,
        mul_div_cancel₀ _ hp.ne']
    have hZpos : 0 < ∫ x, Real.exp (z * X x) ∂μ := integral_exp_pos (hmgf z hz).1
    have hlog_le : Real.log (∫ x, Real.exp (z * X x) ∂μ) ≤ z ^ 2 / 2 := by
      rw [← Real.log_exp (z ^ 2 / 2)]
      exact Real.log_le_log hZpos (hmgf z hz).2
    rw [hLHS, hKL] at hdv
    linarith
  set M := (1 / p) * ∫ x in S, X x ∂μ
  rcases hh0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, Real.sqrt_zero]
    by_contra hgt; push Not at hgt
    have := hDV (M) hgt.le
    rw [← h0] at this; nlinarith
  · set z := Real.sqrt (2 * h)
    have hz_pos : 0 < z := Real.sqrt_pos.2 (by linarith)
    have h1 := hDV z hz_pos.le
    have hz2 : z ^ 2 = 2 * h := Real.sq_sqrt (by linarith)
    rw [hz2] at h1
    have h2 : z * M ≤ z * z := by nlinarith
    exact le_of_mul_le_mul_left h2 hz_pos

/-- **Rare tail bound under subgaussian MGF**: if `μ` is a probability measure, `S` has probability
`p = μ.real S > 0` (`h = -Real.log p`), `E` is a measurable event with `μ.real E ≤ exp (-t² / 2)`,
then the conditional probability `μ.real (S ∩ E) / p` is at most `2 * (h + Real.log 2) / t²`. -/
theorem subgaussian_cond_tail_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {S E : Set α} (hSm : MeasurableSet S) (hEm : MeasurableSet E)
    (hp : 0 < μ.real S) {t : ℝ} (ht : 0 < t)
    (hE : μ.real E ≤ Real.exp (-(t ^ 2 / 2))) :
    μ.real (S ∩ E) / μ.real S ≤ 2 * (-Real.log (μ.real S) + Real.log 2) / t ^ 2 := by
  set p := μ.real S
  set q := μ.real (S ∩ E) / p
  set h := -Real.log p
  have hSE_le : μ.real (S ∩ E) ≤ p := by
    exact ENNReal.toReal_mono (measure_ne_top μ S) (measure_mono Set.inter_subset_left)
  have hq0 : 0 ≤ q := div_nonneg ENNReal.toReal_nonneg hp.le
  have hq1 : q ≤ 1 := (div_le_one hp).2 hSE_le
  -- Apply `donsker_varadhan_integral` with `D = 1_S / p` and `X = (t² / 2) * 1_E`!
  set D : α → ℝ := S.indicator (fun _ => 1 / p)
  set X : α → ℝ := E.indicator (fun _ => t ^ 2 / 2)
  have hD0 : ∀ x, 0 ≤ D x := fun x => by
    dsimp only [D]; by_cases hx : x ∈ S <;> simp [hx, hp.le]
  have hDint : Integrable D μ := (integrable_const (1 / p)).indicator hSm
  have hD1 : ∫ x, D x ∂μ = 1 := by
    dsimp only [D]
    rw [integral_indicator hSm, setIntegral_const, smul_eq_mul, mul_one_div, div_self hp.ne']
  have hDX_eq : (fun x => D x * X x) = (S ∩ E).indicator (fun _ => (t ^ 2 / 2) / p) := by
    funext x; dsimp only [D, X]
    by_cases hxS : x ∈ S <;> by_cases hxE : x ∈ E <;> simp [hxS, hxE]; ring
  have hDX : Integrable (fun x => D x * X x) μ := by
    rw [hDX_eq]; exact (integrable_const _).indicator (hSm.inter hEm)
  have hDlog_eq : (fun x => D x * Real.log (D x)) = S.indicator (fun _ => h / p) := by
    funext x; dsimp only [D]
    by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx, one_div, Real.log_inv, h]; ring
    · simp [hx]
  have hDlog : Integrable (fun x => D x * Real.log (D x)) μ := by
    rw [hDlog_eq]; exact (integrable_const _).indicator hSm
  have hExp_eq : (fun x => Real.exp (X x)) =
      fun x => 1 + E.indicator (fun _ => Real.exp (t ^ 2 / 2) - 1) x := by
    funext x; dsimp only [X]; by_cases hx : x ∈ E <;> simp [hx]
  have hExp : Integrable (fun x => Real.exp (X x)) μ := by
    rw [hExp_eq]; exact (integrable_const 1).add ((integrable_const _).indicator hEm)
  have hdv := donsker_varadhan_integral μ hD0 hDint hD1 hDX hDlog hExp
  have hLHS : ∫ x, D x * X x ∂μ = q * (t ^ 2 / 2) := by
    rw [hDX_eq, integral_indicator (hSm.inter hEm), setIntegral_const, smul_eq_mul]
    dsimp only [q]; ring
  have hKL : ∫ x, D x * Real.log (D x) ∂μ = h := by
    rw [hDlog_eq, integral_indicator hSm, setIntegral_const, smul_eq_mul,
      mul_div_cancel₀ _ hp.ne']
  have hExp_val : ∫ x, Real.exp (X x) ∂μ ≤ 2 := by
    rw [hExp_eq, integral_add (integrable_const 1) ((integrable_const _).indicator hEm),
      integral_const, probReal_univ, one_smul, integral_indicator hEm, setIntegral_const,
      smul_eq_mul]
    have hmul : μ.real E * (Real.exp (t ^ 2 / 2) - 1) ≤
        Real.exp (-(t ^ 2 / 2)) * Real.exp (t ^ 2 / 2) := by
      have h1 : Real.exp (t ^ 2 / 2) - 1 ≤ Real.exp (t ^ 2 / 2) := by linarith
      have h2 : 0 ≤ Real.exp (t ^ 2 / 2) - 1 := by
        have : 1 ≤ Real.exp (t ^ 2 / 2) := Real.one_le_exp (by positivity)
        linarith
      exact (mul_le_mul hE h1 h2 (Real.exp_pos _).le)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  have hExp_pos : 0 < ∫ x, Real.exp (X x) ∂μ := by
    rw [hExp_eq, integral_add (integrable_const 1) ((integrable_const _).indicator hEm),
      integral_const, probReal_univ, one_smul, integral_indicator hEm, setIntegral_const,
      smul_eq_mul]
    have h1 : 0 ≤ Real.exp (t ^ 2 / 2) - 1 := by
      linarith [Real.one_le_exp (show (0 : ℝ) ≤ t ^ 2 / 2 by positivity)]
    have h2 : 0 ≤ μ.real E * (Real.exp (t ^ 2 / 2) - 1) :=
      mul_nonneg ENNReal.toReal_nonneg h1
    linarith
  have hlog2 : Real.log (∫ x, Real.exp (X x) ∂μ) ≤ Real.log 2 :=
    Real.log_le_log hExp_pos hExp_val
  rw [hLHS, hKL] at hdv
  have hbound : q * (t ^ 2 / 2) ≤ h + Real.log 2 := hdv.trans (by linarith)
  rw [le_div_iff₀ (sq_pos_of_pos ht)]
  linarith

end ProbabilityTheory
