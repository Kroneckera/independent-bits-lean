/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.ArmEstimate

/-!
# A weighted binary tail estimate for an exterior test

The test density is at most one. The tail estimate applies also to the zero density.
See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Exponentiating the indicator of a subgaussian tail costs at most two. -/
private theorem tail_exp_le_two {S : Set X} (hS : MeasurableSet S) {a : ℝ} (ha : 0 ≤ a)
    (hp : μ.real S ≤ Real.exp (-a)) :
    Integrable (fun x => Real.exp (S.indicator (fun _ => a) x)) μ ∧
    (∫ x, Real.exp (S.indicator (fun _ => a) x) ∂μ) ≤ 2 := by
  have hEq : (fun x => Real.exp (S.indicator (fun _ => a) x)) =
      fun x => 1 + S.indicator (fun _ => Real.exp a - 1) x := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  have hint : Integrable (fun x => Real.exp (S.indicator (fun _ => a) x)) μ := by
    rw [hEq]; exact (integrable_const 1).add ((integrable_const _).indicator hS)
  refine ⟨hint, ?_⟩
  rw [hEq, integral_add (integrable_const 1) ((integrable_const _).indicator hS),
    integral_const, probReal_univ, one_smul, integral_indicator hS, setIntegral_const,
    smul_eq_mul]
  have h1 : 0 ≤ Real.exp a - 1 := by linarith [Real.one_le_exp ha]
  have h2 : Real.exp a - 1 ≤ Real.exp a := by linarith
  have h3 : μ.real S * (Real.exp a - 1) ≤ Real.exp (-a) * Real.exp a :=
    calc μ.real S * (Real.exp a - 1) ≤ Real.exp (-a) * (Real.exp a - 1) :=
          mul_le_mul_of_nonneg_right hp h1
      _ ≤ Real.exp (-a) * Real.exp a := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
  linarith

/-- The density test has entropy at most its negative log probability. -/
private theorem tail_entropy_le {g : X → ℝ} (hm : Measurable g)
    (hb : ∀ᵐ x ∂μ, g x ∈ Set.Icc (0 : ℝ) 1) {p : ℝ} (hp : 0 < p) (hg : ∫ x, g x ∂μ = p) :
    Integrable (fun x => g x / p * Real.log (g x / p)) μ ∧
      (∫ x, g x / p * Real.log (g x / p) ∂μ) ≤ -Real.log p := by
  have hD : ∀ᵐ x ∂μ, g x / p ∈ Set.Icc (0 : ℝ) (1 / p) := by
    filter_upwards [hb] with x hx
    exact ⟨div_nonneg hx.1 hp.le, div_le_div_of_nonneg_right hx.2 hp.le⟩
  have hint : Integrable (fun x => g x / p * Real.log (g x / p)) μ := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1 / p)).exists_bound_of_continuousOn
      Real.continuous_mul_log.continuousOn
    refine Integrable.of_bound
      (Real.continuous_mul_log.measurable.comp (hm.div_const p)).aestronglyMeasurable C ?_
    filter_upwards [hD] with x hx
    exact hC _ hx
  refine ⟨hint, ?_⟩
  have hpt : ∀ᵐ x ∂μ, g x / p * Real.log (g x / p) ≤ g x / p * (-Real.log p) := by
    filter_upwards [hb] with x hx
    rcases hx.1.eq_or_lt with h0 | h0
    · simp [← h0]
    · have hpos : 0 < g x / p := div_pos h0 hp
      have hle : g x / p ≤ p⁻¹ := by
        rw [← one_div]; exact div_le_div_of_nonneg_right hx.2 hp.le
      have hlog : Real.log (g x / p) ≤ -Real.log p := by
        rw [← Real.log_inv]; exact Real.log_le_log hpos hle
      exact mul_le_mul_of_nonneg_left hlog hpos.le
  have hgint : Integrable g μ := Integrable.of_mem_Icc 0 1 hm.aemeasurable hb
  have hR : Integrable (fun x => g x / p * (-Real.log p)) μ :=
    (hgint.div_const p).mul_const (-Real.log p)
  have hval : ∫ x, g x / p * (-Real.log p) ∂μ = -Real.log p := by
    rw [integral_mul_const, integral_div, hg, div_self hp.ne', one_mul]
  exact (integral_mono_ae hint hR hpt).trans_eq hval

/-- Binary entropy controls the overlap with a rare event, even when the test vanishes. -/
theorem integral_indicator_mul_le_log {g : X → ℝ} (hm : Measurable g)
    (hb : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) {p : ℝ} (hg : ∫ x, g x ∂μ = p)
    {S : Set X} (hS : MeasurableSet S) {R : ℝ} (hR : 0 < R)
    (hp : μ.real S ≤ Real.exp (-(R ^ 2 / 2))) :
    (∫ x in S, g x ∂μ) ≤ 2 * p * (-Real.log p + Real.log 2) / R ^ 2 := by
  have hg0 : 0 ≤ g := fun x => (hb x).1
  have hgint : Integrable g μ := Integrable.of_mem_Icc 0 1 hm.aemeasurable (ae_of_all _ hb)
  have hp0 : 0 ≤ p := hg ▸ integral_nonneg hg0
  rcases hp0.eq_or_lt with h0 | hpos
  · have hae : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hg0 hgint).1 (hg.trans h0.symm)
    have hS0 : ∫ x in S, g x ∂μ = 0 := integral_eq_zero_of_ae (ae_restrict_of_ae hae)
    rw [hS0, ← h0]
    simp
  · have ha : 0 ≤ R ^ 2 / 2 := by positivity
    obtain ⟨hExpI, hExpB⟩ := tail_exp_le_two μ hS ha hp
    have hDlogI := (tail_entropy_le μ hm (ae_of_all _ hb) hpos hg).1
    have hDlogB := (tail_entropy_le μ hm (ae_of_all _ hb) hpos hg).2
    have hDint : Integrable (fun x => g x / p) μ := hgint.div_const p
    have hD1 : ∫ x, g x / p ∂μ = 1 := by
      rw [integral_div, hg, div_self hpos.ne']
    have hDX_eq : (fun x => g x / p * S.indicator (fun _ => R ^ 2 / 2) x) =
        S.indicator (fun x => R ^ 2 / 2 * (g x / p)) := by
      funext x
      by_cases hx : x ∈ S <;> simp [hx, mul_comm]
    have hDX : Integrable (fun x => g x / p * S.indicator (fun _ => R ^ 2 / 2) x) μ := by
      rw [hDX_eq]; exact (hDint.const_mul _).indicator hS
    have hdv := donsker_varadhan_integral μ (D := fun x => g x / p)
      (X := S.indicator (fun _ => R ^ 2 / 2)) (fun x => div_nonneg (hg0 x) hpos.le)
      hDint hD1 hDX hDlogI hExpI
    have hL : ∫ x, g x / p * S.indicator (fun _ => R ^ 2 / 2) x ∂μ =
        R ^ 2 / 2 * ((∫ x in S, g x ∂μ) / p) := by
      rw [hDX_eq, integral_indicator hS, integral_const_mul, integral_div]
    have hlogB : Real.log (∫ x, Real.exp (S.indicator (fun _ => R ^ 2 / 2) x) ∂μ) ≤
        Real.log 2 := Real.log_le_log (integral_exp_pos hExpI) hExpB
    have key : R ^ 2 / 2 * ((∫ x in S, g x ∂μ) / p) ≤ -Real.log p + Real.log 2 := by
      rw [hL] at hdv
      linarith
    have h2 : R ^ 2 / 2 * ((∫ x in S, g x ∂μ) / p) * p = R ^ 2 / 2 * (∫ x in S, g x ∂μ) := by
      field_simp
    have h3 := mul_le_mul_of_nonneg_right key hpos.le
    rw [h2] at h3
    rw [le_div_iff₀ (by positivity)]
    nlinarith [h3]

end Percolation.Influence.Clock
