/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.ArmSurprise
public import Percolation.Influence.Clock.Step.ScoreTime
public import Percolation.Influence.Clock.Step.ElapsedHistory

/-!
# Weighted integral over the clock base measure

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {E : Type*} [Fintype E] {t : Timing} {r : E → ℝ}

/-- Integrating the unnormalized conditional integral restores the reference law. -/
theorem lintegral_baseCharge (hα : 0 < t.alpha) (hr : ∀ e, 0 ≤ r e)
    {f : Sample E → ℝ} (hf : Measurable f) :
    let g := fun x => ∫⁻ q, ENNReal.ofReal (refDensity t.alpha x * f (x,q)) ∂placementLaw r
    (∫⁻ x, g x ∂t.base) = ∫⁻ x, ENNReal.ofReal (f x) ∂t.law r := by
  intro g
  have := isProbabilityMeasure_placementLaw hr
  have hd : Measurable fun x : Sample E => ENNReal.ofReal (refDensity t.alpha x.1) :=
    ((measurable_refDensity t.alpha).comp measurable_fst).ennreal_ofReal
  rw [t.law_eq_withDensity hr,
    lintegral_withDensity_eq_lintegral_mul _ hd hf.ennreal_ofReal,
    lintegral_prod _ (hd.mul hf.ennreal_ofReal).aemeasurable]
  refine lintegral_congr fun x => ?_
  refine lintegral_congr fun q => ?_
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (refDensity_pos hα x).le]

/-- A tick multiplier passes through the conditional integral. -/
theorem lintegral_weighted_baseCharge (hα : 0 < t.alpha) (hr : ∀ e, 0 ≤ r e)
    {f : Sample E → ℝ} (hf : Measurable f) {g : Tick → ℝ} (hg : Measurable g)
    (hg₀ : ∀ᵐ x ∂t.base, 0 ≤ g x) :
    (∫⁻ x, ENNReal.ofReal (g x) *
      (∫⁻ q, ENNReal.ofReal (refDensity t.alpha x * f (x,q)) ∂placementLaw r) ∂t.base) =
      ∫⁻ x, ENNReal.ofReal (g x.1 * f x) ∂t.law r := by
  have := isProbabilityMeasure_placementLaw hr
  have hd : Measurable fun x : Sample E => ENNReal.ofReal (refDensity t.alpha x.1) :=
    ((measurable_refDensity t.alpha).comp measurable_fst).ennreal_ofReal
  have hgf : Measurable fun x : Sample E => ENNReal.ofReal (g x.1 * f x) :=
    ((hg.comp measurable_fst).mul hf).ennreal_ofReal
  rw [t.law_eq_withDensity hr, lintegral_withDensity_eq_lintegral_mul _ hd hgf,
    lintegral_prod _ (hd.mul hgf).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hg₀] with x hx
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun q => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_mul (refDensity_pos hα x).le]
  congr 1
  ring

/-- Conditional integration over a single independent placement is measurable. -/
theorem measurable_baseCharge (t : Timing) (hr : ∀ e, 0 ≤ r e)
    {f : Sample E → ℝ} (hf : Measurable f) :
    Measurable fun x => ∫⁻ q, ENNReal.ofReal (refDensity t.alpha x * f (x,q)) ∂placementLaw r := by
  have := isProbabilityMeasure_placementLaw hr
  refine Measurable.lintegral_prod_right' (f := fun p : Sample E =>
    ENNReal.ofReal (refDensity t.alpha p.1 * f p)) ?_
  exact (((measurable_refDensity t.alpha).comp measurable_fst).mul hf).ennreal_ofReal

end Percolation.Influence.Clock
