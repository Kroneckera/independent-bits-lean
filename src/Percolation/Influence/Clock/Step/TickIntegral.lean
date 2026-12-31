/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.TickLaw

/-!
# Integration over a reference tick

We separate the starting offset and the duration in a tick integral. A finite cutoff contributes
both the open interval of ordinary durations and the remaining exponential tail at the cutoff.
Dividing by the reference density recovers integration over the base, with or without the
independent placement. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {a b α H : ℝ} {ν : Measure ℝ} {cut : Option ℝ}

/-! ## Uniform offsets -/

/-- Nonnegative integration against a uniform offset is normalized interval integration. -/
theorem lintegral_offsetLaw (a b : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x, g x ∂offsetLaw a b = ENNReal.ofReal (1 / (b - a)) * ∫⁻ x in Ioo a b, g x := by
  rw [offsetLaw, lintegral_smul_measure, smul_eq_mul]

/-- The signed integral uses the same normalization, with zero on an empty interval. -/
theorem integral_offsetLaw (a b : ℝ) (g : ℝ → ℝ) :
    ∫ x, g x ∂offsetLaw a b = 1 / (b - a) * ∫ x in Ioo a b, g x := by
  rw [offsetLaw, integral_smul_measure, smul_eq_mul]
  rcases le_total a b with h | h
  · rw [ENNReal.toReal_ofReal (one_div_nonneg.mpr (sub_nonneg.mpr h))]
  · rw [Ioo_eq_empty_of_le h, setIntegral_empty, mul_zero, mul_zero]

/-- Integrability for a uniform offset is integrability on its defining interval. -/
theorem integrable_offsetLaw_iff (hab : a < b) {g : ℝ → ℝ} :
    Integrable g (offsetLaw a b) ↔ IntegrableOn g (Ioo a b) :=
  integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (one_div_pos.mpr (sub_pos.mpr hab)))
    ENNReal.ofReal_ne_top

/-- The offset itself is integrable, including on a degenerate interval. -/
theorem integrable_id_offsetLaw (a b : ℝ) : Integrable (fun x => x) (offsetLaw a b) :=
  Integrable.of_mem_Icc a b measurable_id.aemeasurable
    ((ae_offsetLaw a b).mono fun _ hx => Ioo_subset_Icc_self hx)

/-- The mean uniform starting offset is the midpoint. -/
theorem integral_id_offsetLaw (hab : a < b) :
    ∫ x, x ∂offsetLaw a b = (a + b) / 2 := by
  rw [integral_offsetLaw, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    integral_id, sq_sub_sq, mul_comm (b + a), ← mul_div_assoc, ← mul_assoc,
    div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne'), one_mul, add_comm]

/-! ## Nonnegative tick tests -/

/-- Integrate first in the duration and then in the offset, keeping any atom in the base. -/
theorem lintegral_tickLaw {g : Tick → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂tickLaw ν α cut =
      ∫⁻ b, ∫⁻ d, ENNReal.ofReal (refDensity α (b, d)) * g (b, d) ∂durationBase cut ∂ν := by
  rw [tickLaw, lintegral_withDensity_eq_lintegral_mul _
    (measurable_refDensity α).ennreal_ofReal hg]
  exact lintegral_prod _ (((measurable_refDensity α).ennreal_ofReal.mul hg).aemeasurable)

/-- The uncensored exponential integral for a nonnegative tick test. -/
theorem lintegral_tickLaw_none {g : Tick → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂tickLaw ν α none =
      ∫⁻ b, (∫⁻ v in Ioi 0, ENNReal.ofReal (α * Real.exp (-α * v)) * g (b, v, false)) ∂ν := by
  rw [lintegral_tickLaw hg]
  simp only [lintegral_durationBase_none, refDensity_false]

/-- The capped exponential integral for a nonnegative test, including the tail atom. -/
theorem lintegral_tickLaw_some {g : Tick → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂tickLaw ν α (some H) =
      ∫⁻ b, (∫⁻ v in Ioo 0 H, ENNReal.ofReal (α * Real.exp (-α * v)) * g (b, v, false)) +
        ENNReal.ofReal (Real.exp (-α * H)) * g (b, H, true) ∂ν := by
  rw [lintegral_tickLaw hg]
  simp only [lintegral_durationBase_some, refDensity_false, refDensity_true]

/-! ## Signed tick tests -/

/-- An uncensored base integral uses Lebesgue measure on positive durations. -/
theorem integral_durationBase_none (g : ℝ × Bool → ℝ) :
    ∫ d, g d ∂durationBase none = ∫ v in Ioi 0, g (v, false) := by
  rw [durationBase, (measurableEmbedding_prod_mk_right false).integral_map]

/-- An integrable signed test on the capped base splits into the interval and the atom. -/
theorem integral_durationBase_some {g : ℝ × Bool → ℝ}
    (hg : Integrable g (durationBase (some H))) :
    ∫ d, g d ∂durationBase (some H) = (∫ v in Ioo 0 H, g (v, false)) + g (H, true) := by
  rw [durationBase, integrable_add_measure] at hg
  rw [durationBase, integral_add_measure hg.1 hg.2,
    (measurableEmbedding_prod_mk_right false).integral_map, integral_dirac]

/-- Integrability under the tick law is weighted integrability on the base. -/
theorem integrable_tickLaw_iff (hα : 0 < α) {g : Tick → ℝ} :
    Integrable g (tickLaw ν α cut) ↔
      Integrable (fun x => refDensity α x * g x) (ν.prod (durationBase cut)) := by
  rw [tickLaw, integrable_withDensity_iff_integrable_smul'
    (measurable_refDensity α).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (refDensity_pos hα _).le, smul_eq_mul]

/-- Multiplying by the reference density transfers the signed integral to the base. -/
theorem integral_tickLaw_eq_integral_mul (hα : 0 < α) (g : Tick → ℝ) :
    ∫ x, g x ∂tickLaw ν α cut = ∫ x, refDensity α x * g x ∂ν.prod (durationBase cut) := by
  rw [tickLaw, integral_withDensity_eq_integral_toReal_smul
    (measurable_refDensity α).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (refDensity_pos hα _).le, smul_eq_mul]

/-- Signed disintegration over offsets and durations for an integrable tick test. -/
theorem integral_tickLaw [SFinite ν] (hα : 0 < α) {g : Tick → ℝ}
    (hg : Integrable g (tickLaw ν α cut)) :
    ∫ x, g x ∂tickLaw ν α cut =
      ∫ b, ∫ d, refDensity α (b, d) * g (b, d) ∂durationBase cut ∂ν := by
  rw [integral_tickLaw_eq_integral_mul hα, integral_prod _ ((integrable_tickLaw_iff hα).mp hg)]

/-- Without a cutoff only the continuous exponential density occurs. -/
theorem integral_tickLaw_none [SFinite ν] (hα : 0 < α) {g : Tick → ℝ}
    (hg : Integrable g (tickLaw ν α none)) :
    ∫ x, g x ∂tickLaw ν α none =
      ∫ b, (∫ v in Ioi 0, α * Real.exp (-α * v) * g (b, v, false)) ∂ν := by
  rw [integral_tickLaw hα hg]
  simp only [integral_durationBase_none, refDensity_false]

/-- At a finite cutoff the atom contributes the test value times the exponential tail. -/
theorem integral_tickLaw_some [SFinite ν] (hα : 0 < α) {g : Tick → ℝ}
    (hg : Integrable g (tickLaw ν α (some H))) :
    ∫ x, g x ∂tickLaw ν α (some H) =
      ∫ b, (∫ v in Ioo 0 H, α * Real.exp (-α * v) * g (b, v, false)) +
        Real.exp (-α * H) * g (b, H, true) ∂ν := by
  rw [integral_tickLaw hα hg]
  apply integral_congr_ae
  filter_upwards [((integrable_tickLaw_iff hα).mp hg).prod_right_ae] with b hb
  rw [integral_durationBase_some hb]
  simp only [refDensity_false, refDensity_true]

/-! ## Cancellation of the reference weight -/

private theorem lintegral_div_density {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {d : X → ℝ} (hm : Measurable d) (hd : ∀ x, 0 < d x) (g : X → ℝ≥0∞) :
    (∫⁻ x, g x / ENNReal.ofReal (d x) ∂μ.withDensity (fun x => ENNReal.ofReal (d x))) =
      ∫⁻ x, g x ∂μ := by
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact lintegral_congr fun x => ENNReal.mul_div_cancel (ENNReal.ofReal_ne_zero_iff.mpr (hd x))
    ENNReal.ofReal_ne_top

/-- Dividing a nonnegative test by the reference density removes the tick weighting. -/
theorem lintegral_tickLaw_div_refDensity (hα : 0 < α) (g : Tick → ℝ≥0∞) :
    (∫⁻ x, g x / ENNReal.ofReal (refDensity α x) ∂tickLaw ν α cut) =
      ∫⁻ x, g x ∂ν.prod (durationBase cut) :=
  lintegral_div_density _ (measurable_refDensity α) (refDensity_pos hα) g

/-- Dividing a signed test by the reference density preserves base integrability exactly. -/
theorem integrable_tickLaw_div_refDensity_iff (hα : 0 < α) {g : Tick → ℝ} :
    Integrable (fun x => g x / refDensity α x) (tickLaw ν α cut) ↔
      Integrable g (ν.prod (durationBase cut)) := by
  rw [integrable_tickLaw_iff hα]
  simp only [mul_div_cancel₀ _ (refDensity_pos hα _).ne']

/-- The signed change of density holds even with the zero convention for divergent integrals. -/
theorem integral_tickLaw_div_refDensity (hα : 0 < α) (g : Tick → ℝ) :
    (∫ x, g x / refDensity α x ∂tickLaw ν α cut) = ∫ x, g x ∂ν.prod (durationBase cut) := by
  rw [integral_tickLaw_eq_integral_mul hα]
  exact integral_congr_ae (ae_of_all _ fun x => mul_div_cancel₀ _ (refDensity_pos hα x).ne')

namespace Timing

variable {E : Type*} [Fintype E] {r : E → ℝ} {t : Timing}

/-- Joint nonnegative integration, first over placements and then over duration and offset. -/
theorem lintegral_law (t : Timing) (hr : ∀ e, 0 ≤ r e) {g : Sample E → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x, g x ∂t.law r = ∫⁻ b, ∫⁻ d, ENNReal.ofReal (refDensity t.alpha (b, d)) *
      (∫⁻ p, g ((b, d), p) ∂placementLaw r) ∂durationBase t.cut ∂t.offset := by
  have := isProbabilityMeasure_placementLaw hr
  rw [law, lintegral_prod _ hg.aemeasurable]
  exact lintegral_tickLaw hg.lintegral_prod_right'

/-- A joint test on a tick and a word reduces to a Poisson integral at each tick. -/
theorem lintegral_law_word (t : Timing) (hr : ∀ e, 0 ≤ r e)
    {g : Tick → List (E × ℝ) → ℝ≥0∞} (hg : Measurable fun x : Sample E => g x.1 x.2.word) :
    ∫⁻ x, g x.1 x.2.word ∂t.law r =
      ∫⁻ x, poissonLIntegral r (g x) ∂tickLaw t.offset t.alpha t.cut := by
  have := isProbabilityMeasure_placementLaw hr
  rw [law, lintegral_prod _ hg.aemeasurable]
  exact lintegral_congr fun x => lintegral_placementLaw_word r (g x)

/-- On the joint space the reference density weights only the tick coordinate. -/
theorem law_eq_withDensity (t : Timing) (hr : ∀ e, 0 ≤ r e) :
    t.law r = ((t.offset.prod (durationBase t.cut)).prod (placementLaw r)).withDensity
      fun x => ENNReal.ofReal (refDensity t.alpha x.1) := by
  have := isProbabilityMeasure_placementLaw hr
  exact prod_withDensity_left (measurable_refDensity t.alpha).ennreal_ofReal

/-- A nonnegative test divided by the reference density integrates against the unweighted
product of offset, duration base and placement. No measurability of the test is needed. -/
theorem lintegral_law_div_refDensity (hα : 0 < t.alpha) (hr : ∀ e, 0 ≤ r e)
    (g : Sample E → ℝ≥0∞) :
    (∫⁻ x, g x / ENNReal.ofReal (refDensity t.alpha x.1) ∂t.law r) =
      ∫⁻ x, g x ∂(t.offset.prod (durationBase t.cut)).prod (placementLaw r) := by
  rw [law_eq_withDensity t hr]
  exact lintegral_div_density _ ((measurable_refDensity t.alpha).comp measurable_fst)
    (fun x => refDensity_pos hα x.1) g

/-- The signed change of density on samples leaves the placement law unchanged. -/
theorem integral_law_div_refDensity (hα : 0 < t.alpha) (hr : ∀ e, 0 ≤ r e)
    (g : Sample E → ℝ) :
    (∫ x, g x / refDensity t.alpha x.1 ∂t.law r) =
      ∫ x, g x ∂(t.offset.prod (durationBase t.cut)).prod (placementLaw r) := by
  have hm : Measurable fun x : Sample E => ENNReal.ofReal (refDensity t.alpha x.1) :=
    (measurable_refDensity t.alpha).ennreal_ofReal.comp measurable_fst
  rw [law_eq_withDensity t hr, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (refDensity_pos hα _).le, smul_eq_mul,
    mul_div_cancel₀ _ (refDensity_pos hα _).ne']

end Timing
end Percolation.Influence.Clock
