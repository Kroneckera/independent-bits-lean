/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Reference
public import Percolation.Tools.Analysis.SurvivalHazard
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Residual time of the operational clock

At a fixed offset and on a fixed word, the endpoint has a closed tail given by the survival
function, including the atom at a finite horizon. A unit speed clock therefore gives a lower
bound on the remaining time for every bounded nonnegative increasing test. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {E : Type*} {t : Timing} {U : Speed E} {w : List (E × ℝ)} {b l : ℝ}

/-- Hypotheses on a single speed path. Only an uncensored clock needs eventual unit speed. -/
structure RegularSpeed (t : Timing) (U : Speed E) (w : List (E × ℝ)) : Prop where
  /-- The mean exponential budget is positive. -/
  budget_pos : 0 < t.budget
  /-- The path is measurable in physical age. -/
  measurable : Measurable (U w)
  /-- The clock cannot run backward. -/
  nonneg : ∀ r, 0 ≤ U w r
  /-- The clock cannot run faster than physical time. -/
  le_one : ∀ r, U w r ≤ 1
  /-- Uncensored paths exhaust every finite budget. -/
  eventually_one : t.cut = none → ∀ᶠ r in atTop, U w r = 1

/-- Law on durations and censoring flags for a given offset and word. -/
noncomputable def endpointLaw (t : Timing) (U : Speed E) (w : List (E × ℝ)) (b : ℝ) :
    Measure (ℝ × Bool) :=
  (durationBase t.cut).withDensity fun x => ENNReal.ofReal (endpointWeight t U (b, x) w)

/-- The endpoint law integrates the chosen density against the common duration measure. -/
theorem endpointLaw_apply {s : Set (ℝ × Bool)} (hs : MeasurableSet s) :
    endpointLaw t U w b s =
      ∫⁻ x in s, ENNReal.ofReal (endpointWeight t U (b, x) w) ∂durationBase t.cut :=
  withDensity_apply _ hs

/-- A proposed residual wait clipped to the available physical time, if any. -/
noncomputable def residualTime (cut : Option ℝ) (b l y : ℝ) : ℝ :=
  match cut with
  | none => y
  | some H => min y (b + H - l)

/-- An uncensored clock uses the entire wait. -/
@[simp] theorem residualTime_none (b l y : ℝ) : residualTime none b l y = y := rfl

/-- Censoring takes the minimum with the remaining time to the cutoff. -/
@[simp] theorem residualTime_some (H b l y : ℝ) :
    residualTime (some H) b l y = min y (b + H - l) := rfl

/-- Clipping a residual wait is a continuous operation. -/
@[fun_prop] theorem continuous_residualTime (cut : Option ℝ) (b l : ℝ) :
    Continuous (residualTime cut b l) := by
  cases cut with
  | none => exact continuous_id
  | some H => exact continuous_id.min continuous_const

namespace RegularSpeed

variable (h : RegularSpeed t U w)
include h

/-- Measurability of survival in the physical age. -/
theorem measurable_survival (b : ℝ) : Measurable (survival t U w b) := by
  have hset : MeasurableSet {p : ℝ × ℝ | b < p.2 ∧ p.2 < p.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  have hi := ((h.measurable.comp measurable_snd).indicator hset).stronglyMeasurable
  have hm : Measurable fun r => spent U w b r := by
    simp only [spent, ← integral_indicator measurableSet_Ioo]
    exact (hi.integral_prod_right' (ν := volume)).measurable
  exact (hm.neg.div_const t.budget).exp

/-- Measurability of the duration weight on both branches of the clock. -/
theorem measurable_endpointWeight (b : ℝ) :
    Measurable fun x : ℝ × Bool => endpointWeight t U (b, x) w := by
  have ha : Measurable fun x : ℝ × Bool => b + x.1 := measurable_const.add measurable_fst
  have hs := (h.measurable_survival b).comp ha
  exact Measurable.ite (measurable_snd (measurableSet_singleton true)) hs
    (((h.measurable.comp ha).mul hs).div_const t.budget)

/-- The weight is nonnegative also off the support of the reference law. -/
theorem endpointWeight_nonneg (x : Tick) : 0 ≤ endpointWeight t U x w := by
  unfold endpointWeight
  split
  · exact (exp_pos _).le
  · exact div_nonneg (mul_nonneg (h.nonneg _) (exp_pos _).le) h.budget_pos.le

/-- Integration against the endpoint law as a real weighted integral. -/
theorem integral_endpointLaw (b : ℝ) (g : ℝ × Bool → ℝ) :
    (∫ x, g x ∂endpointLaw t U w b) =
      ∫ x, endpointWeight t U (b, x) w * g x ∂durationBase t.cut := by
  rw [endpointLaw, integral_withDensity_eq_integral_toReal_smul
    (h.measurable_endpointWeight b).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.endpointWeight_nonneg _), smul_eq_mul]

private theorem integral_density (b : ℝ) :
    IntegrableOn (fun r => U w r * survival t U w b r / t.budget) (Ioi b) :=
  (integrableOn_and_integral_Ioi_surv_le_one h.budget_pos h.measurable h.nonneg h.le_one).1

private theorem lintegral_duration {s : Set ℝ} (hs : MeasurableSet s) (hb : s ⊆ Ioi b) :
    (∫⁻ v in (fun v => b + v) ⁻¹' s, ENNReal.ofReal (endpointWeight t U (b, v, false) w)) =
      ENNReal.ofReal (∫ r in s, U w r * survival t U w b r / t.budget) := by
  have hm := (h.measurable.mul (h.measurable_survival b)).div_const t.budget
  rw [ofReal_integral_eq_lintegral_ofReal ((h.integral_density b).mono_set hb)
    (ae_of_all _ fun r => div_nonneg (mul_nonneg (h.nonneg r) (exp_pos _).le) h.budget_pos.le)]
  exact ((measurePreserving_add_left volume b).restrict_preimage hs).lintegral_comp
    hm.ennreal_ofReal

private theorem lintegral_prefix_add_survival (hbl : b ≤ l) :
    (∫⁻ v in Ioo 0 (l - b), ENNReal.ofReal (endpointWeight t U (b, v, false) w)) +
      ENNReal.ofReal (survival t U w b l) = 1 := by
  have he := h.lintegral_duration (b := b) (s := Ioo b l) measurableSet_Ioo Ioo_subset_Ioi_self
  rw [preimage_const_add_Ioo, sub_self] at he
  have hnorm := integral_surv_density_add_atom_meas hbl h.budget_pos h.measurable h.nonneg h.le_one
  dsimp only at hnorm
  have hs (r : ℝ) (hr : b ≤ r) : survival t U w b r =
      exp (-(∫ u in b..r, U w u) / t.budget) := by
    rw [survival, spent, intervalIntegral.integral_of_le hr, integral_Ioc_eq_integral_Ioo]
  have hcongr : (∫ r in Ioo b l, U w r * survival t U w b r / t.budget) =
      ∫ r in b..l, U w r * exp (-(∫ u in b..r, U w u) / t.budget) / t.budget := by
    rw [intervalIntegral.integral_of_le hbl, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun r hr => by rw [hs r hr.1.le]
  have hd : 0 ≤ ∫ r in Ioo b l, U w r * survival t U w b r / t.budget :=
    integral_nonneg fun r => div_nonneg (mul_nonneg (h.nonneg r) (exp_pos _).le) h.budget_pos.le
  have hw : 0 ≤ survival t U w b l := (exp_pos _).le
  rw [he, ← ENNReal.ofReal_add hd hw, hcongr, hs l hbl, hnorm, ENNReal.ofReal_one]

/-- The endpoint density, including its terminal atom if present, has total mass one. -/
theorem isProbabilityMeasure_endpointLaw (b : ℝ) (hcut : ∀ H, t.cut = some H → 0 ≤ H) :
    IsProbabilityMeasure (endpointLaw t U w b) := by
  have hm := (h.measurable_endpointWeight b).ennreal_ofReal
  have hi : Measurable fun v : ℝ => (v, false) := measurable_id.prodMk measurable_const
  constructor
  rw [endpointLaw_apply MeasurableSet.univ, Measure.restrict_univ]
  cases hc : t.cut with
  | some H =>
    rw [durationBase, lintegral_add_measure, lintegral_map hm hi, lintegral_dirac,
      endpointWeight_true]
    simpa only [add_sub_cancel_left] using h.lintegral_prefix_add_survival
      (le_add_of_nonneg_right (a := b) (hcut H hc))
  | none =>
    obtain ⟨R, hR⟩ := eventually_atTop.mp (h.eventually_one hc)
    have hn := (integral_Ioi_surv_identities h.budget_pos (le_max_left b R) h.measurable
      h.nonneg h.le_one (fun r hr => hR r ((le_max_right b R).trans hr))).1
    have he := h.lintegral_duration (b := b) (s := Ioi b) measurableSet_Ioi Subset.rfl
    rw [preimage_const_add_Ioi, sub_self] at he
    rw [durationBase, lintegral_map hm hi, he]
    exact (congrArg ENNReal.ofReal hn).trans ENNReal.ofReal_one

/-- Closed tail of the endpoint. At the censoring boundary this is exactly the atom. -/
theorem endpointLaw_tail (hbl : b ≤ l) (hcut : ∀ H, t.cut = some H → l ≤ b + H) :
    endpointLaw t U w b {x | l ≤ b + x.1} = ENNReal.ofReal (survival t U w b l) := by
  have hp := h.isProbabilityMeasure_endpointLaw b fun H hc =>
    (sub_nonneg.mpr hbl).trans (sub_le_iff_le_add'.mpr (hcut H hc))
  let s := {x : ℝ × Bool | b + x.1 < l}
  have hs : MeasurableSet s :=
    measurableSet_lt (measurable_const.add measurable_fst) measurable_const
  have he : endpointLaw t U w b s + ENNReal.ofReal (survival t U w b l) = 1 := by
    have hi : Measurable fun v : ℝ => (v, false) := measurable_id.prodMk measurable_const
    have hm := (h.measurable_endpointWeight b).ennreal_ofReal
    have hpre : (fun v : ℝ => (v, false)) ⁻¹' s = Iio (l - b) := by
      ext v
      exact (lt_sub_iff_add_lt'.symm : b + v < l ↔ _)
    rw [endpointLaw_apply hs]
    cases hc : t.cut with
    | none =>
      rw [durationBase, setLIntegral_map hs hm hi, hpre,
        Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
      exact h.lintegral_prefix_add_survival hbl
    | some H =>
      have hz : (Measure.dirac (H, true)).restrict s = 0 := by
        rw [Measure.restrict_eq_zero, Measure.dirac_apply, indicator_of_notMem]
        exact not_lt.mpr (hcut H hc)
      rw [durationBase, Measure.restrict_add, hz, add_zero, setLIntegral_map hs hm hi, hpre,
        Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioo,
        min_eq_left (sub_le_iff_le_add'.mpr (hcut H hc))]
      exact h.lintegral_prefix_add_survival hbl
  have hc : {x : ℝ × Bool | l ≤ b + x.1} = sᶜ := by ext; simp [s]
  rw [hc, ← ENNReal.add_right_inj (measure_ne_top (endpointLaw t U w b) s),
    measure_add_measure_compl hs, measure_univ, he]

/-- The physical clock loses at most the exponential tail for the same elapsed time. -/
theorem survival_mul_exp_le (hbl : b ≤ l) {r y : ℝ} (hlr : l ≤ r) (hy : r - l ≤ y) :
    survival t U w b l * exp (-(1 / t.budget * y)) ≤ survival t U w b r := by
  have hi (a c : ℝ) : IntervalIntegrable (U w) volume a c :=
    IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ)))
      h.measurable.aestronglyMeasurable (ae_of_all _ fun x => by
        dsimp only; rw [Real.norm_of_nonneg (h.nonneg x)]; exact h.le_one x)
  have ha := intervalIntegral.integral_add_adjacent_intervals (hi b l) (hi l r)
  rw [intervalIntegral.integral_of_le hbl, intervalIntegral.integral_of_le hlr,
    intervalIntegral.integral_of_le (hbl.trans hlr)] at ha
  simp only [integral_Ioc_eq_integral_Ioo] at ha
  have he : (∫ u in Ioo l r, U w u) ≤ y := by
    refine (integral_mono_of_nonneg (ae_of_all _ h.nonneg) (integrable_const (1 : ℝ))
      (ae_of_all _ h.le_one)).trans ?_
    rwa [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hlr, mul_one]
  rw [survival, survival, spent, spent, ← ha, ← exp_add, one_div, inv_mul_eq_div,
    neg_div, ← neg_add, ← add_div, neg_div]
  exact exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
    (add_le_add_right he _) h.budget_pos.le))

end RegularSpeed

/-- An exponential wait is positive almost surely. -/
theorem ae_expMeasure_pos {v : ℝ} (hv : 0 < v) : ∀ᵐ y ∂expMeasure v, 0 < y := by
  have hp := isProbabilityMeasure_expMeasure hv
  change Ioi (0 : ℝ) ∈ ae (expMeasure v)
  rw [mem_ae_iff_prob_eq_one measurableSet_Ioi, expMeasure_Ioi_eq hv le_rfl, mul_zero,
    neg_zero, exp_zero, ENNReal.ofReal_one]

/-- Exponential waiting time of mean `a` in density form. -/
theorem integral_expMeasure_budget {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ) :
    (∫ y, g y ∂expMeasure (1 / a)) = ∫ y in Ioi 0, 1 / a * exp (-y / a) * g y := by
  have hv := one_div_pos.mpr ha
  have hm : Measurable (exponentialPDF (1 / a)) :=
    (measurable_exponentialPDFReal _).ennreal_ofReal
  have hs : ∀ᵐ y ∂expMeasure (1 / a), y ∈ Ioi (0 : ℝ) := ae_expMeasure_pos hv
  rw [← Measure.restrict_eq_self_of_ae_mem hs,
    show expMeasure (1 / a) = volume.withDensity (exponentialPDF (1 / a)) from rfl,
    restrict_withDensity measurableSet_Ioi, integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  rw [smul_eq_mul, exponentialPDF_of_nonneg hy.le,
    ENNReal.toReal_ofReal (mul_nonneg hv.le (exp_pos _).le), one_div,
    inv_mul_eq_div a y, neg_div]

/-- Bound a superlevel probability by testing its positive times. The infimum need not
belong to the set: it suffices that the comparison tail is continuous there. -/
private theorem expMeasure_le_of_tail {v c : ℝ} (hv : 0 < v) (hc : 0 ≤ c)
    {s : Set ℝ} {K : ℝ≥0∞} (hs : ∀ y > 0, y ∈ s → ENNReal.ofReal (c * exp (-(v * y))) ≤ K) :
    ENNReal.ofReal c * expMeasure v s ≤ K := by
  let T := Ioi (0 : ℝ) ∩ s
  have hsub : expMeasure v s ≤ expMeasure v T := by
    apply measure_mono_ae
    filter_upwards [ae_expMeasure_pos hv] with y hy hs'
    exact ⟨hy, hs'⟩
  rcases T.eq_empty_or_nonempty with ht | ht
  · rw [ht, measure_empty] at hsub
    rw [nonpos_iff_eq_zero.mp hsub, mul_zero]
    exact bot_le
  have hb : 0 ∈ lowerBounds T := fun y hy => hy.1.le
  have hcl : IsClosed {y | ENNReal.ofReal (c * exp (-(v * y))) ≤ K} :=
    isClosed_le (ENNReal.continuous_ofReal.comp (show Continuous
      (fun y => c * exp (-(v * y))) by fun_prop)) continuous_const
  have hK := closure_minimal (s := T) (fun y hy => hs y hy.1 hy.2) hcl
    (csInf_mem_closure ht ⟨0, hb⟩)
  have hnull : NullSingletonClass (expMeasure v) := by
    change NullSingletonClass (volume.withDensity (exponentialPDF v))
    infer_instance
  have hle : expMeasure v s ≤ expMeasure v (Ici (sInf T)) :=
    hsub.trans (measure_mono fun _ hy => csInf_le ⟨0, hb⟩ hy)
  refine (mul_le_mul_right hle _).trans ?_
  rw [← measure_congr Ioi_ae_eq_Ici, expMeasure_Ioi_eq hv (le_csInf ht hb),
    ← ENNReal.ofReal_mul hc]
  exact hK

namespace RegularSpeed

variable (h : RegularSpeed t U w)
include h

private theorem superlevel_le (hbl : b ≤ l) (hcut : ∀ H, t.cut = some H → l ≤ b + H)
    {f : ℝ → ℝ} (hf : Monotone f) (z : ℝ) :
    ENNReal.ofReal (survival t U w b l) *
      expMeasure (1 / t.budget) {y | z ≤ f (residualTime t.cut b l y)} ≤
      endpointLaw t U w b {x | z ≤ if l ≤ b + x.1 then f (b + x.1 - l) else 0} := by
  apply expMeasure_le_of_tail (one_div_pos.mpr h.budget_pos) (exp_pos _).le
  intro y hy hz
  let d := residualTime t.cut b l y
  have hd : 0 ≤ d ∧ d ≤ y ∧ ∀ H, t.cut = some H → l + d ≤ b + H := by
    unfold d
    cases hc : t.cut with
    | none => exact ⟨hy.le, le_rfl, fun H hH => by cases hH⟩
    | some H =>
      rw [residualTime_some]
      refine ⟨le_min hy.le (sub_nonneg.mpr (hcut H hc)), min_le_left _ _, ?_⟩
      rintro _ hH
      cases hH
      exact le_sub_iff_add_le'.mp (min_le_right _ _)
  have hl := le_add_of_nonneg_right (a := l) hd.1
  refine (ENNReal.ofReal_le_ofReal (h.survival_mul_exp_le hbl hl (by
    rw [add_sub_cancel_left]; exact hd.2.1))).trans ?_
  rw [← h.endpointLaw_tail (hbl.trans hl) hd.2.2]
  apply measure_mono
  intro x hx
  change l + d ≤ b + x.1 at hx
  simp only [mem_ofPred_eq, ite_eq_left (hl.trans hx)]
  exact le_trans hz (hf (le_sub_iff_add_le'.mpr hx))

/-- On surviving to `l`, every nonnegative increasing test of the remaining time dominates
its value at a fresh exponential wait clipped to the same deadline. -/
theorem lintegral_residualTime_le (hbl : b ≤ l) (hcut : ∀ H, t.cut = some H → l ≤ b + H)
    {f : ℝ → ℝ} (hf : Monotone f) (hf₀ : ∀ y, 0 ≤ f y) :
    ENNReal.ofReal (survival t U w b l) *
      (∫⁻ y, ENNReal.ofReal (f (residualTime t.cut b l y)) ∂expMeasure (1 / t.budget)) ≤
      ∫⁻ x, ENNReal.ofReal (if l ≤ b + x.1 then f (b + x.1 - l) else 0) ∂endpointLaw t U w b := by
  have hm := hf.measurable.comp (continuous_residualTime t.cut b l).measurable
  have hg : Measurable fun x : ℝ × Bool => if l ≤ b + x.1 then f (b + x.1 - l) else 0 :=
    Measurable.ite (measurableSet_le measurable_const (measurable_const.add measurable_fst))
      (hf.measurable.comp ((measurable_const.add measurable_fst).sub_const l)) measurable_const
  rw [lintegral_eq_lintegral_meas_le _ (ae_of_all _ fun _ => hf₀ _) hm.aemeasurable,
    lintegral_eq_lintegral_meas_le _ (ae_of_all _ fun x => ite_nonneg (hf₀ _) le_rfl)
      hg.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono (h.superlevel_le hbl hcut hf)

/-- Real integral form of the residual comparison for a bounded increasing test, using
only the common duration measure and the selected density on the right. -/
theorem integral_residualTime_le (hbl : b ≤ l) (hcut : ∀ H, t.cut = some H → l ≤ b + H)
    {f : ℝ → ℝ} (hf : Monotone f) (hf₀ : ∀ y, 0 ≤ f y) {M : ℝ} (hM : ∀ y, f y ≤ M) :
    survival t U w b l *
      (∫ y in Ioi 0, 1 / t.budget * exp (-y / t.budget) * f (residualTime t.cut b l y)) ≤
      ∫ x, endpointWeight t U (b, x) w *
        (if l ≤ b + x.1 then f (b + x.1 - l) else 0) ∂durationBase t.cut := by
  have hp := h.isProbabilityMeasure_endpointLaw b fun H hc =>
    (sub_nonneg.mpr hbl).trans (sub_le_iff_le_add'.mpr (hcut H hc))
  have hv := isProbabilityMeasure_expMeasure (one_div_pos.mpr h.budget_pos)
  let g := fun x : ℝ × Bool => if l ≤ b + x.1 then f (b + x.1 - l) else 0
  have hg₀ (x) : 0 ≤ g x := ite_nonneg (hf₀ _) le_rfl
  have hg : Measurable g := Measurable.ite
    (measurableSet_le measurable_const (measurable_const.add measurable_fst))
    (hf.measurable.comp ((measurable_const.add measurable_fst).sub_const l)) measurable_const
  have hgi : Integrable g (endpointLaw t U w b) := by
    refine (integrable_const M).mono' hg.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hg₀ x)]
    unfold g
    split
    · exact hM _
    · exact (hf₀ 0).trans (hM 0)
  have hfi : Integrable (fun y => f (residualTime t.cut b l y)) (expMeasure (1 / t.budget)) := by
    refine (integrable_const M).mono'
      (hf.measurable.comp (continuous_residualTime _ _ _).measurable).aestronglyMeasurable ?_
    exact ae_of_all _ fun y => by rw [Real.norm_of_nonneg (hf₀ _)]; exact hM _
  have he := h.lintegral_residualTime_le hbl hcut hf hf₀
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun _ => hf₀ _),
    ← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg₀),
    ← ENNReal.ofReal_mul (show 0 ≤ survival t U w b l from (exp_pos _).le),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg hg₀),
    integral_expMeasure_budget h.budget_pos, h.integral_endpointLaw] at he
  exact he

end RegularSpeed

end Percolation.Influence.Clock
