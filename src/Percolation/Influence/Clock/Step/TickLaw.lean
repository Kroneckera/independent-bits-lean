/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Reference

/-!
# The reference law of a clock tick

An independent offset precedes an exponential duration. With a cutoff, the entire remaining
probability sits at one censored tick, even when the cutoff is zero. We normalize the law
and give the almost sure support of a tick and of a tick paired with a placement.
See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {a b α : ℝ} {ν : Measure ℝ} {cut : Option ℝ}

/-- The observation age is measurable in the tick. -/
@[fun_prop] theorem Tick.measurable_age : Measurable Tick.age :=
  measurable_fst.add measurable_snd.fst

/-- Both the exponential density and the tail weight are measurable in the tick. -/
@[fun_prop] theorem measurable_refDensity (α : ℝ) : Measurable (refDensity α) := by
  unfold refDensity
  exact (Measurable.ite (measurableSet_eq_fun measurable_snd.snd measurable_const)
    measurable_const measurable_const).mul (measurable_const.mul measurable_snd.fst).exp

/-- A positive reference rate makes both branches strictly positive at every tick. -/
theorem refDensity_pos (hα : 0 < α) (x : Tick) : 0 < refDensity α x := by
  refine mul_pos ?_ (Real.exp_pos _)
  split
  · exact one_pos
  · exact hα

/-- Durations in a window with nonnegative cutoff are nonnegative. -/
theorem InWindow.duration_nonneg {x : Tick} (hx : InWindow cut x)
    (hcut : ∀ H, cut = some H → 0 ≤ H) : 0 ≤ x.2.1 := by
  cases cut with
  | none => exact hx.1.le
  | some H =>
    rcases hx with h | h
    · exact h.1.1.le
    · exact (hcut H rfl).trans_eq h.1.symm

/-- The base for duration integration is s-finite also for an unbounded window. -/
instance instSFiniteDurationBase (cut : Option ℝ) : SFinite (durationBase cut) := by
  cases cut <;> rw [durationBase] <;> infer_instance

/-- With a cutoff the duration base has finite mass. -/
instance instIsFiniteMeasureDurationBaseSome (H : ℝ) :
    IsFiniteMeasure (durationBase (some H)) := by
  rw [durationBase]
  infer_instance

/-- The base measure only sees durations and flags in the window, at every offset. -/
theorem ae_durationBase (cut : Option ℝ) :
    ∀ᵐ d ∂durationBase cut, ∀ b : ℝ, InWindow cut (b, d) := by
  cases cut with
  | none =>
    rw [durationBase, (measurableEmbedding_prod_mk_right false).ae_map_iff]
    exact (ae_restrict_mem measurableSet_Ioi).mono fun _ hv _ => ⟨hv, rfl⟩
  | some H =>
    rw [durationBase, ae_add_measure_iff, (measurableEmbedding_prod_mk_right false).ae_map_iff,
      ae_dirac_eq, Filter.eventually_pure]
    exact ⟨(ae_restrict_mem measurableSet_Ioo).mono fun _ hv _ => .inl ⟨hv, rfl⟩,
      fun _ => .inr ⟨rfl, rfl⟩⟩

/-- An uncensored base integral runs over all strictly positive durations. -/
theorem lintegral_durationBase_none (f : ℝ × Bool → ℝ≥0∞) :
    ∫⁻ d, f d ∂durationBase none = ∫⁻ v in Ioi 0, f (v, false) := by
  rw [durationBase, (measurableEmbedding_prod_mk_right false).lintegral_map]

/-- A capped base integral includes a single atom of unit mass at the cutoff. -/
theorem lintegral_durationBase_some (H : ℝ) (f : ℝ × Bool → ℝ≥0∞) :
    ∫⁻ d, f d ∂durationBase (some H) =
      (∫⁻ v in Ioo 0 H, f (v, false)) + f (H, true) := by
  rw [durationBase, lintegral_add_measure, (measurableEmbedding_prod_mk_right false).lintegral_map,
    lintegral_dirac]

/-- At each offset the reference density, including any censoring weight, integrates to one. -/
theorem lintegral_refDensity (hα : 0 < α) (hcut : ∀ H, cut = some H → 0 ≤ H) (b : ℝ) :
    ∫⁻ d, ENNReal.ofReal (refDensity α (b, d)) ∂durationBase cut = 1 := by
  have hd (v : ℝ) (hv : 0 ≤ v) :
      ENNReal.ofReal (refDensity α (b, v, false)) = exponentialPDF α v := by
    rw [refDensity_false, exponentialPDF_of_nonneg hv, neg_mul]
  cases cut with
  | none =>
    rw [lintegral_durationBase_none, setLIntegral_congr Ioi_ae_eq_Ici,
      setLIntegral_congr_fun measurableSet_Ici (fun v hv => hd v hv)]
    have h := lintegral_add_compl (μ := volume) (exponentialPDF α)
      (measurableSet_Iio (a := (0 : ℝ)))
    rwa [compl_Iio, lintegral_exponentialPDF_of_nonpos le_rfl, zero_add,
      lintegral_exponentialPDF_eq_one hα] at h
  | some H =>
    have hH := hcut H rfl
    have h := lintegral_exponentialPDF_eq_antiDeriv hα H
    rw [lintegral_Iic_eq_lintegral_Iio_add_Icc _ hH,
      lintegral_exponentialPDF_of_nonpos le_rfl, zero_add, ite_eq_left hH] at h
    have he : Real.exp (-(α * H)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hα.le hH))
    rw [lintegral_durationBase_some, setLIntegral_congr Ioo_ae_eq_Icc,
      setLIntegral_congr_fun measurableSet_Icc (fun v hv => hd v hv.1), h, refDensity_true,
      neg_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr he) (Real.exp_pos _).le, sub_add_cancel,
      ENNReal.ofReal_one]

/-- An s-finite offset suffices to integrate ticks in either order against a placement. -/
instance instSFiniteTickLaw [SFinite ν] (α : ℝ) (cut : Option ℝ) : SFinite (tickLaw ν α cut) := by
  unfold tickLaw
  infer_instance

/-- The offset and the duration are independent. The offset argument `b` in the density is
arbitrary, since the density depends only on the duration and the flag. -/
theorem tickLaw_eq_prod (ν : Measure ℝ) (α : ℝ) (cut : Option ℝ) (b : ℝ) :
    tickLaw ν α cut = ν.prod ((durationBase cut).withDensity fun d =>
      ENNReal.ofReal (refDensity α (b, d))) := by
  have hm : Measurable fun d => ENNReal.ofReal (refDensity α (b, d)) :=
    ((measurable_refDensity α).comp measurable_prodMk_left).ennreal_ofReal
  exact (prod_withDensity_right (μ := ν) (ν := durationBase cut) hm).symm

private theorem prob_duration (hα : 0 < α) (hcut : ∀ H, cut = some H → 0 ≤ H) (b : ℝ) :
    IsProbabilityMeasure ((durationBase cut).withDensity fun d =>
      ENNReal.ofReal (refDensity α (b, d))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_refDensity hα hcut]

/-- The offset has its original distribution, also when the duration is censored. -/
theorem measurePreserving_fst_tickLaw (ν : Measure ℝ) (hα : 0 < α)
    (hcut : ∀ H, cut = some H → 0 ≤ H) : MeasurePreserving Prod.fst (tickLaw ν α cut) ν := by
  rw [tickLaw_eq_prod ν α cut 0]
  have := prob_duration hα hcut 0
  exact measurePreserving_fst

/-- Sampling an offset from a probability measure and then a duration gives a probability law. -/
theorem isProbabilityMeasure_tickLaw [IsProbabilityMeasure ν] (hα : 0 < α)
    (hcut : ∀ H, cut = some H → 0 ≤ H) : IsProbabilityMeasure (tickLaw ν α cut) := by
  rw [tickLaw_eq_prod ν α cut 0]
  have := prob_duration hα hcut 0
  infer_instance

/-- A positive reference density does not change the null sets of the base experiment. -/
theorem ae_tickLaw_iff (hα : 0 < α) {P : Tick → Prop} :
    (∀ᵐ x ∂tickLaw ν α cut, P x) ↔ ∀ᵐ x ∂ν.prod (durationBase cut), P x := by
  rw [tickLaw, ae_withDensity_iff (measurable_refDensity α).ennreal_ofReal]
  exact ⟨fun h => h.mono fun x hx => hx (ENNReal.ofReal_ne_zero_iff.mpr (refDensity_pos hα x)),
    fun h => h.mono fun _ hx _ => hx⟩

/-- Almost sure offset conditions hold also on the tick space. -/
theorem ae_tickLaw_fst {P : ℝ → Prop} (h : ∀ᵐ b ∂ν, P b) :
    ∀ᵐ x ∂tickLaw ν α cut, P x.1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (Measure.quasiMeasurePreserving_fst.ae h)

/-- A reference tick is almost surely in the prescribed window. -/
theorem ae_tickLaw (ν : Measure ℝ) (α : ℝ) (cut : Option ℝ) :
    ∀ᵐ x ∂tickLaw ν α cut, InWindow cut x := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact (Measure.quasiMeasurePreserving_snd.ae (ae_durationBase cut)).mono fun x hx => hx x.1

/-- The uniform offset law is finite even for empty intervals. -/
instance instIsFiniteMeasureOffsetLaw (a b : ℝ) : IsFiniteMeasure (offsetLaw a b) :=
  Measure.smul_finite (volume.restrict (Ioo a b)) ENNReal.ofReal_ne_top

/-- A uniform offset on a nonempty interval is a probability measure. -/
theorem isProbabilityMeasure_offsetLaw (hab : a < b) : IsProbabilityMeasure (offsetLaw a b) := by
  have h := sub_pos.mpr hab
  constructor
  rw [offsetLaw, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (one_div_pos.mpr h).le, div_mul_cancel₀ _ h.ne', ENNReal.ofReal_one]

/-- The offset law is concentrated on the open interval. -/
theorem ae_offsetLaw (a b : ℝ) : ∀ᵐ x ∂offsetLaw a b, x ∈ Ioo a b :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioo) _

namespace Timing

variable {E : Type*} [Fintype E] {r : E → ℝ} {t : Timing}

/-- The independent tick and placement give a probability law, even at zero edge rates. -/
theorem isProbabilityMeasure_law [IsProbabilityMeasure t.offset] (hα : 0 < t.alpha)
    (hcut : ∀ H, t.cut = some H → 0 ≤ H) (hr : ∀ e, 0 ≤ r e) :
    IsProbabilityMeasure (t.law r) := by
  have := isProbabilityMeasure_tickLaw (ν := t.offset) hα hcut
  have := isProbabilityMeasure_placementLaw hr
  unfold law
  infer_instance

/-- A reference sample has a valid tick, interior marks and positive rates at all its atoms. -/
theorem ae_law (t : Timing) (hr : ∀ e, 0 ≤ r e) :
    ∀ᵐ x ∂t.law r, InWindow t.cut x.1 ∧ ∀ a ∈ x.2.word, a.2 ∈ Ioo (0 : ℝ) 1 ∧ 0 < r a.1 :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_tickLaw t.offset t.alpha t.cut)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_placementLaw_word hr))

/-- Almost sure offset conditions lift to samples without any condition on the placement. -/
theorem ae_law_start {P : ℝ → Prop} (h : ∀ᵐ b ∂t.offset, P b) :
    ∀ᵐ x ∂t.law r, P x.1.1 :=
  Measure.quasiMeasurePreserving_fst.ae (ae_tickLaw_fst h)

end Timing
end Percolation.Influence.Clock
