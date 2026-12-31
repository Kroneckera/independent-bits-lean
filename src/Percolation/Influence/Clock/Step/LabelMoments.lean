/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Normalization
public import Percolation.Influence.Clock.Step.TimeMoment

/-!
# Time and hazard moments of observed labels

Completion transfers tests of the tick and the accumulated hazard from the observed label
mass to the selected weight on the full word. The corrected hazard pays exactly the parent
posterior, and the mean observed age is the original mean offset plus the starred duration.
See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {L V E : Type*} [Fintype L] [DecidableEq L] [Fintype V] [Fintype E] [DecidableEq E]
  {t : Timing} {M : Model L V E} {G : Network V E} {a b : V} {nd : ClockNode M G a b}
  {U : L → Speed E} {h : Selection t M nd.state U}

/-- For an uncensored clock, every label admits an integrable delay to unit speed on
successful placements. A capped clock needs no such bound. -/
def ClockNode.IntegrableOnset (nd : ClockNode M G a b) (t : Timing) (U : L → Speed E) : Prop :=
  ∀ j, t.cut = none → ∃ R : Placement E → ℝ, Integrable R (placementLaw nd.state.rate) ∧
    ∀ᵐ p ∂placementLaw nd.state.rate, 0 ≤ R p ∧ (nd.labelTest j p.word ≠ 0 →
      ∀ᵐ r ∂t.offset, ∀ l ≥ r + R p, U j p.word l = 1)

/-- The onset condition is vacuous in a finite window. -/
theorem ClockNode.integrableOnset_of_cut (nd : ClockNode M G a b) {H : ℝ}
    (hc : t.cut = some H) : nd.IntegrableOnset t U := by
  intro _ hn
  cases hc.symm.trans hn

local notation "μ₀" => t.law nd.state.rate
local notation "ν₀" => t.base.prod (placementLaw nd.state.rate)
local notation "Obs" => observe t M nd.state U

/-- The elapsed time in the reference experiment is the duration coordinate of the tick. -/
theorem experiment_duration (t : Timing) (nd : ClockNode M G a b) (U : L → Speed E)
    (vol loss : Sample E → ℝ) (cost : Sample E → L → ℝ) :
    (experiment t M nd.state U vol loss cost).duration nd =
      ∫ x, nd.mass (observe t M nd.state U x) * x.1.2.1 ∂t.law nd.state.rate := by
  simp only [Experiment.duration, experiment, Tick.age, add_sub_cancel_left]

namespace Selection

variable (h : Selection t M nd.state U)
include h

private theorem lintegral_labelMass_mul_tick (j : L) {f : Tick → ℝ} (hf : Measurable f)
    (h₀ : ∀ᵐ y ∂t.base, 0 ≤ f y) :
    (∫⁻ x, ENNReal.ofReal (nd.labelMass (Obs x) j * f x.1) ∂μ₀) =
      ∫⁻ x, nd.selectedWeight t U j x * ENNReal.ofReal (f x.1) ∂ν₀ := by
  have hm : Measurable fun x : Sample E => f x.1 := hf.comp measurable_fst
  refine Timing.lintegral_law_of_completion h.alpha nd.rate_nonneg
    ((h.measurable_labelMass j).mul hm)
    ((h.measurable_selectedWeight nd j).mul hm.ennreal_ofReal) ?_
  filter_upwards [h.labelMass_completion j, h₀] with y he hy
  simp only [← mul_assoc (refDensity t.alpha y), ENNReal.ofReal_mul' hy,
    lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact congrArg (· * ENNReal.ofReal (f y)) he

private theorem spent_div_nonneg (j : L) (y : Tick) (p : Placement E) :
    0 ≤ spent (U j) p.word y.1 y.age / t.budget :=
  div_nonneg (integral_nonneg fun l => (h.bounds j p.word l).1) (zero_le_one.trans h.budget)

omit h in
private theorem lintegral_mul_add_const {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ≥0∞} (hf : Measurable f) {s : X → ℝ} (hs : ∀ x, 0 ≤ s x) {c : ℝ} (hc : 0 ≤ c) :
    (∫⁻ x, f x * ENNReal.ofReal (s x + c) ∂μ) =
      (∫⁻ x, f x * ENNReal.ofReal (s x) ∂μ) + (∫⁻ x, f x ∂μ) * ENNReal.ofReal c := by
  simp only [ENNReal.ofReal_add (hs _) hc, mul_add, lintegral_add_right _ (hf.mul_const _),
    lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]

private theorem lintegral_labelMass_mul_hazardCost (j : L) :
    (∫⁻ x, ENNReal.ofReal (nd.labelMass (Obs x) j * hazardCost t (U j) x.1 x.2.word) ∂μ₀) =
      ∫⁻ x, nd.selectedWeight t U j x * ENNReal.ofReal (hazardCost t (U j) x.1 x.2.word) ∂ν₀ := by
  have hm := h.measurable_hazardCost j
  refine Timing.lintegral_law_of_completion h.alpha nd.rate_nonneg
    ((h.measurable_labelMass j).mul hm)
    ((h.measurable_selectedWeight nd j).mul hm.ennreal_ofReal) ?_
  filter_upwards [h.labelMass_completion j, h.labelMass_spent_completion j] with y he hs
  have hc : 0 ≤ (if y.2.2 then (1 : ℝ) else 0) := ite_nonneg zero_le_one le_rfl
  have hn := h.spent_div_nonneg j y
  have hl : Measurable fun p : Placement E => ENNReal.ofReal (refDensity t.alpha y *
      nd.labelMass (Obs (y, p)) j) :=
    ((h.measurable_labelMass j).comp measurable_prodMk_left).const_mul _ |>.ennreal_ofReal
  have hr : Measurable fun p : Placement E => nd.selectedWeight t U j (y, p) :=
    (h.measurable_selectedWeight nd j).comp measurable_prodMk_left
  simp only [hazardCost, ← mul_assoc (refDensity t.alpha y),
    ENNReal.ofReal_mul' (add_nonneg (hn _) hc)]
  rw [lintegral_mul_add_const hl hn hc, lintegral_mul_add_const hr hn hc]
  refine congrArg₂ (· + ·) ?_ (congrArg (· * _) he)
  simp only [← mul_assoc (refDensity t.alpha y), ENNReal.ofReal_mul' (hn _), ← mul_assoc] at hs
  exact hs

end Selection

namespace Selected

private theorem integrable_and_integral_of_moment {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {v : ℝ} (hm : Measurable f) (hf : 0 ≤ᵐ[μ] f) (hv : 0 ≤ v)
    (he : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ENNReal.ofReal v) :
    Integrable f μ ∧ (∫ x, f x ∂μ) = v := by
  refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hf).mpr
    (he.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hf hm.aestronglyMeasurable, he, ENNReal.toReal_ofReal hv]

variable (sel : Selected nd h)
include sel

/-- The hazard charged to a label is integrable and has expectation equal to the posterior.
The hazard includes the unit of residual budget at a censored endpoint. -/
theorem labelMass_hazardCost_moment (j : L) :
    Integrable (fun x => nd.labelMass (Obs x) j * hazardCost t (U j) x.1 x.2.word) μ₀ ∧
      (∫ x, nd.labelMass (Obs x) j * hazardCost t (U j) x.1 x.2.word ∂μ₀) = nd.post j := by
  refine integrable_and_integral_of_moment
    ((h.measurable_labelMass j).mul (h.measurable_hazardCost j)) ?_ (nd.post_nonneg j)
    ((h.lintegral_labelMass_mul_hazardCost j).trans (sel.lintegral_selectedWeight_mul_hazardCost j))
  exact sel.admissible.mono fun x hx => mul_nonneg (hx.labelMass_nonneg j)
    (add_nonneg (h.spent_div_nonneg j x.1 x.2) (ite_nonneg zero_le_one le_rfl))

private theorem labelMass_start_moment (j : L) (hi : Integrable (fun r => r) t.offset) :
    Integrable (fun x => nd.labelMass (Obs x) j * x.1.1) μ₀ ∧
      (∫ x, nd.labelMass (Obs x) j * x.1.1 ∂μ₀) = nd.post j * ∫ r, r ∂t.offset := by
  have hb : ∀ᵐ y ∂t.base, 0 ≤ y.1 :=
    Measure.quasiMeasurePreserving_fst.ae (h.start.mono fun _ hr => hr.le)
  refine integrable_and_integral_of_moment ((h.measurable_labelMass j).mul measurable_fst.fst)
    ?_ (mul_nonneg (nd.post_nonneg j) (integral_nonneg_of_ae (h.start.mono fun _ hr => hr.le)))
    ((h.lintegral_labelMass_mul_tick j measurable_fst hb).trans
      (sel.lintegral_selectedWeight_mul_start j hi))
  filter_upwards [sel.admissible, Timing.ae_law_start h.start] with x hx hr
  exact mul_nonneg (hx.labelMass_nonneg j) hr.le

private theorem mass_start_moment (hi : Integrable (fun r => r) t.offset) :
    Integrable (fun x => nd.mass (Obs x) * x.1.1) μ₀ ∧
      (∫ x, nd.mass (Obs x) * x.1.1 ∂μ₀) = ∫ r, r ∂t.offset := by
  have hj := fun j => sel.labelMass_start_moment j hi
  simp only [ClockNode.mass_eq_sum, sum_mul]
  refine ⟨integrable_finsetSum univ fun j _ => (hj j).1, ?_⟩
  rw [integral_finsetSum univ fun j _ => (hj j).1]
  simp only [(hj _).2, ← sum_mul, nd.post_sum, one_mul]

/-- A label has finite elapsed-time moment, requiring an onset only without a cutoff. -/
theorem integrable_labelMass_mul_duration (honset : nd.IntegrableOnset t U) (j : L) :
    Integrable (fun x => nd.labelMass (Obs x) j * x.1.2.1) μ₀ := by
  have hn : ∀ᵐ y ∂t.base, 0 ≤ y.2.1 :=
    (Measure.quasiMeasurePreserving_snd.ae (ae_durationBase t.cut)).mono fun y hy =>
      (hy y.1).duration_nonneg h.cut
  have he := h.lintegral_labelMass_mul_tick j measurable_snd.fst hn
  refine ⟨((h.measurable_labelMass j).mul measurable_fst.snd.fst).aestronglyMeasurable, ?_⟩
  refine (hasFiniteIntegral_iff_ofReal ?_).mpr
    (he.trans_lt (sel.lintegral_selectedWeight_mul_duration_lt_top j (honset j)))
  filter_upwards [sel.admissible, t.ae_law nd.rate_nonneg] with x hx hy
  exact mul_nonneg (hx.labelMass_nonneg j) (hy.1.duration_nonneg h.cut)

/-- Finite elapsed-time moment under the starred observation law. -/
theorem integrable_mass_mul_duration (honset : nd.IntegrableOnset t U) :
    Integrable (fun x => nd.mass (Obs x) * x.1.2.1) μ₀ := by
  simp only [ClockNode.mass_eq_sum, sum_mul]
  exact integrable_finsetSum univ fun j _ => sel.integrable_labelMass_mul_duration honset j

variable (vol loss : Sample E → ℝ) (cost : Sample E → L → ℝ)

/-- Nonnegativity of the starred duration follows from support, without a moment assumption. -/
theorem duration_nonneg : 0 ≤ (experiment t M nd.state U vol loss cost).duration nd := by
  rw [experiment_duration]
  apply integral_nonneg_of_ae
  filter_upwards [sel.admissible, t.ae_law nd.rate_nonneg] with x hx hy
  exact mul_nonneg hx.mass_nonneg (hy.1.duration_nonneg h.cut)

/-- The starred age has a finite first moment. -/
theorem integrable_mass_mul_age (hi : Integrable (fun r => r) t.offset)
    (honset : nd.IntegrableOnset t U) :
    let P := experiment t M nd.state U vol loss cost
    Integrable (fun x => nd.mass (P.obs x) * P.age x) P.law := by
  simp only [experiment, Tick.age, mul_add]
  exact (sel.mass_start_moment hi).1.add (sel.integrable_mass_mul_duration honset)

/-- The mean offset is unchanged by selection, including with a censoring atom. -/
theorem integral_mass_mul_age (hi : Integrable (fun r => r) t.offset)
    (honset : nd.IntegrableOnset t U) :
    let P := experiment t M nd.state U vol loss cost
    (∫ x, nd.mass (P.obs x) * P.age x ∂P.law) = (∫ r, r ∂t.offset) + P.duration nd := by
  dsimp only
  rw [experiment_duration]
  simp only [experiment, Tick.age, mul_add]
  rw [integral_add (sel.mass_start_moment hi).1 (sel.integrable_mass_mul_duration honset),
    (sel.mass_start_moment hi).2]

end Selected
end Percolation.Influence.Clock
