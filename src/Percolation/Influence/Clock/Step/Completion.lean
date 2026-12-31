/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Selection

/-!
# Completion of observed clock masses

At a fixed tick, integrate out the placement after multiplying the observed mass by the
reference density. Freshness recovers the original event on the full word with its endpoint
weight. The same identity holds for the label charged its spent fraction of the budget.
See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory BernoulliCube
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {L V E : Type*} {t : Timing} {M : Model L V E} {U : L → Speed E}

/-- Joint measurability of the accumulated time for arbitrary measurable limits. -/
theorem measurable_spent_of_measurable_speed {X : Type*} [MeasurableSpace X] {u : Speed E}
    (hu : Measurable fun p : ℝ × Placement E => u p.2.word p.1)
    {w : X → Placement E} {b l : X → ℝ} (hw : Measurable w) (hb : Measurable b)
    (hl : Measurable l) : Measurable fun x => spent u (w x).word (b x) (l x) := by
  have hs : MeasurableSet {q : X × ℝ | b q.1 < q.2 ∧ q.2 < l q.1} :=
    (measurableSet_lt (hb.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hl.comp measurable_fst))
  have hm := (hu.comp (measurable_snd.prodMk (hw.comp measurable_fst))).indicator hs
  simp only [spent, ← integral_indicator measurableSet_Ioo]
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- Joint measurability of the density on ordinary durations and on the censoring atom. -/
theorem measurable_endpointWeight_of_measurable_speed (t : Timing) {u : Speed E}
    (hu : Measurable fun p : ℝ × Placement E => u p.2.word p.1) :
    Measurable fun x : Sample E => endpointWeight t u x.1 x.2.word := by
  have ha : Measurable fun x : Sample E => x.1.age := Tick.measurable_age.comp measurable_fst
  have hs := measurable_spent_of_measurable_speed hu measurable_snd measurable_fst.fst ha
  have hv := (hs.neg.div_const t.budget).exp
  exact Measurable.ite (measurableSet_eq_fun measurable_fst.snd.snd measurable_const) hv
    (((hu.comp (ha.prodMk measurable_snd)).mul hv).div_const t.budget)

variable [Fintype E] [DecidableEq E]

/-- The conditional probability of any event is measurable in the two exposure fields. -/
theorem measurable_conditionalTest {X : Type*} [MeasurableSpace X] (s : ClockState V E)
    {d : X → Exposure E} (ho : Measurable fun x => (d x).opened)
    (hk : Measurable fun x => (d x).keep) (P : (E → Bool) → Prop) :
    Measurable fun x => conditionalTest s (d x) P := by
  let f (ω : E → Bool) (ρ : E → ℝ) := bernProb ρ {y | P (ω ⊔ y)}
  have hm : Measurable fun p : (E → ℝ) × (E → Bool) => f p.2 p.1 :=
    measurable_from_prod_countable_left fun ω => (continuous_bernProb {y | P (ω ⊔ y)}).measurable
  have hr : Measurable fun x => rateBias (fun i => (d x).keep i * s.rate i) := by
    refine Measurable.of_eval fun i => ?_
    simp only [rateBias_apply]
    have hi := (measurable_pi_apply i).comp hk
    exact measurable_const.sub (hi.mul (measurable_const (a := s.rate i))).neg.exp
  have he := hm.comp (hr.prodMk ho)
  exact he

/-- With the constant visible test, freshness replaces the completion probability by the
full event. The multiplier need not be bounded or measurable for this identity. -/
theorem FreshAt.lintegral_completion {s : ClockState V E} {d : List (E × ℝ) → Exposure E}
    {u : ℝ} {g : List (E × ℝ) → ℝ} (hf : FreshAt s d u g)
    (P : (E → Bool) → Prop) {c : ℝ} (hc : 0 ≤ c) :
    (∫⁻ p, ENNReal.ofReal (c * (g p.word * conditionalTest s (d p.word) P)) ∂placementLaw s.rate) =
      ∫⁻ p, ENNReal.ofReal ({ω | P ω}.indicator (fun _ => c) (wordOccupied p.word)) *
        ENNReal.ofReal (g p.word) ∂placementLaw s.rate := by
  classical
  have he := hf P (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ _ => rfl)
    (fun _ _ => measurable_const) (fun _ _ _ => rfl)
  simp only [one_mul, ← lintegral_placementLaw_word] at he
  simp only [ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, he,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun p => ?_
  by_cases hp : P (wordOccupied p.word) <;>
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hp, ite_true, ite_false, mul_one, mul_zero,
      ENNReal.ofReal_zero, zero_mul]

section

omit [DecidableEq E]

/-- Transfer a fixed-tick completion identity to the joint experiment. -/
theorem Timing.lintegral_law_of_completion (hα : 0 < t.alpha) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {f : Sample E → ℝ} {g : Sample E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (he : ∀ᵐ x ∂t.base,
      (∫⁻ p, ENNReal.ofReal (refDensity t.alpha x * f (x, p)) ∂placementLaw r) =
        ∫⁻ p, g (x, p) ∂placementLaw r) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂t.law r) = ∫⁻ x, g x ∂t.base.prod (placementLaw r) := by
  have := isProbabilityMeasure_placementLaw hr
  have hd : Measurable fun x : Sample E => ENNReal.ofReal (refDensity t.alpha x.1) :=
    (measurable_refDensity t.alpha).ennreal_ofReal.comp measurable_fst
  rw [t.law_eq_withDensity hr, lintegral_withDensity_eq_lintegral_mul _ hd hf.ennreal_ofReal,
    lintegral_prod _ (hd.mul hf.ennreal_ofReal).aemeasurable, lintegral_prod _ hg.aemeasurable]
  simp only [ENNReal.ofReal_mul (refDensity_pos hα _).le] at he
  exact lintegral_congr_ae he

end

variable [Fintype L] [DecidableEq L] [Fintype V] {G : Network V E} {a b : V}
  {nd : ClockNode M G a b}

/-- A label on the contracted network tests the original label on the completion. -/
theorem ClockNode.labelMass_eq_conditionalTest (nd : ClockNode M G a b) (o : Observation L E)
    (j : L) : nd.labelMass o j = nd.density j * o.factor j *
      conditionalTest nd.state o.exposure (M.labelEvent G nd.state j) := by
  simp only [labelMass, ClockModel.labelProb, residual, ClockModel.labelEvent_child]
  rfl

namespace Selection

variable (h : Selection t M nd.state U)
include h

private theorem measurable_weightedTest (j : L) (c : ℝ) (P : (E → Bool) → Prop) :
    Measurable fun x => c * (observe t M nd.state U x).factor j *
      conditionalTest nd.state (observe t M nd.state U x).exposure P := by
  have hw := measurable_endpointWeight_of_measurable_speed t (h.measurable j)
  exact (measurable_const.mul (hw.div ((measurable_refDensity t.alpha).comp measurable_fst))).mul
    (measurable_conditionalTest nd.state h.opened h.keep P)

/-- Measurability of the observed mass of a label. -/
theorem measurable_labelMass (j : L) :
    Measurable fun x => nd.labelMass (observe t M nd.state U x) j := by
  simp only [ClockNode.labelMass_eq_conditionalTest]
  exact h.measurable_weightedTest j _ _

/-- Measurability of the comparison mass, before imposing exterior success. -/
theorem measurable_interiorMass (arm : Bool) (γ : ArmState L V E) :
    Measurable fun x => nd.interiorMass (observe t M nd.state U x) arm γ := by
  simp only [ClockNode.interiorMass_eq_bernProb]
  exact h.measurable_weightedTest γ.label _ γ.Interior

/-- Measurability of the observed mass of a successful history. -/
theorem measurable_historyMass (arm : Bool) (γ : ArmState L V E) :
    Measurable fun x => nd.historyMass (observe t M nd.state U x) arm γ := by
  simp only [ClockNode.historyMass_eq_bernProb]
  exact h.measurable_weightedTest γ.label _ fun ω =>
    γ.Interior ω ∧ γ.Success G nd.state.eqv (if arm then b else a) ω

omit h in
private theorem cancel_density {r : ℝ} (hr : 0 < r) (c g q : ℝ) :
    r * (c * (g / r) * q) = c * (g * q) := by
  rw [← mul_assoc, mul_left_comm r, mul_div_cancel₀ _ hr.ne', mul_assoc]

/-- Completion of a public label at almost every tick. -/
theorem labelMass_completion (j : L) :
    ∀ᵐ x ∂t.base, (∫⁻ p, ENNReal.ofReal (refDensity t.alpha x *
      nd.labelMass (observe t M nd.state U (x, p)) j) ∂placementLaw nd.state.rate) =
      ∫⁻ p, ENNReal.ofReal ({ω | M.labelEvent G nd.state j ω}.indicator
        (fun _ => nd.density j) (wordOccupied p.word)) *
        ENNReal.ofReal (endpointWeight t (U j) x p.word)
        ∂placementLaw nd.state.rate := by
  filter_upwards [h.fresh] with x hx
  refine (lintegral_congr fun p => ?_).trans ((hx j).1.lintegral_completion
    (M.labelEvent G nd.state j) (nd.density_nonneg j))
  rw [ClockNode.labelMass_eq_conditionalTest]
  exact congrArg ENNReal.ofReal (cancel_density (refDensity_pos h.alpha x) _ _ _)

/-- Completion of the label weighted by the fraction of the clock budget spent. -/
theorem labelMass_spent_completion (j : L) :
    ∀ᵐ x ∂t.base, (∫⁻ p, ENNReal.ofReal (refDensity t.alpha x *
      (nd.labelMass (observe t M nd.state U (x, p)) j *
        (spent (U j) p.word x.1 x.age / t.budget))) ∂placementLaw nd.state.rate) =
      ∫⁻ p, ENNReal.ofReal ({ω | M.labelEvent G nd.state j ω}.indicator
        (fun _ => nd.density j) (wordOccupied p.word)) *
        ENNReal.ofReal (endpointWeight t (U j) x p.word *
          (spent (U j) p.word x.1 x.age / t.budget)) ∂placementLaw nd.state.rate := by
  filter_upwards [h.fresh] with x hx
  refine (lintegral_congr fun p => ?_).trans ((hx j).2.lintegral_completion
    (M.labelEvent G nd.state j) (nd.density_nonneg j))
  rw [ClockNode.labelMass_eq_conditionalTest, ← mul_assoc]
  dsimp only [observe]
  rw [cancel_density (refDensity_pos h.alpha x), mul_assoc, mul_right_comm
    (endpointWeight t (U j) x p.word)]

/-- Completion of the interior event without an exterior success requirement. -/
theorem interiorMass_completion (arm : Bool) (γ : ArmState L V E) :
    ∀ᵐ x ∂t.base, (∫⁻ p, ENNReal.ofReal (refDensity t.alpha x *
      nd.interiorMass (observe t M nd.state U (x, p)) arm γ) ∂placementLaw nd.state.rate) =
      ∫⁻ p, ENNReal.ofReal ({ω | γ.Interior ω}.indicator
        (fun _ => nd.armDensity arm γ) (wordOccupied p.word)) *
        ENNReal.ofReal (endpointWeight t (U γ.label) x p.word) ∂placementLaw nd.state.rate := by
  filter_upwards [h.fresh] with x hx
  refine (lintegral_congr fun p => ?_).trans
    ((hx γ.label).1.lintegral_completion γ.Interior (nd.armDensity_nonneg arm γ))
  rw [ClockNode.interiorMass_eq_bernProb]
  exact congrArg ENNReal.ofReal (cancel_density (refDensity_pos h.alpha x) _ _ _)

/-- Completion of the joint interior and exterior test for a successful history. -/
theorem historyMass_completion (arm : Bool) (γ : ArmState L V E) :
    ∀ᵐ x ∂t.base, (∫⁻ p, ENNReal.ofReal (refDensity t.alpha x *
      nd.historyMass (observe t M nd.state U (x, p)) arm γ) ∂placementLaw nd.state.rate) =
      ∫⁻ p, ENNReal.ofReal ({ω | γ.Interior ω ∧
        γ.Success G nd.state.eqv (if arm then b else a) ω}.indicator
        (fun _ => nd.armDensity arm γ) (wordOccupied p.word)) *
        ENNReal.ofReal (endpointWeight t (U γ.label) x p.word) ∂placementLaw nd.state.rate := by
  filter_upwards [h.fresh] with x hx
  refine (lintegral_congr fun p => ?_).trans ((hx γ.label).1.lintegral_completion
    (fun ω => γ.Interior ω ∧ γ.Success G nd.state.eqv (if arm then b else a) ω)
    (nd.armDensity_nonneg arm γ))
  rw [ClockNode.historyMass_eq_bernProb]
  exact congrArg ENNReal.ofReal (cancel_density (refDensity_pos h.alpha x) _ _ _)

end Selection
end Percolation.Influence.Clock
