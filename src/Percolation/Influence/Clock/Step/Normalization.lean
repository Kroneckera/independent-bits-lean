/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Completion

/-!
# Normalization of the selected clock experiment

The coupling at a node forces the label event on each successful history of positive
density. Its endpoint law therefore has mass one. For the interior alone the uncensored
clock need not finish, and the survival bound gives a subprobability instead.
See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory BernoulliCube Finset Set
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {L V E T : Type*} {t : Timing} {M : Model L V E} {U : L → Speed E}

/-- Without eventual unit speed the duration law still has mass at most one. -/
theorem endpointLaw_univ_le_one {u : Speed E} {w : List (E × ℝ)}
    (ht : 0 < t.budget) (hcut : ∀ H, t.cut = some H → 0 ≤ H) (hm : Measurable (u w))
    (hu : ∀ l, u w l ∈ Icc (0 : ℝ) 1) (b : ℝ) : endpointLaw t u w b univ ≤ 1 := by
  have h₀ (l) := (hu l).1
  have h₁ (l) := (hu l).2
  by_cases hn : t.cut = none
  · rw [endpointLaw_apply MeasurableSet.univ, Measure.restrict_univ, hn,
      lintegral_durationBase_none]
    let f := fun r => u w r * survival t u w b r / t.budget
    have hshift := ((measurePreserving_add_left volume b).restrict_preimage
      (measurableSet_Ioi (a := b))).lintegral_comp_emb (measurableEmbedding_addLeft b)
        (fun r => ENNReal.ofReal (f r))
    rw [preimage_const_add_Ioi, sub_self] at hshift
    have h := integrableOn_and_integral_Ioi_surv_le_one (a := b) ht hm h₀ h₁
    have hf : ∀ᵐ r ∂volume.restrict (Ioi b), 0 ≤ f r :=
      ae_of_all _ fun r => div_nonneg (mul_nonneg (h₀ r) (Real.exp_pos _).le) ht.le
    exact hshift.trans_le ((ofReal_integral_eq_lintegral_ofReal h.1 hf).symm.trans_le
      ((ENNReal.ofReal_le_ofReal h.2).trans_eq ENNReal.ofReal_one))
  · have h : RegularSpeed t u w := ⟨ht, hm, h₀, h₁, fun h => (hn h).elim⟩
    have := h.isProbabilityMeasure_endpointLaw b hcut
    exact measure_univ.le

variable [Fintype E] [DecidableEq E]

private theorem lintegral_placement_event {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    (A : Set (E → Bool)) {c : ℝ} (hc : 0 ≤ c) :
    (∫⁻ p, ENNReal.ofReal (A.indicator (fun _ => c) (wordOccupied p.word)) ∂placementLaw r) =
      ENNReal.ofReal (c * bernProb (rateBias r) A) := by
  rw [← bernExp_indicator_const, ← poissonLIntegral_occupied_eq_bernExp hr
    (fun ω => Set.indicator_nonneg (fun _ _ => hc) ω), ← lintegral_placementLaw_word]

namespace Selection

variable {s : ClockState V E} (h : Selection t M s U)
include h

private theorem regularSpeed_of_eventually_one (j : L) (p : Placement E)
    (he : t.cut = none → ∀ᶠ l in Filter.atTop, U j p.word l = 1) : RegularSpeed t (U j) p.word :=
  ⟨zero_lt_one.trans_le h.budget, (h.measurable j).comp measurable_prodMk_right,
    fun l => (h.bounds j p.word l).1, fun l => (h.bounds j p.word l).2, he⟩

private theorem lintegral_endpointWeight_base (j : L) (p : Placement E) :
    (∫⁻ x, ENNReal.ofReal (endpointWeight t (U j) x p.word) ∂t.base) =
      ∫⁻ b, endpointLaw t (U j) p.word b univ ∂t.offset := by
  have hm : Measurable fun x : Tick => endpointWeight t (U j) x p.word :=
    (measurable_endpointWeight_of_measurable_speed t (h.measurable j)).comp measurable_prodMk_right
  rw [Timing.base, lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  simp only [endpointLaw_apply MeasurableSet.univ, Measure.restrict_univ]

private theorem lintegral_endpointWeight_base_le_one (j : L) (p : Placement E) :
    (∫⁻ x, ENNReal.ofReal (endpointWeight t (U j) x p.word) ∂t.base) ≤ 1 := by
  have := h.prob
  rw [h.lintegral_endpointWeight_base j p]
  exact (lintegral_mono (g := fun _ => 1) fun b => endpointLaw_univ_le_one
    (zero_lt_one.trans_le h.budget) h.cut ((h.measurable j).comp measurable_prodMk_right)
    (h.bounds j p.word) b).trans_eq (lintegral_one.trans measure_univ)

private theorem lintegral_endpointWeight_base_eq_one (j : L) (p : Placement E)
    (he : t.cut = none → ∀ᶠ l in Filter.atTop, U j p.word l = 1) :
    (∫⁻ x, ENNReal.ofReal (endpointWeight t (U j) x p.word) ∂t.base) = 1 := by
  have := h.prob
  rw [h.lintegral_endpointWeight_base j p]
  refine (lintegral_congr fun b => ?_).trans (lintegral_one.trans measure_univ)
  have := (h.regularSpeed_of_eventually_one j p he).isProbabilityMeasure_endpointLaw b h.cut
  exact measure_univ

private theorem lintegral_completed_mass (hr : ∀ e, 0 ≤ s.rate e) (j : L)
    (F : (E → Bool) → ℝ) {m : Sample E → ℝ} (hm : Measurable m)
    (he : ∀ᵐ x ∂t.base, (∫⁻ p, ENNReal.ofReal (refDensity t.alpha x * m (x, p))
      ∂placementLaw s.rate) = ∫⁻ p, ENNReal.ofReal (F (wordOccupied p.word)) *
        ENNReal.ofReal (endpointWeight t (U j) x p.word) ∂placementLaw s.rate) :
    (∫⁻ x, ENNReal.ofReal (m x) ∂t.law s.rate) =
      ∫⁻ p, ENNReal.ofReal (F (wordOccupied p.word)) *
        (∫⁻ x, ENNReal.ofReal (endpointWeight t (U j) x p.word) ∂t.base) ∂placementLaw s.rate := by
  have := h.prob
  have := isProbabilityMeasure_placementLaw hr
  have : SFinite t.base := by unfold Timing.base; infer_instance
  have hF : Measurable fun p : Placement E => F (wordOccupied p.word) := by
    refine Placement.measurable_iff.mpr fun m π => ?_
    simp only [Placement.word_mk, wordOccupied_ofFn]
    exact measurable_const
  have hg : Measurable fun x : Sample E => ENNReal.ofReal (F (wordOccupied x.2.word)) *
      ENNReal.ofReal (endpointWeight t (U j) x.1 x.2.word) :=
    (hF.comp measurable_snd).ennreal_ofReal.mul
      (measurable_endpointWeight_of_measurable_speed t (h.measurable j)).ennreal_ofReal
  rw [Timing.lintegral_law_of_completion h.alpha hr hm hg he, lintegral_prod_symm _ hg.aemeasurable]
  exact lintegral_congr fun p => lintegral_const_mul' (ENNReal.ofReal (F (wordOccupied p.word)))
    (fun x => ENNReal.ofReal (endpointWeight t (U j) x p.word)) ENNReal.ofReal_ne_top

end Selection

variable [Fintype L] [DecidableEq L] [Fintype V] {G : Network V E} {a b : V}

/-- On the support, a positive-density successful history gives its label event and a
positive label density. -/
theorem ClockNode.label_of_arm_success {N : ClockModel L V E T} (nd : ClockNode N G a b)
    {arm : Bool} {γ : ArmState L V E} {ω : E → Bool} (hγ : 0 < nd.armDensity arm γ)
    (hω : ∀ e, nd.state.rate e = 0 → ω e = false)
    (hs : γ.Interior ω ∧ γ.Success G nd.state.eqv (if arm then b else a) ω) :
    N.labelEvent G nd.state γ.label ω ∧ 0 < nd.density γ.label := by
  classical
  have hp : 0 < if N.labelEvent G nd.state γ.label ω then nd.density γ.label else 0 := by
    rw [nd.armWeight_coupling arm γ.label ω hω]
    refine sum_pos' (fun η _ => ite_nonneg (nd.armDensity_nonneg arm η) le_rfl)
      ⟨γ, mem_filter.mpr ⟨mem_univ _, rfl⟩, ?_⟩
    simpa only [ite_eq_left hs] using hγ
  split at hp
  · exact ⟨by assumption, hp⟩
  · exact (lt_irrefl _ hp).elim

variable {nd : ClockNode M G a b} {h : Selection t M nd.state U}

/-- An interior alone need not force eventual unit speed. Its completed integral is bounded
by its ordinary probability times the arm density. -/
theorem Selection.lintegral_interiorMass_le (h : Selection t M nd.state U)
    (arm : Bool) (γ : ArmState L V E) :
    (∫⁻ x, ENNReal.ofReal (nd.interiorMass (observe t M nd.state U x) arm γ)
      ∂t.law nd.state.rate) ≤ ENNReal.ofReal (nd.armDensity arm γ * γ.interiorProb nd.state) := by
  let A := {ω | γ.Interior ω}
  rw [h.lintegral_completed_mass nd.rate_nonneg γ.label (A.indicator fun _ => nd.armDensity arm γ)
    (h.measurable_interiorMass arm γ) (h.interiorMass_completion arm γ)]
  refine le_trans ?_ (lintegral_placement_event nd.rate_nonneg A (nd.armDensity_nonneg arm γ)).le
  exact lintegral_mono fun p => mul_le_of_le_one_right' (h.lintegral_endpointWeight_base_le_one
    γ.label p)

/-- Successful histories retain all their mass, including when the clock is uncensored. -/
theorem Selected.lintegral_historyMass (sel : Selected nd h) (arm : Bool) (γ : ArmState L V E) :
    (∫⁻ x, ENNReal.ofReal (nd.historyMass (observe t M nd.state U x) arm γ)
      ∂t.law nd.state.rate) = ENNReal.ofReal (nd.armWeight arm γ) := by
  let A := {ω | γ.Interior ω ∧ γ.Success G nd.state.eqv (if arm then b else a) ω}
  rw [h.lintegral_completed_mass nd.rate_nonneg γ.label (A.indicator fun _ => nd.armDensity arm γ)
    (h.measurable_historyMass arm γ) (h.historyMass_completion arm γ)]
  rcases (nd.armDensity_nonneg arm γ).eq_or_lt with hz | hp
  · simp only [ClockNode.armWeight, ← hz, Set.indicator_zero, zero_mul, ENNReal.ofReal_zero,
      lintegral_zero]
  have hc := nd.compatible arm γ hp
  rw [ClockNode.armWeight, ← γ.prob_inter G nd.state _ hc.closed hc.positive,
    ← lintegral_placement_event nd.rate_nonneg A hp.le]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_placementLaw_word nd.rate_nonneg] with p hword
  by_cases hs : wordOccupied p.word ∈ A
  · have hω : ∀ e, nd.state.rate e = 0 → wordOccupied p.word e = false := by
      intro e he
      rw [wordOccupied, decide_eq_false_iff_not]
      rintro ⟨z, hz, rfl⟩
      exact (hword z hz).2.ne' he
    obtain ⟨hj, hd⟩ := nd.label_of_arm_success hp hω hs
    rw [h.lintegral_endpointWeight_base_eq_one γ.label p (sel.eventual _ hd p.word hword hj),
      mul_one]
  · rw [Set.indicator_of_notMem hs, ENNReal.ofReal_zero, zero_mul]

/-- A selected clock normalizes the public and both hidden laws, independently of the
volume, stopping loss and cost charged to the observation. -/
theorem Selected.normalized (sel : Selected nd h) (vol loss : Sample E → ℝ)
    (cost : Sample E → L → ℝ) : (experiment t M nd.state U vol loss cost).Normalized nd := by
  have := h.prob
  have hi (arm : Bool) (γ : ArmState L V E) :=
    sel.admissible.mono fun _ hx => hx.interiorMass_nonneg arm γ
  have hs (arm : Bool) (γ : ArmState L V E) :=
    sel.admissible.mono fun _ hx => hx.historyMass_nonneg arm γ
  refine ⟨Timing.isProbabilityMeasure_law h.alpha h.cut nd.rate_nonneg, sel.admissible,
    fun arm γ => ⟨(h.measurable_interiorMass arm γ).aestronglyMeasurable, ?_⟩,
    fun arm γ => ⟨(h.measurable_historyMass arm γ).aestronglyMeasurable, ?_⟩, ?_, ?_⟩
  · exact (hasFiniteIntegral_iff_ofReal (hi arm γ)).mpr
      ((h.lintegral_interiorMass_le arm γ).trans_lt ENNReal.ofReal_lt_top)
  · exact (hasFiniteIntegral_iff_ofReal (hs arm γ)).mpr
      ((sel.lintegral_historyMass arm γ).trans_lt ENNReal.ofReal_lt_top)
  · intro arm γ
    rw [experiment_law, experiment_obs, integral_eq_lintegral_of_nonneg_ae (hs arm γ)
      (h.measurable_historyMass arm γ).aestronglyMeasurable, sel.lintegral_historyMass,
      ENNReal.toReal_ofReal (nd.armWeight_nonneg arm γ)]
  · intro arm γ
    rw [experiment_law, experiment_obs, integral_eq_lintegral_of_nonneg_ae (hi arm γ)
      (h.measurable_interiorMass arm γ).aestronglyMeasurable]
    have hu : 0 ≤ nd.armDensity arm γ * γ.interiorProb nd.state :=
      mul_nonneg (nd.armDensity_nonneg arm γ) (bernProb_nonneg (isBias_rateBias nd.rate_nonneg) _)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.lintegral_interiorMass_le arm γ)).trans_eq
      (ENNReal.toReal_ofReal hu)

end Percolation.Influence.Clock
