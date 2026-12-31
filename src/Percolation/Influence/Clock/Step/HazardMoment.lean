/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Selection

/-!
# The hazard moment on a completed labelled word

Censoring leaves one unit of mean residual hazard at the atom. The accumulated hazard plus
this correction has mean one on every regular speed path. Integrating the path identities
against the actual label event gives the parent label mass. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory BernoulliCube Set Filter
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {E : Type*} {t : Timing} {U : Speed E} {w : List (E × ℝ)}

/-- Accumulated hazard, with the mean unspent exponential hazard at a censored endpoint. -/
noncomputable def hazardCost (t : Timing) (U : Speed E) (x : Tick) (w : List (E × ℝ)) : ℝ :=
  spent U w x.1 x.age / t.budget + if x.2.2 then 1 else 0

/-- At an ordinary endpoint the cost is just the accumulated hazard. -/
@[simp] theorem hazardCost_false (b v : ℝ) :
    hazardCost t U (b, v, false) w = spent U w b (b + v) / t.budget := add_zero _

/-- At censoring a unit of residual hazard must be added. -/
@[simp] theorem hazardCost_true (b v : ℝ) :
    hazardCost t U (b, v, true) w = spent U w b (b + v) / t.budget + 1 := rfl

namespace RegularSpeed

variable (h : RegularSpeed t U w)
include h

/-- A regular clock spends nonnegative operational time on every interval. -/
theorem spent_nonneg (b l : ℝ) : 0 ≤ spent U w b l := integral_nonneg h.nonneg

/-- Total weight of the continuous part and the possible atom. -/
theorem lintegral_endpointWeight (b : ℝ) (hcut : ∀ H, t.cut = some H → 0 ≤ H) :
    ∫⁻ d, ENNReal.ofReal (endpointWeight t U (b, d) w) ∂durationBase t.cut = 1 := by
  have hp := h.isProbabilityMeasure_endpointLaw b hcut
  simpa only [endpointLaw_apply MeasurableSet.univ, Measure.restrict_univ] using hp.measure_univ

private theorem measurable_hazard (b : ℝ) :
    Measurable fun l => spent U w b l / t.budget := by
  have hm : Measurable fun l => -Real.log (survival t U w b l) := (h.measurable_survival b).log.neg
  simpa only [survival, Real.log_exp, neg_div, neg_neg] using hm

private theorem lintegral_hazard_density (b : ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    (hi : IntegrableOn (fun l => spent U w b l / t.budget *
      (U w l * survival t U w b l / t.budget)) s) :
    (∫⁻ v in (fun v => b + v) ⁻¹' s, ENNReal.ofReal (endpointWeight t U (b, v, false) w) *
        ENNReal.ofReal (hazardCost t U (b, v, false) w)) =
      ENNReal.ofReal (∫ l in s, spent U w b l / t.budget *
        (U w l * survival t U w b l / t.budget)) := by
  have hm : Measurable fun l => spent U w b l / t.budget *
      (U w l * survival t U w b l / t.budget) := (h.measurable_hazard b).mul
    ((h.measurable.mul (h.measurable_survival b)).div_const t.budget)
  have h₀ (l : ℝ) : 0 ≤ spent U w b l / t.budget :=
    div_nonneg (h.spent_nonneg b l) h.budget_pos.le
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun l => mul_nonneg (h₀ l)
    (div_nonneg (mul_nonneg (h.nonneg l) (Real.exp_pos _).le) h.budget_pos.le)),
    ← ((measurePreserving_add_left volume b).restrict_preimage hs).lintegral_comp hm.ennreal_ofReal]
  refine lintegral_congr fun v => ?_
  rw [hazardCost_false, endpointWeight_false, mul_comm, ENNReal.ofReal_mul (h₀ _)]

private theorem hazard_density_integrable (b l : ℝ) :
    IntegrableOn (fun r => spent U w b r / t.budget *
      (U w r * survival t U w b r / t.budget)) (Ioo b l) := by
  have hi : IntegrableOn (fun r => U w r * survival t U w b r / t.budget) (Ioi b) :=
    (integrableOn_and_integral_Ioi_surv_le_one h.budget_pos h.measurable h.nonneg h.le_one).1
  refine (hi.mono_set Ioo_subset_Ioi_self).bdd_mul (c := (l - b) / t.budget)
    (h.measurable_hazard b).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [Real.norm_of_nonneg (div_nonneg (h.spent_nonneg b r) h.budget_pos.le)]
  apply div_le_div_of_nonneg_right _ h.budget_pos.le
  refine (integral_mono_of_nonneg (ae_of_all _ h.nonneg) (integrable_const (1 : ℝ))
    (ae_of_all _ h.le_one)).trans ?_
  rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le hr.1.le]
  exact sub_le_sub hr.2.le le_rfl

private theorem hazard_finite {b l : ℝ} (hbl : b ≤ l) :
    (∫ r in Ioo b l, spent U w b r / t.budget * (U w r * survival t U w b r / t.budget)) +
      survival t U w b l * (spent U w b l / t.budget + 1) = 1 := by
  have ht := integral_surv_trunc_exp_meas hbl h.budget_pos h.measurable h.nonneg h.le_one
  dsimp only at ht
  rw [intervalIntegral.integral_of_le hbl, integral_Ioc_eq_integral_Ioo] at ht
  have he (r : ℝ) (hr : b ≤ r) : spent U w b r = ∫ u in b..r, U w u := by
    rw [spent, intervalIntegral.integral_of_le hr, integral_Ioc_eq_integral_Ioo]
  rw [mul_add, mul_one, mul_comm (survival t U w b l), ← add_assoc, ← eq_sub_iff_add_eq,
    survival, he l hbl]
  refine Eq.trans ?_ ht
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun r hr => by rw [survival, he r hr.1.le]

/-- The selected mean hazard is one, including the residual unit at the cutoff. -/
theorem lintegral_endpointWeight_mul_hazardCost (b : ℝ) (hcut : ∀ H, t.cut = some H → 0 ≤ H) :
    ∫⁻ d, ENNReal.ofReal (endpointWeight t U (b, d) w) *
      ENNReal.ofReal (hazardCost t U (b, d) w) ∂durationBase t.cut = 1 := by
  cases hc : t.cut with
  | none =>
    obtain ⟨R, hR⟩ := eventually_atTop.mp (h.eventually_one hc)
    have he : (∫ l in Ioi b, spent U w b l / t.budget *
        (U w l * survival t U w b l / t.budget)) = 1 :=
      (integral_Ioi_surv_identities h.budget_pos (le_max_left b R) h.measurable h.nonneg h.le_one
        (fun r hr => hR r ((le_max_right b R).trans hr))).2.1
    have hi := h.lintegral_hazard_density b measurableSet_Ioi
      (Integrable.of_integral_ne_zero (he.trans_ne one_ne_zero))
    rw [preimage_const_add_Ioi, sub_self, he, ENNReal.ofReal_one] at hi
    rwa [lintegral_durationBase_none]
  | some H =>
    have hbl := le_add_of_nonneg_right (a := b) (hcut H hc)
    have hi := h.lintegral_hazard_density b measurableSet_Ioo
      (h.hazard_density_integrable b (b + H))
    rw [preimage_const_add_Ioo, sub_self, add_sub_cancel_left] at hi
    have hs : 0 ≤ survival t U w b (b + H) := (Real.exp_pos _).le
    have hd (r : ℝ) : 0 ≤ spent U w b r / t.budget :=
      div_nonneg (h.spent_nonneg b r) h.budget_pos.le
    have hn : 0 ≤ ∫ r in Ioo b (b + H), spent U w b r / t.budget *
        (U w r * survival t U w b r / t.budget) := integral_nonneg fun r => mul_nonneg (hd r)
      (div_nonneg (mul_nonneg (h.nonneg r) (Real.exp_pos _).le) h.budget_pos.le)
    rw [lintegral_durationBase_some, hi, endpointWeight_true, hazardCost_true,
      ← ENNReal.ofReal_mul hs, ← ENNReal.ofReal_add hn (mul_nonneg hs (add_nonneg (hd _)
        zero_le_one)), h.hazard_finite hbl, ENNReal.ofReal_one]

end RegularSpeed

variable {L V : Type*} [Fintype L] [DecidableEq L] [Fintype V] [Fintype E] [DecidableEq E]
  {G : Network V E} {a z : V}

namespace ClockNode

variable {T : Type*} {M : ClockModel L V E T} (nd : ClockNode M G a z)

/-- The density of a successful designation on the completed, rather than exposed, word. -/
noncomputable def labelTest (j : L) (w : List (E × ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal ({ω | M.labelEvent G nd.state j ω}.indicator (fun _ => nd.density j)
    (wordOccupied w))

/-- Evaluate the completed label test using the occupied coordinates. -/
theorem labelTest_apply (j : L) (w : List (E × ℝ)) :
    open scoped Classical in
    nd.labelTest j w = ENNReal.ofReal
      (if M.labelEvent G nd.state j (wordOccupied w) then nd.density j else 0) := rfl

/-- A nonzero test requires both positive density and success. -/
theorem labelTest_ne_zero_iff (j : L) (w : List (E × ℝ)) :
    nd.labelTest j w ≠ 0 ↔ 0 < nd.density j ∧ M.labelEvent G nd.state j (wordOccupied w) := by
  classical
  by_cases he : M.labelEvent G nd.state j (wordOccupied w) <;>
    simp only [labelTest_apply, he, ite_true, ite_false, ENNReal.ofReal_ne_zero_iff, and_true,
      and_false, lt_self_iff_false]

/-- The completed label test is bounded by the density even on unsupported words. -/
theorem labelTest_le (j : L) (w : List (E × ℝ)) :
    nd.labelTest j w ≤ ENNReal.ofReal (nd.density j) := by
  rw [labelTest_apply]
  apply ENNReal.ofReal_le_ofReal
  split
  · exact le_rfl
  · exact nd.density_nonneg j

/-- On each placement fiber the completed event depends only on the edge names. -/
theorem measurable_labelTest (j : L) : Measurable fun p : Placement E => nd.labelTest j p.word := by
  refine Placement.measurable_iff.mpr fun m π => ?_
  simp only [labelTest, Placement.word_mk, wordOccupied_ofFn]
  exact measurable_const

/-- Poisson occupation recovers exactly the posterior of the given label. -/
theorem lintegral_labelTest (j : L) :
    ∫⁻ p, nd.labelTest j p.word ∂placementLaw nd.state.rate = ENNReal.ofReal (nd.post j) := by
  classical
  let A := {ω | M.labelEvent G nd.state j ω}
  have hn : ∀ ω, 0 ≤ A.indicator (fun _ => nd.density j) ω :=
    fun _ => indicator_nonneg (fun _ _ => nd.density_nonneg j) _
  rw [lintegral_placementLaw_word, post_apply, ClockModel.labelProb, ← bernExp_indicator_const]
  exact poissonLIntegral_occupied_eq_bernExp nd.rate_nonneg hn

/-- The selected density on a full placement and endpoint, relative to the untilted base. -/
noncomputable def selectedWeight (t : Timing) (U : L → Speed E) (j : L) (x : Sample E) : ℝ≥0∞ :=
  nd.labelTest j x.2.word * ENNReal.ofReal (endpointWeight t (U j) x.1 x.2.word)

/-- The endpoint factor multiplies the completed label test. -/
theorem selectedWeight_apply (t : Timing) (U : L → Speed E) (j : L) (x : Sample E) :
    nd.selectedWeight t U j x =
      nd.labelTest j x.2.word * ENNReal.ofReal (endpointWeight t (U j) x.1 x.2.word) := rfl

end ClockNode

variable {M : Model L V E} {u : L → Speed E} {nd : ClockNode M G a z}
  {h : Selection t M nd.state u}

namespace Selection

omit [Fintype L] [DecidableEq L] [Fintype V]

variable {s : ClockState V E} (hs : Selection t M s u)
include hs

private theorem measurable_tick_spent (j : L) :
    Measurable fun x : Sample E => spent (u j) x.2.word x.1.1 x.1.age := by
  have hm : MeasurableSet {q : Sample E × ℝ | q.1.1.1 < q.2 ∧ q.2 < q.1.1.age} :=
    (measurableSet_lt measurable_fst.fst.fst measurable_snd).inter
      (measurableSet_lt measurable_snd (Tick.measurable_age.comp measurable_fst.fst))
  have hi := ((hs.measurable j).comp (measurable_snd.prodMk measurable_fst.snd)).indicator hm
  simp only [spent, ← integral_indicator measurableSet_Ioo]
  exact (hi.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- The corrected hazard is measurable jointly in the tick and the placement. -/
theorem measurable_hazardCost (j : L) :
    Measurable fun x : Sample E => hazardCost t (u j) x.1 x.2.word := by
  have hc : MeasurableSet {x : Sample E | x.1.2.2 = true} :=
    measurableSet_eq_fun measurable_fst.snd.snd measurable_const
  exact ((hs.measurable_tick_spent j).div_const t.budget).add
    (Measurable.ite hc measurable_const measurable_const)

end Selection

/-- Joint measurability of the completed label density on the sample space. -/
theorem Selection.measurable_selectedWeight (nd : ClockNode M G a z)
    (h : Selection t M nd.state u) (j : L) : Measurable (nd.selectedWeight t u j) := by
  have hc : MeasurableSet {x : Sample E | x.1.2.2 = true} :=
    measurableSet_eq_fun measurable_fst.snd.snd measurable_const
  have hs := ((h.measurable_tick_spent j).neg.div_const t.budget).exp
  have hu := (h.measurable j).comp ((Tick.measurable_age.comp measurable_fst).prodMk measurable_snd)
  exact ((nd.measurable_labelTest j).comp measurable_snd).mul
    (Measurable.ite hc hs ((hu.mul hs).div_const t.budget)).ennreal_ofReal

/-- Tonelli in the order placement, starting offset, duration, with the label test factored out. -/
theorem Selection.lintegral_selectedWeight_mul (nd : ClockNode M G a z)
    (h : Selection t M nd.state u) (j : L) {f : Sample E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, nd.selectedWeight t u j x * f x ∂t.base.prod (placementLaw nd.state.rate)) =
      ∫⁻ p, nd.labelTest j p.word * (∫⁻ b, ∫⁻ d, ENNReal.ofReal (endpointWeight t (u j) (b, d)
        p.word) * f ((b, d), p) ∂durationBase t.cut ∂t.offset) ∂placementLaw nd.state.rate := by
  have := h.prob
  have := isProbabilityMeasure_placementLaw nd.rate_nonneg
  have hm : Measurable fun x => nd.selectedWeight t u j x * f x :=
    (h.measurable_selectedWeight nd j).mul hf
  rw [Timing.base, lintegral_prod_symm' _ hm]
  refine lintegral_congr fun p => ?_
  have hp : Measurable fun y : Tick => nd.selectedWeight t u j (y, p) * f (y, p) :=
    hm.comp measurable_prodMk_right
  have hn := (nd.labelTest_le j p.word).trans_lt ENNReal.ofReal_lt_top
  rw [lintegral_prod _ hp.aemeasurable, ← lintegral_const_mul' _ _ hn.ne]
  refine lintegral_congr fun b => ?_
  rw [← lintegral_const_mul' _ _ hn.ne]
  exact lintegral_congr fun d => mul_assoc _ _ _

namespace Selected

variable (sel : Selected nd h)
include sel

/-- Every supported word carrying the selected label has a regular speed path. -/
theorem regularSpeed_of_labelTest_ne_zero (j : L) {w : List (E × ℝ)}
    (hw : ∀ p ∈ w, p.2 ∈ Ioo (0 : ℝ) 1 ∧ 0 < nd.state.rate p.1)
    (hne : nd.labelTest j w ≠ 0) : RegularSpeed t (u j) w := by
  obtain ⟨hd, he⟩ := (nd.labelTest_ne_zero_iff j w).mp hne
  refine ⟨zero_lt_one.trans_le h.budget, ?_, fun l => (h.bounds j w l).1,
    fun l => (h.bounds j w l).2, sel.eventual j hd w hw he⟩
  have hm := (h.measurable j).comp (measurable_prodMk_right (y := Placement.ofWord w))
  simpa only [Function.comp_def, Placement.word_ofWord] using hm

private theorem lintegral_of_duration_moment (j : L) {f : Sample E → ℝ≥0∞} (hf : Measurable f)
    (g : ℝ → ℝ≥0∞) (hm : ∀ (p : Placement E), RegularSpeed t (u j) p.word → ∀ b,
      (∫⁻ d, ENNReal.ofReal (endpointWeight t (u j) (b, d) p.word) * f ((b, d), p)
        ∂durationBase t.cut) = g b) :
    (∫⁻ x, nd.selectedWeight t u j x * f x ∂t.base.prod (placementLaw nd.state.rate)) =
      ENNReal.ofReal (nd.post j) * ∫⁻ b, g b ∂t.offset := by
  rw [h.lintegral_selectedWeight_mul nd j hf, ← nd.lintegral_labelTest,
    ← lintegral_mul_const _ (nd.measurable_labelTest j)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_placementLaw_word nd.rate_nonneg] with p hp
  by_cases hz : nd.labelTest j p.word = 0
  · simp only [hz, zero_mul]
  exact congrArg (nd.labelTest j p.word * ·)
    (lintegral_congr (hm p (sel.regularSpeed_of_labelTest_ne_zero j hp hz)))

/-- The offset keeps its original law on each label, even for unbounded nonnegative tests. -/
theorem lintegral_selectedWeight_mul_startTest (j : L) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, nd.selectedWeight t u j x * g x.1.1 ∂t.base.prod (placementLaw nd.state.rate)) =
      ENNReal.ofReal (nd.post j) * ∫⁻ b, g b ∂t.offset := by
  refine sel.lintegral_of_duration_moment j (f := fun x => g x.1.1)
    (hg.comp measurable_fst.fst) g fun p hr b => ?_
  rw [lintegral_mul_const (g b) (hr.measurable_endpointWeight b).ennreal_ofReal,
    hr.lintegral_endpointWeight b h.cut, one_mul]

/-- The selected joint law of a label has mass equal to its posterior. -/
theorem lintegral_selectedWeight (j : L) :
    ∫⁻ x, nd.selectedWeight t u j x ∂t.base.prod (placementLaw nd.state.rate) =
      ENNReal.ofReal (nd.post j) := by
  have := h.prob
  simpa only [mul_one, lintegral_one, measure_univ] using
    sel.lintegral_selectedWeight_mul_startTest j (g := fun _ => 1) measurable_const

/-- The integrated hazard, with the censoring correction, pays the posterior exactly. -/
theorem lintegral_selectedWeight_mul_hazardCost (j : L) :
    (∫⁻ x, nd.selectedWeight t u j x * ENNReal.ofReal (hazardCost t (u j) x.1 x.2.word)
      ∂t.base.prod (placementLaw nd.state.rate)) = ENNReal.ofReal (nd.post j) := by
  have := h.prob
  rw [sel.lintegral_of_duration_moment j (h.measurable_hazardCost j).ennreal_ofReal (fun _ => 1)
    (fun _ hr b => hr.lintegral_endpointWeight_mul_hazardCost b h.cut), lintegral_one,
    measure_univ, mul_one]

end Selected

end Percolation.Influence.Clock
