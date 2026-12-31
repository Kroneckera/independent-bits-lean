/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Later
public import Percolation.Influence.Clock.Step.ScoreIntegral

/-!
# Averaging earlier ages at a selected endpoint

A closed tail in the endpoint variable becomes an open interval in the age variable.
This keeps the censoring atom in the endpoint law. On each speed path the omitted part of
that interval occupies at most the prescribed fraction of its length. On the observed scan,
integrating the affine fee gives a duration charge and a score charge. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {E V : Type*} {t : Timing} {p : DelayParameters} {b : ℝ}

/-- A duration in the observation window cannot exceed the cutoff. -/
theorem InWindow.duration_le_of_cut {cut : Option ℝ} {x : Tick} (hx : InWindow cut x)
    {H : ℝ} (hc : cut = some H) : x.2.1 ≤ H := by
  rw [hc] at hx
  rcases hx with h | h
  · exact h.1.2.le
  · exact h.1.le

/-- At a fixed offset the active ages form a measurable interval. -/
theorem Timing.measurableSet_active (t : Timing) (b : ℝ) : MeasurableSet {l | t.active b l} := by
  cases hc : t.cut with
  | none =>
    simp only [active, hc, reduceCtorEq, false_implies, implies_true, and_true]
    exact measurableSet_Ioi
  | some H =>
    simp only [active, hc, Option.some.injEq, forall_eq']
    exact measurableSet_Ioo

/-- The ages at which the full delay credit applies are measurable. -/
theorem DelayParameters.measurableSet_early (p : DelayParameters) (t : Timing) (b : ℝ) :
    MeasurableSet {l | p.early t b l} := by
  cases hc : t.cut with
  | none =>
    simp only [early, hc, reduceCtorEq, false_implies, implies_true, and_true]
    exact measurableSet_Ioi
  | some H =>
    simp only [early, hc, Option.some.injEq, forall_eq']
    exact measurableSet_Ioc

-- Drop the upper boundary only after swapping: the endpoint measure may have an atom there.
private theorem lintegral_active_swap (t : Timing) (b : ℝ) (S : Set ℝ)
    {f : ℝ → ℝ × Bool → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    (∫⁻ l in {l | t.active b l} ∩ S, ∫⁻ d : ℝ × Bool, if l ≤ b + d.1 then f l d else 0
      ∂durationBase t.cut) =
      ∫⁻ d, (∫⁻ l in Ioo b (b + d.1) ∩ S, f l d) ∂durationBase t.cut := by
  have hm : Measurable fun z : ℝ × ℝ × Bool =>
      if z.1 ≤ b + z.2.1 then f z.1 z.2 else 0 :=
    Measurable.ite (measurableSet_le measurable_fst (measurable_const.add measurable_snd.fst))
      hf measurable_const
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_durationBase t.cut] with d hd
  have he : Iio (b + d.1) ∩ {l | t.active b l} = Ioo b (b + d.1) := by
    ext l
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, fun _ hc =>
      h.2.trans_le (add_le_add le_rfl ((hd b).duration_le_of_cut hc))⟩⟩
  change (∫⁻ l in {l | t.active b l} ∩ S, (Iic (b + d.1)).indicator (fun r => f r d) l) = _
  rw [lintegral_indicator measurableSet_Iic, setLIntegral_congr Iio_ae_eq_Iic.symm,
    Measure.restrict_restrict measurableSet_Iio, ← inter_assoc, he]

namespace RegularSpeed

variable {U : Speed E} {w : List (E × ℝ)} (h : RegularSpeed t U w)
include h

/-- Expected time spent in a measurable set of active ages, counted up to the selected
endpoint, including a possible censored draw. -/
theorem lintegral_survival_inter (b : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    (∫⁻ l in {l | t.active b l} ∩ S, ENNReal.ofReal (survival t U w b l)) =
      ∫⁻ d, ENNReal.ofReal (endpointWeight t U (b, d) w) * volume (Ioo b (b + d.1) ∩ S)
        ∂durationBase t.cut := by
  let g := fun d => ENNReal.ofReal (endpointWeight t U (b, d) w)
  have hm : Measurable g := (h.measurable_endpointWeight b).ennreal_ofReal
  calc
    _ = ∫⁻ l in {l | t.active b l} ∩ S, ∫⁻ d : ℝ × Bool,
        if l ≤ b + d.1 then g d else 0 ∂durationBase t.cut := by
      refine setLIntegral_congr_fun ((t.measurableSet_active b).inter hS) fun l hl => ?_
      have hs : MeasurableSet {d : ℝ × Bool | l ≤ b + d.1} :=
        measurableSet_le measurable_const (measurable_const.add measurable_fst)
      rw [← h.endpointLaw_tail hl.1.1.le (fun H hc => (hl.1.2 H hc).le),
        endpointLaw_apply hs, ← lintegral_indicator hs]
      rfl
    _ = _ := by
      rw [lintegral_active_swap t b S (f := fun _ => g) (hm.comp measurable_snd)]
      exact lintegral_congr fun d => by rw [lintegral_const, Measure.restrict_apply_univ]

/-- Total survival time equals the first moment of the endpoint duration. -/
theorem lintegral_survival (b : ℝ) :
    (∫⁻ l in {l | t.active b l}, ENNReal.ofReal (survival t U w b l)) =
      ∫⁻ d, ENNReal.ofReal (endpointWeight t U (b, d) w) * ENNReal.ofReal d.1
        ∂durationBase t.cut := by
  simpa only [inter_univ, Real.volume_Ioo, add_sub_cancel_left] using
    h.lintegral_survival_inter b MeasurableSet.univ

/-- The speed-weighted survival time cannot exceed the mean operational budget. -/
theorem lintegral_survival_mul_speed_le (b : ℝ) :
    (∫⁻ l in {l | t.active b l}, ENNReal.ofReal (survival t U w b l) * ENNReal.ofReal (U w l)) ≤
      ENNReal.ofReal t.budget := by
  let g := fun l => U w l * survival t U w b l / t.budget
  have hi : IntegrableOn g (Ioi b) ∧ (∫ l in Ioi b, g l) ≤ 1 :=
    integrableOn_and_integral_Ioi_surv_le_one h.budget_pos h.measurable h.nonneg h.le_one
  have hn (l) : 0 ≤ g l := div_nonneg (mul_nonneg (h.nonneg l) (Real.exp_pos _).le)
    h.budget_pos.le
  have hg : (∫⁻ l in Ioi b, ENNReal.ofReal (g l)) ≤ 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi.1 (ae_of_all _ hn)]
    exact (ENNReal.ofReal_le_ofReal hi.2).trans_eq ENNReal.ofReal_one
  have hsub : {l | t.active b l} ⊆ Ioi b := fun _ hl => hl.1
  refine (lintegral_mono_set hsub).trans ?_
  refine le_trans ?_ (mul_le_of_le_one_right' hg)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun l => le_of_eq ?_
  rw [← ENNReal.ofReal_mul h.budget_pos.le, mul_comm, ← ENNReal.ofReal_mul (h.nonneg l)]
  exact congrArg ENNReal.ofReal (mul_div_cancel₀ _ h.budget_pos.ne').symm

omit h in
private theorem volume_not_early_le {θ : ℝ} (hθ : 0 ≤ θ)
    (htail : ∀ H, t.cut = some H → p.omitTail ≤ θ * H) {d : ℝ × Bool}
    (hd : InWindow t.cut (b, d)) :
    volume (Ioo b (b + d.1) ∩ {l | p.early t b l}ᶜ) ≤ ENNReal.ofReal θ * ENNReal.ofReal d.1 := by
  rcases le_total 1 θ with h₁ | h₁
  · refine (measure_mono inter_subset_left).trans ?_
    rw [Real.volume_Ioo, add_sub_cancel_left]
    exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr h₁)
  refine (measure_mono (t := Ioo (b + d.1 - θ * d.1) (b + d.1)) ?_).trans_eq ?_
  · intro l hl
    refine ⟨lt_of_not_ge fun hle => hl.2 ⟨hl.1.1, fun H hc => ?_⟩, hl.1.2⟩
    have hdH : d.1 ≤ H := hd.duration_le_of_cut hc
    linarith only [hle, htail H hc, mul_le_mul_of_nonneg_left hdH (sub_nonneg.mpr h₁)]
  · rw [Real.volume_Ioo, sub_sub_cancel, ENNReal.ofReal_mul hθ]

/-- On each path, the omitted terminal interval costs at most a fraction `θ` of the mean
physical duration. No positivity of the cutoff or upper bound on `θ` is needed. -/
theorem lintegral_survival_not_early_le (b : ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    (htail : ∀ H, t.cut = some H → p.omitTail ≤ θ * H) :
    (∫⁻ l in {l | t.active b l ∧ ¬p.early t b l}, ENNReal.ofReal (survival t U w b l)) ≤
      ENNReal.ofReal θ * (∫⁻ d, ENNReal.ofReal (endpointWeight t U (b, d) w) *
        ENNReal.ofReal d.1 ∂durationBase t.cut) := by
  refine (h.lintegral_survival_inter b (p.measurableSet_early t b).compl).trans_le ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_durationBase t.cut] with d hd
  rw [mul_left_comm (ENNReal.ofReal θ)]
  exact mul_le_mul_right (volume_not_early_le hθ htail (hd b)) _

/-- It suffices to pay for the lost fraction of speed on early active ages. The remaining
charges are the mean operational budget and the permitted fraction of the physical duration. -/
theorem lintegral_duration_le_budget_add_early (b : ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    (htail : ∀ H, t.cut = some H → p.omitTail ≤ θ * H) :
    (∫⁻ d, ENNReal.ofReal (endpointWeight t U (b, d) w) * ENNReal.ofReal d.1
      ∂durationBase t.cut) ≤ ENNReal.ofReal t.budget +
      (∫⁻ l in {l | t.active b l ∧ p.early t b l}, ENNReal.ofReal (survival t U w b l) *
        ENNReal.ofReal (1 - U w l)) +
      ENNReal.ofReal θ * (∫⁻ d, ENNReal.ofReal (endpointWeight t U (b, d) w) *
        ENNReal.ofReal d.1 ∂durationBase t.cut) := by
  let S := {l | t.active b l}
  let T := {l | p.early t b l}
  let g := fun l => ENNReal.ofReal (survival t U w b l)
  have hT : MeasurableSet T := p.measurableSet_early t b
  have he : (∫⁻ l in S, g l) = (∫⁻ l in S ∩ T, g l) + (∫⁻ l in S ∩ Tᶜ, g l) := by
    rw [inter_comm S T, inter_comm S Tᶜ, ← Measure.restrict_restrict hT,
      ← Measure.restrict_restrict hT.compl, lintegral_add_compl g hT]
  refine (h.lintegral_survival b).symm.trans_le (he.trans_le (add_le_add ?_
    (h.lintegral_survival_not_early_le b hθ htail)))
  have hm : Measurable fun l => g l * ENNReal.ofReal (U w l) :=
    (h.measurable_survival b).ennreal_ofReal.mul h.measurable.ennreal_ofReal
  refine le_trans ?_ (add_le_add ((lintegral_mono_set (inter_subset_left (s := S) (t := T))).trans
    (h.lintegral_survival_mul_speed_le b)) le_rfl)
  change (∫⁻ l in S ∩ T, g l) ≤ _ + (∫⁻ l in S ∩ T, g l * ENNReal.ofReal (1 - U w l))
  rw [← lintegral_add_left hm]
  refine lintegral_mono fun l => le_of_eq ?_
  rw [← mul_add, ← ENNReal.ofReal_add (h.nonneg l) (sub_nonneg.mpr (h.le_one l)),
    add_sub_cancel, ENNReal.ofReal_one, mul_one]

end RegularSpeed

namespace ArmTest

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {A : ArmTest E} {s : Search V E}

-- The threshold in `observed` is already the endpoint threshold for every earlier age.
private theorem lintegral_observed_fee (h : A.Regular b) (hr : ∀ e, 0 ≤ s.rate e)
    (hp : 0 ≤ p.intercept) (hq : 0 ≤ p.slope) {d : ℝ × Bool} (hd : 0 ≤ d.1) :
    (∫⁻ l in Ioo b (b + d.1), A.observed s (b, d) (p.fee A.threshold l)) =
      ENNReal.ofReal p.intercept * (ENNReal.ofReal d.1 * poissonLIntegral s.rate
        (A.selected (b, d))) + ENNReal.ofReal p.slope * A.observed s (b, d)
          (fun W => ENNReal.ofReal (scoreIntegral A.threshold (b, d) W)) := by
  let x : Tick := (b, d)
  let u := Real.exp (-x.age)
  let k := threshIdx A.threshold x.age
  let K := s.kernel (1 - u) k (s.restore u (A.selected x))
  have hx : x.1 ≤ x.age := le_add_of_nonneg_right hd
  have hu : u < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (h.start.trans_le hx))
  have := isProbabilityMeasure_expSeqLaw (sub_pos.mpr hu)
  have hs := h.test_selected x
  have hm : Measurable K := s.measurable_kernel _ _ (hs.restore s u).meas
  have hone : (∫⁻ W, K W ∂expSeqLaw (1 - u)) = poissonLIntegral s.rate (A.selected x) := by
    simpa only [Search.mean, one_mul] using s.mean_restore_one (Real.exp_pos _).le hu hr k hs
  have hf : Measurable (Function.uncurry (p.fee A.threshold)) := by
    unfold Function.uncurry DelayParameters.fee
    fun_prop
  calc
    _ = ∫⁻ W, (∫⁻ l in Ioo x.1 x.age, p.fee A.threshold l W * K W) ∂expSeqLaw (1 - u) :=
      lintegral_lintegral_swap (hf.mul (hm.comp measurable_snd)).aemeasurable
    _ = ∫⁻ W, ENNReal.ofReal p.intercept * (ENNReal.ofReal d.1 * K W) +
        ENNReal.ofReal p.slope * (ENNReal.ofReal (scoreIntegral A.threshold x W) * K W)
          ∂expSeqLaw (1 - u) := by
      refine lintegral_congr fun W => ?_
      rw [lintegral_mul_const _ hf.of_uncurry_right]
      unfold DelayParameters.fee
      rw [lintegral_affine_score hx A.threshold hp hq W,
        ENNReal.ofReal_add (mul_nonneg hp hd) (mul_nonneg hq (scoreIntegral_nonneg _ _ _)),
        ENNReal.ofReal_mul hp, ENNReal.ofReal_mul hq, add_mul, mul_assoc, mul_assoc]
    _ = _ := by
      rw [lintegral_add_left ((hm.const_mul _).const_mul _),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul _ hm, hone,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl

/-- Averaging the affine payment over all active ages gives exactly its selected duration
and accumulated score charges. Neither charge is assumed finite. -/
theorem lintegral_later (h : A.Regular b) (hr : ∀ e, 0 ≤ s.rate e)
    (hp : 0 ≤ p.intercept) (hq : 0 ≤ p.slope) (hcut : ∀ H, A.timing.cut = some H → 0 ≤ H) :
    (∫⁻ l in {l | A.timing.active b l}, A.later s p b l) =
      ENNReal.ofReal p.intercept * A.elapsed s b +
        ENNReal.ofReal p.slope * A.observedScore s b := by
  have hf : Measurable fun z : ℝ × ℝ × Bool =>
      A.observed s (b, z.2) (p.fee A.threshold z.1) := by
    refine A.measurable_observed h.test.measurable h.measurable s
      (x := fun z : ℝ × ℝ × Bool => (b, z.2)) (f := fun z => p.fee A.threshold z.1)
      (measurable_const.prodMk measurable_snd) ?_
    unfold Function.uncurry DelayParameters.fee
    fun_prop
  have hg : Measurable fun d => A.observed s (b, d)
      (fun W => ENNReal.ofReal (scoreIntegral A.threshold (b, d) W)) := by
    refine A.measurable_observed h.test.measurable h.measurable s
      (x := Prod.mk b) (f := fun d W => ENNReal.ofReal (scoreIntegral A.threshold (b, d) W))
      measurable_prodMk_left ?_
    unfold Function.uncurry
    fun_prop
  have he := lintegral_active_swap A.timing b univ
    (f := fun l d => A.observed s (b, d) (p.fee A.threshold l)) hf
  simp only [inter_univ] at he
  refine he.trans ?_
  rw [elapsed, observedScore, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_right _ (hg.const_mul _)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_durationBase A.timing.cut] with d hd
  exact lintegral_observed_fee h hr hp hq ((hd b).duration_nonneg hcut)

end ArmTest

end Percolation.Influence.Clock
