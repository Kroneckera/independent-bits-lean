/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.HazardMoment

/-!
# Physical time under completed label selection

The offset contributes its original mean times the posterior mass. A finite horizon bounds
elapsed time directly. Without censoring the clock can lose at most the time until unit speed,
so the hazard moment gives an integrable majorant. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {E : Type*} {t : Timing}

namespace RegularSpeed

variable {U : Speed E} {w : List (E × ℝ)} {b R : ℝ} (h : RegularSpeed t U w)
include h

private theorem duration_le_onset_add_spent (hR : 0 ≤ R) (hu : ∀ l ≥ b + R, U w l = 1)
    (v : ℝ) : v ≤ R + spent U w b (b + v) := by
  rcases le_total v R with hv | hv
  · exact hv.trans (le_add_of_nonneg_right (h.spent_nonneg _ _))
  have hi : IntegrableOn (U w) (Ioo b (b + v)) := by
    refine (integrable_const (1 : ℝ)).mono' h.measurable.aestronglyMeasurable ?_
    exact ae_of_all _ fun l => by rw [Real.norm_of_nonneg (h.nonneg l)]; exact h.le_one l
  have hsub : Ioo (b + R) (b + v) ⊆ Ioo b (b + v) :=
    Ioo_subset_Ioo_left (le_add_of_nonneg_right hR)
  rw [← sub_le_iff_le_add']
  calc
    v - R = ∫ _ in Ioo (b + R) (b + v), (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Ioo_of_le (by gcongr), add_sub_add_left_eq_sub]
    _ = ∫ l in Ioo (b + R) (b + v), U w l :=
      setIntegral_congr_fun measurableSet_Ioo fun l hl => (hu l hl.1.le).symm
    _ ≤ spent U w b (b + v) :=
      setIntegral_mono_set hi (ae_of_all _ h.nonneg) (ae_of_all _ hsub)

/-- Once the clock runs at unit speed after elapsed time `R`, the mean duration is at most
`R` plus the mean exponential budget. -/
theorem lintegral_endpointWeight_mul_duration_le (hcut : ∀ H, t.cut = some H → 0 ≤ H)
    (hR : 0 ≤ R) (hu : ∀ l ≥ b + R, U w l = 1) :
    (∫⁻ d, ENNReal.ofReal (endpointWeight t U (b, d) w) * ENNReal.ofReal d.1
      ∂durationBase t.cut) ≤ ENNReal.ofReal R + ENNReal.ofReal t.budget := by
  let D := fun d : ℝ × Bool => ENNReal.ofReal (endpointWeight t U (b, d) w)
  let C := fun d : ℝ × Bool => ENNReal.ofReal (hazardCost t U (b, d) w)
  have hm : Measurable D := (h.measurable_endpointWeight b).ennreal_ofReal
  have hd : (∫⁻ d, D d ∂durationBase t.cut) = 1 := h.lintegral_endpointWeight b hcut
  have hc : (∫⁻ d, D d * C d ∂durationBase t.cut) = 1 :=
    h.lintegral_endpointWeight_mul_hazardCost b hcut
  calc
    _ ≤ ∫⁻ d, D d * ENNReal.ofReal R + ENNReal.ofReal t.budget * (D d * C d)
        ∂durationBase t.cut := by
      refine lintegral_mono fun d => ?_
      rw [mul_left_comm (ENNReal.ofReal t.budget), ← mul_add]
      apply mul_le_mul_right _ (D d)
      have hs : spent U w b (b + d.1) ≤ t.budget * hazardCost t U (b, d) w := by
        rw [hazardCost, mul_add, mul_div_cancel₀ _ h.budget_pos.ne']
        exact le_add_of_nonneg_right (mul_nonneg h.budget_pos.le (ite_nonneg zero_le_one le_rfl))
      refine (ENNReal.ofReal_le_ofReal ((h.duration_le_onset_add_spent hR hu d.1).trans
        (add_le_add le_rfl hs))).trans ?_
      rw [ENNReal.ofReal_add hR ((h.spent_nonneg _ _).trans hs),
        ENNReal.ofReal_mul h.budget_pos.le]
    _ = _ := by
      rw [lintegral_add_left (hm.mul_const _), lintegral_mul_const _ hm,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hc, hd, one_mul, mul_one]

end RegularSpeed

variable {L V : Type*} [Fintype L] [DecidableEq L] [Fintype V] [Fintype E] [DecidableEq E]
  {M : Model L V E} {G : Network V E} {a z : V} {nd : ClockNode M G a z} {u : L → Speed E}
  {h : Selection t M nd.state u}

namespace Selected

variable (sel : Selected nd h)
include sel

/-- First moment of the starting offset under the completed label law. -/
theorem lintegral_selectedWeight_mul_start (j : L) (hi : Integrable (fun b => b) t.offset) :
    (∫⁻ x, nd.selectedWeight t u j x * ENNReal.ofReal x.1.1
      ∂t.base.prod (placementLaw nd.state.rate)) =
      ENNReal.ofReal (nd.post j * ∫ b, b ∂t.offset) := by
  rw [sel.lintegral_selectedWeight_mul_startTest j (g := ENNReal.ofReal)
      measurable_id.ennreal_ofReal,
    ENNReal.ofReal_mul (nd.post_nonneg j),
    ofReal_integral_eq_lintegral_ofReal hi (h.start.mono fun _ hb => hb.le)]

/-- The selected age splits into its known offset moment and the elapsed-time moment.
The identity holds before any finiteness assumption on the latter. -/
theorem lintegral_selectedWeight_mul_age (j : L) (hi : Integrable (fun b => b) t.offset) :
    (∫⁻ x, nd.selectedWeight t u j x * ENNReal.ofReal x.1.age
      ∂t.base.prod (placementLaw nd.state.rate)) =
      ENNReal.ofReal (nd.post j * ∫ b, b ∂t.offset) +
        ∫⁻ x, nd.selectedWeight t u j x * ENNReal.ofReal x.1.2.1
          ∂t.base.prod (placementLaw nd.state.rate) := by
  have hstart : ∀ᵐ x ∂t.base, 0 < x.1 := Measure.quasiMeasurePreserving_fst.ae h.start
  have hd : ∀ᵐ x ∂t.base, ∀ b, InWindow t.cut (b, x.2) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_durationBase t.cut)
  have hm : Measurable fun x => nd.selectedWeight t u j x * ENNReal.ofReal x.1.1 :=
    (h.measurable_selectedWeight nd j).mul measurable_fst.fst.ennreal_ofReal
  rw [← sel.lintegral_selectedWeight_mul_start j hi, ← lintegral_add_left hm]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hstart.and hd)] with x hx
  rw [Tick.age, ENNReal.ofReal_add hx.1.le ((hx.2 x.1.1).duration_nonneg h.cut), mul_add]

/-- A capped experiment needs no control of the speed after the horizon. -/
theorem lintegral_selectedWeight_mul_duration_le_of_cut (j : L) {H : ℝ} (hc : t.cut = some H) :
    (∫⁻ x, nd.selectedWeight t u j x * ENNReal.ofReal x.1.2.1
      ∂t.base.prod (placementLaw nd.state.rate)) ≤ ENNReal.ofReal (nd.post j * H) := by
  have hd : ∀ᵐ x ∂t.base, x.2.1 ≤ H := by
    unfold Timing.base
    rw [hc]
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_durationBase (some H))] with x hx
    rcases hx x.1 with h | h
    · exact h.1.2.le
    · exact h.1.le
  rw [ENNReal.ofReal_mul (nd.post_nonneg j), ← sel.lintegral_selectedWeight j,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono_ae ((Measure.quasiMeasurePreserving_fst.ae hd).mono fun _ hx =>
    mul_le_mul_right (ENNReal.ofReal_le_ofReal hx) _)

/-- A bound on the time until unit speed is needed only on successful labels, and only
almost surely. The onset term is charged at most the full, unconditioned placement mean
times the label density. The exponential budget is charged only to the posterior mass. -/
theorem lintegral_selectedWeight_mul_duration_le (j : L) {R : Placement E → ℝ}
    (hi : Integrable R (placementLaw nd.state.rate)) (hR : ∀ᵐ p ∂placementLaw nd.state.rate,
      0 ≤ R p ∧ (nd.labelTest j p.word ≠ 0 → ∀ᵐ b ∂t.offset,
        ∀ l ≥ b + R p, u j p.word l = 1)) :
    (∫⁻ x, nd.selectedWeight t u j x * ENNReal.ofReal x.1.2.1
      ∂t.base.prod (placementLaw nd.state.rate)) ≤
      ENNReal.ofReal (nd.density j * (∫ p, R p ∂placementLaw nd.state.rate) +
        nd.post j * t.budget) := by
  have := h.prob
  have hr : 0 ≤ᵐ[placementLaw nd.state.rate] R := hR.mono fun _ hp => hp.1
  have hb := zero_lt_one.trans_le h.budget
  have hm : Measurable fun p : Placement E => nd.labelTest j p.word * ENNReal.ofReal t.budget :=
    (nd.measurable_labelTest j).mul_const _
  rw [h.lintegral_selectedWeight_mul nd j (f := fun x => ENNReal.ofReal x.1.2.1)
    measurable_fst.snd.fst.ennreal_ofReal, ENNReal.ofReal_add
      (mul_nonneg (nd.density_nonneg j) (integral_nonneg_of_ae hr))
      (mul_nonneg (nd.post_nonneg j) hb.le), ENNReal.ofReal_mul (nd.density_nonneg j),
    ENNReal.ofReal_mul (nd.post_nonneg j), ofReal_integral_eq_lintegral_ofReal hi hr,
    ← nd.lintegral_labelTest, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_right _ hm]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_placementLaw_word nd.rate_nonneg, hR] with p hp hon
  by_cases hz : nd.labelTest j p.word = 0
  · rw [hz, zero_mul]
    exact bot_le
  have hreg := sel.regularSpeed_of_labelTest_ne_zero j hp hz
  have hbound := (hon.2 hz).mono fun _ hu =>
    hreg.lintegral_endpointWeight_mul_duration_le h.cut hon.1 hu
  refine (mul_le_mul_right (lintegral_mono_ae hbound) (nd.labelTest j p.word)).trans ?_
  rw [lintegral_const, measure_univ, mul_one, mul_add]
  exact add_le_add (mul_le_mul_left (nd.labelTest_le j p.word) _) le_rfl

/-- The duration moment is finite. Only an uncensored clock needs an integrable onset,
and its speed after that onset matters only on supported successful words. -/
theorem lintegral_selectedWeight_mul_duration_lt_top (j : L)
    (honset : t.cut = none → ∃ R : Placement E → ℝ, Integrable R (placementLaw nd.state.rate) ∧
      ∀ᵐ p ∂placementLaw nd.state.rate, 0 ≤ R p ∧ (nd.labelTest j p.word ≠ 0 →
        ∀ᵐ b ∂t.offset, ∀ l ≥ b + R p, u j p.word l = 1)) :
    (∫⁻ x, nd.selectedWeight t u j x * ENNReal.ofReal x.1.2.1
      ∂t.base.prod (placementLaw nd.state.rate)) < ∞ := by
  cases hc : t.cut with
  | some H =>
    exact (sel.lintegral_selectedWeight_mul_duration_le_of_cut j hc).trans_lt ENNReal.ofReal_lt_top
  | none =>
    obtain ⟨R, hi, hR⟩ := honset hc
    exact (sel.lintegral_selectedWeight_mul_duration_le j hi hR).trans_lt ENNReal.ofReal_lt_top

end Selected

end Percolation.Influence.Clock
