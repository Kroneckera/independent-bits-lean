/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.WordAverage
public import Percolation.Influence.Clock.Step.EarlyPayment
public import Percolation.Influence.Clock.Step.Shift

/-!
# Charging the duration to two arms

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {L V E : Type*} [Fintype L] [DecidableEq L] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {G : Network V E} {a b : V} {M : Model L V E}
  {nd : ClockNode M G a b} {t : Timing} {U : L → Speed E} {H : Selection t M nd.state U}
variable {p : DelayParameters} {h θ τ : ℝ} {all : Bool}
  {miss : Bool → L → ℝ → List (E × ℝ) → ℝ}
  {z : Bool} {γ : ArmState L V E}

omit [DecidableEq V] in
/-- The sum of the label durations and the sum of the losses are measurable. -/
theorem Selection.measurable_durations (H : Selection t M nd.state U) (p : DelayParameters)
    (miss : Bool → L → ℝ → List (E × ℝ) → ℝ)
    (hm : ∀ z j, Measurable fun x : ℝ × Placement E => miss z j x.1 x.2.word) :
    Measurable (fun x : ℝ × Placement E => ∑ j, nd.labelTest j x.2.word *
      wordDuration t (U j) x.1 x.2.word) ∧ ∀ z, Measurable (fun x : ℝ × Placement E =>
        ∑ j, nd.labelTest j x.2.word * wordLoss t (U j) p (miss z j) x.1 x.2.word) := by
  refine ⟨Finset.measurable_sum _ fun j _ =>
    ((nd.measurable_labelTest j).comp measurable_snd).mul
      (measurable_wordDuration t (H.measurable j)), fun z => Finset.measurable_sum _ fun j _ =>
    ((nd.measurable_labelTest j).comp measurable_snd).mul
      (measurable_wordLoss t p (H.measurable j) (hm z j))⟩

/-- Pointwise duration estimate on the supported labels. -/
theorem Selected.duration_bound_word (sel : Selected nd H)
    (ctrl : DelayControl nd t U h all p miss θ) :
    ∀ᵐ x ∂t.startLaw nd.state.rate,
    let mass := ∑ j, nd.labelTest j x.2.word
    let dur := ∑ j, nd.labelTest j x.2.word * wordDuration t (U j) x.1 x.2.word
    let lost := fun z => ∑ j, nd.labelTest j x.2.word * wordLoss t (U j) p (miss z j) x.1 x.2.word
    dur ≤ ENNReal.ofReal t.budget * mass + (lost true + lost false) + ENNReal.ofReal θ * dur := by
  have hsupp : ∀ᵐ x ∂t.startLaw nd.state.rate, ∀ q ∈ x.2.word,
      q.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < nd.state.rate q.1 :=
    (Measure.quasiMeasurePreserving_snd (μ := t.offset)).ae
      (ae_placementLaw_word nd.rate_nonneg)
  have hcov : ∀ᵐ x ∂t.startLaw nd.state.rate, ∀ j, ∀ w : List (E × ℝ),
      (∀ q ∈ w, q.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < nd.state.rate q.1) →
      M.labelEvent G nd.state j (wordOccupied w) → ∀ l, t.active x.1 l →
      1 - U j w l ≤ miss true j l w + miss false j l w :=
    (Measure.quasiMeasurePreserving_fst (μ := t.offset)
      (ν := placementLaw nd.state.rate)).ae ctrl.cover
  filter_upwards [hsupp, hcov] with x hsx hcx
  intro mass dur lost
  have key : ∀ j, nd.labelTest j x.2.word * wordDuration t (U j) x.1 x.2.word ≤
      ENNReal.ofReal t.budget * nd.labelTest j x.2.word +
        (nd.labelTest j x.2.word * wordLoss t (U j) p (miss true j) x.1 x.2.word +
          nd.labelTest j x.2.word * wordLoss t (U j) p (miss false j) x.1 x.2.word) +
        ENNReal.ofReal θ * (nd.labelTest j x.2.word * wordDuration t (U j) x.1 x.2.word) := by
    intro j
    by_cases hne : nd.labelTest j x.2.word = 0
    · simp [hne]
    · have hu := sel.regularSpeed_of_labelTest_ne_zero j hsx hne
      have hf : Measurable fun l : ℝ => miss true j l x.2.word := by
        have hm := (ctrl.measMiss true j).comp
          (measurable_prodMk_right (y := Placement.ofWord x.2.word))
        simpa only [Function.comp_def, Placement.word_ofWord] using hm
      have hlab := ((nd.labelTest_ne_zero_iff j x.2.word).mp hne).2
      have hb := RegularSpeed.duration_le_two_losses hu x.1 ctrl.theta ctrl.tail
        (f := miss true j) (g := miss false j) hf
        (fun l hl => hcx j x.2.word hsx hlab l hl)
      calc nd.labelTest j x.2.word * wordDuration t (U j) x.1 x.2.word
          ≤ nd.labelTest j x.2.word * (ENNReal.ofReal t.budget +
              (wordLoss t (U j) p (miss true j) x.1 x.2.word +
                wordLoss t (U j) p (miss false j) x.1 x.2.word) +
              ENNReal.ofReal θ * wordDuration t (U j) x.1 x.2.word) :=
            mul_le_mul_of_nonneg_left hb zero_le
        _ = ENNReal.ofReal t.budget * nd.labelTest j x.2.word +
              (nd.labelTest j x.2.word * wordLoss t (U j) p (miss true j) x.1 x.2.word +
                nd.labelTest j x.2.word * wordLoss t (U j) p (miss false j) x.1 x.2.word) +
              ENNReal.ofReal θ * (nd.labelTest j x.2.word * wordDuration t (U j) x.1 x.2.word) := by
          ring
  refine (Finset.sum_le_sum fun j _ => key j).trans (le_of_eq ?_)
  simp only [mass, dur, lost, Finset.sum_add_distrib, Finset.mul_sum]

/-- Integrated duration is at most the mean budget, the sum of the two missed times,
and the allowance for the final part of the window. -/
theorem Selected.duration_le_lostBill (sel : Selected nd H) (hon : nd.IntegrableOnset t U)
    (ctrl : DelayControl nd t U h all p miss θ)
    (vol loss : Sample E → ℝ) (cost : Sample E → L → ℝ) :
    let D := ENNReal.ofReal ((experiment t M nd.state U vol loss cost).duration nd)
    D ≤ ENNReal.ofReal t.budget + (nd.lostBill t U h p miss true + nd.lostBill t U h p miss false) +
      ENNReal.ofReal θ * D := by
  intro D
  have hb := sel.duration_bound_word ctrl
  dsimp only at hb
  obtain ⟨hdur, hlost⟩ := H.measurable_durations p miss ctrl.measMiss
  have hmass : Measurable fun x : ℝ × Placement E => ∑ j, nd.labelTest j x.2.word :=
    Finset.measurable_sum _ fun j _ => (nd.measurable_labelTest j).comp measurable_snd
  have hint := lintegral_mono_ae hb
  rw [lintegral_add_right _ (hdur.const_mul (ENNReal.ofReal θ)),
    lintegral_add_left (hmass.const_mul (ENNReal.ofReal t.budget)),
    lintegral_add_right _ (hlost false),
    lintegral_const_mul' (ENNReal.ofReal t.budget) _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' (ENNReal.ofReal θ) _ ENNReal.ofReal_ne_top] at hint
  rw [sel.wordDuration_eq hon vol loss cost, H.startLaw_label_mass, H.wordLoss_eq h p miss
    ctrl.measMiss true, H.wordLoss_eq h p miss ctrl.measMiss false] at hint
  rw [mul_one] at hint
  exact hint

end Percolation.Influence.Clock
