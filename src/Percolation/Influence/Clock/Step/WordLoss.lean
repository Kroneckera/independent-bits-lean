/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.LossDensity
public import Percolation.Influence.Clock.Step.ElapsedHistory

/-!
# Comparing displacement costs on a completed word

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

omit [DecidableEq V] [DecidableEq E] [Fintype E]

/-- Elapsed time on a fixed labelled word. -/
noncomputable def wordDuration (t : Timing) (u : Speed E) (b₀ : ℝ) (w : List (E × ℝ)) : ℝ≥0∞ :=
  ∫⁻ d, ENNReal.ofReal (endpointWeight t u (b₀, d) w) * ENNReal.ofReal d.1 ∂durationBase t.cut

/-- Early one-sided cost for a fixed word. -/
noncomputable def wordLoss (t : Timing) (u : Speed E) (p : DelayParameters)
    (f : ℝ → List (E × ℝ) → ℝ) (b₀ : ℝ) (w : List (E × ℝ)) : ℝ≥0∞ :=
  ∫⁻ l in {l | t.active b₀ l ∧ p.early t b₀ l},
    ENNReal.ofReal (survival t u w b₀ l) * ENNReal.ofReal (f l w)

/-- A pointwise union bound summed against survival up to the early cutoff. -/
theorem RegularSpeed.duration_le_two_losses {u : Speed E} {w : List (E × ℝ)}
    (hu : RegularSpeed t u w) (b₀ : ℝ) (hθ : 0 ≤ θ)
    (ht : ∀ H, t.cut = some H → p.omitTail ≤ θ * H)
    {f g : ℝ → List (E × ℝ) → ℝ} (hf : Measurable fun l => f l w)
    (hc : ∀ l, t.active b₀ l → 1 - u w l ≤ f l w + g l w) :
    wordDuration t u b₀ w ≤ ENNReal.ofReal t.budget +
      (wordLoss t u p f b₀ w + wordLoss t u p g b₀ w) +
        ENNReal.ofReal θ * wordDuration t u b₀ w := by
  have hS : MeasurableSet {l : ℝ | t.active b₀ l ∧ p.early t b₀ l} :=
    (measurableSet_early_pair t p).preimage (measurable_const.prodMk measurable_id)
  have hm : Measurable fun l => ENNReal.ofReal (survival t u w b₀ l) * ENNReal.ofReal (f l w) :=
    (hu.measurable_survival b₀).ennreal_ofReal.mul hf.ennreal_ofReal
  have hbound : ∀ l, t.active b₀ l →
      ENNReal.ofReal (1 - u w l) ≤ ENNReal.ofReal (f l w) + ENNReal.ofReal (g l w) :=
    fun l hl => (ENNReal.ofReal_le_ofReal (hc l hl)).trans ENNReal.ofReal_add_le
  have hloss : (∫⁻ l in {l | t.active b₀ l ∧ p.early t b₀ l},
      ENNReal.ofReal (survival t u w b₀ l) * ENNReal.ofReal (1 - u w l)) ≤
      wordLoss t u p f b₀ w + wordLoss t u p g b₀ w := by
    unfold wordLoss
    rw [← lintegral_add_left hm]
    refine setLIntegral_mono' hS fun l hl => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hbound l hl.1) zero_le
  have h1 : wordDuration t u b₀ w ≤ ENNReal.ofReal t.budget +
      (∫⁻ l in {l | t.active b₀ l ∧ p.early t b₀ l},
        ENNReal.ofReal (survival t u w b₀ l) * ENNReal.ofReal (1 - u w l)) +
      ENNReal.ofReal θ * wordDuration t u b₀ w :=
    hu.lintegral_duration_le_budget_add_early b₀ hθ ht
  refine h1.trans ?_
  gcongr

/-- Measurability of the integrated duration on the offset and placement space. -/
theorem measurable_wordDuration (t : Timing) {u : Speed E}
    (hu : Measurable fun q : ℝ × Placement E => u q.2.word q.1) :
    Measurable fun y : ℝ × Placement E => wordDuration t u y.1 y.2.word := by
  have hs : Measurable fun z : (ℝ × Placement E) × (ℝ × Bool) =>
      ((((z.1.1, z.2) : Tick), z.1.2) : Sample E) :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  have hw := (measurable_endpointWeight_of_measurable_speed t hu).comp hs
  have hF : Measurable fun z : (ℝ × Placement E) × (ℝ × Bool) =>
      ENNReal.ofReal (endpointWeight t u (z.1.1, z.2) z.1.2.word) * ENNReal.ofReal z.2.1 :=
    hw.ennreal_ofReal.mul measurable_snd.fst.ennreal_ofReal
  exact Measurable.lintegral_prod_right' hF

/-- Joint measurability of integrated early losses. -/
theorem measurable_wordLoss (t : Timing) (p : DelayParameters) {u : Speed E}
    (hu : Measurable fun q : ℝ × Placement E => u q.2.word q.1) {f : ℝ → List (E × ℝ) → ℝ}
    (hf : Measurable fun q : ℝ × Placement E => f q.1 q.2.word) :
    Measurable fun y : ℝ × Placement E => wordLoss t u p f y.1 y.2.word := by
  have hE : MeasurableSet {x : ℝ × ℝ | t.active x.1 x.2 ∧ p.early t x.1 x.2} :=
    measurableSet_early_pair t p
  have hS : MeasurableSet
      {z : (ℝ × Placement E) × ℝ | t.active z.1.1 z.2 ∧ p.early t z.1.1 z.2} :=
    hE.preimage ((measurable_fst.fst).prodMk measurable_snd)
  have hsp := measurable_spent_of_measurable_speed hu measurable_fst.snd measurable_fst.fst
    measurable_snd
  have hsv : Measurable fun z : (ℝ × Placement E) × ℝ => survival t u z.1.2.word z.1.1 z.2 :=
    (hsp.neg.div_const t.budget).exp
  have hfz : Measurable fun z : (ℝ × Placement E) × ℝ => f z.2 z.1.2.word :=
    hf.comp (measurable_snd.prodMk measurable_fst.snd)
  have hg : Measurable fun z : (ℝ × Placement E) × ℝ =>
      ENNReal.ofReal (survival t u z.1.2.word z.1.1 z.2) * ENNReal.ofReal (f z.2 z.1.2.word) :=
    hsv.ennreal_ofReal.mul hfz.ennreal_ofReal
  have hH := hg.indicator hS
  have heq : (fun y : ℝ × Placement E => wordLoss t u p f y.1 y.2.word) =
      fun y => ∫⁻ l, {z : (ℝ × Placement E) × ℝ |
          t.active z.1.1 z.2 ∧ p.early t z.1.1 z.2}.indicator
        (fun z => ENNReal.ofReal (survival t u z.1.2.word z.1.1 z.2) *
          ENNReal.ofReal (f z.2 z.1.2.word)) (y, l) := by
    funext y
    have hl : MeasurableSet {l : ℝ | t.active y.1 l ∧ p.early t y.1 l} :=
      hE.preimage (measurable_const.prodMk measurable_id)
    unfold wordLoss
    rw [← lintegral_indicator hl]
    congr 1
  rw [heq]
  exact Measurable.lintegral_prod_right' hH

end Percolation.Influence.Clock
