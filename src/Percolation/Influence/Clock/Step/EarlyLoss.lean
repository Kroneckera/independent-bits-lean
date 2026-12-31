/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.ArmEstimate
public import Percolation.Influence.Clock.Step.AgeAverage

/-!
# Averaging losses over a random offset

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {L V E : Type*} [Fintype L] [DecidableEq L] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {G : Network V E} {a b : V} {M : Model L V E}
  {nd : ClockNode M G a b} {t : Timing} {U : L → Speed E} {H : Selection t M nd.state U}

/-- The one-sided loss averaged over the offset law and the hidden posterior. -/
noncomputable def ClockNode.lostBill (nd : ClockNode M G a b) (t : Timing) (U : L → Speed E)
    (h : ℝ) (p : DelayParameters) (miss : Bool → L → ℝ → List (E × ℝ) → ℝ) (z : Bool) : ℝ≥0∞ :=
  ∑ γ, ENNReal.ofReal (nd.armDensity z γ) * ∫⁻ b₀,
    ∫⁻ l in {l | t.active b₀ l ∧ p.early t b₀ l},
      (nd.armTest t U h z γ).missed nd.state.rate (miss z γ.label) b₀ l ∂volume ∂t.offset

omit [DecidableEq V] [DecidableEq E]

/-- The two-variable early interval is measurable, including with no cutoff. -/
theorem measurableSet_early_pair (t : Timing) (p : DelayParameters) :
    MeasurableSet {x : ℝ × ℝ | t.active x.1 x.2 ∧ p.early t x.1 x.2} := by
  cases hc : t.cut with
  | none =>
    simp only [Timing.active, DelayParameters.early, hc, reduceCtorEq, false_implies,
      implies_true, and_true, and_self]
    exact measurableSet_lt measurable_fst measurable_snd
  | some H =>
    simp only [Timing.active, DelayParameters.early, hc, Option.some.injEq,
      forall_eq']
    have h1 : MeasurableSet {x : ℝ × ℝ | x.1 < x.2} :=
      measurableSet_lt measurable_fst measurable_snd
    have h2 : MeasurableSet {x : ℝ × ℝ | x.2 < x.1 + H} :=
      measurableSet_lt measurable_snd (measurable_fst.add_const H)
    have h3 : MeasurableSet {x : ℝ × ℝ | x.2 ≤ x.1 + H - p.omitTail} :=
      measurableSet_le measurable_snd ((measurable_fst.add_const H).sub_const _)
    exact (h1.inter h2).inter (h1.inter h3)

/-- The expected one-sided loss is measurable in its offset and log age. -/
theorem ArmTest.measurable_missed (A : ArmTest E) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    (he : Search.Test A.event) (hu : Measurable fun p : ℝ × Placement E => A.speed p.2.word p.1)
    {g : ℝ → List (E × ℝ) → ℝ} (hg : Measurable fun p : ℝ × Placement E => g p.1 p.2.word) :
    Measurable fun y : ℝ × ℝ => A.missed r g y.1 y.2 := by
  have he' : Measurable fun q : Placement E => A.event q.word := Search.Test.measurable he
  have := isProbabilityMeasure_placementLaw hr
  have hF : Measurable fun z : (ℝ × ℝ) × Placement E =>
      A.alive z.1.1 z.1.2 z.2.word * ENNReal.ofReal (g z.1.2 z.2.word) := by
    have h1 := A.measurable_alive he' hu (measurable_fst.comp measurable_fst)
      (measurable_snd.comp measurable_fst) measurable_snd
    have h2 : Measurable fun z : (ℝ × ℝ) × Placement E => g z.1.2 z.2.word :=
      hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact h1.mul h2.ennreal_ofReal
  have hm := hF.lintegral_prod_right' (ν := placementLaw r)
  convert hm using 1
  funext y
  rw [ArmTest.missed, ← lintegral_placementLaw_word]

/-- Measurability after averaging in the early log ages. -/
theorem ArmTest.measurable_early_missed (A : ArmTest E) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    (he : Search.Test A.event) (hu : Measurable fun p : ℝ × Placement E => A.speed p.2.word p.1)
    {g : ℝ → List (E × ℝ) → ℝ} (hg : Measurable fun p : ℝ × Placement E => g p.1 p.2.word)
    (p : DelayParameters) :
    Measurable fun b => ∫⁻ l in {l | A.timing.active b l ∧ p.early A.timing b l},
      A.missed r g b l := by
  have hm := A.measurable_missed hr he hu hg
  have hE := measurableSet_early_pair A.timing p
  have hslice : ∀ b : ℝ, ∫⁻ l in {l | A.timing.active b l ∧ p.early A.timing b l},
      A.missed r g b l = ∫⁻ l, {x : ℝ × ℝ | A.timing.active x.1 x.2 ∧
        p.early A.timing x.1 x.2}.indicator (fun y => A.missed r g y.1 y.2) (b, l) := by
    intro b
    have hSb : MeasurableSet {l | A.timing.active b l ∧ p.early A.timing b l} :=
      (A.timing.measurableSet_active b).inter (p.measurableSet_early A.timing b)
    rw [← lintegral_indicator hSb]
    refine lintegral_congr fun l => ?_
    unfold Set.indicator
    split_ifs <;> first | rfl | exact (‹¬_› ‹_›).elim
  have hmeas := (hm.indicator hE).lintegral_prod_right' (ν := volume)
  convert hmeas using 1
  exact funext hslice

end Percolation.Influence.Clock
