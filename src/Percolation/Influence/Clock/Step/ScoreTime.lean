/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.ArmEstimate
public import Percolation.Influence.Clock.Step.ScoreEntropy

/-!
# The exponential moment integrated over time

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {t : Timing}

/-- The comparison envelope, with its exact censoring atom. -/
noncomputable def Timing.envelope (t : Timing) (x : Tick) : ℝ :=
  (if x.2.2 then 1 else 1 / t.budget) * Real.exp (-x.2.1 / t.budget)

/-- The envelope is the density at the reciprocal budget. -/
theorem Timing.envelope_eq (t : Timing) (x : Tick) :
    t.envelope x = refDensity (1 / t.budget) x := by
  unfold Timing.envelope refDensity
  congr 2
  ring

/-- The contribution from the unconditional exponential moment integrates to one. -/
theorem Timing.lintegral_envelope (ht : IsProbabilityMeasure t.offset) (hw : 0 < t.budget)
    (hc : ∀ H, t.cut = some H → 0 ≤ H) :
    ∫⁻ x, ENNReal.ofReal (t.envelope x) ∂t.base = 1 := by
  have hα : 0 < 1 / t.budget := one_div_pos.mpr hw
  simp only [Timing.envelope_eq]
  rw [Timing.base, lintegral_prod _ ((measurable_refDensity _).ennreal_ofReal).aemeasurable]
  simp only [lintegral_refDensity hα hc]
  rw [lintegral_const, measure_univ, mul_one]

/-- The selected score at a fixed tick is measurable in the tick. -/
theorem ArmTest.measurable_observed_score {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (A : ArmTest E) (s : Search V E) (he : Search.Test A.event)
    (hu : Measurable fun p : ℝ × Placement E => A.speed p.2.word p.1) :
    Measurable fun x => A.observed s x (ENNReal.ofReal ∘ scoreIntegral A.threshold x) := by
  have hf : Measurable fun p : Tick × (ℕ → ℝ) => scoreIntegral A.threshold p.1 p.2 :=
    measurable_scoreIntegral (h := fun _ => A.threshold) measurable_const measurable_fst
      measurable_snd
  exact A.measurable_observed he.measurable hu s (x := id) measurable_id
    (f := fun x W => ENNReal.ofReal (scoreIntegral A.threshold x W)) hf.ennreal_ofReal

/-- Integrating the observed scores over all ticks is the offset average of the score bill. -/
theorem ArmTest.lintegral_observed_score {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (A : ArmTest E) (s : Search V E) (he : Search.Test A.event)
    (hu : Measurable fun p : ℝ × Placement E => A.speed p.2.word p.1) :
    (∫⁻ x, A.observed s x (ENNReal.ofReal ∘ scoreIntegral A.threshold x) ∂A.timing.base) =
      ∫⁻ b, A.observedScore s b ∂A.timing.offset :=
  lintegral_prod _ (A.measurable_observed_score s he hu).aemeasurable

end Percolation.Influence.Clock
