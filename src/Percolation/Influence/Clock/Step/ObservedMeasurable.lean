/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.KernelMeasurable
public import Percolation.Influence.Clock.Step.Completion

/-!
# Measurability of the observed arm statistic

The tick and the wait payment may share an arbitrary parameter, for example an earlier age
at which the waits are scored. The selected density and the survival weight use the same
measurable speed path. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {X V E : Type*} [MeasurableSpace X]

/-- The mark-cube condition of a scan test gives measurability on placements. -/
theorem Search.Test.measurable {F : List (E × ℝ) → ℝ≥0∞} (h : Search.Test F) :
    Measurable fun p : Placement E => F p.word :=
  Placement.measurable_iff.mpr h.meas

namespace ArmTest

variable (A : ArmTest E)
  (he : Measurable fun p : Placement E => A.event p.word)
  (hu : Measurable fun p : ℝ × Placement E => A.speed p.2.word p.1)

include he hu

/-- Joint measurability of the selected test in the tick and the completed placement. -/
theorem measurable_selected : Measurable fun p : Sample E => A.selected p.1 p.2.word :=
  (he.comp measurable_snd).mul
    (measurable_endpointWeight_of_measurable_speed A.timing hu).ennreal_ofReal

/-- Both age limits and the placement may vary in the survival test. -/
theorem measurable_alive {b l : X → ℝ} {w : X → Placement E} (hb : Measurable b)
    (hl : Measurable l) (hw : Measurable w) :
    Measurable fun x => A.alive (b x) (l x) (w x).word := by
  have hs := measurable_spent_of_measurable_speed hu hw hb hl
  exact (he.comp hw).mul (hs.neg.div_const A.timing.budget).exp.ennreal_ofReal

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (s : Search V E)
  {x : X → Tick} {f : X → (ℕ → ℝ) → ℝ≥0∞}

/-- The budget of the observed scan can be set at an earlier age, independently of the
endpoint used to select the completion and split the marks. -/
theorem measurable_mean_restore_selected (hx : Measurable x) {k : X → ℕ} (hk : Measurable k)
    (hf : Measurable (Function.uncurry f)) :
    Measurable fun a =>
      let u := Real.exp (-(x a).age)
      s.mean (1 - u) (k a) (s.restore u (A.selected (x a))) (f a) := by
  have hsplit : Measurable fun a => Real.exp (-(x a).age) := (Tick.measurable_age.comp hx).neg.exp
  have hsel : Measurable fun p : X × Placement E => A.selected (x p.1) p.2.word :=
    (A.measurable_selected he hu).comp ((hx.comp measurable_fst).prodMk measurable_snd)
  have hr := s.measurable_restore (F := fun a => A.selected (x a)) hsplit
    (Placement.measurable_prod_iff.mp hsel)
  exact s.measurable_mean (measurable_const.sub hsplit) hk hr hf

/-- The observed statistic is jointly measurable in any parameters of the tick and payment,
including at nonpositive ages. -/
theorem measurable_observed (hx : Measurable x) (hf : Measurable (Function.uncurry f)) :
    Measurable fun a => A.observed s (x a) (f a) :=
  A.measurable_mean_restore_selected he hu s hx
    ((measurable_threshIdx A.threshold).comp (Tick.measurable_age.comp hx)) hf

/-- A jointly measurable accumulated score gives a measurable duration average at every
offset, for both the continuous and the censored clock. -/
theorem measurable_observedScore
    (hf : Measurable fun p : Tick × (ℕ → ℝ) => scoreIntegral A.threshold p.1 p.2) :
    Measurable (A.observedScore s) := by
  have hm := A.measurable_observed he hu s (x := id) measurable_id
    (f := fun x W => ENNReal.ofReal (scoreIntegral A.threshold x W)) hf.ennreal_ofReal
  exact hm.lintegral_prod_right' (ν := durationBase A.timing.cut)

end ArmTest
end Percolation.Influence.Clock
