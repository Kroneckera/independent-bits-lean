/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Endpoint

/-!
# Reference experiments for the operational clock

Record the speed on marked words. It determines the sampling factor relative to the
reference experiment, including any atom at the censoring age. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Percolation.Influence.Clock

/-- Parameters of the continuous and censored experiments. -/
structure Timing where
  /-- Law of the starting offset. -/
  offset : Measure ℝ
  /-- Reference exponential rate. -/
  alpha : ℝ
  /-- Mean of the operational exponential clock. -/
  budget : ℝ
  /-- Optional maximum duration. -/
  cut : Option ℝ

/-- A speed as a function of the completed word and the physical age. -/
abbrev Speed (E : Type*) := List (E × ℝ) → ℝ → ℝ

variable {L V E : Type*} (t : Timing) (U : Speed E)

/-- Accumulated operational time between `b` and `l`. -/
noncomputable def spent (w : List (E × ℝ)) (b l : ℝ) : ℝ := ∫ r in Set.Ioo b l, U w r

/-- Survival at physical age `l` starting at `b`. -/
noncomputable def survival (w : List (E × ℝ)) (b l : ℝ) : ℝ :=
  Real.exp (-spent U w b l / t.budget)

/-- Density or censoring atom for the clock on this word, measured before division by
the ordinary density. -/
noncomputable def endpointWeight (x : Tick) (w : List (E × ℝ)) : ℝ :=
  if x.2.2 then survival t U w x.1 x.age
  else U w x.age * survival t U w x.1 x.age / t.budget

/-- The reference sample is the independent product of the ordinary tick and the placement. -/
noncomputable def Timing.law [Fintype E] (r : E → ℝ) : Measure (Sample E) :=
  (tickLaw t.offset t.alpha t.cut).prod (placementLaw r)

/-- The exposure can read the terminal age and censoring flag but not the chosen label. -/
abbrev Model (L V E : Type*) := ClockModel L V E (ℝ × Bool × List (E × ℝ))

variable (M : Model L V E) (s : ClockState V E) (speed : L → Speed E)

/-- Exposure and likelihood multipliers attached to a reference sample. -/
noncomputable def observe (x : Sample E) : Observation L E where
  exposure := M.exposure s (x.1.age, x.1.2.2, x.2.word)
  factor j := endpointWeight t (speed j) x.1 x.2.word / refDensity t.alpha x.1

/-- The common reference experiment with a chosen outgoing volume, stopping loss and
upper estimate on the extra logarithmic charge. -/
noncomputable def experiment [Fintype E] (vol loss : Sample E → ℝ)
    (cost : Sample E → L → ℝ) : Experiment L E (Sample E) where
  law := t.law s.rate
  obs := observe t M s speed
  start x := x.1.1
  age x := x.1.age
  volume := vol
  loss := loss
  cost := cost

/-- The reference law does not involve the posterior. -/
@[simp] theorem experiment_law [Fintype E] (vol loss : Sample E → ℝ) (cost : Sample E → L → ℝ) :
    (experiment t M s speed vol loss cost).law = t.law s.rate := rfl

/-- The observation does not involve the volume or cost estimates. -/
@[simp] theorem experiment_obs [Fintype E] (vol loss : Sample E → ℝ) (cost : Sample E → L → ℝ) :
    (experiment t M s speed vol loss cost).obs = observe t M s speed := rfl

/-- At uncensored times the selected density is speed times survival over the mean budget. -/
@[simp] theorem endpointWeight_false (b v : ℝ) (w : List (E × ℝ)) :
    endpointWeight t U (b, v, false) w = U w (b + v) * survival t U w b (b + v) / t.budget := rfl

/-- At censoring the selected mass is the surviving tail. -/
@[simp] theorem endpointWeight_true (b v : ℝ) (w : List (E × ℝ)) :
    endpointWeight t U (b, v, true) w = survival t U w b (b + v) := rfl

end Percolation.Influence.Clock
