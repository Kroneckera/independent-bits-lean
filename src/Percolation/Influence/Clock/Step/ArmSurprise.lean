/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.ArmEstimate
public import Percolation.Influence.Clock.Step.ScoreEntropy

/-!
# Residual surprise as two arm integrals

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {L V E : Type*} [Fintype L] [DecidableEq L] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {G : Network V E} {a b : V} {M : Model L V E}
  {nd : ClockNode M G a b} {t : Timing} {U : L → Speed E} {H : Selection t M nd.state U}

variable (sel : Selected nd H) (vol loss : Sample E → ℝ) (cost : Sample E → L → ℝ)

omit [DecidableEq V]
include sel

/-- Each arm contributes an integrable conditional surprise. -/
theorem Selected.integrable_finalSurprise (z : Bool) :
    Integrable (fun x => nd.finalSurprise z (observe t M nd.state U x)) (t.law nd.state.rate) := by
  have hn := sel.normalized (fun _ => 0) (fun _ => 0) (fun _ _ => 0)
  unfold ClockNode.finalSurprise
  exact integrable_finsetSum _ fun γ _ =>
    ClockNode.integrable_history_surprise sel.admissible (hn.intHistory z γ) (hn.intInterior z γ)

/-- Each contribution to the residual surprise is nonnegative. -/
theorem Selected.nextSurprise_nonneg (z : Bool) : 0 ≤ nd.nextSurprise t U z := by
  unfold ClockNode.nextSurprise
  refine integral_nonneg_of_ae ?_
  filter_upwards [sel.admissible] with x hx
  unfold ClockNode.finalSurprise
  exact sum_nonneg fun γ _ => mul_nonneg (hx.historyMass_nonneg z γ)
    (neg_nonneg.mpr (Real.log_nonpos (hx.residualSuccess_mem_Icc z γ).1
      (hx.residualSuccess_mem_Icc z γ).2))

/-- The residual surprise is the average of the two arm charges. -/
theorem Selected.remaining_eq :
    (experiment t M nd.state U vol loss cost).remaining nd =
      (nd.nextSurprise t U true + nd.nextSurprise t U false) / 2 := by
  rw [Experiment.remaining, experiment_law, experiment_obs, ClockNode.nextSurprise,
    ClockNode.nextSurprise, ← integral_add (sel.integrable_finalSurprise true)
      (sel.integrable_finalSurprise false)]
  simp only [ClockNode.surpriseMass, ClockNode.finalSurprise, Fintype.sum_bool]
  rw [integral_div]

end Percolation.Influence.Clock
