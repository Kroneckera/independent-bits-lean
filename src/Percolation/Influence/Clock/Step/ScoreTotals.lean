/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.ScoreCharge
public import Percolation.Influence.Clock.Step.ScoreSplit

/-!
# Summing the affine charges on the two arms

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

omit [DecidableEq V]

/-- The age terms in the summed comparison are nonnegative. -/
theorem Selected.historyPayment_nonneg (sel : Selected nd H) (z : Bool) (γ : ArmState L V E) :
    let q := γ.successProb G nd.state (if z then b else a)
    let f := fun y => nd.historyMass (observe t M nd.state U y) z γ
    0 ≤ (1052 / 1000 + 1 / t.budget) * (∫ y, f y * y.1.2.1 ∂t.law nd.state.rate) +
      (Real.log 6 - Real.log q) * nd.armWeight z γ := by
  intro q f
  have hb : 0 < 1 / t.budget := one_div_pos.mpr (zero_lt_one.trans_le H.budget)
  have hC : 0 ≤ 1052 / 1000 + 1 / t.budget := by linarith
  have hD : 0 ≤ ∫ y, f y * y.1.2.1 ∂t.law nd.state.rate := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [sel.admissible, t.ae_law nd.rate_nonneg] with x hx hy
    exact mul_nonneg (hx.historyMass_nonneg z γ) (hy.1.duration_nonneg H.cut)
  have hq0 : 0 ≤ q := bernProb_nonneg (isBias_rateBias nd.rate_nonneg) _
  have hq1 : q ≤ 1 := bernProb_le_one (isBias_rateBias nd.rate_nonneg) _
  have hL : 0 ≤ Real.log 6 - Real.log q := by
    have h1 : Real.log q ≤ 0 := Real.log_nonpos hq0 hq1
    have h2 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    linarith
  exact add_nonneg (mul_nonneg hC hD) (mul_nonneg hL (nd.armWeight_nonneg z γ))

/-- Summed residual log charges are the arm's expected surprise after observation. -/
theorem Selected.sum_residualCharge (sel : Selected nd H) (z : Bool) :
    ∑ γ, ENNReal.ofReal (∫ y, nd.residualCharge t U z γ y ∂t.law nd.state.rate) =
      ENNReal.ofReal (nd.nextSurprise t U z) := by
  have hn := sel.normalized (fun _ => 0) (fun _ => 0) (fun _ _ => 0)
  have hint : ∀ γ : ArmState L V E, Integrable (nd.residualCharge t U z γ)
      (t.law nd.state.rate) :=
    fun γ => ClockNode.integrable_history_surprise sel.admissible (hn.intHistory z γ)
      (hn.intInterior z γ)
  have hnn : ∀ γ : ArmState L V E, 0 ≤ ∫ y, nd.residualCharge t U z γ y ∂t.law nd.state.rate :=
    fun γ => integral_nonneg_of_ae <| sel.admissible.mono fun x hx =>
      mul_nonneg (hx.historyMass_nonneg z γ)
        (neg_nonneg.mpr (Real.log_nonpos (hx.residualSuccess_mem_Icc z γ).1
          (hx.residualSuccess_mem_Icc z γ).2))
  rw [← ENNReal.ofReal_sum_of_nonneg fun γ _ => hnn γ]
  congr 1
  unfold ClockNode.nextSurprise
  rw [← integral_finsetSum Finset.univ fun γ _ => hint γ]
  rfl

/-- The sum of the one-history payments depends only on duration and initial surprise. -/
theorem Selected.sum_historyPayment (sel : Selected nd H) (hon : nd.IntegrableOnset t U)
    (z : Bool) (vol loss : Sample E → ℝ) (cost : Sample E → L → ℝ) :
    let D := (experiment t M nd.state U vol loss cost).duration nd
    (∑ γ : ArmState L V E, ENNReal.ofReal ((1052 / 1000 + 1 / t.budget) *
      (∫ y, nd.historyMass (observe t M nd.state U y) z γ * y.1.2.1 ∂t.law nd.state.rate) +
      (Real.log 6 - Real.log (γ.successProb G nd.state (if z then b else a))) * nd.armWeight z γ)) =
      ENNReal.ofReal ((1052 / 1000 + 1 / t.budget) * D + Real.log 6 + nd.initialSurprise z) := by
  dsimp only
  have hD : ∑ γ : ArmState L V E, ∫ y, nd.historyMass (observe t M nd.state U y) z γ * y.1.2.1
      ∂t.law nd.state.rate = (experiment t M nd.state U vol loss cost).duration nd := by
    rw [← integral_finsetSum (f := fun γ y => nd.historyMass (observe t M nd.state U y) z γ *
      y.1.2.1) Finset.univ fun γ _ => sel.integrable_history_duration hon z γ,
      experiment_duration]
    refine integral_congr_ae ?_
    filter_upwards [sel.admissible] with x hx
    rw [← sum_mul, hx.historyMass_sum z]
  have hS : ∑ γ : ArmState L V E, (Real.log 6 -
      Real.log (γ.successProb G nd.state (if z then b else a))) * nd.armWeight z γ =
      Real.log 6 + nd.initialSurprise z := by
    have h1 : ∑ γ : ArmState L V E, (Real.log 6 -
        Real.log (γ.successProb G nd.state (if z then b else a))) * nd.armWeight z γ =
        Real.log 6 * ∑ γ : ArmState L V E, nd.armWeight z γ + ∑ γ : ArmState L V E,
          nd.armWeight z γ * -Real.log (γ.successProb G nd.state (if z then b else a)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun γ _ => by ring
    rw [h1, nd.armWeight_sum z, mul_one, ClockNode.initialSurprise]
  rw [← ENNReal.ofReal_sum_of_nonneg fun γ _ => sel.historyPayment_nonneg z γ]
  congr 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hD, hS]
  ring

end Percolation.Influence.Clock
