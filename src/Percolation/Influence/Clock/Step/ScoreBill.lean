/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.ScoreHistory
public import Percolation.Influence.Clock.Step.ScoreTotals
public import Percolation.Influence.Clock.Step.LostBound
public import Percolation.Influence.Clock.Step.AveragePayment

/-!
# The observed score is paid by the drop of surprise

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
/-- Each component of the initial surprise is nonnegative. -/
theorem ClockNode.initialSurprise_nonneg (nd : ClockNode M G a b) (z : Bool) :
    0 ≤ nd.initialSurprise z := by
  unfold ClockNode.initialSurprise
  refine Finset.sum_nonneg fun γ _ => mul_nonneg ?_ ?_
  · exact mul_nonneg (nd.armDensity_nonneg z γ)
      (mul_nonneg (bernProb_nonneg (isBias_rateBias nd.rate_nonneg) _)
        (bernProb_nonneg (isBias_rateBias nd.rate_nonneg) _))
  · exact neg_nonneg.mpr (Real.log_nonpos (bernProb_nonneg (isBias_rateBias nd.rate_nonneg) _)
      (bernProb_le_one (isBias_rateBias nd.rate_nonneg) _))

/-- The initial weight may vanish. In that case its contribution is still bounded by
the nonnegative affine charge. -/
theorem Selected.score_history_le (sel : Selected nd H) (hon : nd.IntegrableOnset t U)
    (all z : Bool) (hh : 0 < h) (hk : ∀ᵐ r ∂t.offset, 6 * 10 ^ 6 ≤ threshIdx h r)
    (γ : ArmState L V E) :
    let q := γ.successProb G nd.state (if z then b else a)
    let f := fun y => nd.historyMass (observe t M nd.state U y) z γ
    ENNReal.ofReal (nd.armDensity z γ) * (∫⁻ b₀, (nd.armTest t U h z γ).observedScore
        (γ.search G nd.state all) b₀ ∂t.offset) +
        ENNReal.ofReal (∫ y, nd.residualCharge t U z γ y ∂t.law nd.state.rate) ≤
      ENNReal.ofReal ((1052 / 1000 + 1 / t.budget) *
        (∫ y, f y * y.1.2.1 ∂t.law nd.state.rate) +
          (Real.log 6 - Real.log q) * nd.armWeight z γ) := by
  intro q f
  have key := H.integral_tickScore h all z γ
  dsimp only at key
  rw [← key]
  rcases (nd.armDensity_nonneg z γ).eq_or_lt with hz | hp
  · rw [nd.tickScore_zero hz.symm t U h all]
    exact zero_le
  · exact sel.tickScore_integral_le hon hp all hh hk

/-- The observed score on one arm, together with its residual surprise, is bounded by
the cost of the observed duration and the original surprise. -/
theorem Selected.scoreBill_le (sel : Selected nd H) (hon : nd.IntegrableOnset t U)
    (all z : Bool) (hh : 0 < h) (hk : ∀ᵐ r ∂t.offset, 6 * 10 ^ 6 ≤ threshIdx h r)
    (vol loss : Sample E → ℝ) (cost : Sample E → L → ℝ) :
    let D := (experiment t M nd.state U vol loss cost).duration nd
    nd.scoreBill t U h all z + ENNReal.ofReal (nd.nextSurprise t U z) ≤
      ENNReal.ofReal ((1052 / 1000 + 1 / t.budget) * D + Real.log 6 + nd.initialSurprise z) := by
  have hb := sum_le_sum (s := univ) fun γ _ => sel.score_history_le hon all z hh hk γ
  dsimp only at hb
  rw [sum_add_distrib, sel.sum_residualCharge z] at hb
  exact hb.trans_eq (sel.sum_historyPayment hon z vol loss cost)

end Percolation.Influence.Clock
