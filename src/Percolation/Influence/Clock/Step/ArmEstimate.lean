/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.DelayPrice
public import Percolation.Influence.Clock.Step.ScoreBound
public import Percolation.Influence.Clock.Step.CostBound
public import Percolation.Influence.Clock.Step.InteriorScan

/-!
# From one-sided observations to an arm estimate

The comparison of the observed score with the log success ratio is averaged over
histories at their original densities. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset BernoulliCube
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {V E L : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype L]
  [DecidableEq L] {M : Model L V E} {G : Network V E} {a b : V} (nd : ClockNode M G a b)
  (t : Timing) (U : L → Speed E) (h : ℝ) (all : Bool)

namespace ClockNode

/-- The one-sided test for a history of the current node. -/
noncomputable def armTest (z : Bool) (γ : ArmState L V E) : ArmTest E :=
  γ.test G nd.state.eqv (if z then b else a) t (U γ.label) h

/-- Total selected observation score for a fixed arm. -/
noncomputable def scoreBill (z : Bool) : ℝ≥0∞ :=
  ∑ γ : ArmState L V E, ENNReal.ofReal (nd.armDensity z γ) *
    ∫⁻ b₀, (nd.armTest t U h z γ).observedScore (γ.search G nd.state all) b₀ ∂t.offset

/-- The elapsed physical time summed over the histories of one arm. -/
noncomputable def elapsedBill (z : Bool) : ℝ≥0∞ :=
  ∑ γ : ArmState L V E, ENNReal.ofReal (nd.armDensity z γ) *
    ∫⁻ b₀, (nd.armTest t U h z γ).elapsed (γ.search G nd.state all) b₀ ∂t.offset

/-- Success surprise of one arm before observation. -/
noncomputable def initialSurprise (z : Bool) : ℝ :=
  ∑ γ, nd.armWeight z γ * -Real.log (γ.successProb G nd.state (if z then b else a))

/-- Unnormalized success surprise of one arm after observation. -/
noncomputable def finalSurprise (z : Bool) (o : Observation L E) : ℝ :=
  ∑ γ, nd.historyMass o z γ * -Real.log (nd.residualSuccess o z γ)

/-- Expected residual cost of one arm. -/
noncomputable def nextSurprise (z : Bool) : ℝ :=
  ∫ x, nd.finalSurprise z (observe t M nd.state U x) ∂t.law nd.state.rate

omit [DecidableEq V]

/-- The same hazard speed is used when examining either arm. -/
@[simp] theorem armTest_speed (z : Bool) (γ : ArmState L V E) :
    (nd.armTest t U h z γ).speed = U γ.label := rfl

/-- The mean hidden surprise is the average over the two arms. -/
theorem hbar_eq : nd.hbar = (nd.initialSurprise true + nd.initialSurprise false) / 2 := by
  rw [hbar, Fintype.sum_bool]; rfl

end ClockNode

/-- The labels in an exterior history agree with both test ports. Each one-sided loss
is charged only when the corresponding component fails to reach the threshold. -/
structure DelayControl (p : DelayParameters) (miss : Bool → L → ℝ → List (E × ℝ) → ℝ)
    (θ : ℝ) : Prop where
  /-- A positive threshold. -/
  pos : 0 < h
  /-- Every score index is large enough for the uniform exponential moment. -/
  start : ∀ᵐ b₀ ∂t.offset, 6 * 10 ^ 6 ≤ threshIdx h b₀
  /-- A nonnegative tail allowance. -/
  theta : 0 ≤ θ
  /-- Omitted tail length. -/
  tail : ∀ H, t.cut = some H → p.omitTail ≤ θ * H
  /-- The scalar price is measurable. -/
  meas : Measurable p.penalty
  /-- Miss penalties are nonnegative. -/
  posPenalty : ∀ x, 0 ≤ x → 0 ≤ p.penalty x
  /-- The range where transfer is used is measurable. -/
  accept : MeasurableSet {x | p.accepted x}
  /-- Joint measurability of each miss. -/
  measMiss : ∀ z j, Measurable fun x : ℝ × Placement E => miss z j x.1 x.2.word
  /-- On supported contacts the two one-sided misses cover lost operational time. -/
  cover : ∀ᵐ b₀ ∂t.offset, ∀ j, ∀ w : List (E × ℝ),
    (∀ q ∈ w, q.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < nd.state.rate q.1) →
    M.labelEvent G nd.state j (wordOccupied w) → ∀ l, t.active b₀ l →
    1 - U j w l ≤ miss true j l w + miss false j l w
  /-- Loss transfer on every history of positive density. -/
  price : ∀ᵐ b₀ ∂t.offset, ∀ z γ, 0 < nd.armDensity z γ →
    let A := nd.armTest t U h z γ
    let s := γ.search G nd.state all
    A.Promotable s p b₀ ∧ p.Valid A b₀ ∧ A.Credited p s.rate b₀ ∧
      ∀ l, t.active b₀ l → A.Paid s p (miss z γ.label) b₀ l

/-- On a finite horizon one can discard scores above a fixed level; on an infinite
horizon every score must be admitted. -/
inductive TailBound (t : Timing) (p : DelayParameters) : ℝ → Prop
  /-- No discarded scores. -/
  | full (h : ∀ x, p.accepted x) : TailBound t p 0
  /-- Discard a Gaussian tail, uniformly up to the censoring age. -/
  | censored {H R : ℝ} (hH : t.cut = some H) (hR : 0 < R)
      (h : ∀ x, x ≤ R → p.accepted x) : TailBound t p (2 * H / R ^ 2)

end Percolation.Influence.Clock
