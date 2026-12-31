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
# Averaging the early loss and the rare tail over histories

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
/-- The sum of all discarded score payments on one arm depends only on its mean surprise. -/
theorem ClockNode.sum_tail (nd : ClockNode M G a b) (z : Bool) (ht : 0 ≤ τ) :
    (∑ γ : ArmState L V E, ENNReal.ofReal (nd.armDensity z γ) * ENNReal.ofReal
      (τ * (γ.interiorProb nd.state * γ.successProb G nd.state (if z then b else a)) *
        (-Real.log (γ.successProb G nd.state (if z then b else a)) + Real.log 2))) =
      ENNReal.ofReal (τ * (nd.initialSurprise z + Real.log 2)) := by
  have hS1 : ∀ γ : ArmState L V E,
      γ.successProb G nd.state (if z then b else a) ≤ 1 := fun γ =>
    bernProb_le_one (isBias_rateBias nd.rate_nonneg) _
  have hS0 : ∀ γ : ArmState L V E,
      0 ≤ γ.successProb G nd.state (if z then b else a) := fun γ =>
    bernProb_nonneg (isBias_rateBias nd.rate_nonneg) _
  have hL : ∀ γ : ArmState L V E,
      0 ≤ -Real.log (γ.successProb G nd.state (if z then b else a)) + Real.log 2 := by
    intro γ
    have h1 := Real.log_nonpos (hS0 γ) (hS1 γ)
    have h2 := Real.log_pos one_lt_two
    linarith
  have hterm : ∀ γ : ArmState L V E,
      ENNReal.ofReal (nd.armDensity z γ) * ENNReal.ofReal
        (τ * (γ.interiorProb nd.state * γ.successProb G nd.state (if z then b else a)) *
          (-Real.log (γ.successProb G nd.state (if z then b else a)) + Real.log 2)) =
      ENNReal.ofReal (nd.armWeight z γ *
        (τ * (-Real.log (γ.successProb G nd.state (if z then b else a)) + Real.log 2))) := by
    intro γ
    rw [← ENNReal.ofReal_mul (nd.armDensity_nonneg z γ)]
    congr 1
    rw [ClockNode.armWeight]
    ring
  calc _ = ∑ γ : ArmState L V E, ENNReal.ofReal (nd.armWeight z γ *
        (τ * (-Real.log (γ.successProb G nd.state (if z then b else a)) + Real.log 2))) :=
      Finset.sum_congr rfl fun γ _ => hterm γ
    _ = ENNReal.ofReal (∑ γ : ArmState L V E, nd.armWeight z γ *
        (τ * (-Real.log (γ.successProb G nd.state (if z then b else a)) + Real.log 2))) :=
      (ENNReal.ofReal_sum_of_nonneg fun γ _ =>
        mul_nonneg (nd.armWeight_nonneg z γ) (mul_nonneg ht (hL γ))).symm
    _ = ENNReal.ofReal (τ * (nd.initialSurprise z + Real.log 2)) := by
      congr 1
      have key : ∀ γ : ArmState L V E, nd.armWeight z γ *
          (τ * (-Real.log (γ.successProb G nd.state (if z then b else a)) + Real.log 2)) =
          τ * (nd.armWeight z γ * -Real.log (γ.successProb G nd.state (if z then b else a))) +
            (τ * Real.log 2) * nd.armWeight z γ := fun γ => by ring
      rw [Finset.sum_congr rfl fun γ _ => key γ, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, nd.armWeight_sum z, ClockNode.initialSurprise]
      ring

/-- Multiplying a two-sided early-loss bound by a nonnegative armwise density. -/
private theorem ennreal_scale_le {d X I E S O C : ENNReal}
    (hm : 2 * X ≤ I * E + S * O + 2 * C) :
    2 * (d * X) ≤ I * (d * E) + S * (d * O) + 2 * (d * C) := by
  calc 2 * (d * X) = d * (2 * X) := by ring
    _ ≤ d * (I * E + S * O + 2 * C) := by gcongr
    _ = I * (d * E) + S * (d * O) + 2 * (d * C) := by ring

/-- Average over the hidden conditioning data on one arm. -/
theorem Selection.lostBill_le (H : Selection t M nd.state U)
    (ctrl : DelayControl nd t U h all p miss θ) (ht : TailBound t p τ) (z : Bool) :
    2 * nd.lostBill t U h p miss z ≤
      ENNReal.ofReal p.intercept * nd.elapsedBill t U h all z +
      ENNReal.ofReal p.slope * nd.scoreBill t U h all z +
      2 * ENNReal.ofReal (τ * (nd.initialSurprise z + Real.log 2)) := by
  have hC : ∑ γ : ArmState L V E, ENNReal.ofReal (nd.armDensity z γ) *
      ENNReal.ofReal (τ * (γ.interiorProb nd.state *
          γ.successProb G nd.state (if z then b else a)) *
        (-Real.log (γ.successProb G nd.state (if z then b else a)) + Real.log 2)) =
      ENNReal.ofReal (τ * (nd.initialSurprise z + Real.log 2)) := by
    rcases le_or_gt 0 τ with hτ | hτ
    · exact nd.sum_tail z hτ
    · have hI : ∀ γ : ArmState L V E, 0 ≤ γ.interiorProb nd.state := fun γ =>
        bernProb_nonneg (isBias_rateBias nd.rate_nonneg) _
      have hS0 : ∀ γ : ArmState L V E,
          0 ≤ γ.successProb G nd.state (if z then b else a) := fun γ =>
        bernProb_nonneg (isBias_rateBias nd.rate_nonneg) _
      have hS1 : ∀ γ : ArmState L V E,
          γ.successProb G nd.state (if z then b else a) ≤ 1 := fun γ =>
        bernProb_le_one (isBias_rateBias nd.rate_nonneg) _
      have hL : ∀ γ : ArmState L V E,
          0 ≤ -Real.log (γ.successProb G nd.state (if z then b else a)) + Real.log 2 := by
        intro γ
        have h1 := Real.log_nonpos (hS0 γ) (hS1 γ)
        have h2 := Real.log_pos one_lt_two
        linarith
      have hl2 := Real.log_pos one_lt_two
      have hIS : 0 ≤ nd.initialSurprise z := Finset.sum_nonneg fun γ _ =>
        mul_nonneg (nd.armWeight_nonneg z γ) (neg_nonneg.2 (Real.log_nonpos (hS0 γ) (hS1 γ)))
      have hneg : ∀ γ : ArmState L V E,
          τ * (γ.interiorProb nd.state * γ.successProb G nd.state (if z then b else a)) *
            (-Real.log (γ.successProb G nd.state (if z then b else a)) + Real.log 2) ≤ 0 :=
        fun γ => by nlinarith [mul_nonneg (mul_nonneg (hI γ) (hS0 γ)) (hL γ)]
      have hfin : τ * (nd.initialSurprise z + Real.log 2) ≤ 0 := by
        nlinarith [mul_nonneg (neg_nonneg.2 hτ.le) (add_nonneg hIS hl2.le)]
      have hterm : ∀ γ : ArmState L V E, ENNReal.ofReal (nd.armDensity z γ) *
          ENNReal.ofReal (τ * (γ.interiorProb nd.state *
            γ.successProb G nd.state (if z then b else a)) *
            (-Real.log (γ.successProb G nd.state (if z then b else a)) + Real.log 2)) = 0 :=
        fun γ => by rw [ENNReal.ofReal_of_nonpos (hneg γ), mul_zero]
      simp only [hterm, Finset.sum_const_zero]
      rw [ENNReal.ofReal_of_nonpos hfin]
  rw [ClockNode.lostBill, ClockNode.elapsedBill, ClockNode.scoreBill, ← hC]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun γ _ => ?_
  rcases (nd.armDensity_nonneg z γ).eq_or_lt with hz | hγ
  · rw [← hz]
    simp
  · exact ennreal_scale_le (H.mean_early_miss_le ctrl ht hγ)

end Percolation.Influence.Clock
