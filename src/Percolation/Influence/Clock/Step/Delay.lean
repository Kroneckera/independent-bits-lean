/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.ScoreBill
public import Percolation.Influence.Clock.Step.LossBill
public import Percolation.Influence.Clock.Step.DelayAlgebra

/-!
# Charging the observed cost of both arms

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

/-- Nonnegativity of the affine score allowance. -/
private theorem score_allowance_nonneg {D w I : ℝ} (hd : 0 ≤ D) (hw : 0 < w) (hi : 0 ≤ I) :
    0 ≤ (1052 / 1000 + 1 / w) * D + Real.log 6 + I := by
  have hw' : 0 ≤ 1 / w := (one_div_pos.mpr hw).le
  have h1 : 0 ≤ 1052 / 1000 + 1 / w := by linarith
  have h2 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  exact add_nonneg (add_nonneg (mul_nonneg h1 hd) h2) hi

/-- Bound the loss on one side in real arithmetic, retaining the posterior surprise. -/
theorem Selected.lostBill_toReal_le (sel : Selected nd H) (hon : nd.IntegrableOnset t U)
    (ctrl : DelayControl nd t U h all p miss θ) (ht : TailBound t p τ)
    (ha : 0 ≤ p.intercept) (hc : 0 ≤ p.slope) (z : Bool)
    (vol loss : Sample E → ℝ) (cost : Sample E → L → ℝ) :
    let D := (experiment t M nd.state U vol loss cost).duration nd
    let g := nd.lostBill t U h p miss z
    g ≠ ⊤ ∧ 2 * g.toReal ≤ p.intercept * D + p.slope *
      ((1052 / 1000 + 1 / t.budget) * D + Real.log 6 + nd.initialSurprise z -
        nd.nextSurprise t U z) +
      2 * (τ * (nd.initialSurprise z + Real.log 2)) := by
  intro D g
  have hw : 0 < t.budget := zero_lt_one.trans_le H.budget
  have hτ : 0 ≤ τ := ht.nonneg H.cut
  have hl2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  have hL := H.lostBill_le ctrl ht z
  rw [sel.elapsedBill_eq h all z hon vol loss cost] at hL
  have hS : nd.scoreBill t U h all z + ENNReal.ofReal (nd.nextSurprise t U z) ≤
      ENNReal.ofReal ((1052 / 1000 + 1 / t.budget) * D + Real.log 6 + nd.initialSurprise z) :=
    sel.scoreBill_le hon all z ctrl.pos ctrl.start vol loss cost
  have hd : 0 ≤ (1052 / 1000 + 1 / t.budget) * D + Real.log 6 + nd.initialSurprise z :=
    score_allowance_nonneg (sel.duration_nonneg vol loss cost) hw (nd.initialSurprise_nonneg z)
  obtain ⟨hs, hsr⟩ := score_real_le hd (sel.nextSurprise_nonneg z) hS
  have hR : 0 ≤ τ * (nd.initialSurprise z + Real.log 2) :=
    mul_nonneg hτ (add_nonneg (nd.initialSurprise_nonneg z) hl2)
  obtain ⟨hg, hreal⟩ := loss_real_le ha hc (sel.duration_nonneg vol loss cost) hR hs hL
  refine ⟨hg, ?_⟩
  calc 2 * g.toReal ≤ p.intercept * D + p.slope * (nd.scoreBill t U h all z).toReal +
        2 * (τ * (nd.initialSurprise z + Real.log 2)) := hreal
    _ ≤ p.intercept * D + p.slope * ((1052 / 1000 + 1 / t.budget) * D + Real.log 6 +
        nd.initialSurprise z - nd.nextSurprise t U z) +
        2 * (τ * (nd.initialSurprise z + Real.log 2)) := by
      gcongr
      linarith

/-- The physical duration is bounded by the budget and the information consumed in one step.
Both finite and infinite horizons use the same comparison. -/
theorem Selected.arm_delay (sel : Selected nd H) (hon : nd.IntegrableOnset t U)
    (ctrl : DelayControl nd t U h all p miss θ) (ht : TailBound t p τ)
    (ha : 0 ≤ p.intercept) (hc : 0 ≤ p.slope)
    (vol loss : Sample E → ℝ) (cost : Sample E → L → ℝ) :
    let P := experiment t M nd.state U vol loss cost
    let D := P.duration nd
    D ≤ t.budget + (p.intercept + θ) * D + p.slope *
      ((1052 / 1000 + 1 / t.budget) * D + (nd.hbar - P.remaining nd) + Real.log 6) +
      2 * τ * (nd.hbar + Real.log 2) := by
  exact two_arm_delay (sel.duration_nonneg vol loss cost) (zero_lt_one.trans_le H.budget)
    ctrl.theta nd.hbar_eq (sel.remaining_eq vol loss cost)
    (sel.duration_le_lostBill hon ctrl vol loss cost)
    (fun z => sel.lostBill_toReal_le hon ctrl ht ha hc z vol loss cost)

end Percolation.Influence.Clock
