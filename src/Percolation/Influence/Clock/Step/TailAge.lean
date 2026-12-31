/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.TailKernel
public import Percolation.Influence.Clock.Step.EarlyLoss
public import Percolation.Influence.Clock.Step.AgeTransfer
public import Percolation.Influence.Clock.Step.ElapsedHistory

/-!
# The discarded part of the retiming payment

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
/-- Probability of the event tested by an arm of positive density. -/
theorem ClockNode.armTest_mass (nd : ClockNode M G a b) (t : Timing) (U : L → Speed E)
    (h : ℝ) (hγ : 0 < nd.armDensity z γ) :
    poissonLIntegral nd.state.rate (nd.armTest t U h z γ).event =
      ENNReal.ofReal (γ.interiorProb nd.state * γ.successProb G nd.state (if z then b else a)) := by
  classical
  have hc := nd.compatible z γ hγ
  have hev : (nd.armTest t U h z γ).event = fun w =>
      ENNReal.ofReal ((({ω : E → Bool | γ.Interior ω ∧
        γ.Success G nd.state.eqv (if z then b else a) ω}).indicator (1 : (E → Bool) → ℝ))
          (wordOccupied w)) := by
    funext w
    unfold ClockNode.armTest ArmState.test ArmState.jointTest
    by_cases hw : γ.Interior (wordOccupied w) ∧
        γ.Success G nd.state.eqv (if z then b else a) (wordOccupied w) <;>
      simp [hw]
  rw [hev, poissonLIntegral_occupied_eq_bernExp (Ψ := ({ω : E → Bool | γ.Interior ω ∧
      γ.Success G nd.state.eqv (if z then b else a) ω}).indicator (1 : (E → Bool) → ℝ))
    nd.rate_nonneg (fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω),
    ← γ.prob_inter G nd.state (if z then b else a) hc.closed hc.positive]
  rfl

/-- The kernel of a successful arm is bounded by the mass of its interior requirements. -/
theorem ClockNode.armTest_kernel_le (nd : ClockNode M G a b) (t : Timing) (U : L → Speed E)
    (h : ℝ) (hγ : 0 < nd.armDensity z γ) (k : ℕ) (all : Bool) :
    ∀ᵐ W ∂expSeqLaw 1, (γ.search G nd.state all).kernel 1 k (nd.armTest t U h z γ).event W ≤
      ENNReal.ofReal (γ.interiorProb nd.state) := by
  have hc := nd.compatible z γ hγ
  have hle : ∀ w, (nd.armTest t U h z γ).event w ≤ γ.interiorTest w := by
    intro w
    unfold ClockNode.armTest ArmState.test ArmState.jointTest ArmState.interiorTest
    by_cases hI : γ.Interior (wordOccupied w) <;>
      by_cases hS : γ.Success G nd.state.eqv (if z then b else a) (wordOccupied w) <;>
      simp [hI, hS]
  filter_upwards [γ.kernel_interiorTest_ae G nd.state all k nd.rate_nonneg hc.closed hc.positive]
    with W hW
  exact ((γ.search G nd.state all).kernel_mono 1 k hle W).trans hW.le

omit [DecidableEq V] in
/-- The successful survival weight is bounded by the joint test at each age. -/
theorem Selection.alive_le_event (H : Selection t M nd.state U) (z : Bool)
    (γ : ArmState L V E) (h b₀ l : ℝ) (w : List (E × ℝ)) :
    (nd.armTest t U h z γ).alive b₀ l w ≤ (nd.armTest t U h z γ).event w := by
  have hn : 0 ≤ spent (U γ.label) w b₀ l := integral_nonneg fun r => (H.bounds γ.label w r).1
  have hs : survival t (U γ.label) w b₀ l ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn)
      (zero_le_one.trans H.budget))
  unfold ArmTest.alive
  exact mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.mpr hs)

/-- The per-age Gaussian tail comparison for a censored arm. -/
theorem Selection.mean_rejected_le (H : Selection t M nd.state U) (hγ : 0 < nd.armDensity z γ)
    (all : Bool) {R : ℝ} (hR : 0 < R) (ha : ∀ x, x ≤ R → p.accepted x)
    (b₀ l : ℝ) (hk : 1 ≤ threshIdx h l) :
    let q := γ.successProb G nd.state (if z then b else a)
    let A := nd.armTest t U h z γ
    let s := γ.search G nd.state all
    open scoped Classical in
    s.mean 1 (threshIdx h l) (A.alive b₀ l)
      (fun W => if p.accepted (score h l W) then 0 else 1) ≤
      ENNReal.ofReal (2 * (γ.interiorProb nd.state * q) * (-Real.log q + Real.log 2) / R ^ 2) := by
  classical
  intro q A s
  have hF : Search.Test (nd.armTest t U h z γ).event :=
    γ.test_jointTest G nd.state.eqv (if z then b else a)
  have hb : ∀ᵐ W ∂expSeqLaw 1, s.kernel 1 (threshIdx h l) (nd.armTest t U h z γ).event W ≤
      ENNReal.ofReal (γ.interiorProb nd.state) :=
    nd.armTest_kernel_le t U h hγ (threshIdx h l) all
  have he := nd.armTest_mass t U h hγ
  have hq : q ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨bernProb_nonneg (isBias_rateBias nd.rate_nonneg) _,
      bernProb_le_one (isBias_rateBias nd.rate_nonneg) _⟩
  have hm : 0 ≤ γ.interiorProb nd.state :=
    bernProb_nonneg (isBias_rateBias nd.rate_nonneg) _
  have hf : ∀ W, (if p.accepted (score h l W) then (0 : ℝ≥0∞) else 1) ≤
      if score h l W ≤ R then 0 else 1 := by
    intro W
    by_cases hS : score h l W ≤ R
    · simp [hS, ha _ hS]
    · simp only [hS, ↓reduceIte]
      split_ifs <;> simp
  have step : s.mean 1 (threshIdx h l) (A.alive b₀ l)
      (fun W => if p.accepted (score h l W) then 0 else 1) ≤
      s.mean 1 (threshIdx h l) (nd.armTest t U h z γ).event
        (fun W => if score h l W ≤ R then 0 else 1) := by
    unfold Search.mean
    refine lintegral_mono fun W => mul_le_mul' (hf W) ?_
    exact s.kernel_mono 1 _ (fun w => H.alive_le_event z γ h b₀ l w) W
  exact step.trans (s.mean_large_score_le hR hk hF (fun e => nd.rate_nonneg e) hm hq hb he)

end Percolation.Influence.Clock
