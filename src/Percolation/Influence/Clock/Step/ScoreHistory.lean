/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.ScoreCharge
public import Percolation.Influence.Clock.Step.ScoreSplit

/-!
# Charging the score of a single history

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

/-- Integrating the one-tick score inequality cancels the mass against the normalized
exponential envelope. -/
theorem Selected.tickScore_integral_le (sel : Selected nd H) (hon : nd.IntegrableOnset t U)
    (hγ : 0 < nd.armDensity z γ) (all : Bool) (hh : 0 < h)
    (hk : ∀ᵐ r ∂t.offset, 6 * 10 ^ 6 ≤ threshIdx h r) :
    let q := γ.successProb G nd.state (if z then b else a)
    let f := fun y => nd.historyMass (observe t M nd.state U y) z γ
    (∫⁻ x, nd.tickScore t U h all z γ x ∂t.base) +
        ENNReal.ofReal (∫ y, nd.residualCharge t U z γ y ∂t.law nd.state.rate) ≤
      ENNReal.ofReal ((1052 / 1000 + 1 / t.budget) *
        (∫ y, f y * y.1.2.1 ∂t.law nd.state.rate) +
          (Real.log 6 - Real.log q) * nd.armWeight z γ) := by
  intro q f
  have hw : 0 < t.budget := lt_of_lt_of_le one_pos H.budget
  have hA : 0 ≤ 1052 / 1000 + 1 / t.budget := by
    have := one_div_pos.mpr hw
    linarith
  have hq0 : 0 ≤ q := bernProb_nonneg (isBias_rateBias nd.rate_nonneg) _
  have hq1 : q ≤ 1 := bernProb_le_one (isBias_rateBias nd.rate_nonneg) _
  have hB : 0 ≤ Real.log 6 - Real.log q := by
    have h1 := Real.log_nonpos hq0 hq1
    have h2 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    linarith
  have hmeasT : Measurable (nd.tickScore t U h all z γ) := H.measurable_tickScore h all z γ
  have hmeasR : Measurable fun x => baseCharge t nd.state.rate (nd.residualCharge t U z γ) x :=
    measurable_baseCharge t nd.rate_nonneg (H.measurable_residualCharge z γ)
  have henv : Measurable fun x : Tick => ENNReal.ofReal (t.envelope x) := by
    simp only [Timing.envelope_eq]
    exact (measurable_refDensity _).ennreal_ofReal
  have hmeasTR : Measurable fun x =>
      nd.tickScore t U h all z γ x + baseCharge t nd.state.rate (nd.residualCharge t U z γ) x :=
    hmeasT.add hmeasR
  have hbR : ∫⁻ x, baseCharge t nd.state.rate (nd.residualCharge t U z γ) x ∂t.base =
      ENNReal.ofReal (∫ y, nd.residualCharge t U z γ y ∂t.law nd.state.rate) :=
    sel.baseCharge_residual z γ
  have hbf : ∫⁻ x, baseCharge t nd.state.rate f x ∂t.base = ENNReal.ofReal (nd.armWeight z γ) :=
    sel.baseCharge_mass z γ
  have haff : ∫⁻ x, ENNReal.ofReal ((1052 / 1000 + 1 / t.budget) * x.2.1 +
      (Real.log 6 - Real.log q)) * baseCharge t nd.state.rate f x ∂t.base =
      ENNReal.ofReal ((1052 / 1000 + 1 / t.budget) *
        (∫ y, f y * y.1.2.1 ∂t.law nd.state.rate) + (Real.log 6 - Real.log q) * nd.armWeight z γ) :=
    sel.affine_history hA hB (sel.integrable_history_duration hon z γ)
  have hE : ∫⁻ x, ENNReal.ofReal (nd.armWeight z γ) * ENNReal.ofReal (t.envelope x) ∂t.base =
      ENNReal.ofReal (nd.armWeight z γ) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      Timing.lintegral_envelope (t := t) H.prob hw H.cut, mul_one]
  have hmain := H.tickScore_le hγ all hh hk
  dsimp only at hmain
  have hpt : ∀ᵐ x ∂t.base, nd.tickScore t U h all z γ x +
      baseCharge t nd.state.rate (nd.residualCharge t U z γ) x + baseCharge t nd.state.rate f x ≤
      ENNReal.ofReal ((1052 / 1000 + 1 / t.budget) * x.2.1 +
        (Real.log 6 - Real.log q)) * baseCharge t nd.state.rate f x +
        ENNReal.ofReal (nd.armWeight z γ) * ENNReal.ofReal (t.envelope x) := by
    filter_upwards [hmain] with x hx
    rw [add_sub_assoc] at hx
    exact hx
  have hint := lintegral_mono_ae hpt
  rw [lintegral_add_left hmeasTR, lintegral_add_left hmeasT,
    lintegral_add_right _ (henv.const_mul _), hbR, hbf, haff, hE] at hint
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hint

/-- At a history of zero density both the observed score and the residual charge vanish. -/
theorem ClockNode.tickScore_zero (nd : ClockNode M G a b) (hz : nd.armDensity z γ = 0)
    (t : Timing) (U : L → Speed E) (h : ℝ) (all : Bool) :
    (∫⁻ x, nd.tickScore t U h all z γ x ∂t.base) +
        ENNReal.ofReal (∫ y, nd.residualCharge t U z γ y ∂t.law nd.state.rate) = 0 := by
  have hI : ∀ x : Sample E, nd.interiorMass (observe t M nd.state U x) z γ = 0 := by
    intro x
    unfold ClockNode.interiorMass
    split_ifs <;> simp [hz]
  have hres : ∀ x : Sample E, nd.residualCharge t U z γ x = 0 := by
    intro x
    simp only [ClockNode.residualCharge, ClockNode.historyMass, hI x, zero_mul]
  simp only [ClockNode.tickScore, hz, ENNReal.ofReal_zero, zero_mul, lintegral_zero, hres,
    integral_zero, add_zero]

end Percolation.Influence.Clock
