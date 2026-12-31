/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.ArmSurprise
public import Percolation.Influence.Clock.Step.ScoreTime
public import Percolation.Influence.Clock.Step.ElapsedHistory

/-!
# Posterior form of the observed score comparison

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

/-- Residual charge of a single history on the reference experiment. -/
noncomputable def ClockNode.residualCharge (nd : ClockNode M G a b) (t : Timing)
    (U : L → Speed E) (z : Bool) (γ : ArmState L V E) (x : Sample E) : ℝ :=
  let o := observe t M nd.state U x
  nd.historyMass o z γ * -Real.log (nd.residualSuccess o z γ)

/-- Unconditional score cost of one history at one tick. -/
noncomputable def ClockNode.tickScore (nd : ClockNode M G a b) (t : Timing) (U : L → Speed E)
    (h : ℝ) (all z : Bool) (γ : ArmState L V E) (x : Tick) : ℝ≥0∞ :=
  ENNReal.ofReal (nd.armDensity z γ) * (nd.armTest t U h z γ).observed
    (γ.search G nd.state all) x (ENNReal.ofReal ∘ scoreIntegral h x)

/-- Lift an observed nonnegative test to the duration base measure. -/
noncomputable def baseCharge (t : Timing) (r : E → ℝ) (f : Sample E → ℝ) (x : Tick) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal (refDensity t.alpha x * f (x,q)) ∂placementLaw r

omit [DecidableEq V] in
/-- The conditional surprise on a placement is exactly the observed surprise charge. -/
theorem Selection.baseCharge_surprise (H : Selection t M nd.state U) (z : Bool)
    (γ : ArmState L V E) (x : Tick) :
    let g := endpointWeight t (U γ.label) x
    let d := fun w => M.exposure nd.state (x.age, x.2.2, w)
    let P := fun ω => γ.Interior ω ∧ γ.Success G nd.state.eqv (if z then b else a) ω
    baseCharge t nd.state.rate (nd.residualCharge t U z γ) x =
      ENNReal.ofReal (nd.armDensity z γ) * poissonLIntegral nd.state.rate fun w => ENNReal.ofReal
        (g w * conditionalTest nd.state (d w) P *
          -Real.log (nd.residualSuccess (observe t M nd.state U (x, Placement.ofWord w)) z γ)) := by
  intro g d P
  have hD := refDensity_pos H.alpha x
  have hA := nd.armDensity_nonneg z γ
  unfold baseCharge
  rw [← poissonLIntegral_const_mul _ ENNReal.ofReal_ne_top, ← lintegral_placementLaw_word]
  refine lintegral_congr fun q => ?_
  dsimp only [ClockNode.residualCharge]
  rw [nd.historyMass_eq_bernProb, Placement.ofWord_word, ← ENNReal.ofReal_mul hA]
  congr 1
  simp only [g, d, P, observe, ClockNode.residual, Exposure.child, conditionalTest]
  field_simp

omit [DecidableEq V] in
/-- Rewrite the original joint mass as its observed conditional expectation. -/
theorem Selection.baseCharge_history (H : Selection t M nd.state U) (h : ℝ) (z : Bool)
    (γ : ArmState L V E) :
    ∀ᵐ x ∂t.base, baseCharge t nd.state.rate
      (fun y => nd.historyMass (observe t M nd.state U y) z γ) x =
        ENNReal.ofReal (nd.armDensity z γ) *
          poissonLIntegral nd.state.rate ((nd.armTest t U h z γ).selected x) := by
  filter_upwards [H.historyMass_completion z γ] with x hx
  dsimp only [baseCharge]
  rw [hx, ← poissonLIntegral_const_mul _ ENNReal.ofReal_ne_top, ← lintegral_placementLaw_word]
  refine lintegral_congr fun p => ?_
  dsimp only [ClockNode.armTest, ArmTest.selected, ArmState.test]
  by_cases hP : γ.Interior (wordOccupied p.word) ∧
      γ.Success G nd.state.eqv (if z then b else a) (wordOccupied p.word)
  · simp [ArmState.jointTest, hP]
  · simp [ArmState.jointTest, hP]

/-- The duration coordinate of a point of the window is nonnegative. -/
private theorem inWindow_snd_nonneg {cut : Option ℝ} (hc : ∀ H, cut = some H → 0 ≤ H)
    {b : ℝ} {d : ℝ × Bool} (hd : InWindow cut (b, d)) : 0 ≤ d.1 := by
  cases cut with
  | none =>
    change 0 < d.1 ∧ d.2 = false at hd
    exact hd.1.le
  | some H =>
    change (d.1 ∈ Set.Ioo 0 H ∧ d.2 = false) ∨ (d.1 = H ∧ d.2 = true) at hd
    rcases hd with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1.1.le
    · rw [h1]
      exact hc H rfl

/-- Posterior form of the fixed-time comparison, ready to be integrated. -/
theorem Selection.tickScore_le (H : Selection t M nd.state U) (hγ : 0 < nd.armDensity z γ)
    (all : Bool) (hh : 0 < h) (hk : ∀ᵐ r ∂t.offset, 6 * 10 ^ 6 ≤ threshIdx h r) :
    let q := γ.successProb G nd.state (if z then b else a)
    let f := fun y => nd.historyMass (observe t M nd.state U y) z γ
    ∀ᵐ x ∂t.base, nd.tickScore t U h all z γ x +
      baseCharge t nd.state.rate (nd.residualCharge t U z γ) x + baseCharge t nd.state.rate f x ≤
      ENNReal.ofReal ((1052 / 1000 + 1 / t.budget) * x.2.1 + Real.log 6 - Real.log q) *
        baseCharge t nd.state.rate f x + ENNReal.ofReal (nd.armWeight z γ) *
          ENNReal.ofReal (t.envelope x) := by
  intro q f
  dsimp only [q, f]
  have hfst : ∀ᵐ x ∂t.base, 0 < x.1 := Measure.quasiMeasurePreserving_fst.ae H.start
  have hkfst : ∀ᵐ x ∂t.base, 6 * 10 ^ 6 ≤ threshIdx h x.1 :=
    Measure.quasiMeasurePreserving_fst.ae hk
  have hdur : ∀ᵐ x ∂t.base, ∀ b : ℝ, InWindow t.cut (b, x.2) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_durationBase t.cut)
  filter_upwards [hfst, hkfst, hdur, H.fresh, H.ae_keep_nonneg nd.rate_nonneg,
    H.baseCharge_history h z γ] with x hx0 hk0 hdx hfr hkeep hhist
  have hS := H.baseCharge_surprise z γ x
  dsimp only at hS
  have hd0 : 0 ≤ x.2.1 := inWindow_snd_nonneg H.cut (hdx x.1)
  have hxl : x.1 ≤ Tick.age x := by
    unfold Tick.age
    linarith
  have I := H.observed_score_entropy_le hγ all hx0 hxl hh hk0 (hfr γ.label).1 hkeep
  dsimp only at I
  have hA := nd.armDensity_nonneg z γ
  have hW := nd.armWeight_nonneg z γ
  have hT : ENNReal.ofReal (nd.armDensity z γ) * ENNReal.ofReal
      (γ.successProb G nd.state (if z then b else a) * γ.interiorProb nd.state *
        (if x.2.2 then 1 else 1 / t.budget) * Real.exp (-x.2.1 / t.budget)) =
      ENNReal.ofReal (nd.armWeight z γ) * ENNReal.ofReal (t.envelope x) := by
    rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hW]
    congr 1
    unfold ClockNode.armWeight Timing.envelope
    ring
  have J := mul_le_mul_of_nonneg_left I
    (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (nd.armDensity z γ))
  rw [hS, hhist]
  unfold ClockNode.tickScore ClockNode.armTest
  refine le_trans (le_of_eq (by ring)) (le_trans J (le_of_eq ?_))
  rw [mul_add, hT]
  ring

end Percolation.Influence.Clock
