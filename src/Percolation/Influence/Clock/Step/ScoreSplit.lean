/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.BaseCharge
public import Percolation.Influence.Clock.Step.TickScore

/-!
# Splitting the weighted score and the age term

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

/-- The tick score is measurable, also outside the range of the sampled age. -/
theorem Selection.measurable_tickScore (H : Selection t M nd.state U) (h : ℝ)
    (all z : Bool) (γ : ArmState L V E) : Measurable (nd.tickScore t U h all z γ) := by
  have he : Search.Test (nd.armTest t U h z γ).event :=
    γ.test_jointTest G nd.state.eqv (if z then b else a)
  unfold ClockNode.tickScore
  exact measurable_const.mul
    ((nd.armTest t U h z γ).measurable_observed_score _ he (H.measurable γ.label))

/-- The tick integral accounts for the complete score at one history. -/
theorem Selection.integral_tickScore (H : Selection t M nd.state U) (h : ℝ)
    (all z : Bool) (γ : ArmState L V E) :
    let A := nd.armTest t U h z γ
    let s := γ.search G nd.state all
    (∫⁻ x, nd.tickScore t U h all z γ x ∂t.base) =
      ENNReal.ofReal (nd.armDensity z γ) * ∫⁻ b₀, A.observedScore s b₀ ∂t.offset := by
  intro A s
  have he : Search.Test A.event := γ.test_jointTest G nd.state.eqv (if z then b else a)
  have key := A.lintegral_observed_score s he (H.measurable γ.label)
  unfold ClockNode.tickScore
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact congrArg (ENNReal.ofReal (nd.armDensity z γ) * ·) key

omit [DecidableEq V] in
/-- The mean of an affine charge is determined by the mean duration and the prior weight. -/
theorem Selected.affine_history (sel : Selected nd H) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hi : Integrable (fun x => nd.historyMass (observe t M nd.state U x) z γ * x.1.2.1)
      (t.law nd.state.rate)) :
    let f := fun y => nd.historyMass (observe t M nd.state U y) z γ
    (∫⁻ x, ENNReal.ofReal (A * x.2.1 + B) * baseCharge t nd.state.rate f x ∂t.base) =
      ENNReal.ofReal
        (A * (∫ y, f y * y.1.2.1 ∂t.law nd.state.rate) + B * nd.armWeight z γ) := by
  intro f
  have hn : ∀ᵐ y ∂t.base, 0 ≤ y.2.1 :=
    (Measure.quasiMeasurePreserving_snd.ae (ae_durationBase t.cut)).mono fun y hy =>
      (hy y.1).duration_nonneg H.cut
  have hf : Measurable f := H.measurable_historyMass z γ
  have hg : Measurable fun x : Tick => A * x.2.1 + B := by fun_prop
  have hg₀ : ∀ᵐ x ∂t.base, 0 ≤ A * x.2.1 + B := hn.mono fun x hx => by
    have := mul_nonneg ha hx
    linarith
  have key := lintegral_weighted_baseCharge H.alpha nd.rate_nonneg hf hg hg₀
  have hfi : Integrable f (t.law nd.state.rate) :=
    (sel.normalized (fun _ => 0) (fun _ => 0) (fun _ _ => 0)).intHistory z γ
  have hW : ∫ x, f x ∂(t.law nd.state.rate) = nd.armWeight z γ :=
    (sel.normalized (fun _ => 0) (fun _ => 0) (fun _ _ => 0)).history z γ
  have hnn : 0 ≤ᵐ[t.law nd.state.rate] fun x : Sample E => (A * x.1.2.1 + B) * f x := by
    filter_upwards [sel.admissible, t.ae_law nd.rate_nonneg] with x hx hy
    have hd : 0 ≤ A * x.1.2.1 + B := by
      have := mul_nonneg ha (hy.1.duration_nonneg H.cut)
      linarith
    exact mul_nonneg hd (hx.historyMass_nonneg z γ)
  have hφi : Integrable (fun x : Sample E => (A * x.1.2.1 + B) * f x) (t.law nd.state.rate) := by
    have h1 : (fun x : Sample E => (A * x.1.2.1 + B) * f x) =
        fun x => A * (f x * x.1.2.1) + B * f x := by
      funext x
      ring
    rw [h1]
    exact (hi.const_mul A).add (hfi.const_mul B)
  have hint : ∫ x : Sample E, (A * x.1.2.1 + B) * f x ∂(t.law nd.state.rate) =
      A * (∫ y, f y * y.1.2.1 ∂t.law nd.state.rate) + B * nd.armWeight z γ := by
    have h1 : (fun x : Sample E => (A * x.1.2.1 + B) * f x) =
        fun x => A * (f x * x.1.2.1) + B * f x := by
      funext x
      ring
    rw [h1, integral_add (hi.const_mul A) (hfi.const_mul B), integral_const_mul,
      integral_const_mul, hW]
  unfold baseCharge
  beta_reduce at key
  rw [key, ← hint]
  exact (ofReal_integral_eq_lintegral_ofReal hφi hnn).symm

end Percolation.Influence.Clock
