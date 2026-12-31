/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Surprise

/-!
# The hidden-arm chain inequality

Each successful history has its original mass in expectation. Its comparison mass need only
have the corresponding upper bound. A tangent at the parent success probability then bounds
the expected residual surprise. No integrability of unweighted logarithms is required.
See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory

namespace Percolation.Influence.Clock.ClockNode

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The tangent at `q` bounds the weighted surprise, including at `p = 0`. -/
private theorem mul_neg_log_le_tangent {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p * -Real.log p ≤ p * (-Real.log q - 1) + q := by
  have h := mul_le_mul_log_sub_add_exp (b := Real.log q) hp
  rw [Real.exp_log hq] at h
  linarith only [h]

/-- On the support of `I`, the success probability is the quotient of the two masses.
Off that support the weighted logarithm vanishes regardless of the probability. -/
private theorem integrable_mul_neg_log {I p : X → ℝ}
    (hH : Integrable (fun x => I x * p x) μ) (hI : Integrable I μ)
    (ha : ∀ᵐ x ∂μ, 0 ≤ I x ∧ p x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x => I x * p x * -Real.log (p x)) μ := by
  refine hI.mono' ?_ ?_
  · have heq : (fun x => I x * p x * -Real.log (p x)) =
        fun x => I x * p x * -Real.log (I x * p x / I x) := by
      funext x
      by_cases hx : I x = 0
      · simp only [hx, zero_mul]
      · rw [mul_div_cancel_left₀ _ hx]
    rw [heq]
    exact (hH.aemeasurable.mul (hH.aemeasurable.div hI.aemeasurable).log.neg).aestronglyMeasurable
  · filter_upwards [ha] with x hx
    have hp := Real.negMulLog_nonneg hx.2.1 hx.2.2
    have hle := (Real.negMulLog_le_one_sub_self hx.2.1).trans (sub_le_self _ hx.2.1)
    rw [mul_assoc, mul_neg, ← congrFun Real.negMulLog_eq_neg (p x), Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hx.1 hp)]
    exact mul_le_of_le_one_right hx.1 hle

variable {L V E T : Type*} [Fintype L] [DecidableEq L] [Fintype V] [Fintype E] [DecidableEq E]
  {M : ClockModel L V E T} {G : Network V E} {a b : V} {n : ClockNode M G a b}
  {o : X → Observation L E}

/-- The contribution of one history to the mean residual surprise is integrable. -/
theorem integrable_history_surprise (ho : ∀ᵐ x ∂μ, n.Admissible (o x))
    {arm : Bool} {γ : ArmState L V E}
    (hH : Integrable (fun x => n.historyMass (o x) arm γ) μ)
    (hI : Integrable (fun x => n.interiorMass (o x) arm γ) μ) :
    Integrable (fun x => n.historyMass (o x) arm γ *
      -Real.log (n.residualSuccess (o x) arm γ)) μ :=
  integrable_mul_neg_log (p := fun x => n.residualSuccess (o x) arm γ) hH hI
    (ho.mono fun _ h => ⟨h.interiorMass_nonneg arm γ, h.residualSuccess_mem_Icc arm γ⟩)

/-- For a history of zero prior weight, the successful mass vanishes almost everywhere.
For a positive weight, apply the tangent bound to each observation before integrating. -/
private theorem integral_history_surprise_le (ho : ∀ᵐ x ∂μ, n.Admissible (o x))
    {arm : Bool} {γ : ArmState L V E}
    (hH : Integrable (fun x => n.historyMass (o x) arm γ) μ)
    (hI : Integrable (fun x => n.interiorMass (o x) arm γ) μ)
    (he : ∫ x, n.historyMass (o x) arm γ ∂μ = n.armWeight arm γ)
    (hle : (∫ x, n.interiorMass (o x) arm γ ∂μ) ≤ n.armDensity arm γ * γ.interiorProb n.state) :
    (∫ x, n.historyMass (o x) arm γ * -Real.log (n.residualSuccess (o x) arm γ) ∂μ) ≤
      n.armWeight arm γ * -Real.log (γ.successProb G n.state (if arm then b else a)) := by
  rcases (n.armWeight_nonneg arm γ).eq_or_lt with hz | hw
  · have hz' := (integral_eq_zero_iff_of_nonneg_ae
      (ho.mono fun _ h => h.historyMass_nonneg arm γ) hH).mp (he.trans hz.symm)
    rw [← hz, zero_mul]
    refine le_of_eq (integral_eq_zero_of_ae ?_)
    filter_upwards [hz'] with x hx
    exact mul_eq_zero_of_left hx _
  let q := γ.successProb G n.state (if arm then b else a)
  have hq : 0 < q := n.successProb_pos hw
  have hi : Integrable (fun x => n.historyMass (o x) arm γ * (-Real.log q - 1) +
      n.interiorMass (o x) arm γ * q) μ := (hH.mul_const _).add (hI.mul_const _)
  refine (integral_mono_ae (integrable_history_surprise ho hH hI) hi ?_).trans ?_
  · filter_upwards [ho] with x hx
    have ht := mul_neg_log_le_tangent (hx.residualSuccess_mem_Icc arm γ).1 hq
    simpa only [historyMass, mul_add, ← mul_assoc] using
      mul_le_mul_of_nonneg_left ht (hx.interiorMass_nonneg arm γ)
  · rw [integral_add (hH.mul_const _) (hI.mul_const _), integral_mul_const,
      integral_mul_const, he]
    have hbound : (∫ x, n.interiorMass (o x) arm γ ∂μ) * q ≤ n.armWeight arm γ := by
      rw [armWeight, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hle hq.le
    refine (add_le_add le_rfl hbound).trans_eq ?_
    rw [mul_sub, mul_one, sub_add_cancel]

variable (n)

/-- The two families of integrable masses suffice for integrability of the weighted surprise. -/
theorem integrable_surpriseMass (ho : ∀ᵐ x ∂μ, n.Admissible (o x))
    (hH : ∀ arm γ, Integrable (fun x => n.historyMass (o x) arm γ) μ)
    (hI : ∀ arm γ, Integrable (fun x => n.interiorMass (o x) arm γ) μ) :
    Integrable (fun x => n.surpriseMass (o x)) μ := by
  unfold surpriseMass
  refine Integrable.div_const (integrable_finsetSum _ fun arm _ => ?_) _
  exact integrable_finsetSum _ fun γ _ => integrable_history_surprise ho (hH arm γ) (hI arm γ)

/-- **Hidden-arm chain inequality.** The expected unnormalized surprise after the observation
is at most the parent surprise. The comparison law may lose mass. -/
theorem integral_surpriseMass_le (ho : ∀ᵐ x ∂μ, n.Admissible (o x))
    (hH : ∀ arm γ, Integrable (fun x => n.historyMass (o x) arm γ) μ)
    (hI : ∀ arm γ, Integrable (fun x => n.interiorMass (o x) arm γ) μ)
    (he : ∀ arm γ, ∫ x, n.historyMass (o x) arm γ ∂μ = n.armWeight arm γ)
    (hle : ∀ arm γ, (∫ x, n.interiorMass (o x) arm γ ∂μ) ≤
      n.armDensity arm γ * γ.interiorProb n.state) :
    (∫ x, n.surpriseMass (o x) ∂μ) ≤ n.hbar := by
  have hi (arm : Bool) (γ : ArmState L V E) := integrable_history_surprise ho (hH arm γ) (hI arm γ)
  unfold surpriseMass hbar
  rw [integral_div, integral_finsetSum _ fun arm _ =>
    integrable_finsetSum _ fun γ _ => hi arm γ]
  refine div_le_div_of_nonneg_right (sum_le_sum fun arm _ => ?_) zero_le_two
  rw [integral_finsetSum _ fun γ _ => hi arm γ]
  exact sum_le_sum fun γ _ =>
    integral_history_surprise_le ho (hH arm γ) (hI arm γ) (he arm γ) (hle arm γ)

end Percolation.Influence.Clock.ClockNode
