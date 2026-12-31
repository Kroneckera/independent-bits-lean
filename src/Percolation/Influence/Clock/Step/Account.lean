/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Drift
public import Percolation.Influence.Clock.Step.Chain
public import Percolation.Influence.Clock.Step.Integration

/-!
# A common step estimate for connection clocks

For an observation on a probability space, it suffices to estimate the mean log cost and
the two nonnegative ordinary payments. The public and hidden accounts then propagate an
affine upper bound on the child potential. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory Finset

namespace Percolation.Influence.Clock

variable {L V E T X : Type*} [Fintype L] [DecidableEq L] [Fintype V] [Fintype E]
  [DecidableEq E] [MeasurableSpace X] {M : ClockModel L V E T} {G : Network V E} {a b : V}

/-- A clock experiment with a scalar loss on stopped observations. -/
structure Experiment (L E X : Type*) [MeasurableSpace X] where
  /-- Joint law of the ordinary age and the marked word. -/
  law : Measure X
  /-- Exposure and designation likelihood multipliers. -/
  obs : X → Observation L E
  /-- Starting offset. -/
  start : X → ℝ
  /-- Log-age at observation. -/
  age : X → ℝ
  /-- Outgoing volume for the second potential. -/
  volume : X → ℝ
  /-- Loss deducted from the first potential at a stop. -/
  loss : X → ℝ
  /-- Upper estimate on the log-cost in addition to the physical age. -/
  cost : X → L → ℝ

namespace Experiment

variable (P : Experiment L E X) (n : ClockNode M G a b)

/-- Mean physical duration under the starred observation law. -/
noncomputable def duration : ℝ :=
  ∫ x, n.mass (P.obs x) * (P.age x - P.start x) ∂P.law

/-- Mean residual surprise, including the likelihood of the transcript. -/
noncomputable def remaining : ℝ := ∫ x, n.surpriseMass (P.obs x) ∂P.law

/-- Normalization on the labels and the histories, with their integrability conditions. -/
structure Normalized : Prop where
  /-- The ordinary law has mass one. -/
  prob : IsProbabilityMeasure P.law
  /-- A valid exposure retaining every designation of positive posterior mass. -/
  valid : ∀ᵐ x ∂P.law, n.Admissible (P.obs x)
  /-- Each comparison mass is integrable. -/
  intInterior : ∀ z γ, Integrable (fun x => n.interiorMass (P.obs x) z γ) P.law
  /-- Integrability of each successful history. -/
  intHistory : ∀ z γ, Integrable (fun x => n.historyMass (P.obs x) z γ) P.law
  /-- The successful histories remain normalized. -/
  history : ∀ z γ, (∫ x, n.historyMass (P.obs x) z γ ∂P.law) = n.armWeight z γ
  /-- The comparison may lose mass on a path which never completes. -/
  interior : ∀ z γ, (∫ x, n.interiorMass (P.obs x) z γ ∂P.law) ≤
    n.armDensity z γ * γ.interiorProb n.state

/-- Ordinary volume budget, stop budget and log-cost estimate. -/
structure Payments (Z c δ offset K : ℝ) : Prop where
  /-- Volume is nonnegative, and positive on the starred support. -/
  vol : ∀ᵐ x ∂P.law, 0 ≤ P.volume x ∧ (0 < n.mass (P.obs x) → 0 < P.volume x)
  /-- Logarithmic cost on the supported labels. -/
  cost_le : ∀ᵐ x ∂P.law, ∀ j, 0 < n.labelMass (P.obs x) j →
    Real.log ((P.obs x).factor j / (P.obs x).exposure.keep (M.edge j)) ≤ P.age x + P.cost x j
  /-- Weighted cost integrability. -/
  intCost : ∀ j, Integrable (fun x => n.labelMass (P.obs x) j * P.cost x j) P.law
  /-- Physical age integrability. -/
  intAge : Integrable (fun x => n.mass (P.obs x) * P.age x) P.law
  /-- Integrability of the volume payment. -/
  intVolume : Integrable (fun x => Real.exp (2 * P.age x) * P.volume x / Z) P.law
  /-- Integrability of the stop payment. -/
  intLoss : Integrable (fun x => Real.exp (2 * P.loss x)) P.law
  /-- The stop payment is at most one plus the prescribed allowance. -/
  loss_le : (∫ x, Real.exp (2 * P.loss x) ∂P.law) ≤ 1 + δ
  /-- Ordinary payment for outgoing volume. -/
  volume_le : (∫ x, Real.exp (2 * P.age x) * P.volume x / Z ∂P.law) ≤ c
  /-- Offset estimate under the starred law. -/
  age_le : (∫ x, n.mass (P.obs x) * P.age x ∂P.law) ≤ offset + P.duration n
  /-- Mean log-cost bound. -/
  meanCost : (∫ x, ∑ j, n.labelMass (P.obs x) j * P.cost x j ∂P.law) ≤ K

variable {P n}

/-- Integrability on the label follows by summing the histories of either arm. -/
theorem Normalized.intLabel (h : P.Normalized n) (j : L) :
    Integrable (fun x => n.labelMass (P.obs x) j) P.law := by
  refine (integrable_finsetSum (univ.filter fun γ : ArmState L V E => γ.label = j)
    fun γ _ => h.intHistory false γ).congr ?_
  exact h.valid.mono fun _ hx => hx.historyMass_marginal false j

/-- The expected posterior on any public label is the parent posterior. -/
theorem Normalized.integral_labelMass (h : P.Normalized n) (j : L) :
    (∫ x, n.labelMass (P.obs x) j ∂P.law) = n.post j := by
  calc
    _ = ∫ x, ∑ γ : ArmState L V E with γ.label = j, n.historyMass (P.obs x) false γ ∂P.law :=
      integral_congr_ae (h.valid.mono fun _ hx => (hx.historyMass_marginal false j).symm)
    _ = _ := by
      rw [integral_finsetSum _ fun γ _ => h.intHistory false γ]
      simp only [h.history, n.armWeight_marginal]

/-- The likelihood of the observation is integrable. -/
theorem Normalized.intMass (h : P.Normalized n) : Integrable (fun x => n.mass (P.obs x)) P.law := by
  simp only [ClockNode.mass_eq_sum]
  exact integrable_finsetSum univ fun j _ => h.intLabel j

/-- The starred step law is normalized. -/
theorem Normalized.integral_mass (h : P.Normalized n) : (∫ x, n.mass (P.obs x) ∂P.law) = 1 := by
  simp only [ClockNode.mass_eq_sum, integral_finsetSum univ (fun j _ => h.intLabel j),
    h.integral_labelMass, n.post_sum]

/-- Mean residual surprise cannot increase. -/
theorem Normalized.remaining_le (h : P.Normalized n) : P.remaining n ≤ n.hbar :=
  n.integral_surpriseMass_le h.valid h.intHistory h.intInterior h.history h.interior

/-- Propagation of a child bound with affine dependence on the mean surprise. -/
theorem Normalized.propagate (h : P.Normalized n) {Z c δ offset K ρ D₀ D₁ : ℝ}
    (p : P.Payments n Z c δ offset K) (hZ : 0 < Z) (hc : 0 < c) (hρ : 0 ≤ ρ) (hD : 0 ≤ D₁)
    (child : ∀ᵐ x ∂P.law, ∀ (hx : n.Admissible (P.obs x)) (hm : 0 < n.mass (P.obs x)),
      let m := hx.node hm
      let F := M.potF G m.state m.post
      ρ * (F - P.loss x) + (F - Real.log (P.volume x) / 2) ≤ D₀ + D₁ * m.hbar) :
    let F := M.potF G n.state n.post
    ρ * (F - offset - P.duration n - K - δ / 2) + (F - Real.log Z / 2 - K - Real.log c / 2) ≤
      D₀ + D₁ * P.remaining n := by
  have := h.prob
  refine n.joint_drift_integral hZ hρ hc hD h.valid (p.vol.mono fun _ hx => hx.1)
    (p.vol.mono fun _ hx => hx.2) (h.valid.mono fun _ hx => hx.surpriseMass_nonneg)
    p.cost_le ?_ h.intLabel p.intCost p.intAge p.intVolume p.intLoss
    (n.integrable_surpriseMass h.valid h.intHistory h.intInterior) h.integral_labelMass
    p.loss_le p.volume_le p.age_le p.meanCost
  filter_upwards [child] with x hx h' hm
  refine (mul_le_mul_of_nonneg_left (hx h' hm) hm.le).trans_eq ?_
  rw [mul_add, mul_comm _ D₀, mul_left_comm _ D₁, h'.mass_mul_hbar hm]

end Experiment
end Percolation.Influence.Clock
