/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Potential
public import Percolation.Tools.Probability.DonskerVaradhan

/-!
# Densities and unnormalized moments of a clock step

At a fixed observation the completed word is integrated over the residual Bernoulli cube.
All the integrands below include the observation likelihood. The age law and the mark law
are left out of these definitions. See `GUIDE.md` §11.6.
-/

@[expose] public section

open Finset BernoulliCube MeasureTheory ProbabilityTheory

namespace Percolation.Influence.Clock

/-- An observation, with a multiplier for each designation. -/
structure Observation (L E : Type*) where
  /-- Residual network information. -/
  exposure : Exposure E
  /-- Clock density relative to the reference density, including the censoring atom. -/
  factor : L → ℝ

namespace ClockNode

variable {L V E T : Type*} [Fintype L] [DecidableEq L] [Fintype V] [Fintype E] [DecidableEq E]
  {M : ClockModel L V E T} {G : Network V E} {a b : V} (n : ClockNode M G a b)
  (o : Observation L E)

/-- Posterior state determined by the observation. -/
noncomputable def residual : ClockState V E := o.exposure.child G n.state

/-- Unnormalized public mass of one designation. -/
noncomputable def labelMass (j : L) : ℝ :=
  n.density j * o.factor j * M.labelProb G (n.residual o) j

/-- Total starred density on the observation, relative to its ordinary law. -/
noncomputable def mass : ℝ := n.likelihood o.exposure o.factor

/-- The public masses sum to the starred density. -/
theorem mass_eq_sum : n.mass o = ∑ j, n.labelMass o j := rfl

/-- Probability of an exterior success after contracting the exposed edges. -/
noncomputable def residualSuccess (arm : Bool) (γ : ArmState L V E) : ℝ :=
  γ.successProb G (n.residual o) (if arm then b else a)

open Classical in
/-- Comparison mass of a history. Only its interior conditions are imposed. -/
noncomputable def interiorMass (arm : Bool) (γ : ArmState L V E) : ℝ :=
  if ∀ e ∈ γ.closed, o.exposure.opened e = false then
    n.armDensity arm γ * o.factor γ.label *
      (γ.advance o.exposure.opened).interiorProb (n.residual o)
  else 0

/-- Unnormalized starred mass from an old history, before merging histories. -/
noncomputable def historyMass (arm : Bool) (γ : ArmState L V E) : ℝ :=
  n.interiorMass o arm γ * n.residualSuccess o arm γ

/-- Unnormalized mean surprise of the residual successful histories. -/
noncomputable def surpriseMass : ℝ :=
  (∑ arm : Bool, ∑ γ : ArmState L V E,
    n.historyMass o arm γ * -Real.log (n.residualSuccess o arm γ)) / 2

/-- Validity on a transcript in the support of the ordinary experiment. -/
structure Admissible : Prop where
  /-- No invisible edge of zero rate can have been observed open. -/
  valid : o.exposure.Valid n.state
  /-- The clock contributes a nonnegative multiplier. -/
  nonneg : ∀ j, 0 ≤ o.factor j
  /-- An observed contact must retain positive intensity. -/
  keep : ∀ j, 0 < n.labelMass o j → 0 < (n.residual o).rate (M.edge j)

variable {n o}

/-- The unnormalized public masses are nonnegative. -/
theorem Admissible.labelMass_nonneg (h : n.Admissible o) (j : L) : 0 ≤ n.labelMass o j :=
  mul_nonneg (mul_nonneg (n.density_nonneg j) (h.nonneg j))
    (bernProb_nonneg (isBias_rateBias (h.valid.nonneg n.rate_nonneg)) _)

/-- Starred likelihoods on valid observations are nonnegative. -/
theorem Admissible.mass_nonneg (h : n.Admissible o) : 0 ≤ n.mass o :=
  sum_nonneg fun j _ => h.labelMass_nonneg j

/-- A positive likelihood determines a new clock node. -/
noncomputable def Admissible.node (h : n.Admissible o) (hm : 0 < n.mass o) : ClockNode M G a b :=
  n.child o.exposure o.factor h.valid h.nonneg hm h.keep

/-- The new node contracts exactly the exposed edges. -/
@[simp] theorem Admissible.node_state (h : n.Admissible o) (hm : 0 < n.mass o) :
    (h.node hm).state = n.residual o := rfl

/-- Multiplication by the observation likelihood cancels the posterior normalization. -/
theorem Admissible.mass_mul_post (h : n.Admissible o) (hm : 0 < n.mass o) (j : L) :
    n.mass o * (h.node hm).post j = n.labelMass o j := by
  change n.mass o * (n.density j * o.factor j / n.mass o * M.labelProb G (n.residual o) j) = _
  rw [← mul_assoc, mul_div_cancel₀ _ hm.ne']
  rfl

end ClockNode
end Percolation.Influence.Clock
