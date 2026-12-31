/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Kernel

/-!
# Hidden masses on a clock observation

For either arm the histories on the residual cube have the prescribed label marginal,
even on observations of zero likelihood. At positive likelihood, pushing them through
`ArmState.advance` gives the child posterior and its mean surprise. See `GUIDE.md` §11.6.
-/

@[expose] public section

open Finset BernoulliCube

namespace Percolation.Influence.Clock.ClockNode

variable {L V E T : Type*} [Fintype L] [DecidableEq L] [Fintype V] [Fintype E] [DecidableEq E]
  {M : ClockModel L V E T} {G : Network V E} {a b : V} (n : ClockNode M G a b)
  (o : Observation L E)

/-- The comparison mass tests the old interior on the completed word. -/
theorem interiorMass_eq_bernProb (arm : Bool) (γ : ArmState L V E) :
    n.interiorMass o arm γ = n.armDensity arm γ * o.factor γ.label *
      bernProb (rateBias (n.residual o).rate) {y | γ.Interior (o.exposure.opened ⊔ y)} := by
  classical
  by_cases hx : ∀ e ∈ γ.closed, o.exposure.opened e = false
  · simp only [interiorMass, ArmState.interior_sup, and_iff_right hx, ite_eq_left hx,
      ArmState.interiorProb]
  · simp only [interiorMass, ArmState.interior_sup, hx, false_and, ite_false, Set.ofPred_false,
      bernProb_empty, mul_zero]

/-- The starred mass imposes both the old interior and the old exterior test on the completion.
The cut identity is needed only at histories of positive density. -/
theorem historyMass_eq_bernProb (arm : Bool) (γ : ArmState L V E) :
    n.historyMass o arm γ = n.armDensity arm γ * o.factor γ.label *
      bernProb (rateBias (n.residual o).rate) {y | γ.Interior (o.exposure.opened ⊔ y) ∧
        γ.Success G n.state.eqv (if arm then b else a) (o.exposure.opened ⊔ y)} := by
  classical
  rw [historyMass, interiorMass]
  rcases (n.armDensity_nonneg arm γ).eq_or_lt with hz | hp
  · simp only [← hz, zero_mul, ite_self]
  by_cases hx : ∀ e ∈ γ.closed, o.exposure.opened e = false
  · have hc := n.compatible arm γ hp
    have ha := hc.advance hx
    simp only [ite_eq_left hx, ArmState.interior_sup, and_iff_right hx, hc.cut _ _ hx]
    rw [mul_assoc]
    exact congrArg (n.armDensity arm γ * o.factor γ.label * ·)
      ((γ.advance o.exposure.opened).prob_inter G (n.residual o)
        (if arm then b else a) ha.closed ha.positive).symm
  · simp only [ite_false, ArmState.interior_sup, hx, false_and, Set.ofPred_false,
      bernProb_empty, mul_zero, zero_mul]

variable {n o}

/-- On either arm summing the old histories of a label gives its public mass. -/
theorem Admissible.historyMass_marginal (h : n.Admissible o) (arm : Bool) (j : L) :
    ∑ γ : ArmState L V E with γ.label = j, n.historyMass o arm γ = n.labelMass o j := by
  classical
  simp only [historyMass_eq_bernProb, labelMass, ClockModel.labelProb, ← bernExp_indicator_const,
    ← bernExp_finset_sum]
  refine bernExp_congr_of_pinned fun y hy _ => ?_
  have hs := h.valid.support (G := G) (ω := y) fun e he => hy e (rateBias_eq_zero he)
  have heq := congrArg (· * o.factor j) (n.armWeight_coupling arm j _ hs)
  simp only [sum_mul, ite_mul, zero_mul] at heq
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, residual, ClockModel.labelEvent_child, heq]
  exact sum_congr rfl fun γ hγ => by rw [(mem_filter.mp hγ).2]

/-- Summing all hidden histories of one arm gives the observation likelihood. -/
theorem Admissible.historyMass_sum (h : n.Admissible o) (arm : Bool) :
    ∑ γ, n.historyMass o arm γ = n.mass o := by
  rw [← sum_fiberwise univ ArmState.label, mass_eq_sum]
  exact sum_congr rfl fun j _ => h.historyMass_marginal arm j

/-- An exterior success probability on the residual network belongs to the unit interval. -/
theorem Admissible.residualSuccess_mem_Icc (h : n.Admissible o) (arm : Bool)
    (γ : ArmState L V E) : n.residualSuccess o arm γ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨bernProb_nonneg (isBias_rateBias (h.valid.nonneg n.rate_nonneg)) _,
    bernProb_le_one (isBias_rateBias (h.valid.nonneg n.rate_nonneg)) _⟩

/-- Comparison masses are nonnegative on admissible observations. -/
theorem Admissible.interiorMass_nonneg (h : n.Admissible o) (arm : Bool) (γ : ArmState L V E) :
    0 ≤ n.interiorMass o arm γ := by
  rw [interiorMass_eq_bernProb]
  exact mul_nonneg (mul_nonneg (n.armDensity_nonneg arm γ) (h.nonneg γ.label))
    (bernProb_nonneg (isBias_rateBias (h.valid.nonneg n.rate_nonneg)) _)

/-- Successful history masses are nonnegative on admissible observations. -/
theorem Admissible.historyMass_nonneg (h : n.Admissible o) (arm : Bool) (γ : ArmState L V E) :
    0 ≤ n.historyMass o arm γ :=
  mul_nonneg (h.interiorMass_nonneg arm γ) (h.residualSuccess_mem_Icc arm γ).1

/-- The mean surprise weighted by the observation likelihood is nonnegative. -/
theorem Admissible.surpriseMass_nonneg (h : n.Admissible o) : 0 ≤ n.surpriseMass o := by
  refine div_nonneg (sum_nonneg fun arm _ => sum_nonneg fun γ _ => ?_) zero_le_two
  have hp := h.residualSuccess_mem_Icc arm γ
  exact mul_nonneg (h.historyMass_nonneg arm γ) (neg_nonneg.mpr (Real.log_nonpos hp.1 hp.2))

/-- Integrate a test of the child history before merging histories with the same update. -/
theorem Admissible.mass_mul_sum_armWeight (h : n.Admissible o) (hm : 0 < n.mass o)
    (arm : Bool) (f : ArmState L V E → ℝ) :
    n.mass o * (∑ η, (h.node hm).armWeight arm η * f η) =
      ∑ γ, n.historyMass o arm γ * f (γ.advance o.exposure.opened) := by
  classical
  let g (η : ArmState L V E) := η.interiorProb (n.residual o) *
    η.successProb G (n.residual o) (if arm then b else a) * f η
  rw [mul_sum]
  trans ∑ η, n.advanceDensity o.exposure o.factor arm η * g η
  · refine sum_congr rfl fun η _ => ?_
    change n.mass o * (n.advanceDensity o.exposure o.factor arm η / n.mass o *
      (η.interiorProb (n.residual o) * η.successProb G (n.residual o) (if arm then b else a)) *
      f η) = _
    rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hm.ne']
    simp only [g, mul_assoc]
  · rw [sum_advanceDensity, sum_filter]
    refine sum_congr rfl fun γ _ => ?_
    simp only [g, historyMass, interiorMass, ite_mul, zero_mul, mul_assoc]
    rfl

/-- The unnormalized surprise is the likelihood times the child's mean surprise. -/
theorem Admissible.mass_mul_hbar (h : n.Admissible o) (hm : 0 < n.mass o) :
    n.mass o * (h.node hm).hbar = n.surpriseMass o := by
  rw [hbar, ← mul_div_assoc, mul_sum, surpriseMass]
  congr 1
  exact sum_congr rfl fun arm _ => h.mass_mul_sum_armWeight hm arm fun η =>
    -Real.log (η.successProb G (n.residual o) (if arm then b else a))

end Percolation.Influence.Clock.ClockNode
