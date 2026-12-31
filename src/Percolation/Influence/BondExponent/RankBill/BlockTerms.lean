/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.Freeze.Defs
public import Percolation.Influence.BondExponent.Scan.SecondMoment
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The rank contribution of a component

Sum over the classes of the parent partition. A component of rank `y` contains `y + 1`
classes, so giving each of them weight `y / (y + 1)` counts its rank once. The likelihood
is computed separately from each starting class. See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory

namespace Percolation.Influence.BondExponent

/-- Exponential tail of the reference age. -/
theorem integral_bDens_Ioi (c : ℝ) :
    ∫ L in Set.Ioi c, bDens L = Real.exp (-bAlpha * (c - bL0)) := by
  have h (L : ℝ) : bDens L = bAlpha * Real.exp (bAlpha * bL0) * Real.exp (-bAlpha * L) := by
    rw [bDens_apply, mul_assoc, ← Real.exp_add]; ring_nf
  simp_rw [h, integral_const_mul]
  rw [integral_exp_mul_Ioi (by unfold bAlpha; norm_num : -bAlpha < 0)]
  rw [show -bAlpha * (c - bL0) = bAlpha * bL0 + -bAlpha * c by ring, Real.exp_add]
  have ha : bAlpha ≠ 0 := by unfold bAlpha; norm_num
  field_simp

/-- The reference density has a finite integral on every right ray. -/
theorem integrableOn_bDens_Ioi (c : ℝ) : IntegrableOn bDens (Set.Ioi c) := by
  have h : bDens = fun L => bAlpha * Real.exp (bAlpha * bL0) * Real.exp (-bAlpha * L) := by
    funext L
    rw [bDens_apply, mul_assoc, ← Real.exp_add]; ring_nf
  rw [h]
  exact (integrableOn_exp_mul_Ioi (by unfold bAlpha; norm_num : -bAlpha < 0) c).const_mul _

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Network V E) (eqv : Setoid V) (a b : V) (r : E → ℝ)

open Classical in
/-- Normalized contribution of nonterminal components in a specified range of ranks. -/
noncomputable def bondBlockTerm (P : ℕ → Prop) (L : ℝ) : ℝ :=
  (expOpenRank G eqv r)⁻¹ * markedPoissonExp r fun _ π s _ =>
    ∑ q : Quotient eqv,
      let v := q.out
      let y := bondCompRank G eqv π v
      if bondCompNonterm G eqv a b π v ∧ P y then
        ((y : ℝ) / ((y : ℝ) + 1)) * bKernel (Real.exp (-L) * Real.sqrt y) *
          (bondScanLikelihood G eqv r π s v (Real.exp (-L)) - 1)
      else 0

/-- Contribution of ranks to which the Mellin comparison applies. -/
noncomputable def bondLargeBlockTerm (L : ℝ) : ℝ :=
  bondBlockTerm G eqv a b r (bKStar ≤ ·) L

/-- Contribution of positive ranks below the Mellin threshold. -/
noncomputable def bondSmallBlockTerm (L : ℝ) : ℝ :=
  bondBlockTerm G eqv a b r (fun y => 0 < y ∧ y < bKStar) L

open Classical in
/-- Small-rank part of the full-likelihood payment, integrated over the original interval. -/
noncomputable def bondSmallCredit : ℝ :=
  ∫ L in Set.Ioi bL0, bDens L * ((expOpenRank G eqv r)⁻¹ * markedPoissonExp r fun _ π s _ =>
    ∑ q : Quotient eqv,
      let v := q.out
      let y := bondCompRank G eqv π v
      if bondCompNonterm G eqv a b π v ∧ 0 < y ∧ y < bKStar then
        ((y : ℝ) / ((y : ℝ) + 1)) * bondScanLikelihood G eqv r π s v (Real.exp (-L))
      else 0)

/-- Large blocks have rank at least the threshold. -/
theorem bondLargeBlockTerm_apply (L : ℝ) :
    bondLargeBlockTerm G eqv a b r L = bondBlockTerm G eqv a b r (bKStar ≤ ·) L := rfl

/-- Small blocks have positive rank strictly below the threshold. -/
theorem bondSmallBlockTerm_apply (L : ℝ) :
    bondSmallBlockTerm G eqv a b r L = bondBlockTerm G eqv a b r (fun y => 0 < y ∧ y < bKStar) L :=
  rfl

end Percolation.Influence.BondExponent
