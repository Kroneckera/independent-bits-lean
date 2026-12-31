/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Membership.FixedInputs
public import PosetLaws.Tools.Computability.RealFeasibilityDecidable
public import Tarski.ModelTheory.RealClosed.Decidable

/-!
# Decidability of real feasibility and of membership with a fixed number of inputs

Decidability of real feasibility and of membership in the finite image laws with a fixed number
of inputs (GUIDE.md §9): the three theorems of `Undecidability/Decision/Statements`.

Statement in words: it is decidable whether a system of polynomial equations and weak and strict
inequalities with integer coefficients has a real solution (`realFeasibilityDecidable`); and
whether a rational vector lies in `F_m(P)`, the laws of monotone maps of `m` independent
Bernoulli inputs into a finite poset `P`, with `m` an input, uniformly in a poset code
(`finiteMembershipDimDecidableUniform`) and for a fixed poset (`finiteMembershipDimDecidable`).

Proof: Tarski's theorem that the first-order theory of `ℝ` is decidable
(`Tarski.realTheoryDecidable`, Tarski), the translation of systems into formulas of
`Tools/Computability/RealFeasibilityDecidable`, and the reductions of
`Membership/FixedInputs`.
-/

@[expose] public section

namespace PosetLaws.Undecidability

/-- **Real feasibility of polynomial systems with integer coefficients is decidable.** -/
theorem realFeasibilityDecidable : RealFeasibilityDecidable :=
  Tools.computablePred_realFeasible_of_realTheoryDecidable Tarski.realTheoryDecidable

/-- **Membership of rational laws in `F_m(P)` is decidable, uniformly in the poset.** -/
theorem finiteMembershipDimDecidableUniform : FiniteMembershipDimDecidableUniform :=
  finiteMembershipDimDecidableUniform_of_realFeasibilityDecidable realFeasibilityDecidable

/-- **Membership of rational laws in `F_m(P)` is decidable**, for a fixed finite poset. -/
theorem finiteMembershipDimDecidable : FiniteMembershipDimDecidable :=
  finiteMembershipDimDecidable_of_finiteMembershipDimDecidableUniform
    finiteMembershipDimDecidableUniform

end PosetLaws.Undecidability
