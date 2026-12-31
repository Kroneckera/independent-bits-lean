/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Computability.RealFeasibility
public import PosetLaws.Undecidability.Membership.FiniteMembership

/-!
# Computable enumerability of real feasibility and of membership

Computable enumerability of real feasibility and of membership in the finite image laws
(GUIDE.md §8): the three theorems of `Undecidability/Membership/Statements`.

Statement in words: the systems of polynomial equations and weak and strict inequalities with
integer coefficients that have a real solution form a computably enumerable set
(`realFeasibilityRE`); hence the pairs of a valid poset code and a rational law in `F(P)` form
a computably enumerable set (`finiteMembershipREUniform`), and so do the rational laws in `F(P)`
for a fixed finite poset (`finiteMembershipRE`).

Real feasibility is proved in `Tools/Computability/RealFeasibility` (through the algebraic
points of `Tarski`), the reduction in `Membership/FiniteMembership`.
-/

@[expose] public section

namespace PosetLaws.Undecidability

/-- **Real feasibility of polynomial systems with integer coefficients is computably
enumerable.** -/
theorem realFeasibilityRE : RealFeasibilityRE :=
  Tools.rePred_realFeasible

/-- **Membership of rational laws in `F(P)` is computably enumerable, uniformly in the
poset.** -/
theorem finiteMembershipREUniform : FiniteMembershipREUniform :=
  finiteMembershipREUniform_of_realFeasibilityRE realFeasibilityRE

/-- **Membership of rational laws in `F(P)` is computably enumerable**, for a fixed poset. -/
theorem finiteMembershipRE : FiniteMembershipRE :=
  finiteMembershipRE_of_finiteMembershipREUniform finiteMembershipREUniform

end PosetLaws.Undecidability
