/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Computability.PolySystem
public import PosetLaws.Undecidability.Compactness.Statements

/-!
# Statements: computable enumerability of real feasibility and of membership

Statements of the computable enumerability of real feasibility and of membership of rational
laws in the finite image laws (GUIDE.md §8).

Statements:
* `RealFeasibilityRE`: the systems of polynomial equations and weak and strict inequalities
  with integer (equivalently rational) coefficients that have a real solution form a
  computably enumerable set.
* `FiniteMembershipRE`: for a fixed finite poset, the rational vectors in `F(P)` form a
  computably enumerable set.
* `FiniteMembershipREUniform`: the same uniformly in a poset given as data (`PosetCode`).
-/

@[expose] public section

namespace PosetLaws.Undecidability

open PosetLaws.Tools

/-- **Real feasibility of polynomial systems with rational coefficients is computably
enumerable.** -/
def RealFeasibilityRE : Prop :=
  REPred PolySystem.RealFeasible

/-- **Membership of rational laws in `F(P)` is computably enumerable**,
for a fixed finite poset. -/
def FiniteMembershipRE : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] [MeasurableSpace P] [Primcodable P],
    REPred fun q : RatVec P => q.toFun ∈ finiteImageLaws P

/-- **Membership of rational laws in `F(P)` is computably enumerable, uniformly in the poset**:
the pairs of a valid poset code and a rational vector in `F(P)` form a computably enumerable
set. -/
def FiniteMembershipREUniform : Prop :=
  REPred fun x : PosetCode × RatVec ℕ =>
    ∃ h : x.1.IsPartialOrder, x.2.onPoset x.1 h ∈ finiteImageLaws (x.1.Poset h)

end PosetLaws.Undecidability
