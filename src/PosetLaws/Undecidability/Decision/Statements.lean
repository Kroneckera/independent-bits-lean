/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Membership.Statements

/-!
# Statements: decidability of real feasibility and of membership with `m` inputs

Statements of the decidability of real feasibility and of membership of rational laws in the
finite image laws with a fixed number of inputs (GUIDE.md §9).

The decision procedure for real feasibility is the decidability of the existential theory of the
real field (Tarski); see S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*.

`F_m(P)` (`finiteImageLawsDim P m`) is the set of laws of monotone maps `{0,1}^m → P` under `m`
independent Bernoulli inputs: the definition of `finiteImageLaws` (`PosetLaws/ImageLaws.lean`)
with the number of inputs fixed to `m`. `F(P)` is the union of the `F_m(P)`
(`finiteImageLaws_eq_iUnion`).

Statements:
* `RealFeasibilityDecidable`: real feasibility of systems of polynomial equations and weak and
  strict inequalities with integer (equivalently rational) coefficients is decidable.
* `FiniteMembershipDimDecidable`: for a fixed finite poset, membership of a rational vector in
  `F_m(P)` is decidable, `m` an input.
* `FiniteMembershipDimDecidableUniform`: the same uniformly in a poset given as data
  (`PosetCode`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PosetLaws.Undecidability

open PosetLaws.Tools

/-- **Real feasibility of polynomial systems with rational coefficients is decidable.** -/
def RealFeasibilityDecidable : Prop :=
  ComputablePred PolySystem.RealFeasible

/-- **Membership of rational laws in `F_m(P)` is decidable**, `m` an input, for a fixed finite
poset. -/
def FiniteMembershipDimDecidable : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] [MeasurableSpace P] [Primcodable P],
    ComputablePred fun x : ℕ × RatVec P => x.2.toFun ∈ finiteImageLawsDim P x.1

/-- **Membership of rational laws in `F_m(P)` is decidable, uniformly in the poset**: the triples
of a valid poset code, a number `m` of inputs and a rational vector on `ℕ` whose reading on the
coded poset lies in `F_m(P)` form a decidable set. -/
def FiniteMembershipDimDecidableUniform : Prop :=
  ComputablePred fun x : (PosetCode × ℕ) × RatVec ℕ =>
    ∃ h : x.1.1.IsPartialOrder, x.2.onPoset x.1.1 h ∈ finiteImageLawsDim (x.1.1.Poset h) x.1.2

end PosetLaws.Undecidability
