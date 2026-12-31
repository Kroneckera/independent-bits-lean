/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Computability.PolyExpr
public import Mathlib.Basic.Real.Basic

/-!
# Systems of polynomial conditions with integer coefficients

Systems of polynomial conditions with integer coefficients, as syntax, and their real
feasibility (GUIDE.md §8). Definitions only; this module is part of the trust base of the
statements in `Undecidability/Membership/Statements`.

A system is a triple of lists of polynomial expressions (`Mrdp.PolyExpr`, integer coefficients,
variables `x 0, x 1, …`): equations `p = 0`, weak inequalities `p ≥ 0`, strict inequalities
`p > 0`. A system with rational coefficients is one of these after multiplying each condition
by a positive common denominator.
-/

@[expose] public section

namespace PosetLaws.Tools

open Mrdp

/-- A system of polynomial conditions with integer coefficients in the variables `x 0, x 1, …`,
as syntax: equations `p = 0`, weak inequalities `p ≥ 0` and strict inequalities `p > 0`. -/
abbrev PolySystem : Type := List PolyExpr × List PolyExpr × List PolyExpr

/-- A system is feasible over `ℝ` when some real point satisfies all its conditions. -/
def PolySystem.RealFeasible (S : PolySystem) : Prop :=
  ∃ x : ℕ → ℝ, (∀ p ∈ S.1, p.eval x = 0) ∧ (∀ p ∈ S.2.1, 0 ≤ p.eval x) ∧
    ∀ p ∈ S.2.2, 0 < p.eval x

end PosetLaws.Tools
