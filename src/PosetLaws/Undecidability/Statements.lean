/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.ImageLaws
public import PosetLaws.Syntax.Defs
public import Mathlib.Computability.RE

/-!
# Statements: undecidability of quadratic validity

Statements of the undecidability of quadratic validity on the closure of the finite image laws
of a Boolean cube (GUIDE.md §6).

The cube `B m = {0,1}^m`, ordered coordinatewise, is `Cube m`. `U(B m)` is the closure of
`finiteImageLaws (Cube m)` in `Cube m → ℝ`. An instance is a list of integer linear forms
`L₁, …, L_b` and one more form `Z` in the `2^m` atom masses of a law, given as syntax
(`LinForm (Cube m)`: a list of terms `(v, c)`, each standing for `c · μ v`; constants are multiples
of the total mass). It is valid when `oneNegSquare (L, Z) μ = ∑ⱼ Lⱼ(μ)² - Z(μ)² ≥ 0` for every
`μ ∈ U(B m)`.

Statements:
* `QuadraticValidityNotRE`: for every `m ≥ 34` the valid instances whose `Z` has nonnegative
  coefficients do not form a computably enumerable set.
* `QuadraticValidityUndecidable`: for every `m ≥ 34` validity is undecidable and its valid instances
  are not computably enumerable, also among the instances whose `Z` has nonnegative coefficients.
* `QuadraticValidityFinite`: each instance has the same answer on the finite image laws as on
  their closure.
* `QuadraticViolationRE`: the invalid instances form a computably enumerable set.
-/

@[expose] public section

namespace PosetLaws.Undecidability

/-- The Boolean cube `B m = {0,1}^m`, ordered coordinatewise (`false < true`). -/
abbrev Cube (m : ℕ) : Type := Fin m → Bool

/-- An instance is valid on `U(B m)`: its quadratic is nonnegative on the closure of the finite
image laws. -/
def QuadValid (m : ℕ) (e : List (LinForm (Cube m)) × LinForm (Cube m)) : Prop :=
  ∀ μ ∈ closure (finiteImageLaws (Cube m)), 0 ≤ oneNegSquare e μ

/-- **Valid instances are not computably enumerable**, for every `m ≥ 34`: the valid instances
whose form `Z` has nonnegative coefficients do not form a computably enumerable set.
Undecidability itself is `QuadraticValidityUndecidable`. -/
def QuadraticValidityNotRE : Prop :=
  ∀ m, 34 ≤ m → ¬REPred fun e : List (LinForm (Cube m)) × LinForm (Cube m) =>
    (∀ t ∈ e.2, 0 ≤ t.2) ∧ QuadValid m e

/-- **Quadratic validity on `U(B m)` is undecidable** for every `m ≥ 34`: no algorithm decides
it, its valid instances are not computably enumerable, and it stays undecidable among the
instances whose form `Z` has nonnegative coefficients. -/
def QuadraticValidityUndecidable : Prop :=
  ∀ m, 34 ≤ m →
    ¬ComputablePred (QuadValid m) ∧ ¬REPred (QuadValid m) ∧
      ¬ComputablePred fun e : List (LinForm (Cube m)) × LinForm (Cube m) => (∀ t ∈ e.2, 0 ≤ t.2) ∧ QuadValid m e

/-- The answer is the same on the finite image laws as on their closure. -/
def QuadraticValidityFinite : Prop :=
  ∀ m (e : List (LinForm (Cube m)) × LinForm (Cube m)),
    QuadValid m e ↔ ∀ μ ∈ finiteImageLaws (Cube m), 0 ≤ oneNegSquare e μ

/-- The invalid instances form a computably enumerable set. -/
def QuadraticViolationRE : Prop :=
  ∀ m, REPred fun e : List (LinForm (Cube m)) × LinForm (Cube m) => ¬QuadValid m e

end PosetLaws.Undecidability
