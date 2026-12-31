/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Tactic.TypeStar

/-!
# Integer polynomials and linear forms as syntax

The instances of the decision problems are polynomials and linear forms with integer coefficients
in the coordinates of a vector `x : σ → R`, where `R` is a commutative ring, mostly `ℝ`. An
algorithm reads them as syntax:

* `PolyList σ`: an integer polynomial, given by the list of its monomials, each an integer
  coefficient and the list of its factors, repeated with multiplicity. `PolyList.eval` is its value
  at `x`, `PolyList.degree` its degree, and `PolyList.IsHomogeneous d` says that all monomials have
  the degree `d`. A polynomial in the unknowns `0, 1, 2, …` is also an equation, and
  `PolyList.HasPosRoot` says that it has a solution in positive integers.
* `LinForm σ`: an integer linear form, given by a list of terms `(a, c)`, each standing for
  `c * x a` (`LinForm.eval`).
* `oneNegSquare (L, Z)`: the quadratic form `∑ⱼ Lⱼ(x)² - Z(x)²` of a list `L` of linear forms and a
  linear form `Z`.

There is no cancellation: monomials and terms are never merged. The arithmetic of these objects is
in `Syntax/PolyList` and `Syntax/LinForm`.
-/

@[expose] public section

namespace PosetLaws

variable {σ R : Type*} [CommRing R]

/-! ### Polynomials -/

/-- An integer polynomial in the unknowns `σ`, given as syntax: a list of monomials, each an integer
coefficient and the list of its factors, repeated with multiplicity. A monomial without factors is
a constant. -/
abbrev PolyList (σ : Type*) : Type _ :=
  List (ℤ × List σ)

namespace PolyList

/-- The value of a polynomial at `x`. -/
def eval (P : PolyList σ) (x : σ → R) : R :=
  (P.map fun t => (t.1 : R) * (t.2.map x).prod).sum

/-- The degree of a polynomial as syntax: the largest number of factors of a monomial. -/
def degree (P : PolyList σ) : ℕ :=
  (P.map fun t => t.2.length).foldr max 0

/-- The value of the empty sum. -/
@[simp]
theorem eval_nil (x : σ → R) : eval ([] : PolyList σ) x = 0 :=
  rfl

/-- The value of a sum with a first monomial. -/
@[simp]
theorem eval_cons (t : ℤ × List σ) (P : PolyList σ) (x : σ → R) :
    eval (t :: P) x = t.1 * (t.2.map x).prod + P.eval x := by
  simp [eval]

/-- The degree of the empty sum. -/
@[simp]
theorem degree_nil : degree ([] : PolyList σ) = 0 :=
  rfl

/-- The degree of a sum with a first monomial. -/
@[simp]
theorem degree_cons (t : ℤ × List σ) (P : PolyList σ) :
    degree (t :: P) = max t.2.length P.degree :=
  rfl

/-- A polynomial as syntax has degree at most `d` when each of its monomials has at most `d`
factors. -/
theorem degree_le_iff {P : PolyList σ} {d : ℕ} : P.degree ≤ d ↔ ∀ t ∈ P, t.2.length ≤ d := by
  induction P with
  | nil => simp
  | cons t P ih => rw [degree_cons, max_le_iff, ih, List.forall_mem_cons]

/-- A polynomial as syntax is homogeneous of degree `d`: every monomial has exactly `d` factors. -/
def IsHomogeneous (d : ℕ) (P : PolyList σ) : Prop :=
  ∀ t ∈ P, t.2.length = d

/-- The equation `P = 0`, in the unknowns `0, 1, 2, …`, has a solution in positive integers. -/
def HasPosRoot (P : PolyList ℕ) : Prop :=
  ∃ z : ℕ → ℕ, (∀ i, 0 < z i) ∧ P.eval (fun i => (z i : ℤ)) = 0

end PolyList

/-! ### Linear forms -/

/-- An integer linear form in the unknowns `σ`, given as syntax: a list of terms `(a, c)`, each
standing for `c * x a`. -/
abbrev LinForm (σ : Type*) : Type _ :=
  List (σ × ℤ)

/-- The value of a linear form at `x`. -/
def LinForm.eval (L : LinForm σ) (x : σ → R) : R :=
  (L.map fun t => (t.2 : R) * x t.1).sum

/-- The value of the empty form. -/
@[simp]
theorem LinForm.eval_nil (x : σ → R) : LinForm.eval ([] : LinForm σ) x = 0 :=
  rfl

/-- The value of a form with a first term. -/
@[simp]
theorem LinForm.eval_cons (t : σ × ℤ) (L : LinForm σ) (x : σ → R) :
    LinForm.eval (t :: L) x = t.2 * x t.1 + L.eval x := by
  simp [LinForm.eval]

/-! ### Quadratic forms -/

/-- The quadratic form `∑ⱼ Lⱼ(x)² - Z(x)²` of a pair `e = (L, Z)` of a list of linear forms and a
linear form. -/
def oneNegSquare (e : List (LinForm σ) × LinForm σ) (x : σ → R) : R :=
  (e.1.map fun L => L.eval x ^ 2).sum - e.2.eval x ^ 2

/-- Unfolding of `oneNegSquare`. -/
theorem oneNegSquare_def (e : List (LinForm σ) × LinForm σ) (x : σ → R) :
    oneNegSquare e x = (e.1.map fun L => L.eval x ^ 2).sum - e.2.eval x ^ 2 :=
  rfl

end PosetLaws
