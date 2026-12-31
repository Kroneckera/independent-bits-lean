/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Computability.Reduce
public import Percolation.Undecidability.Definability.SetFormula
public import Percolation.Undecidability.Defs

/-!
# Statements on undecidability for site percolation at a fixed number of terminals

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

The headline theorems of this part are recorded here as `def … : Prop`, without proofs. This file
imports only definitions, and `PercolationChallenge.lean` tests the proofs of
`Percolation.Undecidability.Site.Main` against it.

The sets of laws are all sets `V` between the site laws `siteLaws (Fin n)` and their closure; the
two ends are the two cases of the catalog.

* `SitePolynomialComplete`: from `2821 = 9 * 312 + 13` terminals on, violation of integer
  polynomials of a fixed degree is c.e.-complete (Jones's nine unknowns).
* `SiteQuadraticUndecidable`: from `5256 = (314 + 3 * 17) * 14 + 3 * 18 + 92` terminals on, the
  same for the forms `∑ⱼ Lⱼ² - Z²` with `Z` of nonnegative coefficients, and feasibility of linear
  systems with one strict inequality is undecidable (the universal pair `(14, 226572)`).
* `SiteLawsNotSemialgebraic`: from `36` terminals on, `V` is not semialgebraic, even with real
  parameters.
* `SiteIntegersDefinable`: from `36` terminals on, the integers are definable from `V`, and the set
  formulas that hold on `V` for all real assignments are not computably decidable.
-/

@[expose] public section

open scoped Percolation.Partitions Percolation.Codes
open PosetLaws

namespace Percolation

universe u

/-- **Violation of polynomials on the site laws is c.e.-complete from `2821` terminals on**
(Theorem 6.3, part 1). For some degree bound `D`, every `n ≥ 2821` and every set `V` between the
laws of site percolation with `n` terminals and their closure, the polynomials of degree at most
`D` that are negative at some law of `V` form a computably enumerable set to which every
computably enumerable set reduces; the polynomials of degree at most `D` that are nonnegative on
`V` do not form a computably enumerable set; and nonnegativity on `V` is not decidable. -/
def SitePolynomialComplete : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, 2821 ≤ n → ∀ V : Set (Setoid (Fin n) → ℝ),
    siteLaws (Fin n) ⊆ V → V ⊆ closure (siteLaws (Fin n)) →
      (REPred fun Q : PolyList (Setoid (Fin n)) => Q.degree ≤ D ∧ ∃ μ ∈ V, Q.eval μ < 0) ∧
      (∀ W : ℕ → Prop, REPred W →
        W ≤₀ fun Q : PolyList (Setoid (Fin n)) => Q.degree ≤ D ∧ ∃ μ ∈ V, Q.eval μ < 0) ∧
      (¬REPred fun Q : PolyList (Setoid (Fin n)) => Q.degree ≤ D ∧ ∀ μ ∈ V, 0 ≤ Q.eval μ) ∧
      ¬ComputablePred fun Q : PolyList (Setoid (Fin n)) => ∀ μ ∈ V, 0 ≤ Q.eval μ

/-- **Quadratic forms and linear feasibility are undecidable from `5256` terminals on**
(Theorem 6.3, parts 2 and 3). For every `n ≥ 5256` and every set `V` between the laws of site
percolation with `n` terminals and their closure:

* the pairs `(L, Z)`, with `Z` of nonnegative coefficients, whose form `∑ⱼ Lⱼ² - Z²` is negative at
  some law of `V` form a computably enumerable set to which every computably enumerable set
  reduces; the forms with `Z` of nonnegative coefficients that are nonnegative on `V` do not form
  a computably enumerable set; and nonnegativity on `V` is not decidable;
* every computably enumerable set `W` has a computable reduction to systems of linear equalities,
  weak inequalities and one strict inequality in the masses that are feasible on
  `siteLaws (Fin n)` for `j ∈ W` and are not feasible even on its closure for `j ∉ W`; so
  feasibility on `V` is undecidable. -/
def SiteQuadraticUndecidable : Prop :=
  ∀ n : ℕ, 5256 ≤ n →
    (∀ V : Set (Setoid (Fin n) → ℝ), siteLaws (Fin n) ⊆ V → V ⊆ closure (siteLaws (Fin n)) →
      (REPred fun e : List (LinForm (Setoid (Fin n))) × LinForm (Setoid (Fin n)) =>
        (∀ t ∈ e.2, 0 ≤ t.2) ∧ ∃ μ ∈ V, oneNegSquare e μ < 0) ∧
      (∀ W : ℕ → Prop, REPred W →
        W ≤₀ fun e : List (LinForm (Setoid (Fin n))) × LinForm (Setoid (Fin n)) =>
          (∀ t ∈ e.2, 0 ≤ t.2) ∧ ∃ μ ∈ V, oneNegSquare e μ < 0) ∧
      (¬REPred fun e : List (LinForm (Setoid (Fin n))) × LinForm (Setoid (Fin n)) =>
        (∀ t ∈ e.2, 0 ≤ t.2) ∧ ∀ μ ∈ V, 0 ≤ oneNegSquare e μ) ∧
      (¬ComputablePred fun e : List (LinForm (Setoid (Fin n))) × LinForm (Setoid (Fin n)) =>
        ∀ μ ∈ V, 0 ≤ oneNegSquare e μ) ∧
      ¬ComputablePred fun s : LinSystem (Setoid (Fin n)) => s.Feasible V) ∧
    ∀ W : ℕ → Prop, REPred W → ∃ f : ℕ → LinSystem (Setoid (Fin n)), Computable f ∧ ∀ j,
      (W j → (f j).Feasible (siteLaws (Fin n))) ∧
        ((f j).Feasible (closure (siteLaws (Fin n))) → W j)

/-- **Site percolation is not semialgebraic from `36` terminals on** (Theorem 6.3, definability):
no set between the laws of site percolation and their closure is semialgebraic, even with real
parameters. -/
def SiteLawsNotSemialgebraic : Prop :=
  ∀ (T : Type u) [Finite T], 36 ≤ Nat.card T → ∀ X : Set (Setoid T → ℝ),
    siteLaws T ⊆ X → X ⊆ closure (siteLaws T) → ¬IsSemialgebraicSet ℝ X

/-- **Site percolation defines the integers from `36` terminals on**: for every finite `T` with
`36 ≤ Nat.card T` and every set `V` between the site laws of `T` and their closure, the integers
are definable from `V`, and the set formulas that hold on `V` for every assignment of real numbers
to their variables do not form a computable set. -/
def SiteIntegersDefinable : Prop :=
  ∀ (T : Type u) [Finite T], 36 ≤ Nat.card T → ∀ V : Set (Setoid T → ℝ),
    siteLaws T ⊆ V → V ⊆ closure (siteLaws T) →
      IsDefinableFrom V (Set.range ((↑) : ℤ → ℝ)) ∧
      ¬ComputablePred fun φ : SetFormula => ∀ env : ℕ → ℝ, φ.Holds V env

end Percolation
