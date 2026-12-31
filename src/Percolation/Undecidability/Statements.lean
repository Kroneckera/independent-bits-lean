/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Real.Name
public import Mathlib.Computability.Reduce
public import Percolation.Undecidability.Defs

/-!
# Statements on computability, undecidability and definability of the law spaces

Outline: `GUIDE.md` §10.10. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
§6.3 and §6.4.

The headline theorems of this part are recorded here as `def … : Prop`, without proofs. This file
imports only definitions, and `PercolationChallenge.lean` tests the proofs of
`Percolation.Undecidability.Main` and of the modules named there against it.

* **Computability.** `LawSpacesComputablyCompact`: the closures of the law spaces are computably
  compact, uniformly in the number of terminals and the size of the hyperedges (proved from the
  explicit influence bound: `lawSpacesComputablyCompact` in
  `Percolation.Undecidability.Compactness.ExplicitLaws`).
* **Undecidability at a fixed number of terminals**, for bond networks without edges between
  hidden vertices (`hubLaws`): violation of polynomials of a fixed degree is c.e.-complete from
  `36` terminals on (from Jones's nine unknowns); the forms `∑ⱼ Lⱼ² - Z²` and linear systems with
  one strict inequality are undecidable from `551` terminals on (from Jones's universal pair
  `(58, 4)`).
* **Definability.** For at least three terminals no set between the laws of finite bond networks
  and their closure is semialgebraic, even with real parameters. (For three terminals the site
  laws are semialgebraic and validity on them is decidable: `isSemialgebraicSet_siteLaws_fin_three`
  and `computablePred_forall_mem_siteLaws_fin_three_nonneg`, from `SiteLawsThree`.)

The approximation of the closures by few random hyperedges at a power rate
(`exists_tvDist_le_rpow`), the computable compactness of each closure separately
(`LawSpacesComputablyCompact.isComputablyCompact_closure_rankLaws`,
`LawSpacesComputablyCompact.isComputablyCompact_closure_hyperLaws`), the c.e. violation sets of the
closures (`rePred_exists_mem_closure_rankLaws_eval_neg`,
`rePred_exists_mem_closure_hyperLaws_eval_neg`), the generic consequences of computable
compactness (`IsComputablyCompact.rePred_notMem` and the lemmas after it) and the connectivity of
coordinate faces (`IsBiasStable.exists_joinedIn_pointMass`) are library theorems.

Laws of partitions of `Fin n` are vectors `Setoid (Fin n) → ℝ`, polynomials in their masses are
`PolyList (Setoid (Fin n))`, and the encodings are those of `Percolation.Codes`.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open PosetLaws.Undecidability (RatVec)
open scoped Percolation.Partitions Percolation.Codes
open PosetLaws

namespace Percolation

universe u

/-! ### Computable compactness -/

/-- The closures of the law spaces are **computably compact, uniformly**: one computable function
of `(n, k, j)` lists rational laws of networks on `Fin n` with hyperedges of at most `k` members,
such that every law of the closure is within total variation `1 / (j + 1)` of one of them; and
one computable function of `(n, j)` does the same for hyperedge networks. Laws are read through
`partitionCode`. (Theorem 6.1, part 1; proved from the explicit influence bound.) -/
def LawSpacesComputablyCompact : Prop :=
  (∃ net : ℕ × ℕ × ℕ → List (RatVec ℕ), Computable net ∧ ∀ n k j : ℕ,
    (∀ q ∈ net (n, k, j), q.onPartitions n ∈ rankLaws (Fin n) k) ∧
      ∀ μ ∈ closure (rankLaws (Fin n) k), ∃ q ∈ net (n, k, j),
        tvDist μ (q.onPartitions n) ≤ 1 / (j + 1)) ∧
  ∃ net : ℕ × ℕ → List (RatVec ℕ), Computable net ∧ ∀ n j : ℕ,
    (∀ q ∈ net (n, j), q.onPartitions n ∈ hyperLaws (Fin n)) ∧
      ∀ μ ∈ closure (hyperLaws (Fin n)), ∃ q ∈ net (n, j),
        tvDist μ (q.onPartitions n) ≤ 1 / (j + 1)

/-! ### Undecidability for bond networks without edges between hidden vertices -/

/-- **Violation of polynomials on the hub laws is c.e.-complete from `36` terminals on**
(Theorem 6.4, part 1). For some degree bound `D` and every `n ≥ 36`, the polynomials of degree at
most `D` that are negative at some law of `hubLaws (Fin n)` form a computably enumerable set to
which every computably enumerable set reduces; the polynomials of degree at most `D` that are
nonnegative on `hubLaws (Fin n)` do not form a computably enumerable set; and nonnegativity is not
decidable. -/
def HubPolynomialComplete : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, 36 ≤ n →
    (REPred fun Q : PolyList (Setoid (Fin n)) =>
      Q.degree ≤ D ∧ ∃ μ ∈ hubLaws (Fin n), Q.eval μ < 0) ∧
    (∀ W : ℕ → Prop, REPred W → W ≤₀ fun Q : PolyList (Setoid (Fin n)) =>
      Q.degree ≤ D ∧ ∃ μ ∈ hubLaws (Fin n), Q.eval μ < 0) ∧
    (¬REPred fun Q : PolyList (Setoid (Fin n)) =>
      Q.degree ≤ D ∧ ∀ μ ∈ hubLaws (Fin n), 0 ≤ Q.eval μ) ∧
    ¬ComputablePred fun Q : PolyList (Setoid (Fin n)) => ∀ μ ∈ hubLaws (Fin n), 0 ≤ Q.eval μ

/-- **Quadratic forms and linear feasibility are undecidable from `551` terminals on**
(Theorem 6.4, part 2). For every `n ≥ 551`:

* every computably enumerable set reduces to the pairs `(L, Z)`, with `Z` of nonnegative
  coefficients, whose form `∑ⱼ Lⱼ² - Z²` is negative at some law of `hubLaws (Fin n)`; the forms
  with `Z` of nonnegative coefficients that are nonnegative on `hubLaws (Fin n)` do not form a
  computably enumerable set; and nonnegativity is not decidable;
* every computably enumerable set `W` has a computable reduction to systems of linear equalities,
  weak inequalities and one strict inequality in the masses that are feasible on `hubLaws (Fin n)`
  for `j ∈ W` and are not feasible even on its closure for `j ∉ W`; so feasibility is undecidable
  on both sets. -/
def HubQuadraticUndecidable : Prop :=
  ∀ n : ℕ, 551 ≤ n →
    ((∀ W : ℕ → Prop, REPred W →
      W ≤₀ fun e : List (LinForm (Setoid (Fin n))) × LinForm (Setoid (Fin n)) =>
        (∀ t ∈ e.2, 0 ≤ t.2) ∧ ∃ μ ∈ hubLaws (Fin n), oneNegSquare e μ < 0) ∧
    (¬REPred fun e : List (LinForm (Setoid (Fin n))) × LinForm (Setoid (Fin n)) =>
      (∀ t ∈ e.2, 0 ≤ t.2) ∧ ∀ μ ∈ hubLaws (Fin n), 0 ≤ oneNegSquare e μ) ∧
    ¬ComputablePred fun e : List (LinForm (Setoid (Fin n))) × LinForm (Setoid (Fin n)) =>
      ∀ μ ∈ hubLaws (Fin n), 0 ≤ oneNegSquare e μ) ∧
    (∀ W : ℕ → Prop, REPred W → ∃ f : ℕ → LinSystem (Setoid (Fin n)), Computable f ∧ ∀ j,
      (W j → (f j).Feasible (hubLaws (Fin n))) ∧
        ((f j).Feasible (closure (hubLaws (Fin n))) → W j)) ∧
    (¬ComputablePred fun s : LinSystem (Setoid (Fin n)) => s.Feasible (hubLaws (Fin n))) ∧
    ¬ComputablePred fun s : LinSystem (Setoid (Fin n)) => s.Feasible (closure (hubLaws (Fin n)))

/-! ### Definability -/

/-- **Bond percolation is not semialgebraic** (Theorem 6.2, part 1): for at least three terminals
no set between the laws of finite bond networks and their closure is semialgebraic, even with real
parameters. -/
def BondLawsNotSemialgebraic : Prop :=
  ∀ (T : Type u) [Finite T], 3 ≤ Nat.card T → ∀ X : Set (Setoid T → ℝ),
    bondLaws T ⊆ X → X ⊆ bondClosure T → ¬IsSemialgebraicSet ℝ X

end Percolation
