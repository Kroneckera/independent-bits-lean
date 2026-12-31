/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.ImageLaws
public import PosetLaws.Syntax.PolyListOps
public import Percolation.Law.Probability.Defs
public import Percolation.Undecidability.Definability.PositivePrimitive.Defs
public import Percolation.Undecidability.Syntax.PairLabels

/-!
# Pair connection matrices and polynomial validity

Specifications for `GUIDE.md` §10. A matrix records both orders of a pair. In the reduced
quadratic class only strictly increasing pairs are allowed: diagonal entries would supply
constant terms. The statements below do not depend on a choice of reduction.
-/

@[expose] public section

open PosetLaws
open scoped Percolation.Partitions

namespace Percolation

/-- The matrix of pair connection probabilities of a law. -/
noncomputable def connMatrix {T : Type*} [Finite T] (μ : Setoid T → ℝ) (e : T × T) : ℝ :=
  connProb μ e.1 e.2

/-- The image of a class of terminal laws under the matrix of pair probabilities. -/
noncomputable def pairLaws {T : Type*} [Finite T] (K : Set (Setoid T → ℝ)) : Set (T × T → ℝ) :=
  connMatrix '' K

/-- Matrices of pair probabilities of finite bond networks. -/
noncomputable def bondPairLaws (T : Type*) [Finite T] : Set (T × T → ℝ) := pairLaws (bondLaws T)

/-- Matrices of pair probabilities of finite site networks. -/
noncomputable def sitePairLaws (T : Type*) [Finite T] : Set (T × T → ℝ) := pairLaws (siteLaws T)

/-- Reduced quadratics in strictly upper-triangular coordinates. -/
def IsPairQuadratic {n : ℕ} (Q : PolyList (Fin n × Fin n)) : Prop :=
  Q.UsesOnly {e | e.1 < e.2} ∧ Q.IsReducedQuadratic

/-- The non-semialgebraicity assertion for bond pair matrices. -/
def BondPairLawsNotSemialgebraic.{u} : Prop :=
  ∀ (T : Type u) [Finite T], 4 ≤ Nat.card T →
    ∀ X : Set (T × T → ℝ), bondPairLaws T ⊆ X → X ⊆ closure (bondPairLaws T) →
      ¬IsSemialgebraicSet ℝ X

/-- Bounded-degree reduction of positive integral solvability to strict bond violation. -/
def BondPairEquationReduction : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, 6451 ≤ n → ∃ F : PolyList ℕ → PolyList (Fin n × Fin n), Computable F ∧
    ∀ P : PolyList ℕ, (F P).degree ≤ D ∧
      ∀ X : Set (Fin n × Fin n → ℝ), bondPairLaws (Fin n) ⊆ X →
        X ⊆ closure (bondPairLaws (Fin n)) → ((∃ x ∈ X, (F P).eval x < 0) ↔ P.HasPosRoot)

/-- Completeness at a single degree bound, uniform in the number of terminals. -/
def BondPairPolynomialComplete : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, 6451 ≤ n → ∀ X : Set (Fin n × Fin n → ℝ),
    bondPairLaws (Fin n) ⊆ X → X ⊆ closure (bondPairLaws (Fin n)) →
      IsViolationComplete (fun Q => Q.degree ≤ D) X

/-- Translation from nonhalting to validity on bond pair matrices. -/
def BondPairInequalityOfProgram : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, 6451 ≤ n →
    ∃ F : Nat.Partrec.Code → PolyList (Fin n × Fin n), Computable F ∧
      ∀ c : Nat.Partrec.Code, (F c).degree ≤ D ∧
        ∀ X : Set (Fin n × Fin n → ℝ), bondPairLaws (Fin n) ⊆ X →
          X ⊆ closure (bondPairLaws (Fin n)) →
            ((∀ x ∈ X, 0 ≤ (F c).eval x) ↔ ¬(c.eval 0).Dom)

/-- A reduction with only reduced quadratic outputs. -/
def BondPairQuadraticReduction : Prop :=
  ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ F : PolyList ℕ → PolyList (Fin n × Fin n), Computable F ∧
    ∀ P : PolyList ℕ, IsPairQuadratic (F P) ∧
      ∀ X : Set (Fin n × Fin n → ℝ), bondPairLaws (Fin n) ⊆ X →
        X ⊆ closure (bondPairLaws (Fin n)) → ((∃ x ∈ X, (F P).eval x < 0) ↔ P.HasPosRoot)

/-- Completeness of reduced quadratic violation on bond pair matrices. -/
def BondPairQuadraticUndecidable : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ X : Set (Fin n × Fin n → ℝ),
    bondPairLaws (Fin n) ⊆ X → X ⊆ closure (bondPairLaws (Fin n)) →
      IsViolationComplete IsPairQuadratic X

/-- Reduction to site pair matrices, with the input arity and degree as parameters. -/
def SitePairEquationReduction : Prop :=
  ∀ n : ℕ, ∃ F : ℕ × ℕ × PolyList ℕ → PolyList (Fin n × Fin n), Computable F ∧
    ∀ b g : ℕ, 1 ≤ b → b + 276000 ≤ n →
      ∀ P : PolyList ℕ, (∀ t ∈ P, ∀ i ∈ t.2, i < b) → P.degree ≤ g →
        (F (b, g, P)).degree ≤ max 8 (2 * g + 2) ∧
        ∀ X : Set (Fin n × Fin n → ℝ), sitePairLaws (Fin n) ⊆ X →
          X ⊆ closure (sitePairLaws (Fin n)) →
            ((∃ x ∈ X, (F (b, g, P)).eval x < 0) ↔ P.HasPosRoot)

/-- Completeness of bounded-degree violation on site pair matrices. -/
def SitePairPolynomialComplete : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, 276009 ≤ n → ∀ X : Set (Fin n × Fin n → ℝ),
    sitePairLaws (Fin n) ⊆ X → X ⊆ closure (sitePairLaws (Fin n)) →
      IsViolationComplete (fun Q => Q.degree ≤ D) X

/-- Completeness of reduced quadratic violation on site pair matrices. -/
def SitePairQuadraticUndecidable : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ X : Set (Fin n × Fin n → ℝ),
    sitePairLaws (Fin n) ⊆ X → X ⊆ closure (sitePairLaws (Fin n)) →
      IsViolationComplete IsPairQuadratic X

/-- Uniform decidability of affine and homogeneous inequalities on any family of probability
laws containing the bond laws. -/
def PairValidityDecidable : Prop :=
  ∀ K : (n : ℕ) → Set (Setoid (Fin n) → ℝ),
    (∀ n, bondLaws (Fin n) ⊆ K n) → (∀ n, K n ⊆ simplex (Setoid (Fin n))) →
      (ComputablePred fun x : ℕ × PolyList (ℕ × ℕ) =>
        x.2.degree ≤ 1 ∧ ∀ μ ∈ K x.1, 0 ≤ x.2.eval (pairConn μ)) ∧
      ComputablePred fun x : (ℕ × ℕ) × PolyList (ℕ × ℕ) =>
        UsesLabels x.1.1 x.2 ∧ x.2.IsHomogeneous x.1.2 ∧
          ∀ μ ∈ K x.1.1, 0 ≤ x.2.eval (pairConn μ)

end Percolation
