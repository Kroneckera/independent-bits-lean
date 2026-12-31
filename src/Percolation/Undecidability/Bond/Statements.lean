/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Definability.PositivePrimitive.Defs
public import Percolation.Undecidability.Defs

/-!
# Polynomial tests and definability for bond networks

Specifications for `GUIDE.md` §10. The eight-terminal test is on a coordinate face. The
unrestricted test has one more terminal. The degree bound is uniform in the equation and the
number of terminals; the reduction is computable for each fixed arity.
-/

@[expose] public section

open PosetLaws
open scoped Percolation.Partitions Percolation.Codes

namespace Percolation

/-- Reduction from positive integral roots to strict violation on the eight-terminal face
where an exact anchor pair cannot coexist with another nonsingleton block. -/
def BondFaceEquationReduction : Prop :=
  ∃ (D : ℕ) (F : PolyList ℕ → PolyList (Setoid (Fin 8))), Computable F ∧
    ∀ P : PolyList ℕ, (F P).degree ≤ D ∧
      ∀ V : Set (Setoid (Fin 8) → ℝ), bondLaws (Fin 8) ⊆ V → V ⊆ bondClosure (Fin 8) →
        ((∃ μ ∈ V, (∀ π ∈ anchorForbiddenEvent 0 1, μ π = 0) ∧ (F P).eval μ < 0) ↔
          P.HasPosRoot)

/-- From nine terminals on, a single degree bound suffices for all equations and all
classes between finite bond laws and their closure. -/
def BondEquationReduction : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, 9 ≤ n → ∃ F : PolyList ℕ → PolyList (Setoid (Fin n)), Computable F ∧
    ∀ P : PolyList ℕ, (F P).degree ≤ D ∧
      ∀ V : Set (Setoid (Fin n) → ℝ), bondLaws (Fin n) ⊆ V → V ⊆ bondClosure (Fin n) →
        ((∃ μ ∈ V, (F P).eval μ < 0) ↔ P.HasPosRoot)

/-- At fixed bounded degree strict violation is c.e.-complete and validity is not c.e. -/
def BondPolynomialComplete : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, 9 ≤ n → ∀ V : Set (Setoid (Fin n) → ℝ),
    bondLaws (Fin n) ⊆ V → V ⊆ bondClosure (Fin n) →
      IsViolationComplete (fun Q => Q.degree ≤ D) V

/-- At nine terminals each program gives a bounded-degree inequality valid exactly when
that program does not halt on input zero. -/
def BondInequalityOfProgram : Prop :=
  ∃ (D : ℕ) (F : Nat.Partrec.Code → PolyList (Setoid (Fin 9))), Computable F ∧ ∀ c,
    (F c).degree ≤ D ∧ ((∀ μ ∈ bondLaws (Fin 9), 0 ≤ (F c).eval μ) ↔ ¬(c.eval 0).Dom)

/-- From eight terminals on the integers are parameter-free definable, and every c.e. set
reduces to satisfiability of positive primitive formulas with the law predicate. -/
def BondIntegersDefinable.{u} : Prop :=
  ∀ (T : Type u) [Finite T], 8 ≤ Nat.card T → ∀ V : Set (Setoid T → ℝ),
    bondLaws T ⊆ V → V ⊆ bondClosure T →
      IsDefinableFrom V (Set.range ((↑) : ℤ → ℝ)) ∧
      ∀ W : ℕ → Prop, REPred W →
        W ≤₀ fun φ : SetFormula => φ.IsPositivePrimitive ∧ ∃ env : ℕ → ℝ, φ.Holds V env

end Percolation
