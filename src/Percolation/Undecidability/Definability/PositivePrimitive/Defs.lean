/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.Defs
public import Mathlib.Computability.Reduce
public import Percolation.Undecidability.Definability.SetFormula

/-!
# Positive primitive formulas and violation-complete classes: definitions

See `GUIDE.md` §10. The syntactic fragment admits only positive occurrences of the added
predicate. `IsViolationComplete` packages the completeness of strict violation for a class of
polynomials over a set of laws.
-/

@[expose] public section

open PosetLaws Tarski

namespace Percolation

namespace SetFormula

/-- The fragment generated from quantifier-free ordered ring formulas and membership atoms
by conjunction and existential quantification. -/
def IsPositivePrimitive : SetFormula → Prop
  | .real φ => φ.IsQF
  | .mem _ => True
  | .not _ => False
  | .and φ ψ => φ.IsPositivePrimitive ∧ ψ.IsPositivePrimitive
  | .ex φ => φ.IsPositivePrimitive

/-- An ordered ring formula is allowed precisely when it is quantifier-free. -/
@[simp] theorem isPositivePrimitive_real {φ : Formula} :
    (real φ).IsPositivePrimitive ↔ φ.IsQF := Iff.rfl

/-- Membership is an atom of the fragment. -/
@[simp] theorem isPositivePrimitive_mem (l : List ℕ) : (mem l).IsPositivePrimitive := trivial

/-- Negation in the extended language is excluded. -/
@[simp] theorem not_isPositivePrimitive_not (φ : SetFormula) : ¬φ.not.IsPositivePrimitive := id

/-- Conjunction preserves and reflects membership of both arguments in the fragment. -/
@[simp] theorem isPositivePrimitive_and {φ ψ : SetFormula} :
    (φ.and ψ).IsPositivePrimitive ↔ φ.IsPositivePrimitive ∧ ψ.IsPositivePrimitive := Iff.rfl

/-- A leading existential quantifier does not affect membership in the fragment. -/
@[simp] theorem isPositivePrimitive_ex {φ : SetFormula} :
    φ.ex.IsPositivePrimitive ↔ φ.IsPositivePrimitive := Iff.rfl

/-- Bind any number of variables of a positive primitive formula. -/
theorem IsPositivePrimitive.exN {φ : SetFormula} (hφ : φ.IsPositivePrimitive) (n : ℕ) :
    (SetFormula.exN n φ).IsPositivePrimitive := by
  induction n generalizing φ with
  | zero => exact hφ
  | succ n ih => exact ih (φ := φ.ex) hφ

end SetFormula

/-- The anchors form a block and two different terminals outside it are connected. -/
def anchorForbiddenEvent {T : Type*} (a b : T) : Set (Setoid T) :=
  {π | π a b ∧ (∀ x, π a x → x = a ∨ x = b) ∧
    ∃ x y, x ∉ ({a, b} : Set T) ∧ y ∉ ({a, b} : Set T) ∧ x ≠ y ∧ π x y}

/-- Membership criterion for the forbidden anchor event. -/
theorem mem_anchorForbiddenEvent {T : Type*} {a b : T} {π : Setoid T} :
    π ∈ anchorForbiddenEvent a b ↔ π a b ∧ (∀ x, π a x → x = a ∨ x = b) ∧
      ∃ x y, x ∉ ({a, b} : Set T) ∧ y ∉ ({a, b} : Set T) ∧ x ≠ y ∧ π x y := Iff.rfl

/-- Strict violations are c.e.-complete and validity is neither c.e. nor decidable within `A`. -/
structure IsViolationComplete {σ : Type*} [Primcodable σ] (A : PolyList σ → Prop)
    (X : Set (σ → ℝ)) : Prop where
  /-- The strict violations can be enumerated. -/
  rePred_violation : REPred fun Q : PolyList σ => A Q ∧ ∃ x ∈ X, Q.eval x < 0
  /-- All c.e. predicates reduce to strict violation. -/
  complete (W : ℕ → Prop) : REPred W → W ≤₀ fun Q : PolyList σ => A Q ∧ ∃ x ∈ X, Q.eval x < 0
  /-- Valid inequalities in the class cannot be enumerated. -/
  not_rePred_validity : ¬REPred fun Q : PolyList σ => A Q ∧ ∀ x ∈ X, 0 ≤ Q.eval x
  /-- Validity in the class is undecidable. -/
  not_computablePred_validity : ¬ComputablePred fun Q : PolyList σ => A Q ∧ ∀ x ∈ X, 0 ≤ Q.eval x

end Percolation
