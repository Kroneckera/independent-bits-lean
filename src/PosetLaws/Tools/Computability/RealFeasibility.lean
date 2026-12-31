/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Computability.FeasCert
public import Mrdp.NumberTheory.Dioph.REPred
public import Tarski.RealAlgebraicGeometry.Semialgebraic.AlgebraicPoints

/-!
# Real feasibility of polynomial systems with integer coefficients is computably enumerable

Outline: GUIDE.md §8.

Statement in words: the systems of polynomial equations, weak inequalities and strict
inequalities with integer coefficients that have a real solution form a computably enumerable
set (`PosetLaws.Tools.rePred_realFeasible`).

Proof: such a system is feasible iff it has a certificate (`FeasCert`), and validity of
certificates is decidable, computably (`computablePred_certValid`); so feasibility is the
projection of a decidable predicate. A valid certificate gives a solution
(`realFeasible_of_certValid`). Conversely, the solutions in the finitely many variables that
occur form a nonempty `ℚ`-semialgebraic set (`isSemialgebraic_solSet`), which contains a point
with algebraic coordinates (`Tarski`: `IsSemialgebraic.exists_mem_forall_isAlgebraic`;
`exists_isAlgebraic_of_realFeasible`), and a solution with algebraic coordinates has a valid
certificate (`exists_certValid_of_isAlgebraic`).
-/

@[expose] public section

namespace PosetLaws.Tools

open Mrdp IntPoly

/-! ### A feasible system has an algebraic solution -/

/-- A polynomial expression as a polynomial in `n` rational variables, the variables `x i` with
`i ≥ n` being `0`. -/
noncomputable def toMv (n : ℕ) (P : PolyExpr) : MvPolynomial (Fin n) ℚ :=
  P.eval fun i => if h : i < n then MvPolynomial.X ⟨i, h⟩ else 0

/-- Evaluating `toMv n P` at `y` evaluates `P` at the extension of `y` by zero. -/
theorem aeval_toMv (n : ℕ) (P : PolyExpr) (y : Fin n → ℝ) :
    MvPolynomial.aeval y (toMv n P) = P.eval (Tarski.joinEnv y 0) := by
  have h := PolyExpr.map_eval (MvPolynomial.aeval (R := ℚ) y).toRingHom
    (fun i => if h : i < n then (MvPolynomial.X ⟨i, h⟩ : MvPolynomial (Fin n) ℚ) else 0) P
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [toMv, h]
  congr 1
  funext i
  simp only [Function.comp_apply, Tarski.joinEnv]
  split_ifs <;> simp

/-- The solutions in `ℝⁿ` of a system, the variables `x i` with `i ≥ n` being `0`. -/
def solSet (n : ℕ) (S : PolySystem) : Set (Fin n → ℝ) :=
  {y | (∀ p ∈ S.1, MvPolynomial.aeval y (toMv n p) = 0) ∧
    (∀ p ∈ S.2.1, 0 ≤ MvPolynomial.aeval y (toMv n p)) ∧
    ∀ p ∈ S.2.2, 0 < MvPolynomial.aeval y (toMv n p)}

/-- The solutions of a system in `ℝⁿ` form a `ℚ`-semialgebraic set. -/
theorem isSemialgebraic_solSet (n : ℕ) (S : PolySystem) : IsSemialgebraic ℚ (solSet n S) := by
  classical
  have h : solSet n S =
      (⋂ p ∈ S.1.toFinset, {y : Fin n → ℝ | MvPolynomial.aeval y (toMv n p) = 0}) ∩
        ((⋂ p ∈ S.2.1.toFinset, {y : Fin n → ℝ | 0 ≤ MvPolynomial.aeval y (toMv n p)}) ∩
          ⋂ p ∈ S.2.2.toFinset, {y : Fin n → ℝ | 0 < MvPolynomial.aeval y (toMv n p)}) := by
    ext y
    simp [solSet]
  rw [h]
  exact (IsSemialgebraicIn.biInter_finset _ fun p _ => .zero _).inter
    ((IsSemialgebraicIn.biInter_finset _ fun p _ => .setOf_aeval_nonneg _).inter
      (IsSemialgebraicIn.biInter_finset _ fun p _ => .pos _))

/-- An expression in the first `n` variables does not see the extension by zero. -/
theorem eval_joinEnv_zero_eq {n : ℕ} {p : PolyExpr} (hp : ∀ i ∈ p.vars, i < n) (x : ℕ → ℝ) :
    p.eval (Tarski.joinEnv (fun j : Fin n => x j) 0) = p.eval x :=
  PolyExpr.eval_congr fun i hi => by simp [Tarski.joinEnv, hp i hi]

/-- A feasible system has a solution with algebraic coordinates. -/
theorem exists_isAlgebraic_of_realFeasible {S : PolySystem} (h : S.RealFeasible) :
    ∃ x : ℕ → ℝ, ((∀ p ∈ S.1, p.eval x = 0) ∧ (∀ p ∈ S.2.1, 0 ≤ p.eval x) ∧
      ∀ p ∈ S.2.2, 0 < p.eval x) ∧ ∀ i, IsAlgebraic ℚ (x i) := by
  obtain ⟨x, h₁, h₂, h₃⟩ := h
  set n := systemVarBound S
  have hv : ∀ p ∈ S.1 ++ S.2.1 ++ S.2.2,
      p.eval (Tarski.joinEnv (fun j : Fin n => x j) 0) = p.eval x :=
    fun p hp => eval_joinEnv_zero_eq (fun i hi => lt_systemVarBound hp hi) x
  have hne : (solSet n S).Nonempty := by
    refine ⟨fun j => x j, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
    · rw [aeval_toMv, hv p (by simp [hp])]
      exact h₁ p hp
    · rw [aeval_toMv, hv p (by simp [hp])]
      exact h₂ p hp
    · rw [aeval_toMv, hv p (by simp [hp])]
      exact h₃ p hp
  obtain ⟨y, ⟨hy₁, hy₂, hy₃⟩, hyalg⟩ :=
    (isSemialgebraic_solSet n S).exists_mem_forall_isAlgebraic hne
  refine ⟨Tarski.joinEnv y 0, ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩, fun i => ?_⟩
  · rw [← aeval_toMv]
    exact hy₁ p hp
  · rw [← aeval_toMv]
    exact hy₂ p hp
  · rw [← aeval_toMv]
    exact hy₃ p hp
  · unfold Tarski.joinEnv
    split_ifs
    exacts [hyalg _, isAlgebraic_zero]

/-- **Real feasibility is computably enumerable.** -/
theorem rePred_realFeasible : REPred PolySystem.RealFeasible :=
  (ComputablePred.exists_re computablePred_certValid).of_eq fun _ =>
    ⟨fun ⟨_, h⟩ => realFeasible_of_certValid h, fun h =>
      let ⟨_, hx, halg⟩ := exists_isAlgebraic_of_realFeasible h
      exists_certValid_of_isAlgebraic hx halg⟩

end PosetLaws.Tools
