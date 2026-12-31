/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Halting
public import Mrdp.Computability.PolyExprRec
public import Mrdp.Jones.NineUnknowns
public import Mrdp.NumberTheory.Dioph.Hilbert10Uniform

/-!
# Hilbert's tenth problem with nine positive unknowns

* `exists_mvPolynomial_nine_complete`: there is **one** integer polynomial `M(w, z₁, …, z₉)` such
  that the set of the positive integers `w` for which `M(w, ·)` has a zero in positive integers is
  computably enumerable and complete: every computably enumerable predicate reduces to it. Hence
  this set is not decidable (`exists_mvPolynomial_nine_not_computablePred`).
* `Mrdp.PolyExpr.not_computablePred_exists_pos_root`: no algorithm decides for all polynomials with
  integer coefficients, given as syntax, whether they have a zero in positive integers.

Both follow from Jones's theorem on nine unknowns (`Mrdp.Jones.jonesNineUnknowns`) and from the
undecidability in natural numbers (`Mrdp.PolyExpr.not_computablePred_exists_nat_root`).
-/

@[expose] public section

open Nat.Partrec (Code)

/-- **Hilbert's tenth problem with nine unknowns.** There is an integer polynomial
`M(w, z₁, …, z₉)` such that the set of the positive integers `w` for which `M(w, ·)` has a zero in
positive integers is computably enumerable, and every computably enumerable predicate reduces to
it. -/
theorem exists_mvPolynomial_nine_complete :
    ∃ M : MvPolynomial (Fin 10) ℤ,
      (REPred fun w : ℕ => 0 < w ∧ ∃ z : Fin 9 → ℕ, (∀ i, 0 < z i) ∧
        MvPolynomial.eval (Fin.cons (w : ℤ) fun i => (z i : ℤ)) M = 0) ∧
      ∀ {α : Type*} [Primcodable α] (p : α → Prop), REPred p → p ≤₀ fun w : ℕ =>
        0 < w ∧ ∃ z : Fin 9 → ℕ, (∀ i, 0 < z i) ∧
          MvPolynomial.eval (Fin.cons (w : ℤ) fun i => (z i : ℤ)) M = 0 := by
  -- the diagonal halting set, shifted by one
  have hW : REPred fun w : ℕ => 0 < w ∧ Code.diagonalHaltSet (w - 1) :=
    REPred.and (Primrec.nat_lt.comp (Primrec.const 0) Primrec.id).computablePred.to_re
      (Code.rePred_diagonalHaltSet.preimage Primrec.pred.to_comp)
  obtain ⟨M, hM⟩ := Mrdp.Jones.jonesNineUnknowns {w | 0 < w ∧ Code.diagonalHaltSet (w - 1)} hW
  have hiff (w : ℕ) : (0 < w ∧ ∃ z : Fin 9 → ℕ, (∀ i, 0 < z i) ∧
      MvPolynomial.eval (Fin.cons (w : ℤ) fun i => (z i : ℤ)) M = 0) ↔
      0 < w ∧ Code.diagonalHaltSet (w - 1) :=
    ⟨fun h => (hM w h.1).2 h.2, fun h => ⟨h.1, (hM w h.1).1 h⟩⟩
  refine ⟨M, hW.of_eq fun w => (hiff w).symm, fun p hp => ?_⟩
  obtain ⟨g, hg, h⟩ := hp.manyOneReducible_diagonalHaltSet
  exact ⟨fun a => g a + 1, Computable.succ.comp hg, fun a =>
    (h a).trans (by simpa using (hiff (g a + 1)).symm)⟩

/-- There is an integer polynomial `M(w, z₁, …, z₉)` for which no algorithm decides, given a
positive integer `w`, whether `M(w, ·)` has a zero in positive integers. -/
theorem exists_mvPolynomial_nine_not_computablePred :
    ∃ M : MvPolynomial (Fin 10) ℤ, ¬ComputablePred fun w : ℕ => 0 < w ∧ ∃ z : Fin 9 → ℕ,
      (∀ i, 0 < z i) ∧ MvPolynomial.eval (Fin.cons (w : ℤ) fun i => (z i : ℤ)) M = 0 := by
  obtain ⟨M, -, hM⟩ := exists_mvPolynomial_nine_complete
  exact ⟨M, Code.not_computablePred_of_manyOneReducible (hM _ Code.rePred_haltSet)⟩

/-- **Hilbert's tenth problem for positive integers**: no algorithm decides for all polynomials
with integer coefficients whether they have a zero in positive integers. -/
theorem Mrdp.PolyExpr.not_computablePred_exists_pos_root :
    ¬ComputablePred fun p : PolyExpr =>
      ∃ x : ℕ → ℕ, (∀ i, 0 < x i) ∧ (p.eval fun i => (x i : ℤ)) = 0 := by
  -- replace every unknown `xᵢ` by `xᵢ - 1`
  have hσ : Primrec fun i : ℕ => add (var i) (const (-1)) :=
    primrec₂_add.comp primrec_var (Primrec.const _)
  refine fun h => not_computablePred_exists_nat_root
    (ComputablePred.computable_of_manyOneReducible
      ⟨subst fun i => add (var i) (const (-1)), (primrec_subst hσ).to_comp, fun p => ?_⟩ h)
  simp only [eval_subst, eval_add, eval_var, eval_const, Int.cast_id]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun i => x i + 1, fun i => Nat.succ_pos _, by simpa using hx⟩
  · rintro ⟨x, hx, h0⟩
    refine ⟨fun i => x i - 1, ?_⟩
    have hx' : (fun i => ((x i - 1 : ℕ) : ℤ)) = fun i => (x i : ℤ) + -1 := funext fun i => by
      have := hx i
      omega
    rwa [hx']
