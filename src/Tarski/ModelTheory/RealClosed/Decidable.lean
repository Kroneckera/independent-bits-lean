/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Tarski.ModelTheory.RealClosed.QuantifierElimination
public import Mathlib.FieldTheory.IsRealClosed.Real

/-!
# Decidability and transfer for real closed fields

A formula holds in a real closed ordered field `K` under every environment iff its universal
closure holds at the zero environment, iff the quantifier-free formula `qe (closure φ)` holds at
the zero environment. At the zero environment every term takes an integer value, so a
quantifier-free formula holds there iff a computation in `ℤ` (`Tarski.Formula.decideAtZero`)
returns `true`, the same for all `K` (`Tarski.Formula.forall_holds_iff_decideAtZero`). Hence:

* `Tarski.realTheoryDecidable`: **Tarski's theorem**, the first-order theory of `ℝ` is decidable;
* `Tarski.realClosedTransfer`: all real closed ordered fields satisfy the same formulas.

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu06], §2.5.1,
  Theorems 2.98 and 2.99 (the Tarski–Seidenberg principle and transfer).
* A. Tarski, *A decision method for elementary algebra and geometry* (1951).
-/

@[expose] public section

namespace Tarski

namespace Term

/-- At the zero environment, every term takes the value of an integer. -/
theorem eval_zero_eq_intCast {K : Type*} [CommRing K] (t : Term) :
    t.eval (0 : ℕ → K) = ((t.eval (0 : ℕ → ℤ) : ℤ) : K) := by
  rw [← eq_intCast (Int.castRingHom K), ← eval_comp_ringHom]
  congr 1
  funext n
  simp

end Term

namespace Formula

/-- The truth value of a quantifier-free formula at the zero environment, computed in `ℤ`. -/
def decideAtZero : Formula → Bool :=
  fold (fun t => decide (t.eval (0 : ℕ → ℤ) = 0)) (fun t => decide (0 < t.eval (0 : ℕ → ℤ)))
    (fun b => !b) (fun b c => b && c) (fun _ => false)

/-- A quantifier-free formula holds at the zero environment iff `decideAtZero` returns `true`. -/
theorem holds_zero_iff_decideAtZero {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {φ : Formula} (hφ : φ.IsQF) :
    φ.Holds (0 : ℕ → K) ↔ φ.decideAtZero = true := by
  induction φ with
  | eqZero t =>
    change t.eval (0 : ℕ → K) = 0 ↔ decide (t.eval (0 : ℕ → ℤ) = 0) = true
    rw [Term.eval_zero_eq_intCast, Int.cast_eq_zero, decide_eq_true_iff]
  | pos t =>
    change 0 < t.eval (0 : ℕ → K) ↔ decide (0 < t.eval (0 : ℕ → ℤ)) = true
    rw [Term.eval_zero_eq_intCast, Int.cast_pos, decide_eq_true_iff]
  | not φ ih =>
    change ¬φ.Holds (0 : ℕ → K) ↔ (!φ.decideAtZero) = true
    rw [ih hφ]
    cases φ.decideAtZero <;> simp
  | and φ ψ hφ' hψ' =>
    change φ.Holds (0 : ℕ → K) ∧ ψ.Holds (0 : ℕ → K) ↔
      (φ.decideAtZero && ψ.decideAtZero) = true
    rw [hφ' hφ.1, hψ' hφ.2, Bool.and_eq_true]
  | ex φ _ => exact hφ.elim

/-- `decideAtZero` is primitive recursive: it is a fold over the formula. -/
theorem primrec_decideAtZero : Primrec decideAtZero := by
  have hev : Primrec fun t : Term => t.eval (0 : ℕ → ℤ) := Term.primrec_eval (Primrec.const 0)
  have he : Primrec₂ fun (_ : Unit) (t : Term) => decide (t.eval (0 : ℕ → ℤ) = 0) :=
    Primrec₂.mk (Primrec.eq.decide.comp (hev.comp Primrec.snd) (Primrec.const 0))
  have hp : Primrec₂ fun (_ : Unit) (t : Term) => decide (0 < t.eval (0 : ℕ → ℤ)) :=
    Primrec₂.mk (Primrec.int_lt.decide.comp (Primrec.const 0) (hev.comp Primrec.snd))
  have hn : Primrec₂ fun (_ : Unit) (b : Bool) => !b := Primrec₂.mk (Primrec.not.comp Primrec.snd)
  have ha : Primrec₂ fun (_ : Unit) (s : Bool × Bool) => s.1 && s.2 :=
    Primrec₂.mk (Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  have hx : Primrec₂ fun (_ : Unit) (_ : Bool) => false := Primrec₂.mk (Primrec.const false)
  exact (primrec_fold he hp hn ha hx).comp (Primrec.const ()) Primrec.id

/-- A formula holds in a real closed ordered field under every environment iff the integer
computation `decideAtZero (qe (closure φ))` returns `true`. -/
theorem forall_holds_iff_decideAtZero {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] (φ : Formula) :
    (∀ env : ℕ → K, φ.Holds env) ↔ (qe φ.closure).decideAtZero = true := by
  rw [← holds_closure (env := (0 : ℕ → K)), ← holds_qe,
    holds_zero_iff_decideAtZero (isQF_qe _)]

end Formula

universe u

/-- **Tarski's theorem**: the first-order theory of the ordered field `ℝ` is decidable. -/
theorem realTheoryDecidable : RealTheoryDecidable := by
  rw [RealTheoryDecidable, ComputablePred.computable_iff]
  refine ⟨fun φ => (Formula.qe φ.closure).decideAtZero,
    (Formula.primrec_decideAtZero.comp
      (Formula.primrec_qe.comp Formula.primrec_closure)).to_comp, ?_⟩
  funext φ
  exact propext (Formula.forall_holds_iff_decideAtZero φ)

/-- **Transfer**: all real closed ordered fields satisfy the same first-order formulas. -/
theorem realClosedTransfer : RealClosedTransfer.{u} := fun K _ _ _ _ φ => by
  rw [Formula.forall_holds_iff_decideAtZero, Formula.forall_holds_iff_decideAtZero]

end Tarski
