/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Computability.PolySystem
public import Mathlib.Computability.Reduce
public import Tarski.ModelTheory.Formula.Primrec
public import Tarski.StatementsRealClosed

/-!
# Decidability of real feasibility from the decidability of the theory of `ℝ`

Real feasibility of polynomial systems is decidable once the first-order theory of `ℝ` is
(GUIDE.md §9).

Statement in words: if it is decidable whether a first-order formula of ordered rings holds in
`ℝ` under every environment (`Tarski.RealTheoryDecidable`, Tarski's theorem), then it is
decidable whether a system of polynomial equations and weak and strict inequalities with integer
coefficients has a real solution (`computablePred_realFeasible_of_realTheoryDecidable`).

Proof: a system `S` is translated, primitive recursively, into the quantifier-free formula
`systemFormula S`, the conjunction (`Tarski.Formula.conj`) of its conditions `p = 0`, `0 ≤ p`
(`Tarski.Formula.le`) and `0 < p` (`holds_systemFormula_iff`); the formulas, their semantics and the
primitive recursiveness of their constructors are Tarski's
(`Tarski.ModelTheory.Formula.Primrec`); the polynomial expressions of `Mrdp` and the terms of
`Tarski` have the same constructors and the same codes (`encode_termOf`). The system is
feasible iff the negation of its formula does not hold under every environment.
-/

@[expose] public section

namespace PosetLaws.Tools

open Mrdp Tarski

/-- A polynomial expression of `Mrdp` as a term of `Tarski`. -/
def termOf : PolyExpr → Term
  | .var i => .var i
  | .const c => .const c
  | .add p q => .add (termOf p) (termOf q)
  | .mul p q => .mul (termOf p) (termOf q)

theorem eval_termOf {K : Type*} [CommRing K] (env : ℕ → K) (p : PolyExpr) :
    (termOf p).eval env = p.eval env := by
  induction p with
  | var i => rfl
  | const c => rfl
  | add p q hp hq => simp only [termOf, Term.eval, hp, hq, PolyExpr.eval_add]
  | mul p q hp hq => simp only [termOf, Term.eval, hp, hq, PolyExpr.eval_mul]

/-- `termOf` preserves codes. -/
theorem encode_termOf (p : PolyExpr) : Encodable.encode (termOf p) = Encodable.encode p := by
  induction p with
  | var i => rfl
  | const c => rfl
  | add p q hp hq =>
    change 4 * Nat.pair (Encodable.encode (termOf p)) (Encodable.encode (termOf q)) + 2 = _
    rw [hp, hq]
    rfl
  | mul p q hp hq =>
    change 4 * Nat.pair (Encodable.encode (termOf p)) (Encodable.encode (termOf q)) + 3 = _
    rw [hp, hq]
    rfl

theorem primrec_termOf : Primrec termOf :=
  Primrec.encode_iff.1 <| Primrec.encode.of_eq fun p => (encode_termOf p).symm

/-- The quantifier-free formula of a system: the conjunction of its conditions. -/
def systemFormula (S : PolySystem) : Formula :=
  Formula.conj (S.1.map (fun p => Formula.eqZero (termOf p)) ++
    S.2.1.map (fun p => Formula.le (.const 0) (termOf p)) ++
      S.2.2.map (fun p => Formula.pos (termOf p)))

theorem holds_systemFormula_iff (S : PolySystem) (x : ℕ → ℝ) :
    (systemFormula S).Holds x ↔ (∀ p ∈ S.1, p.eval x = 0) ∧ (∀ p ∈ S.2.1, 0 ≤ p.eval x) ∧
      ∀ p ∈ S.2.2, 0 < p.eval x := by
  simp only [systemFormula, Formula.holds_conj, List.mem_append, List.mem_map, or_imp,
    forall_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Formula.holds_eqZero,
    Formula.holds_pos, Formula.holds_le, Term.eval_const, Int.cast_zero, eval_termOf, and_assoc]

theorem primrec_systemFormula : Primrec systemFormula :=
  Formula.primrec_conj.comp <| Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.list_map Primrec.fst
        ((Formula.primrec_eqZero.comp primrec_termOf).comp Primrec.snd).to₂)
      (Primrec.list_map (Primrec.fst.comp Primrec.snd)
        ((Formula.primrec₂_le.comp (Primrec.const _) primrec_termOf).comp Primrec.snd).to₂))
    (Primrec.list_map (Primrec.snd.comp Primrec.snd)
      ((Formula.primrec_pos.comp primrec_termOf).comp Primrec.snd).to₂)

/-- A system is feasible iff the negation of its formula does not hold under every
environment. -/
theorem realFeasible_iff_not_forall_holds (S : PolySystem) :
    S.RealFeasible ↔ ¬∀ env : ℕ → ℝ, (Formula.not (systemFormula S)).Holds env := by
  simp only [Formula.holds_not, not_forall, not_not, holds_systemFormula_iff,
    PolySystem.RealFeasible]

/-- **Real feasibility is decidable given Tarski's theorem.** -/
theorem computablePred_realFeasible_of_realTheoryDecidable (h : RealTheoryDecidable) :
    ComputablePred PolySystem.RealFeasible := by
  have hc : ComputablePred fun S : PolySystem =>
      ∀ env : ℕ → ℝ, (Formula.not (systemFormula S)).Holds env :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun S => Formula.not (systemFormula S),
        (Formula.primrec_not.comp primrec_systemFormula).to_comp, fun _ => Iff.rfl⟩ h
  exact hc.not.of_eq fun S => (realFeasible_iff_not_forall_holds S).symm

end PosetLaws.Tools
