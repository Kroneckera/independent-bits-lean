/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Witness
public import Percolation.Undecidability.Main

/-!
# No complete list of axioms

Let an algorithm print polynomials that are nonnegative on the laws of all hub networks with `n`
terminals, for instance all inequalities that follow from a sound system of axioms. Then it misses
such a polynomial of bounded degree if `n ≥ 36` (`hubNoCompleteList`), and even one of the form
`∑ⱼ Lⱼ² - Z²` with linear forms `Lⱼ` and `Z` if `n ≥ 551` (`hubNoCompleteListQuadratic`).
-/

@[expose] public section

open scoped Percolation.Codes
open PosetLaws

namespace Percolation

/-- **No complete list of axioms.** For some degree bound `D` and every `n ≥ 36`: if a computably
enumerable set of polynomials contains only polynomials that are nonnegative on the laws of hub
networks with `n` terminals, then some polynomial of degree at most `D` is nonnegative on these laws
and does not belong to the set. -/
theorem hubNoCompleteList : ∃ D : ℕ, ∀ n : ℕ, 36 ≤ n →
    ∀ S : PolyList (Setoid (Fin n)) → Prop, REPred S →
      (∀ Q, S Q → ∀ μ ∈ hubLaws (Fin n), 0 ≤ Q.eval μ) →
        ∃ Q : PolyList (Setoid (Fin n)), Q.degree ≤ D ∧ (∀ μ ∈ hubLaws (Fin n), 0 ≤ Q.eval μ) ∧
          ¬S Q := by
  obtain ⟨D, hD⟩ := hubPolynomialComplete
  exact ⟨D, fun n hn S hS hsound => REPred.exists_and_not_of_not_rePred
    (Primrec.nat_le.comp PolyList.primrec_degree (Primrec.const D)).computablePred.to_re hS
    (hD n hn).2.2.1 hsound⟩

/-- **No complete list of axioms, one negative square.** Let `n ≥ 551`. If a computably enumerable
set of polynomials contains only polynomials that are nonnegative on the laws of hub networks with
`n` terminals, then for some integer linear forms `L₁, …, Lₘ` and `Z`, where `Z` has nonnegative
coefficients, the polynomial `∑ⱼ Lⱼ² - Z²` is nonnegative on these laws and does not belong to the
set. -/
theorem hubNoCompleteListQuadratic {n : ℕ} (hn : 551 ≤ n) {S : PolyList (Setoid (Fin n)) → Prop}
    (hS : REPred S) (hsound : ∀ Q, S Q → ∀ μ ∈ hubLaws (Fin n), 0 ≤ Q.eval μ) :
    ∃ e : List (LinForm (Setoid (Fin n))) × LinForm (Setoid (Fin n)), (∀ t ∈ e.2, 0 ≤ t.2) ∧
      (∀ μ ∈ hubLaws (Fin n), 0 ≤ oneNegSquare e μ) ∧ ¬S (oneNegSquarePoly e) := by
  have hpos : PrimrecPred fun e : List (LinForm (Setoid (Fin n))) × LinForm (Setoid (Fin n)) =>
      ∀ t ∈ e.2, 0 ≤ t.2 := by
    refine (PrimrecRel.forall_mem_list (R := fun (t : Setoid (Fin n) × ℤ) (_ : Unit) => 0 ≤ t.2)
      ?_).comp Primrec.snd (Primrec.const ())
    exact Primrec.int_le.comp (Primrec.const 0) (Primrec.snd.comp Primrec.fst)
  refine REPred.exists_and_not_of_not_rePred hpos.computablePred.to_re
    (hS.preimage primrec_oneNegSquarePoly.to_comp) (hubQuadraticUndecidable n hn).1.2.1
    fun e he μ hμ => ?_
  rw [← eval_oneNegSquarePoly]
  exact hsound _ he μ hμ

end Percolation
