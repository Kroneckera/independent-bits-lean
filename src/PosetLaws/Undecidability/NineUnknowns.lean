/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.Equation
public import ComputableAnalysis.Computability.Primrec.Int
public import ComputableAnalysis.Computability.Primrec.List

/-!
# Reduction of positive-integer equations to nine unknowns

A list of natural numbers represents positive values by taking successors and using one past
its end. This gives an enumerable predicate. Composing the reduction to halting with the
bounded-degree family of equations of programs gives a single bound for all inputs.
See `GUIDE.md`, Diophantine equations.
-/

@[expose] public section

namespace PosetLaws.PolyList

private theorem primrec_eval_succ_getD :
    Primrec fun x : PolyList ℕ × List ℕ =>
      x.1.eval fun i => (((x.2.getD i 0).succ : ℕ) : ℤ) := by
  have hget : Primrec fun y : (PolyList ℕ × List ℕ) × ℕ =>
      (((y.1.2.getD y.2 0).succ : ℕ) : ℤ) :=
    Primrec.int_natCast.comp
      (Primrec.succ.comp ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have hterm : Primrec fun y : (PolyList ℕ × List ℕ) × (ℤ × List ℕ) =>
      y.2.1 * (y.2.2.map fun i => (((y.1.2.getD i 0).succ : ℕ) : ℤ)).prod := by
    have hmap : Primrec fun y : (PolyList ℕ × List ℕ) × (ℤ × List ℕ) =>
        y.2.2.map fun i => (((y.1.2.getD i 0).succ : ℕ) : ℤ) :=
      Primrec.list_map (Primrec.snd.comp Primrec.snd)
        (hget.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
    exact Primrec.int_mul.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.int_list_prod.comp hmap)
  have hsum : Primrec fun x : PolyList ℕ × List ℕ =>
      (x.1.map fun t => t.1 * (t.2.map fun i => (((x.2.getD i 0).succ : ℕ) : ℤ)).prod).sum :=
    Primrec.int_list_sum.comp (Primrec.list_map Primrec.fst hterm.to₂)
  exact hsum

private theorem hasPosRoot_of_eval_succ_getD {P : PolyList ℕ} {l : List ℕ}
    (h : P.eval (fun i => (((l.getD i 0).succ : ℕ) : ℤ)) = 0) : P.HasPosRoot := by
  unfold HasPosRoot
  exact ⟨fun i => (l.getD i 0).succ, fun i => Nat.succ_pos _, h⟩

private theorem exists_eval_succ_getD_of_hasPosRoot {P : PolyList ℕ} (h : P.HasPosRoot) :
    ∃ l : List ℕ, P.eval (fun i => (((l.getD i 0).succ : ℕ) : ℤ)) = 0 := by
  unfold HasPosRoot at h
  obtain ⟨z, hz, h0⟩ := h
  refine ⟨(List.range P.varBound).map fun i => (z i).pred, ?_⟩
  refine Eq.trans ?_ h0
  refine PolyList.UsesOnly.eval_congr (S := {i | i < P.varBound})
    (fun t ht i hi => PolyList.lt_varBound ht hi) fun i hi => ?_
  have hi' : i < ((List.range P.varBound).map fun i => (z i).pred).length := by
    simpa using hi
  rw [List.getD_eq_getElem _ _ hi', List.getElem_map, List.getElem_range,
    Nat.succ_pred_eq_of_pos (hz i)]

/-- Solvability of an integer polynomial in positive integers is computably enumerable. -/
theorem rePred_hasPosRoot : REPred HasPosRoot := by
  have h := (Primrec.eq.comp primrec_eval_succ_getD (Primrec.const 0)).computablePred.to_re
  refine (REPred.exists (p := fun (P : PolyList ℕ) (l : List ℕ) =>
    P.eval (fun i => (((l.getD i 0).succ : ℕ) : ℤ)) = 0) h).of_eq fun P => ?_
  exact ⟨fun ⟨_, he⟩ => hasPosRoot_of_eval_succ_getD he, exists_eval_succ_getD_of_hasPosRoot⟩

/-- One computable transformation to nine variables of uniformly bounded degree suffices for
all equations with positive integer unknowns. -/
theorem exists_computable_nine_unknowns :
    ∃ (g : ℕ) (F : PolyList ℕ → PolyList ℕ), Computable F ∧ ∀ P : PolyList ℕ,
      (F P).UsesOnly {i | i < 9} ∧ (F P).degree ≤ g ∧ ((F P).HasPosRoot ↔ P.HasPosRoot) := by
  obtain ⟨Q, hQ, ⟨g, hbound⟩, hhalt⟩ := exists_primrec_haltSet_iff_hasPosRoot
  obtain ⟨code, hcode, h⟩ := rePred_hasPosRoot.manyOneReducible_haltSet
  exact ⟨g, Q ∘ code, hQ.to_comp.comp hcode, fun P =>
    ⟨(hbound _).1, (hbound _).2, ((h P).trans (hhalt _)).symm⟩⟩

end PosetLaws.PolyList
