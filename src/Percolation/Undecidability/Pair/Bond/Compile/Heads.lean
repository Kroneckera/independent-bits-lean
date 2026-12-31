/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Step.MargPoly

/-!
# Removing a marginal on at most two labels

There is a single partition on zero or one label. On two labels the two atom probabilities
are a pair reading and its complement. Substituting these affine polynomials removes the
first marginal without increasing the degree, and preserves the value on every law of mass one.
See `GUIDE.md` §10, bond pair probabilities.
-/

@[expose] public section

open PosetLaws
open scoped Percolation.Partitions Percolation.Codes

namespace Percolation.BondPair

variable {n k : ℕ}

private theorem fin_two_ext_iff (π σ : Setoid (Fin 2)) : π = σ ↔ (π 0 1 ↔ σ 0 1) := by
  refine ⟨by rintro rfl; rfl, fun h => Setoid.ext fun i j => ?_⟩
  fin_cases i <;> fin_cases j
  · exact iff_of_true (π.refl' _) (σ.refl' _)
  · exact h
  · exact π.comm'.trans (h.trans σ.comm')
  · exact iff_of_true (π.refl' _) (σ.refl' _)

private theorem exists_atom_poly (hk : k ≤ 2) (f : Fin k ↪ Fin n) (ms : MargSpec n)
    (π : Setoid (Fin k)) :
    ∃ Q : PolyList (MargVar ms), Q.degree ≤ 1 ∧ ∀ μ : Setoid (Fin n) → ℝ,
      (∑ τ, μ τ) = 1 → Q.eval (evalMarg ms μ) = lawComap f μ π := by
  rcases hk.eq_or_lt with rfl | hk
  · let x := pairVar ms (f 0) (f 1)
    let A := {τ : Setoid (Fin n) | τ (f 0) (f 1)}
    by_cases h : π 0 1
    · have he : {τ : Setoid (Fin n) | τ.comap f = π} = A := by
        ext τ
        simp only [A, Set.mem_ofPred_eq, fin_two_ext_iff, h, iff_true, Setoid.comap_rel]
      refine ⟨PolyList.var x, (PolyList.degree_var _).le, fun μ _ => ?_⟩
      rw [PolyList.eval_var, lawComap_apply_eq_lawProb, he]
      exact evalMarg_pairVar ms μ _ _
    · have he : {τ : Setoid (Fin n) | τ.comap f = π} = Aᶜ := by
        ext τ
        simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, fin_two_ext_iff, h, iff_false,
          Setoid.comap_rel]
      refine ⟨PolyList.const 1 ++ (PolyList.var x).smul (-1), by simp, fun μ hμ => ?_⟩
      rw [PolyList.eval_append, PolyList.eval_const, PolyList.eval_smul, PolyList.eval_var,
        Int.cast_one, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg,
        lawComap_apply_eq_lawProb, he, sub_eq_iff_eq_add']
      rw [evalMarg_pairVar, connProb_def, ← lawProb_union μ disjoint_compl_right,
        Set.union_compl_self, lawProb_univ, hμ]
  · have : Subsingleton (Fin k) := Fintype.card_le_one_iff_subsingleton.mp
      ((Fintype.card_fin k).trans_le (Nat.le_of_lt_succ hk))
    have he : {τ : Setoid (Fin n) | τ.comap f = π} = Set.univ := by
      refine Set.eq_univ_of_forall fun τ => Setoid.ext fun i j => ?_
      rw [Subsingleton.elim j i]
      exact iff_of_true ((τ.comap f).refl' i) (π.refl' i)
    refine ⟨PolyList.const 1, by simp, fun μ hμ => ?_⟩
    rw [PolyList.eval_const, Int.cast_one, lawComap_apply_eq_lawProb, he, lawProb_univ, hμ]

/-- Removing a small head marginal preserves evaluation at every unit-mass vector.
The substitution is primitive recursive for fixed embeddings and never increases the degree. -/
theorem exists_elim_small_head (hk : k ≤ 2) (f : Fin k ↪ Fin n) (ms : MargSpec n) :
    ∃ F : PolyList (MargVar (⟨k, f⟩ :: ms)) → PolyList (MargVar ms), Primrec F ∧
      ∀ P, (F P).degree ≤ P.degree ∧ ∀ μ : Setoid (Fin n) → ℝ, (∑ τ, μ τ) = 1 →
        (F P).eval (evalMarg ms μ) = P.eval (evalMarg (⟨k, f⟩ :: ms) μ) := by
  choose Q hdeg heval using exists_atom_poly hk f ms
  let τ : MargVar (⟨k, f⟩ :: ms) → PolyList (MargVar ms) := Sum.elim Q PolyList.var
  refine ⟨PolyList.subst τ, PolyList.primrec_subst (τ := fun _ => τ)
    ((Primrec.dom_finite τ).comp Primrec.snd) Primrec.id, fun P => ⟨?_, ?_⟩⟩
  · have hτ : ∀ v, (τ v).degree ≤ 1 := by
      intro v
      change Setoid (Fin k) ⊕ MargVar ms at v
      exact Sum.rec hdeg (fun w => (PolyList.degree_var w).le) v
    exact (PolyList.degree_subst_le hτ P).trans_eq (Nat.mul_one _)
  · intro μ hμ
    rw [PolyList.eval_subst]
    refine congrArg P.eval (funext fun v => ?_)
    change Setoid (Fin k) ⊕ MargVar ms at v
    cases v with
    | inl π => exact heval π μ hμ
    | inr w => exact PolyList.eval_var _ w

end Percolation.BondPair
