/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Halting
public import Percolation.Undecidability.Decidable.FormulaValidity
public import Percolation.Undecidability.Definability.PositivePrimitive.Defs
public import Percolation.Undecidability.Reduction.Equations

/-!
# Definable reciprocals and the positive primitive fragment

See `GUIDE.md` §10. The fragment `SetFormula.IsPositivePrimitive` and the structure
`IsViolationComplete` are defined in
`Percolation.Undecidability.Definability.PositivePrimitive.Defs`. This file proves that defining
the positive integral reciprocals suffices to define the integers and makes the theory
undecidable; these consequences apply to the full language.
-/

@[expose] public section

open PosetLaws Tarski

namespace Percolation

variable {P : Type*} [Fintype P] {V : Set (P → ℝ)}

/-- Defining the positive integral reciprocals suffices to define all integers. -/
theorem IsDefinableFrom.intCast (h : IsDefinableFrom V {x : ℝ | ∃ k : ℕ, 0 < k ∧ x = (k : ℝ)⁻¹}) :
    IsDefinableFrom V (Set.range ((↑) : ℤ → ℝ)) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨.or (.real (.eqZero (.var 0))) (.ex (.and (.real (.eqZero (.sub
    (.pow (.mul (.var 1) (.var 0)) 2) (.const 1)))) φ)), fun x env => ?_⟩
  simp only [SetFormula.holds_or, SetFormula.holds_ex, SetFormula.holds_and, SetFormula.holds_real,
    hφ, Formula.holds_eqZero, Term.eval_sub, Term.eval_pow, Term.eval_mul, Term.eval_var,
    Term.eval_const, consEnv, Int.cast_one, sub_eq_zero, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro (rfl | ⟨s, hs, k, hk, rfl⟩)
    · exact ⟨0, Int.cast_zero⟩
    · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
      rcases mul_self_eq_one_iff.1 ((sq _).symm.trans hs) with h | h
      · exact ⟨k, by field_simp at h; simp [h]⟩
      · exact ⟨-k, by field_simp at h; simp [h]⟩
  · rintro ⟨z, rfl⟩
    rcases eq_or_ne z 0 with rfl | hz
    · exact Or.inl Int.cast_zero
    · refine Or.inr ⟨((z.natAbs : ℕ) : ℝ)⁻¹, ?_, z.natAbs, Int.natAbs_pos.2 hz, rfl⟩
      have hz' : (z : ℝ) ≠ 0 := Int.cast_ne_zero.2 hz
      rw [Nat.cast_natAbs, Int.cast_abs, mul_pow, inv_pow, sq_abs]
      exact mul_inv_cancel₀ (pow_ne_zero 2 hz')

/-- A predicate defining the reciprocals of the positive integers is not semialgebraic. -/
theorem IsDefinableFrom.not_isSemialgebraicSet
    (h : IsDefinableFrom V {x : ℝ | ∃ k : ℕ, 0 < k ∧ x = (k : ℝ)⁻¹}) : ¬IsSemialgebraicSet ℝ V :=
  fun hV => not_isSemialgebraicSet_inv_natCast (isSemialgebraicSet_of_isDefinableFrom hV h)

/-- Defining the positive integral reciprocals makes the theory undecidable. -/
theorem IsDefinableFrom.not_computablePred_holds
    (h : IsDefinableFrom V {x : ℝ | ∃ k : ℕ, 0 < k ∧ x = (k : ℝ)⁻¹}) :
    ¬ComputablePred fun φ : SetFormula => ∀ env : ℕ → ℝ, φ.Holds V env := by
  obtain ⟨φ₀, hφ₀⟩ := h
  let isPosInt : ℕ → SetFormula := fun j =>
    .ex (.and (.real (.eqZero (.sub (.mul (.var (j + 1)) (.var 0)) (.const 1)))) φ₀)
  have hposInt (j : ℕ) (env : ℕ → ℝ) :
      (isPosInt j).Holds V env ↔ ∃ k : ℕ, 0 < k ∧ env j = k := by
    simp only [isPosInt, SetFormula.holds_ex, SetFormula.holds_and, SetFormula.holds_real, hφ₀,
      Formula.holds_eqZero, Term.eval_sub, Term.eval_mul, Term.eval_var, Term.eval_const, consEnv,
      Int.cast_one, sub_eq_zero, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, hs, k, hk, rfl⟩
      exact ⟨k, hk, by simpa using eq_inv_of_mul_eq_one_left hs⟩
    · rintro ⟨k, hk, hj⟩
      exact ⟨(k : ℝ)⁻¹, by rw [hj, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hk.ne')], k, hk, rfl⟩
  let hasZero : PolyList ℕ → SetFormula := fun Q =>
    .exN 9 (.and (.real (.eqZero (Q.toTerm id)))
      ((List.range 9).foldr (fun j ψ => .and (isPosInt j) ψ) (.real .top)))
  have hhasZero {Q : PolyList ℕ} (hQ : Q.UsesOnly {i | i < 9}) (env : ℕ → ℝ) :
      (hasZero Q).Holds V env ↔ Q.HasPosRoot := by
    have hfold (l : List ℕ) (e : ℕ → ℝ) :
        (l.foldr (fun j ψ => SetFormula.and (isPosInt j) ψ) (.real .top)).Holds V e ↔
          ∀ j ∈ l, ∃ k : ℕ, 0 < k ∧ e j = k := by
      induction l with
      | nil => simp
      | cons a l ih => simp [ih, hposInt]
    simp only [hasZero, SetFormula.holds_exN, SetFormula.holds_and, SetFormula.holds_real,
      Formula.holds_eqZero, PolyList.eval_toTerm, Function.comp_id, hfold, List.mem_range,
      PolyList.hasPosRoot_iff ℝ]
    constructor
    · rintro ⟨x, h0, hx⟩
      choose! z hz hxz using hx
      refine ⟨fun i => if i < 9 then z i else 1, fun i => ?_, ?_⟩
      · dsimp only; split_ifs with hi
        exacts [hz i hi, one_pos]
      · rw [← h0]
        refine hQ.eval_congr fun i (hi : i < 9) => ?_
        dsimp only; rw [ite_eq_left hi, hxz i hi]
    · rintro ⟨z, hz, h0⟩
      refine ⟨fun i => z i, ?_, fun j hj => ⟨z j, hz j, joinEnv_of_lt _ _ hj⟩⟩
      rw [← h0]
      exact hQ.eval_congr fun i (hi : i < 9) => joinEnv_of_lt _ _ hi
  have hprim : Primrec hasZero :=
    (SetFormula.primrec_exN 9).comp (SetFormula.primrec₂_and.comp (SetFormula.primrec_real.comp
      (Formula.primrec_eqZero.comp (PolyList.primrec_toTerm Primrec.id))) (Primrec.const _))
  obtain ⟨g, hU⟩ := exists_equationsUniversal_nine
  obtain ⟨P, hP, hPj, hW⟩ := hU _ Nat.Partrec.Code.rePred_haltSet
  refine Nat.Partrec.Code.not_computablePred_of_manyOneReducible
    ⟨fun e => hasZero (P e), hprim.to_comp.comp hP, fun e => ?_⟩
  simp only [hhasZero (hPj e).1, forall_const]
  exact hW e

end Percolation
