/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Halting
public import PosetLaws.Syntax.PolyList
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mrdp.Jones.NineUnknowns

/-!
# Equations in positive integers, and the equation of a program

An *equation* is an integer polynomial `P` in the unknowns `0, 1, 2, …`, given as syntax. It is
solvable, `PolyList.HasPosRoot P`, if `P` has a zero in positive integers.

* `PolyList.ofMvPolynomial`: an integer polynomial as syntax.
* `PolyList.exists_primrec_hasPosRoot_iff`: a polynomial with a parameter as a primitive recursive
  family of equations.
* `exists_primrec_haltSet_iff_hasPosRoot`: **the equation of a program**. By Jones's theorem on nine
  unknowns there is a primitive recursive family of equations in nine unknowns and of bounded
  degree, one for each program, such that the equation of a program is solvable exactly if the
  program halts on the input `0`.
* Therefore every computably enumerable predicate reduces to the solvability of equations
  (`REPred.manyOneReducible_hasPosRoot`), and the insolvable equations are not computably
  enumerable, nor is any set to which they reduce (`not_rePred_of_iff_not_hasPosRoot`).
-/

@[expose] public section

open Nat.Partrec (Code)

namespace PosetLaws

namespace PolyList

/-! ### Integer polynomials as syntax -/

section MvPolynomial

variable {σ R : Type*} [CommRing R]

/-- An integer polynomial written as syntax: a monomial for each exponent of its support, with
the unknowns repeated according to their exponents. -/
noncomputable def ofMvPolynomial (p : MvPolynomial σ ℤ) : PolyList σ :=
  p.support.toList.map fun m => (p.coeff m, (Finsupp.toMultiset m).toList)

/-- The product of the values of the factors of a monomial, read as a finite exponent. -/
private theorem prod_map_toList_toMultiset (x : σ → R) (f : σ →₀ ℕ) :
    ((Finsupp.toMultiset f).toList.map x).prod = f.prod fun i n => x i ^ n := by
  classical
  rw [Multiset.prod_map_toList, Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _]

/-- Evaluating the syntax of an integer polynomial evaluates the polynomial. -/
theorem eval_ofMvPolynomial (p : MvPolynomial σ ℤ) (x : σ → R) :
    (ofMvPolynomial p).eval x = MvPolynomial.aeval x p := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  unfold ofMvPolynomial eval
  rw [List.map_map, ← Finset.sum_map_toList]
  refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
  simp only [Function.comp_apply, algebraMap_int_eq, eq_intCast]
  rw [prod_map_toList_toMultiset, Finsupp.prod]

/-- The syntax of an integer polynomial has at most its total degree. -/
theorem degree_ofMvPolynomial_le (p : MvPolynomial σ ℤ) :
    (ofMvPolynomial p).degree ≤ p.totalDegree := by
  rw [degree_le_iff]
  intro m hm
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hm
  rw [Multiset.length_toList, Finsupp.card_toMultiset]
  exact MvPolynomial.le_totalDegree (Finset.mem_toList.1 hs)

end MvPolynomial

/-! ### Equations in positive integers -/

/-- Solvability in positive integers, with the value in any ring of characteristic zero, for
instance in `ℝ`. -/
theorem hasPosRoot_iff (R : Type*) [CommRing R] [CharZero R] {P : PolyList ℕ} :
    P.HasPosRoot ↔ ∃ z : ℕ → ℕ, (∀ i, 0 < z i) ∧ P.eval (fun i => (z i : R)) = 0 := by
  simp only [HasPosRoot, eval_natCast (R := R), Int.cast_eq_zero]

/-- **A polynomial with a parameter as a family of equations.** For an integer polynomial `M` in a
parameter and `ν` unknowns and for an integer `c` there is a primitive recursive family of equations
in the unknowns `0, …, ν - 1`, of degree at most that of `M`, such that the equation number `x` has
a solution in positive integers exactly if `M` vanishes at the parameter `x` and at numbers
`u i + c` with `u i > 0`. -/
theorem exists_primrec_hasPosRoot_iff {ν : ℕ} (M : MvPolynomial (Fin (ν + 1)) ℤ) (c : ℤ) :
    ∃ P : ℕ → PolyList ℕ, Primrec P ∧
      (∀ x, (P x).UsesOnly {i | i < ν} ∧ (P x).degree ≤ M.totalDegree) ∧
      ∀ x : ℕ, (P x).HasPosRoot ↔ ∃ u : Fin ν → ℕ, (∀ i, 0 < u i) ∧
        MvPolynomial.eval (Fin.cons (x : ℤ) fun i => (u i : ℤ) + c) M = 0 := by
  let τ : ℕ → Fin (ν + 1) → PolyList ℕ := fun x a =>
    if (a : ℕ) = 0 then const x else var ((a : ℕ) - 1) ++ const c
  have heval (x : ℕ) (z : ℕ → ℤ) : ((ofMvPolynomial M).subst (τ x)).eval z =
      MvPolynomial.eval (Fin.cons (x : ℤ) fun i => z i + c) M := by
    have h : (fun a => (τ x a).eval z) = Fin.cons (x : ℤ) fun i => z i + c :=
      funext fun a => by refine Fin.cases ?_ (fun i => ?_) a <;> simp [τ]
    rw [eval_subst, eval_ofMvPolynomial, h]
    exact DFunLike.congr_fun (MvPolynomial.coe_aeval_eq_eval _) M
  refine ⟨fun x => (ofMvPolynomial M).subst (τ x), ?_, fun x => ⟨?_, ?_⟩, fun x => ?_⟩
  · have hτ : Primrec fun y : ℕ × Fin (ν + 1) => τ y.1 y.2 := by
      have h : Primrec fun y : ℕ × Fin (ν + 1) => (y.2 : ℕ) := Primrec.fin_val.comp Primrec.snd
      primrec
    primrec
  · refine UsesOnly.subst (S := Set.univ) (fun _ _ _ _ => Set.mem_univ _) fun a _ => ?_
    have ha := a.isLt
    by_cases h : (a : ℕ) = 0
    · simpa only [τ, h, ite_true] using usesOnly_const _
    · simpa only [τ, h, ite_false] using
        (usesOnly_var (show (a : ℕ) - 1 < ν by omega)).append (usesOnly_const _)
  · refine (degree_subst_le (n := 1) (fun a => ?_) _).trans
      ((mul_one _).trans_le (degree_ofMvPolynomial_le M))
    change (if (a : ℕ) = 0 then const x else var ((a : ℕ) - 1) ++ const c).degree ≤ 1
    split_ifs <;> simp
  · simp only [HasPosRoot, heval]
    refine ⟨fun ⟨z, hz, h⟩ => ⟨fun i => z i, fun i => hz i, h⟩, fun ⟨u, hu, h⟩ =>
      ⟨fun i => if h : i < ν then u ⟨i, h⟩ else 1, fun i => ?_, by simpa using h⟩⟩
    dsimp only
    split_ifs
    exacts [hu _, one_pos]

end PolyList

/-! ### The equation of a program -/

/-- **The equation of a program** (from Jones's theorem on nine unknowns). There is a primitive
recursive family of integer polynomials in nine unknowns, of bounded degree, such that the
polynomial with the number `c` has a zero in positive integers exactly if the program with the
number `c` halts on the input `0`. -/
theorem exists_primrec_haltSet_iff_hasPosRoot :
    ∃ Q : ℕ → PolyList ℕ, Primrec Q ∧
      (∃ g, ∀ c, (Q c).UsesOnly {i | i < 9} ∧ (Q c).degree ≤ g) ∧
        ∀ c, Code.haltSet c ↔ (Q c).HasPosRoot := by
  -- one polynomial for the halting set; the program number `c` has the parameter `c + 1`
  obtain ⟨M, hM⟩ := Mrdp.Jones.jonesNineUnknowns {w | Code.haltSet (w - 1)}
    (Code.rePred_haltSet.preimage Primrec.pred.to_comp)
  obtain ⟨P, hP, hPx, hPe⟩ := PolyList.exists_primrec_hasPosRoot_iff M 0
  refine ⟨fun c => P (c + 1), hP.comp Primrec.succ, ⟨M.totalDegree, fun c => hPx _⟩, fun c =>
    (show Code.haltSet c ↔ _ from hM _ (Nat.succ_pos c)).trans ?_⟩
  simp only [hPe, add_zero]

/-- **Solvability of equations is complete**: every computably enumerable predicate reduces to the
question whether an integer polynomial has a zero in positive integers. -/
theorem _root_.REPred.manyOneReducible_hasPosRoot {α : Type*} [Primcodable α] {p : α → Prop}
    (hp : REPred p) : p ≤₀ PolyList.HasPosRoot := by
  obtain ⟨Q, hQ, -, h⟩ := exists_primrec_haltSet_iff_hasPosRoot
  exact hp.manyOneReducible_haltSet.trans ⟨Q, hQ.to_comp, h⟩

/-- A predicate `q` is not computably enumerable if an algorithm turns every integer polynomial `P`
into an instance `F P` such that `q (F P)` holds exactly if `P` has no zero in positive integers. -/
theorem not_rePred_of_iff_not_hasPosRoot {β : Type*} [Primcodable β] {q : β → Prop}
    {F : PolyList ℕ → β} (hF : Computable F) (h : ∀ P, q (F P) ↔ ¬P.HasPosRoot) : ¬REPred q := by
  obtain ⟨Q, hQ, -, hQ'⟩ := exists_primrec_haltSet_iff_hasPosRoot
  exact Code.not_rePred_of_manyOneReducible
    ⟨fun c => F (Q c), hF.comp hQ.to_comp, fun c => (hQ' c).not.trans (h (Q c)).symm⟩

end PosetLaws
