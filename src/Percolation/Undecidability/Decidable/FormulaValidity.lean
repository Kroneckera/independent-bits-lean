/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.ComputablePred
public import PosetLaws.Syntax.PolyList
public import PosetLaws.Undecidability.Compactness.RationalTest
public import Mathlib.Computability.Reduce
public import Tarski.ModelTheory.Formula.Primrec
public import Tarski.ModelTheory.RealClosed.Decidable

/-!
# Sets of real vectors that are given by a formula

Let a set `K` of real vectors be described by a first-order formula about real numbers. Then it is
decidable whether an integer polynomial is nonnegative on `K`, also if its minimum is zero, and
whether a rational vector belongs to `K`.

* `PolyList.toTerm`: an integer polynomial in the masses as a term of ordered rings, the mass of
  `a : P` becoming the variable `var (idx a)`; the translation is primitive recursive.
* `computablePred_forall_holds_imp_eval_nonneg`, `computablePred_holds_toFun`: one algorithm
  receives the formula together with the polynomial, or with the vector. In the formula and in the
  polynomial the coordinates of a vector are the variables `0, 1, 2, …`. The algorithms use Tarski's
  theorem (`Tarski.realTheoryDecidable`).
* `PolyList.computablePred_forall_nonneg_of_holds_iff`, `computablePred_mem_of_holds_iff`: the same
  for one set `K` of vectors on a finite type `P`, whose elements are numbered by `e : P ≃ Fin n`.
-/

@[expose] public section

open Tarski
open PosetLaws.Undecidability (RatVec)

/-! ### Polynomials as terms -/

namespace PosetLaws.PolyList

variable {P : Type*}

/-- The term of a monomial `(c, [a₁, …, aₖ])`: the product `var (idx a₁) * (⋯ * (var (idx aₖ) * c))`
of the variables of its factors and its coefficient. -/
def monomialTerm (idx : P → ℕ) (m : ℤ × List P) : Term :=
  m.2.foldr (fun a s => .mul (.var (idx a)) s) (.const m.1)

/-- The term of a polynomial in the masses: the sum of the terms of its monomials, the mass of
`a` becoming the variable `var (idx a)`. -/
def toTerm (idx : P → ℕ) (Q : PolyList P) : Term :=
  Q.foldr (fun m t => .add (monomialTerm idx m) t) (.const 0)

/-- The value of the term of a monomial. -/
theorem eval_monomialTerm {K : Type*} [CommRing K] (idx : P → ℕ) (m : ℤ × List P) (env : ℕ → K) :
    (monomialTerm idx m).eval env = m.1 * (m.2.map (env ∘ idx)).prod := by
  obtain ⟨c, l⟩ := m
  change (l.foldr (fun a s => Term.mul (Term.var (idx a)) s) (Term.const c)).eval env =
    c * (l.map (env ∘ idx)).prod
  induction l with
  | nil => simp only [List.foldr_nil, List.map_nil, List.prod_nil, mul_one, Term.eval_const]
  | cons a l ih =>
    simp only [List.foldr_cons, Term.eval_mul, Term.eval_var, ih, List.map_cons, List.prod_cons,
      Function.comp_apply]
    ring

/-- The value of the term of a polynomial is the value of the polynomial at the masses
`env (idx a)`. -/
theorem eval_toTerm (idx : P → ℕ) (Q : PolyList P) (env : ℕ → ℝ) :
    (Q.toTerm idx).eval env = Q.eval (env ∘ idx) := by
  induction Q with
  | nil => simp only [toTerm, PolyList.eval_nil, List.foldr_nil, Term.eval_const, Int.cast_zero]
  | cons m Q ih =>
    have h : toTerm idx (m :: Q) = Term.add (monomialTerm idx m) (toTerm idx Q) := rfl
    rw [h, Term.eval_add, eval_monomialTerm, ih, PolyList.eval_cons]

/-- The translation of polynomials into terms is primitive recursive. -/
theorem primrec_toTerm [Primcodable P] {idx : P → ℕ} (hidx : Primrec idx) :
    Primrec (toTerm idx) := by
  have hh : Primrec₂ fun (_ : ℤ × List P) (p : P × Term) => Term.mul (Term.var (idx p.1)) p.2 :=
    Primrec₂.mk (Term.primrec₂_mul.comp (Term.primrec_var.comp (hidx.comp (Primrec.fst.comp
      Primrec.snd))) (Primrec.snd.comp Primrec.snd))
  have hM : Primrec (monomialTerm idx) :=
    (Primrec.list_foldr Primrec.snd (Term.primrec_const.comp Primrec.fst) hh).of_eq fun _ => rfl
  have hh2 : Primrec₂ fun (_ : List (ℤ × List P)) (p : (ℤ × List P) × Term) =>
      Term.add (monomialTerm idx p.1) p.2 :=
    Primrec₂.mk (Term.primrec₂_add.comp (hM.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_foldr Primrec.id (Primrec.const (Term.const 0)) hh2).of_eq fun _ => rfl

end PosetLaws.PolyList

open PosetLaws

namespace Percolation

/-! ### The condition as input -/

/-- **Exact descriptions, validity.** One algorithm receives a formula `φ` and an integer polynomial
`Q`, and decides whether `Q` is nonnegative at all real vectors that satisfy `φ`. -/
theorem computablePred_forall_holds_imp_eval_nonneg :
    ComputablePred fun x : Formula × PolyList ℕ => ∀ ν : ℕ → ℝ, x.1.Holds ν → 0 ≤ x.2.eval ν := by
  refine (ComputablePred.comp realTheoryDecidable
    (f := fun x : Formula × PolyList ℕ => (x.1.and (.pos (x.2.toTerm id).neg)).not)
    (Formula.primrec_not.comp (Formula.primrec₂_and.comp Primrec.fst (Formula.primrec_pos.comp
      (Term.primrec_neg.comp ((PolyList.primrec_toTerm Primrec.id).comp
        Primrec.snd))))).to_comp).of_eq fun x => ?_
  refine forall_congr' fun ν => ?_
  simp only [Formula.holds_not, Formula.holds_and, Formula.holds_pos, Term.eval_neg,
    PolyList.eval_toTerm, neg_pos, not_and, not_lt, Function.comp_id]

/-- **Exact descriptions, membership.** One algorithm receives a formula `φ` and a rational vector
and decides whether the vector satisfies `φ`. -/
theorem computablePred_holds_toFun :
    ComputablePred fun x : Formula × RatVec ℕ => x.1.Holds x.2.toFun := by
  -- the sentence "every vector with the given coordinates satisfies `φ`"
  let ψ : Formula × RatVec ℕ → Formula := fun x =>
    ((Formula.conj ((List.range x.1.varBound).map fun i =>
      .eqZero (.sub (.mul (.const x.2.den) (.var i)) (.const (x.2.num i))))).and x.1.not).not
  have hψ : Primrec ψ := by
    have hq : Primrec fun y : (Formula × RatVec ℕ) × ℕ => y.1.2 := Primrec.snd.comp Primrec.fst
    have hterm : Primrec₂ fun (x : Formula × RatVec ℕ) (i : ℕ) =>
        Formula.eqZero (.sub (.mul (.const x.2.den) (.var i)) (.const (x.2.num i))) :=
      Formula.primrec_eqZero.comp (Term.primrec₂_sub.comp (Term.primrec₂_mul.comp
        (Term.primrec_const.comp (Primrec.int_natCast.comp
          (PosetLaws.Undecidability.primrec_ratVec_den.comp hq)))
        (Term.primrec_var.comp Primrec.snd)) (Term.primrec_const.comp
          (PosetLaws.Undecidability.primrec_ratVec_num.comp hq Primrec.snd)))
    exact Formula.primrec_not.comp (Formula.primrec₂_and.comp (Formula.primrec_conj.comp
      (Primrec.list_map (Primrec.list_range.comp (Formula.primrec_varBound.comp Primrec.fst))
        hterm)) (Formula.primrec_not.comp Primrec.fst))
  refine (ComputablePred.comp realTheoryDecidable hψ.to_comp).of_eq fun x => ?_
  have hcoord (env : ℕ → ℝ) (i : ℕ) :
      (x.2.den : ℝ) * env i - x.2.num i = 0 ↔ env i = x.2.toFun i := by
    have hden : (x.2.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 x.2.den_pos.ne'
    rw [RatVec.toFun_eq_num_div_den, eq_div_iff hden, sub_eq_zero, mul_comm]
  simp only [ψ, Formula.holds_not, Formula.holds_and, Formula.holds_conj, List.mem_map,
    List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Formula.holds_eqZero,
    Term.eval_sub, Term.eval_mul, Term.eval_const, Term.eval_var, Int.cast_natCast, hcoord,
    not_and, not_not]
  exact ⟨fun h => h _ fun _ _ => rfl, fun h env henv => (x.1.holds_congr henv).2 h⟩

/-! ### One set -/

section OneSet

variable {P : Type*} [Primcodable P] {n : ℕ} (e : P ≃ Fin n) {K : Set (P → ℝ)} {φ : Formula}

/-- The first `n` values of an environment and the other ones. -/
private theorem eq_joinEnv (n : ℕ) (ν : ℕ → ℝ) :
    ν = joinEnv (fun i : Fin n => ν i) fun j => ν (n + j) := by
  funext i
  by_cases hi : i < n
  · rw [joinEnv_of_lt _ _ hi]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hi)
    rw [joinEnv_add]

/-- **Nonnegativity on a definable set is decidable.** If a set `K` of vectors on a finite type
is defined by a first-order formula of ordered rings without parameters, nonnegativity of
integer polynomials in the coordinates on `K` is decidable (Tarski's theorem). -/
theorem _root_.PosetLaws.PolyList.computablePred_forall_nonneg_of_holds_iff
    (hφ : ∀ (x : Fin n → ℝ) (c : ℕ → ℝ), φ.Holds (joinEnv x c) ↔ x ∘ e ∈ K) :
    ComputablePred fun Q : PolyList P => ∀ μ ∈ K, 0 ≤ Q.eval μ := by
  have : Finite P := Finite.of_equiv _ e.symm
  refine (ComputablePred.comp computablePred_forall_holds_imp_eval_nonneg
    ((Primrec.const φ).pair (PolyList.primrec_relabel (Primrec.dom_finite fun a : P =>
      (e a : ℕ)))).to_comp).of_eq fun Q => ?_
  simp only [PolyList.eval_relabel]
  constructor
  · intro h μ hμ
    have h₁ : joinEnv (μ ∘ e.symm) 0 ∘ (fun a => (e a : ℕ)) = μ := funext fun a => by
      simp [joinEnv_of_lt]
    exact h₁ ▸ h (joinEnv (μ ∘ e.symm) 0) ((hφ _ _).2 (by simpa [Function.comp_def] using hμ))
  · intro h ν hν
    rw [eq_joinEnv n ν] at hν
    exact h _ ((hφ _ _).1 hν)

/-- **Membership in a definable set is decidable** for rational vectors, if the set is defined by a
first-order formula of ordered rings without parameters. -/
theorem computablePred_mem_of_holds_iff [DecidableEq P]
    (hφ : ∀ (x : Fin n → ℝ) (c : ℕ → ℝ), φ.Holds (joinEnv x c) ↔ x ∘ e ∈ K) :
    ComputablePred fun q : RatVec P => q.toFun ∈ K := by
  have : Finite P := Finite.of_equiv _ e.symm
  -- the vector with the numbers of the coordinates
  let g : RatVec P → RatVec ℕ := fun q => (q.1.map fun t => ((e t.1 : ℕ), t.2), q.2)
  have hg : Primrec g := (Primrec.list_map Primrec.fst (((Primrec.dom_finite fun a : P =>
    (e a : ℕ)).comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd)).to₂).pair
    Primrec.snd
  have hval (q : RatVec P) (a : P) : (g q).toFun (e a) = q.toFun a := by
    simp [g, RatVec.toFun, List.filter_map, Function.comp_def, Fin.val_inj]
  refine (ComputablePred.comp computablePred_holds_toFun
    ((Primrec.const φ).pair hg).to_comp).of_eq fun q => ?_
  change φ.Holds (g q).toFun ↔ _
  rw [eq_joinEnv n (g q).toFun, hφ]
  exact iff_of_eq (congrArg (· ∈ K) (funext fun a => hval q a))

end OneSet

end Percolation
