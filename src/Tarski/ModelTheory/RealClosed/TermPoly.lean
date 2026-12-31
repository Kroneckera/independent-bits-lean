/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Tarski.ModelTheory.Formula.Primrec
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.List.GetD

/-!
# Polynomials with symbolic coefficients

A `Tarski.TermPoly` is a polynomial in one variable whose coefficients are terms
(`Tarski.Term`), given by the list of its coefficients, the constant one first. Under an
environment `env : ℕ → K` it evaluates to a polynomial over `K` (`Tarski.TermPoly.eval`). The
arithmetic operations, the derivative, multiplication by a power of `X`, and the formal leading
coefficient `lead` (the last entry of the list) are computed on coefficient lists, without case
distinctions; they commute with evaluation. The formal length of the list bounds the degree;
when the formal leading coefficient does not vanish under `env`, it is the leading coefficient of
the evaluation and the length is one more than its degree.

`Tarski.Term.toTermPoly t` is the term `t` seen as a polynomial in the variable `var 0`, with
coefficients in the other variables, renumbered: under `env`, it evaluates at `x` to the value of
`t` under the environment `consEnv x env`.

All these operations are primitive recursive.

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu06], §1.2 and
  §2.5.1 (polynomials with parametric coefficients).
-/

@[expose] public section

namespace Tarski

/-- A polynomial in one variable with coefficients given by terms: the list of its coefficients,
the constant coefficient first. -/
abbrev TermPoly := List Term

namespace TermPoly

open Polynomial

/-- The constant polynomial with coefficient `t`. -/
def C (t : Term) : TermPoly := [t]

/-- The polynomial `X`. -/
def X : TermPoly := [.const 0, .const 1]

/-- The sum, coefficientwise. -/
def add (p q : TermPoly) : TermPoly :=
  (List.range (max p.length q.length)).map fun i =>
    Term.add (p.getD i (.const 0)) (q.getD i (.const 0))

/-- The negation, coefficientwise. -/
def neg (p : TermPoly) : TermPoly := p.map Term.neg

/-- The difference. -/
def sub (p q : TermPoly) : TermPoly := add p (neg q)

/-- Multiplication by the constant `t`. -/
def smul (t : Term) (p : TermPoly) : TermPoly := p.map (Term.mul t)

/-- Multiplication by `X ^ k`. -/
def shift (k : ℕ) (p : TermPoly) : TermPoly := List.replicate k (Term.const 0) ++ p

/-- The product, by Horner's rule on the first factor: `(t + X * p) * q = t * q + X * (p * q)`. -/
def mul (p q : TermPoly) : TermPoly := p.foldr (fun t r => add (smul t q) (shift 1 r)) []

/-- The product of a list of polynomials. -/
def prod (l : List TermPoly) : TermPoly := l.foldr mul [.const 1]

/-- The derivative. -/
def derivative (p : TermPoly) : TermPoly :=
  (List.range (p.length - 1)).map fun i : ℕ =>
    Term.mul (.const ((i + 1 : ℕ) : ℤ)) (p.getD (i + 1) (.const 0))

/-- The formal leading coefficient: the last coefficient of the list (`0` for the empty list). -/
def lead (p : TermPoly) : Term := p.getLastD (.const 0)

section eval

variable {K : Type*} [CommRing K] (env : ℕ → K)

/-- The polynomial over `K` whose coefficients are the values of the terms of `p` under `env`. -/
noncomputable def eval (p : TermPoly) : K[X] :=
  p.foldr (fun t q => Polynomial.C (t.eval env) + Polynomial.X * q) 0

@[simp] theorem eval_nil : eval env [] = 0 := rfl

@[simp] theorem eval_cons (t : Term) (p : TermPoly) :
    eval env (t :: p) = Polynomial.C (t.eval env) + Polynomial.X * eval env p := rfl

/-- The value at `i` of a coefficient list mapped from `range n`, inside the range. -/
private theorem getD_map_range {β : Type*} (f : ℕ → β) (n i : ℕ) (d : β) (h : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, h]

theorem coeff_eval (p : TermPoly) (i : ℕ) :
    (eval env p).coeff i = (p.getD i (.const 0)).eval env := by
  induction p generalizing i with
  | nil => simp
  | cons t p ih =>
    cases i with
    | zero =>
      simp [eval_cons]
    | succ i =>
      simp [eval_cons, Polynomial.coeff_X_mul, ih]

@[simp] theorem eval_C (t : Term) : eval env (C t) = Polynomial.C (t.eval env) := by
  simp [C]

@[simp] theorem eval_X : eval env X = (Polynomial.X : K[X]) := by
  simp [X, Term.eval]

/-- Appending a coefficient adds a monomial of degree the length. -/
theorem eval_append_singleton (L : TermPoly) (t : Term) :
    eval env (L ++ [t]) = eval env L + Polynomial.X ^ L.length * Polynomial.C (t.eval env) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.cons_append, eval_cons, ih, eval_cons, List.length_cons]
    ring

/-- The coefficient of the sum, evaluated. -/
private theorem getD_add_eval (p q : TermPoly) (i : ℕ) :
    ((add p q).getD i (.const 0)).eval env =
      (p.getD i (.const 0)).eval env + (q.getD i (.const 0)).eval env := by
  by_cases h : i < max p.length q.length
  · simp only [add]
    rw [getD_map_range _ _ _ _ h]
    simp [Term.eval]
  · have hp : p.length ≤ i := le_trans (le_max_left _ _) (not_lt.mp h)
    have hq : q.length ≤ i := le_trans (le_max_right _ _) (not_lt.mp h)
    have hadd : (add p q).length ≤ i := by
      simp only [add, List.length_map, List.length_range]
      exact not_lt.mp h
    rw [List.getD_eq_default _ _ hadd, List.getD_eq_default _ _ hp, List.getD_eq_default _ _ hq]
    simp [Term.eval]

@[simp] theorem eval_add (p q : TermPoly) : eval env (add p q) = eval env p + eval env q := by
  ext i
  simp only [Polynomial.coeff_add, coeff_eval, getD_add_eval]

@[simp] theorem eval_neg (p : TermPoly) : eval env (neg p) = -eval env p := by
  induction p with
  | nil => simp [neg]
  | cons t p ih =>
    have h : neg (t :: p) = Term.neg t :: neg p := rfl
    rw [h, eval_cons, eval_cons, ih, Term.eval_neg, map_neg]
    ring

@[simp] theorem eval_sub (p q : TermPoly) : eval env (sub p q) = eval env p - eval env q := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem eval_smul (t : Term) (p : TermPoly) :
    eval env (smul t p) = Polynomial.C (t.eval env) * eval env p := by
  induction p with
  | nil => simp [smul]
  | cons a p ih =>
    have h : smul t (a :: p) = Term.mul t a :: smul t p := rfl
    rw [h, eval_cons, eval_cons, ih]
    simp only [Term.eval, map_mul]
    ring

@[simp] theorem eval_shift (k : ℕ) (p : TermPoly) :
    eval env (shift k p) = Polynomial.X ^ k * eval env p := by
  induction k with
  | zero => simp [shift]
  | succ k ih =>
    have h : shift (k + 1) p = .const 0 :: shift k p := by simp [shift, List.replicate_succ]
    rw [h, eval_cons, ih]
    simp only [Term.eval, Int.cast_zero, map_zero, zero_add]
    ring

@[simp] theorem eval_mul (p q : TermPoly) : eval env (mul p q) = eval env p * eval env q := by
  induction p with
  | nil => simp [mul]
  | cons t p ih =>
    have h : mul (t :: p) q = add (smul t q) (shift 1 (mul p q)) := rfl
    rw [h, eval_add, eval_smul, eval_shift, ih, eval_cons]
    ring

@[simp] theorem eval_prod (l : List TermPoly) : eval env (prod l) = (l.map (eval env)).prod := by
  induction l with
  | nil => simp [prod, Term.eval]
  | cons P l ih =>
    have h : prod (P :: l) = mul P (prod l) := rfl
    rw [h, eval_mul, ih, List.map_cons, List.prod_cons]

/-- The coefficient of the derivative, evaluated. -/
private theorem getD_derivative_eval (p : TermPoly) (i : ℕ) :
    ((derivative p).getD i (.const 0)).eval env =
      (p.getD (i + 1) (.const 0)).eval env * ((i : K) + 1) := by
  by_cases h : i < p.length - 1
  · simp only [derivative, getD_map_range _ _ _ _ h, Term.eval]
    push_cast
    ring
  · have hp : p.length - 1 ≤ i := not_lt.mp h
    have hd : (derivative p).length ≤ i := by
      simp only [derivative, List.length_map, List.length_range]
      exact hp
    have hp' : p.length ≤ i + 1 := by omega
    rw [List.getD_eq_default _ _ hd, List.getD_eq_default _ _ hp']
    simp [Term.eval]

@[simp] theorem eval_derivative (p : TermPoly) :
    eval env (derivative p) = Polynomial.derivative (eval env p) := by
  ext i
  rw [coeff_eval, Polynomial.coeff_derivative, coeff_eval, getD_derivative_eval]

/-- The formal length bounds the degree. -/
theorem degree_eval_lt (p : TermPoly) : (eval env p).degree < p.length := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_eval, List.getD_eq_default _ _ hm]
  simp [Term.eval]

/-- Dropping a formal leading coefficient that vanishes does not change the polynomial. -/
theorem eval_dropLast {p : TermPoly} (h : p.lead.eval env = 0) :
    eval env p.dropLast = eval env p := by
  rcases List.eq_nil_or_concat p with rfl | ⟨L, t, rfl⟩
  · rfl
  · rw [List.concat_eq_append] at h ⊢
    have ht : t.eval env = 0 := by simpa [lead] using h
    rw [List.dropLast_concat, eval_append_singleton, ht, map_zero, mul_zero, add_zero]

/-- The formal leading coefficient is the entry at index `length - 1`. -/
theorem lead_eq_getD (p : TermPoly) :
    p.lead = p.getD (p.length - 1) (.const 0) := by
  simp [lead, List.getD_eq_getElem?_getD, List.getLast?_eq_getElem?]

variable {env}

/-- If the formal leading coefficient does not vanish, the length is one more than the degree. -/
theorem natDegree_eval {p : TermPoly} (h : p.lead.eval env ≠ 0) :
    (eval env p).natDegree = p.length - 1 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_degree_le, Polynomial.degree_le_iff_coeff_zero]
    intro N hN
    have hN' : p.length - 1 < N := by exact_mod_cast hN
    rw [coeff_eval, List.getD_eq_default _ _ (by omega)]
    simp [Term.eval]
  · rw [coeff_eval]
    rw [lead_eq_getD] at h
    exact h

/-- If the formal leading coefficient does not vanish, it is the leading coefficient. -/
theorem leadingCoeff_eval {p : TermPoly} (h : p.lead.eval env ≠ 0) :
    (eval env p).leadingCoeff = p.lead.eval env := by
  rw [Polynomial.leadingCoeff, natDegree_eval h, coeff_eval, lead_eq_getD]

/-- If the formal leading coefficient does not vanish, neither does the polynomial. -/
theorem eval_ne_zero {p : TermPoly} (h : p.lead.eval env ≠ 0) : eval env p ≠ 0 := fun h0 =>
  h (by rw [← leadingCoeff_eval h, h0, Polynomial.leadingCoeff_zero])

end eval

theorem length_add (p q : TermPoly) : (add p q).length = max p.length q.length := by
  simp [add]

theorem length_neg (p : TermPoly) : (neg p).length = p.length := by
  simp [neg]

theorem length_smul (t : Term) (p : TermPoly) : (smul t p).length = p.length := by
  simp [smul]

theorem length_shift (k : ℕ) (p : TermPoly) : (shift k p).length = k + p.length := by
  simp [shift]

/-! ### Primitive recursiveness -/

theorem primrec_C : Primrec C :=
  (Primrec.list_cons.comp Primrec.id (Primrec.const [])).of_eq fun _ => rfl

theorem primrec₂_add : Primrec₂ add := by
  have hrange : Primrec fun p : TermPoly × TermPoly => List.range (max p.1.length p.2.length) :=
    Primrec.list_range.comp (Primrec.nat_max.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd))
  have hget1 : Primrec fun q : (TermPoly × TermPoly) × ℕ => q.1.1.getD q.2 (.const 0) :=
    (Primrec.list_getD (Term.const 0)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hget2 : Primrec fun q : (TermPoly × TermPoly) × ℕ => q.1.2.getD q.2 (.const 0) :=
    (Primrec.list_getD (Term.const 0)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hg : Primrec₂ fun (p : TermPoly × TermPoly) (i : ℕ) =>
      Term.add (p.1.getD i (.const 0)) (p.2.getD i (.const 0)) :=
    Primrec₂.mk (Term.primrec₂_add.comp hget1 hget2)
  exact Primrec₂.mk ((Primrec.list_map hrange hg).of_eq fun _ => rfl)

theorem primrec_neg : Primrec neg :=
  (Primrec.list_map Primrec.id (Primrec₂.mk (Term.primrec_neg.comp Primrec.snd))).of_eq
    fun _ => rfl

theorem primrec₂_sub : Primrec₂ sub :=
  Primrec₂.mk ((primrec₂_add.comp Primrec.fst (primrec_neg.comp Primrec.snd)).of_eq fun _ => rfl)

theorem primrec₂_smul : Primrec₂ smul := by
  have hg : Primrec₂ fun (p : Term × TermPoly) (t : Term) => Term.mul p.1 t :=
    Primrec₂.mk (Term.primrec₂_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec₂.mk ((Primrec.list_map Primrec.snd hg).of_eq fun _ => rfl)

/-- Multiplication by `X ^ k` is the `k`-fold iteration of prepending the constant `0`. -/
private theorem shift_eq_iterate (k : ℕ) (p : TermPoly) :
    shift k p = (fun l : TermPoly => Term.const 0 :: l)^[k] p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    simp [shift, List.replicate_succ]

theorem primrec₂_shift : Primrec₂ shift := by
  have hh : Primrec₂ fun (_ : ℕ × TermPoly) (l : TermPoly) => Term.const 0 :: l :=
    Primrec₂.mk (Primrec.list_cons.comp (Primrec.const (Term.const 0)) Primrec.snd)
  exact Primrec₂.mk ((Primrec.nat_iterate Primrec.fst Primrec.snd hh).of_eq fun q =>
    (shift_eq_iterate q.1 q.2).symm)

theorem primrec₂_mul : Primrec₂ mul := by
  have hh : Primrec₂ fun (a : TermPoly × TermPoly) (x : Term × TermPoly) =>
      TermPoly.add (TermPoly.smul x.1 a.2) (TermPoly.shift 1 x.2) :=
    Primrec₂.mk (primrec₂_add.comp
      (primrec₂_smul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
      (primrec₂_shift.comp (Primrec.const 1) (Primrec.snd.comp Primrec.snd)))
  exact Primrec₂.mk ((Primrec.list_foldr Primrec.fst (Primrec.const []) hh).of_eq fun _ => rfl)

theorem primrec_prod : Primrec prod := by
  have hh : Primrec₂ fun (_ : List TermPoly) (x : TermPoly × TermPoly) => mul x.1 x.2 :=
    Primrec₂.mk (primrec₂_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_foldr Primrec.id (Primrec.const [.const 1]) hh).of_eq fun _ => rfl

/-- The coefficient `(i + 1) * p_(i+1)` of the derivative. -/
private theorem primrec₂_derivative_coeff :
    Primrec₂ fun (p : TermPoly) (i : ℕ) =>
      Term.mul (.const ((i + 1 : ℕ) : ℤ)) (p.getD (i + 1) (.const 0)) := by
  have c1 : Primrec fun q : TermPoly × ℕ => Term.const ((q.2 + 1 : ℕ) : ℤ) :=
    Term.primrec_const.comp (Primrec.int_natCast.comp (Primrec.nat_add.comp Primrec.snd
      (Primrec.const 1)))
  have c2 : Primrec fun q : TermPoly × ℕ => q.1.getD (q.2 + 1) (.const 0) :=
    (Primrec.list_getD (Term.const 0)).comp Primrec.fst
      (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))
  exact Primrec₂.mk (Term.primrec₂_mul.comp c1 c2)

theorem primrec_derivative : Primrec derivative := by
  have hlen : Primrec fun p : TermPoly => p.length := Primrec.list_length
  have hr : Primrec fun p : TermPoly => List.range (p.length - 1) :=
    Primrec.list_range.comp (Primrec.nat_sub.comp hlen (Primrec.const 1))
  exact (Primrec.list_map hr primrec₂_derivative_coeff).of_eq fun _ => rfl

theorem primrec_lead : Primrec lead := by
  have hlen : Primrec fun p : TermPoly => p.length := Primrec.list_length
  exact ((Primrec.list_getD (Term.const 0)).comp Primrec.id
    (Primrec.nat_sub.comp hlen (Primrec.const 1))).of_eq fun p => (lead_eq_getD p).symm

end TermPoly

namespace Term

/-- The term `t` as a polynomial in the variable `var 0`, whose coefficients are terms in the
variables `var (n + 1)`, renamed `var n`. -/
def toTermPoly : Term → TermPoly
  | var 0 => TermPoly.X
  | var (n + 1) => TermPoly.C (var n)
  | const c => TermPoly.C (const c)
  | add s t => TermPoly.add s.toTermPoly t.toTermPoly
  | mul s t => TermPoly.mul s.toTermPoly t.toTermPoly

theorem eval_toTermPoly {K : Type*} [CommRing K] (env : ℕ → K) (x : K) (t : Term) :
    (t.toTermPoly.eval env).eval x = t.eval (consEnv x env) := by
  induction t with
  | var n =>
    cases n with
    | zero => simp [toTermPoly, TermPoly.eval_X, consEnv, Term.eval]
    | succ n => simp [toTermPoly, consEnv, Term.eval]
  | const c => simp [toTermPoly, Term.eval]
  | add s t hs ht => simp [toTermPoly, TermPoly.eval_add, Term.eval, hs, ht]
  | mul s t hs ht => simp [toTermPoly, TermPoly.eval_mul, Term.eval, hs, ht]

/-- The fold description of `toTermPoly`, by induction on the term. -/
private theorem toTermPoly_eq_fold (t : Term) :
    t.toTermPoly = t.fold (fun n => if n = 0 then TermPoly.X else TermPoly.C (var (n - 1)))
      (fun c => TermPoly.C (const c)) TermPoly.add TermPoly.mul := by
  induction t with
  | var n =>
    cases n with
    | zero => simp [toTermPoly, fold]
    | succ n => simp [toTermPoly, fold]
  | const c => simp [toTermPoly, fold]
  | add s t hs ht => simp [toTermPoly, fold, hs, ht]
  | mul s t hs ht => simp [toTermPoly, fold, hs, ht]

theorem primrec_toTermPoly : Primrec toTermPoly := by
  have hc : PrimrecPred fun q : Unit × ℕ => q.2 = 0 :=
    Primrec.eq.comp Primrec.snd (Primrec.const 0)
  have hf : Primrec fun _ : Unit × ℕ => TermPoly.X := Primrec.const _
  have hg : Primrec fun q : Unit × ℕ => TermPoly.C (var (q.2 - 1)) :=
    TermPoly.primrec_C.comp
      (Term.primrec_var.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))
  have hv : Primrec₂ fun (_ : Unit) (n : ℕ) =>
      if n = 0 then TermPoly.X else TermPoly.C (var (n - 1)) :=
    Primrec₂.mk (Primrec.ite hc hf hg)
  have hc' : Primrec₂ fun (_ : Unit) (c : ℤ) => TermPoly.C (const c) :=
    Primrec₂.mk (TermPoly.primrec_C.comp (Term.primrec_const.comp Primrec.snd))
  have ha : Primrec₂ fun (_ : Unit) (s : TermPoly × TermPoly) => TermPoly.add s.1 s.2 :=
    Primrec₂.mk (TermPoly.primrec₂_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))
  have hm : Primrec₂ fun (_ : Unit) (s : TermPoly × TermPoly) => TermPoly.mul s.1 s.2 :=
    Primrec₂.mk (TermPoly.primrec₂_mul.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))
  have key := Term.primrec_fold (α := Unit) (σ := TermPoly) (fv := fun _ n =>
      if n = 0 then TermPoly.X else TermPoly.C (var (n - 1)))
    (fc := fun _ c => TermPoly.C (const c)) (fa := fun _ => TermPoly.add)
    (fm := fun _ => TermPoly.mul) hv hc' ha hm
  exact (key.comp (Primrec.const ()) Primrec.id).of_eq fun t => (toTermPoly_eq_fold t).symm

end Term

end Tarski
