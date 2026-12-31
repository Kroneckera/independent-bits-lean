/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Tarski.ModelTheory.Formula.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finset.Sort

/-!
# Polynomials as terms

A polynomial `p` over a commutative ring `R` in the variables `X₀, …, X_{n-1}` is written as a
term (`Tarski.Term.ofMvPolynomial idx p`) whose variable `Xᵢ` is `var i` and whose coefficient
`a` is the parameter variable `var (n + idx a)`. Under the environment `joinEnv x (ι ∘ c)`, where
the parameters `c` list the coefficients (`c (idx a) = a`) and `ι : R →+* L`, the term evaluates
to the value at `x` of the image of `p` under `ι` (`Tarski.Term.eval_ofMvPolynomial`). This is how
systems of polynomial conditions with coefficients in an arbitrary ring become formulas with
parameters.

## Main definitions

* `Tarski.Term.monomial m`: the term `∏ i, var i ^ m i`.
* `Tarski.Term.ofMvPolynomial idx p`: the term of `p`, with parameter variables for the
  coefficients.

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu06], §2.5.1
  (formulas with parameters).
-/

@[expose] public section

namespace Tarski.Term

open MvPolynomial

variable {n : ℕ}

/-- The monomial `∏ i, var i ^ m i`. -/
def monomial (m : Fin n →₀ ℕ) : Term :=
  (List.finRange n).foldr (fun (i : Fin n) t => .mul ((Term.var (i : ℕ)).pow (m i)) t) (.const 1)

private theorem eval_foldr_mul_pow {K : Type*} [CommRing K] (m : Fin n →₀ ℕ) (x : Fin n → K)
    (c : ℕ → K) (l : List (Fin n)) :
    (l.foldr (fun (i : Fin n) t => Term.mul ((Term.var (i : ℕ)).pow (m i)) t) (.const 1)).eval
      (joinEnv x c) = (l.map fun i => x i ^ m i).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.foldr_cons, eval_mul, ih, eval_pow, eval_var, joinEnv_of_lt x c i.isLt,
      List.map_cons, List.prod_cons]

/-- The term of a monomial evaluates to the monomial. -/
theorem eval_monomial {K : Type*} [CommRing K] (m : Fin n →₀ ℕ) (x : Fin n → K) (c : ℕ → K) :
    (monomial m).eval (joinEnv x c) = ∏ i, x i ^ m i := by
  rw [monomial, eval_foldr_mul_pow, Fin.prod_univ_def]

/-- A polynomial over `R` in `n` variables as a term: the variable `Xᵢ` is `var i`, and the
coefficient `a` is the parameter variable `var (n + idx a)`. -/
noncomputable def ofMvPolynomial {R : Type*} [CommRing R] (idx : R → ℕ)
    (p : MvPolynomial (Fin n) R) : Term :=
  (p.support.toList.map fun m => Term.mul (.var (n + idx (p.coeff m))) (monomial m)).foldr
    .add (.const 0)

private theorem eval_foldr_add {R L : Type*} [CommRing R] [CommRing L] (idx : R → ℕ)
    (c : ℕ → R) (p : MvPolynomial (Fin n) R) (ι : R →+* L) (x : Fin n → L)
    (l : List (Fin n →₀ ℕ)) (hc : ∀ m ∈ l, c (idx (p.coeff m)) = p.coeff m) :
    ((l.map fun m => Term.mul (.var (n + idx (p.coeff m))) (monomial m)).foldr Term.add
      (Term.const 0)).eval (joinEnv x (ι ∘ c)) =
      (l.map fun m => ι (p.coeff m) * ∏ i, x i ^ m i).sum := by
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    rw [eval_add, ih fun m' hm' => hc m' (List.mem_cons_of_mem _ hm')]
    congr 1
    rw [eval_mul, eval_var, joinEnv_add, Function.comp_apply, hc m List.mem_cons_self,
      eval_monomial]

/-- If the parameters list the coefficients of `p` (`c (idx a) = a`), the term of `p` evaluates
to `p`, mapped by `ι`. -/
theorem eval_ofMvPolynomial {R L : Type*} [CommRing R] [CommRing L] {idx : R → ℕ} {c : ℕ → R}
    {p : MvPolynomial (Fin n) R} (hc : Set.LeftInvOn c idx p.coeffs) (ι : R →+* L)
    (x : Fin n → L) :
    (ofMvPolynomial idx p).eval (joinEnv x (ι ∘ c)) = MvPolynomial.eval x (map ι p) := by
  rw [ofMvPolynomial, eval_foldr_add idx c p ι x p.support.toList fun m hm =>
    hc (coeff_mem_coeffs m (mem_support_iff.mp (Finset.mem_toList.mp hm))),
    MvPolynomial.eval_map, eval₂_eq', Finset.sum_map_toList]

/-- If the parameters list the coefficients of `p`, the term of `p` evaluates under
`joinEnv x (algebraMap R L ∘ c)` to `aeval x p`. -/
theorem eval_ofMvPolynomial_algebraMap {R L : Type*} [CommRing R] [CommRing L] [Algebra R L]
    {idx : R → ℕ} {c : ℕ → R} {p : MvPolynomial (Fin n) R} (hc : Set.LeftInvOn c idx p.coeffs)
    (x : Fin n → L) :
    (ofMvPolynomial idx p).eval (joinEnv x (algebraMap R L ∘ c)) = aeval x p := by
  rw [eval_ofMvPolynomial hc, aeval_def, eval₂_eq_eval_map]

end Tarski.Term
