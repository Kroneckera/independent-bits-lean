/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.Group.Torsion

/-!
# Polynomials that are even in some variables

A multivariate polynomial that is unchanged when the sign of `X i` is flipped, for every `i` in a
set `s` of variables, is a polynomial in the squares `X i ^ 2` (`i ∈ s`) and the other variables,
provided the coefficient ring has no `2`-torsion. This is how one sees that a product over all
sign choices, such as `∏ (X ± √A₁ ± ⋯ ± √A_q)`, has coefficients that are polynomials in the
`Aᵢ` (Yu. Matijasevič and J. Robinson, *Reduction of an arbitrary diophantine equation to one in
13 unknowns*, Acta Arith. 27 (1975), §1, the polynomials `J_q` of Theorem 1 and `M_q` of
Theorem 3).

## Main definitions

* `MvPolynomial.squareVars s`: the substitution `X i ↦ X i ^ 2` for `i ∈ s`, `X i ↦ X i`
  otherwise.
* `MvPolynomial.negVar i`: the substitution `X i ↦ -X i`, fixing the other variables.

## Main statements

* `MvPolynomial.coeff_negVar`: flipping the sign of `X i` multiplies the coefficient of `m` by
  `(-1) ^ m i`.
* `MvPolynomial.mem_range_squareVars_of_even`: a polynomial whose monomials have even exponents in
  the variables of `s` is in the range of `squareVars s`.
* `MvPolynomial.mem_range_squareVars_of_negVar_eq`: a polynomial invariant under `negVar i` for
  every `i ∈ s` is in the range of `squareVars s`.
-/

@[expose] public section

namespace MvPolynomial

variable {σ R : Type*} [CommRing R]

section squareVars

variable (s : Set σ) [DecidablePred (· ∈ s)]

/-- The substitution `X i ↦ X i ^ 2` for `i ∈ s`, and `X i ↦ X i` for `i ∉ s`. -/
noncomputable def squareVars : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i => if i ∈ s then X i ^ 2 else X i

/-- `squareVars s` squares the variables in `s` and fixes the others. -/
theorem squareVars_X (i : σ) :
    squareVars (R := R) s (X i) = if i ∈ s then X i ^ 2 else X i := by
  simp [squareVars]

/-- Evaluating `squareVars s p` at `x` is evaluating `p` at `x` with the coordinates in `s`
squared. -/
theorem aeval_squareVars {S : Type*} [CommRing S] [Algebra R S] (x : σ → S)
    (p : MvPolynomial σ R) :
    aeval x (squareVars s p) = aeval (fun i => if i ∈ s then x i ^ 2 else x i) p := by
  rw [squareVars, comp_aeval_apply]
  congr 2 with i
  split_ifs <;> simp

/-- A polynomial whose monomials have even exponents in every variable of `s` is a polynomial in
the squares of these variables. -/
theorem mem_range_squareVars_of_even (p : MvPolynomial σ R)
    (hp : ∀ m ∈ p.support, ∀ i ∈ s, Even (m i)) :
    p ∈ (squareVars (R := R) s).range := by
  rw [p.as_sum]
  refine Subalgebra.sum_mem _ fun m hm => ?_
  rw [monomial_eq, Finsupp.prod]
  refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.prod_mem _ fun i _ => ?_)
  by_cases hi : i ∈ s
  · obtain ⟨k, hk⟩ := hp m hm i hi
    exact ⟨X i ^ k, by simp [squareVars_X, hi, ← pow_mul, hk, two_mul]⟩
  · exact ⟨X i ^ m i, by simp [squareVars_X, hi]⟩

end squareVars

section negVar

variable [DecidableEq σ]

/-- The substitution `X i ↦ -X i`, fixing the other variables. -/
noncomputable def negVar (i : σ) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval (Function.update X i (-X i))

/-- `negVar i` flips the sign of `X i` and fixes the other variables. -/
theorem negVar_X (i j : σ) : negVar (R := R) i (X j) = if j = i then -X j else X j := by
  by_cases h : j = i
  · subst h; simp [negVar]
  · simp [negVar, h]

/-- Flipping the sign of `X i` multiplies the coefficient of `m` by `(-1) ^ m i`. -/
theorem coeff_negVar (i : σ) (p : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (negVar i p).coeff m = (-1) ^ m i * p.coeff m := by
  have hprod : ∀ u : σ →₀ ℕ,
      u.prod (fun j k => (Function.update (X : σ → MvPolynomial σ R) i (-X i) j) ^ k) =
        (-1 : MvPolynomial σ R) ^ u i * u.prod (fun j k => X j ^ k) := by
    intro u
    have hf : ∀ j k, (Function.update (X : σ → MvPolynomial σ R) i (-X i) j) ^ k =
        (if j = i then (-1 : MvPolynomial σ R) ^ k else 1) * X j ^ k := by
      intro j k
      by_cases h : j = i
      · subst h; rw [ite_eq_left rfl, Function.update_self, neg_pow]
      · rw [ite_eq_right h, Function.update_of_ne h, one_mul]
    unfold Finsupp.prod
    simp only [hf, Finset.prod_mul_distrib]
    by_cases hi : i ∈ u.support
    · simp [Finset.prod_ite_eq', hi]
    · have h1 : ∏ x ∈ u.support, (if x = i then (-1 : MvPolynomial σ R) ^ u x else 1) = 1 :=
        Finset.prod_eq_one fun j hj => ite_eq_right (fun h : j = i => hi (h ▸ hj))
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero, h1, one_mul]
  have hmono : ∀ (u : σ →₀ ℕ) (a : R),
      negVar i (monomial u a) = monomial u ((-1) ^ u i * a) := by
    intro u a
    rw [negVar, aeval_monomial, monomial_eq, hprod, algebraMap_eq]
    simp only [map_mul, map_pow, map_neg, map_one]
    ac_rfl
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [hmono, coeff_monomial, coeff_monomial]
    by_cases h : u = m
    · subst h; simp
    · simp [Ne.symm h]
  | add p q hp hq =>
    simp [hp, hq, mul_add]

/-- A polynomial invariant under `X i ↦ -X i` has zero coefficients at the monomials of odd
degree in `X i`, if `R` has no `2`-torsion. -/
theorem coeff_eq_zero_of_negVar_eq [IsAddTorsionFree R] {i : σ} {p : MvPolynomial σ R}
    (hp : negVar i p = p) {m : σ →₀ ℕ} (hm : Odd (m i)) : p.coeff m = 0 := by
  have h := congrArg (fun q : MvPolynomial σ R => q.coeff m) hp
  simp only [coeff_negVar, hm.neg_one_pow, neg_one_mul] at h
  have h2 : (2 : ℕ) • p.coeff m = 0 := by
    rw [two_nsmul]
    nth_rw 1 [← h]
    exact neg_add_cancel _
  exact (nsmul_eq_zero_iff_right two_ne_zero).mp h2

/-- A polynomial invariant under `X i ↦ -X i` for every `i ∈ s` is a polynomial in the squares
of these variables, if `R` has no `2`-torsion. -/
theorem mem_range_squareVars_of_negVar_eq [IsAddTorsionFree R] (s : Set σ)
    [DecidablePred (· ∈ s)] {p : MvPolynomial σ R} (hp : ∀ i ∈ s, negVar i p = p) :
    p ∈ (squareVars (R := R) s).range := by
  refine mem_range_squareVars_of_even s p fun m hm i hi => ?_
  by_contra h
  exact (mem_support_iff.mp hm) (coeff_eq_zero_of_negVar_eq (hp i hi) (Nat.not_even_iff_odd.mp h))

end negVar

end MvPolynomial
