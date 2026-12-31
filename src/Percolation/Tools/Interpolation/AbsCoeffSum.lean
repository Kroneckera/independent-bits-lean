/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Algebra.ProductEstimates
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The sum of the absolute values of the coefficients of a polynomial

Outline: `GUIDE.md` §1.14.

`MvPolynomial.absCoeffSum p` is the sum `‖p‖₁` of the absolute values of the coefficients of a
polynomial over a linearly ordered commutative ring. It is subadditive and submultiplicative
(`MvPolynomial.absCoeffSum_add_le`, `MvPolynomial.absCoeffSum_mul_le`), and it controls the values:
`|p(x)| ≤ ‖p‖₁ A ^ m` if `|x i| ≤ A` for all `i`, `1 ≤ A` and `deg p ≤ m`
(`MvPolynomial.abs_eval_le_absCoeffSum_mul_pow`).
-/

@[expose] public section

open Finset

namespace MvPolynomial

variable {σ τ R : Type*} [CommRing R] [LinearOrder R]

/-- The sum of the absolute values of the coefficients of a polynomial. -/
def absCoeffSum (p : MvPolynomial σ R) : R := ∑ s ∈ p.support, |p.coeff s|

/-- The definition of `absCoeffSum`. -/
theorem absCoeffSum_def (p : MvPolynomial σ R) : p.absCoeffSum = ∑ s ∈ p.support, |p.coeff s| :=
  rfl

/-- The zero polynomial has no coefficients. -/
@[simp]
theorem absCoeffSum_zero : (0 : MvPolynomial σ R).absCoeffSum = 0 := by
  rw [absCoeffSum, support_zero, sum_empty]

variable [IsStrictOrderedRing R]

/-- The sum may be taken over any finite set of exponents that contains the support. -/
theorem absCoeffSum_eq_sum_of_subset {p : MvPolynomial σ R} {S : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ S) : p.absCoeffSum = ∑ s ∈ S, |p.coeff s| :=
  sum_subset h fun s _ hs => by rw [notMem_support_iff.1 hs, abs_zero]

/-- A monomial has one coefficient. -/
@[simp]
theorem absCoeffSum_monomial (s : σ →₀ ℕ) (a : R) : (monomial s a).absCoeffSum = |a| := by
  classical
  rw [absCoeffSum_eq_sum_of_subset support_monomial_subset, sum_singleton, coeff_monomial,
    ite_eq_left rfl]

/-- A constant polynomial has one coefficient. -/
@[simp]
theorem absCoeffSum_C (a : R) : (C a : MvPolynomial σ R).absCoeffSum = |a| :=
  absCoeffSum_monomial 0 a

/-- The coefficient of a variable is `1`. -/
@[simp]
theorem absCoeffSum_X (i : σ) : (X i : MvPolynomial σ R).absCoeffSum = 1 :=
  (absCoeffSum_monomial _ _).trans abs_one

/-- The coefficient of the constant `1` is `1`. -/
@[simp]
theorem absCoeffSum_one : (1 : MvPolynomial σ R).absCoeffSum = 1 :=
  (absCoeffSum_C 1).trans abs_one

/-- The sum of the absolute values of the coefficients is nonnegative. -/
theorem absCoeffSum_nonneg (p : MvPolynomial σ R) : 0 ≤ p.absCoeffSum :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- A coefficient is at most the sum of all of them, in absolute value. -/
theorem abs_coeff_le_absCoeffSum (p : MvPolynomial σ R) (s : σ →₀ ℕ) :
    |p.coeff s| ≤ p.absCoeffSum := by
  by_cases hs : s ∈ p.support
  · exact single_le_sum (f := fun s => |p.coeff s|) (fun _ _ => abs_nonneg _) hs
  · rw [notMem_support_iff.1 hs, abs_zero]
    exact p.absCoeffSum_nonneg

/-- The sum of the absolute values of the coefficients is subadditive. -/
theorem absCoeffSum_add_le (p q : MvPolynomial σ R) :
    (p + q).absCoeffSum ≤ p.absCoeffSum + q.absCoeffSum := by
  classical
  rw [absCoeffSum_eq_sum_of_subset (support_add (p := p) (q := q)),
    absCoeffSum_eq_sum_of_subset (p := p) subset_union_left,
    absCoeffSum_eq_sum_of_subset (p := q) subset_union_right, ← sum_add_distrib]
  exact sum_le_sum fun s _ => by simpa using abs_add_le (p.coeff s) (q.coeff s)

/-- Subadditivity for finite sums. -/
theorem absCoeffSum_sum_le {α : Type*} (S : Finset α) (f : α → MvPolynomial σ R) :
    (∑ a ∈ S, f a).absCoeffSum ≤ ∑ a ∈ S, (f a).absCoeffSum :=
  le_sum_of_subadditive _ absCoeffSum_zero.le absCoeffSum_add_le S f

/-- The sum of the absolute values of the coefficients is submultiplicative. -/
theorem absCoeffSum_mul_le (p q : MvPolynomial σ R) :
    (p * q).absCoeffSum ≤ p.absCoeffSum * q.absCoeffSum := by
  have h : p * q = ∑ s ∈ p.support, ∑ t ∈ q.support,
      monomial (s + t) (p.coeff s * q.coeff t) := by
    conv_lhs => rw [p.as_sum, q.as_sum, sum_mul_sum]
    simp only [monomial_mul_monomial]
  rw [h, absCoeffSum_def p, absCoeffSum_def q, sum_mul_sum]
  refine (absCoeffSum_sum_le _ _).trans (sum_le_sum fun s _ => (absCoeffSum_sum_le _ _).trans_eq ?_)
  exact sum_congr rfl fun t _ => by rw [absCoeffSum_monomial, abs_mul]

/-- A power product of degree at most `m` of numbers at most `A`, where `1 ≤ A`, is at most
`A ^ m`. -/
private theorem prod_pow_le_pow {s : σ →₀ ℕ} {m : ℕ} (hs : (s.sum fun _ n => n) ≤ m) {x : σ → R}
    {A : R} (hA : 1 ≤ A) (h0 : ∀ i, 0 ≤ x i) (hx : ∀ i, x i ≤ A) :
    ∏ i ∈ s.support, x i ^ s i ≤ A ^ m :=
  calc ∏ i ∈ s.support, x i ^ s i ≤ ∏ i ∈ s.support, A ^ s i := by
        gcongr with i
        · exact fun i _ => pow_nonneg (h0 i) _
        · exact h0 i
        · exact hx i
    _ = A ^ (s.sum fun _ n => n) := prod_pow_eq_pow_sum _ _ _
    _ ≤ A ^ m := pow_le_pow_right₀ hA hs

/-- The value of a polynomial of total degree at most `m` at a point with coordinates at most `A`,
where `1 ≤ A`, is at most `‖p‖₁ A ^ m`. -/
theorem abs_eval_le_absCoeffSum_mul_pow {p : MvPolynomial σ R} {m : ℕ} (hp : p.totalDegree ≤ m)
    {x : σ → R} {A : R} (hA : 1 ≤ A) (hx : ∀ i, |x i| ≤ A) :
    |eval x p| ≤ p.absCoeffSum * A ^ m := by
  rw [eval_eq, absCoeffSum, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
  rw [abs_mul, abs_prod]
  simp only [abs_pow]
  exact mul_le_mul_of_nonneg_left (prod_pow_le_pow ((le_totalDegree hs).trans hp) hA
    (fun i => abs_nonneg (x i)) hx) (abs_nonneg _)

end MvPolynomial
