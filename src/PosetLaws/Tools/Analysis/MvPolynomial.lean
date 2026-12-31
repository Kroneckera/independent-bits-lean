/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Algebra.ProductEstimates
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Evaluation of multivariate polynomials: continuity and a Lipschitz bound

* `MvPolynomial.continuous_aeval`: `x ↦ aeval x p` is continuous for a polynomial `p` over `R` and a
  topological `R`-algebra.
* `MvPolynomial.abs_eval_sub_eval_le`: a real polynomial `p` is Lipschitz on the unit cube `[0,1]^σ`
  in the `ℓ¹` distance, with the explicit constant `∑ₛ |cₛ| deg(s)` over its monomials `cₛ xˢ`. The
  constant is a finite expression in the coefficients, so it is rational, and computable from a term
  list, when the coefficients are rational. A monomial has the constant `deg(s)`
  (`MvPolynomial.abs_eval_monomial_sub_le`), by telescoping.
-/

@[expose] public section

open Finset

namespace MvPolynomial

/-- The evaluation `x ↦ aeval x p` of a polynomial over `R` in a topological `R`-algebra is
continuous. -/
theorem continuous_aeval {σ R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [TopologicalSpace A] [IsTopologicalSemiring A] (p : MvPolynomial σ R) :
    Continuous fun x : σ → A => aeval x p := by
  simpa only [aeval_def, eval₂_eq_eval_map] using continuous_eval (p.map (algebraMap R A))

variable {σ : Type*} [Fintype σ]

/-- A monomial is Lipschitz on the unit cube: for `x, y ∈ [0,1]^σ`,
`|∏ xᵢ^sᵢ - ∏ yᵢ^sᵢ| ≤ deg(s) ∑ᵢ |xᵢ - yᵢ|`. -/
theorem abs_eval_monomial_sub_le (s : σ →₀ ℕ) {x y : σ → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    |eval x (monomial s 1) - eval y (monomial s 1)| ≤ s.degree * ∑ i, |x i - y i| := by
  have hpow : ∀ i, |x i ^ s i - y i ^ s i| ≤ (s i : ℝ) * |x i - y i| := fun i => by
    have hmax : max |x i| |y i| ≤ 1 := max_le (by rw [abs_of_nonneg (hx i).1]; exact (hx i).2)
      (by rw [abs_of_nonneg (hy i).1]; exact (hy i).2)
    calc |x i ^ s i - y i ^ s i| ≤ |x i - y i| * s i * max |x i| |y i| ^ (s i - 1) :=
          abs_pow_sub_pow_le ..
      _ ≤ |x i - y i| * s i * 1 := mul_le_mul_of_nonneg_left
          (pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) hmax)
          (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
      _ = s i * |x i - y i| := by ring
  have hxp : ∀ i ∈ s.support, x i ^ s i ∈ Set.Icc (0 : ℝ) 1 := fun i _ =>
    ⟨pow_nonneg (hx i).1 _, pow_le_one₀ (hx i).1 (hx i).2⟩
  have hyp : ∀ i ∈ s.support, y i ^ s i ∈ Set.Icc (0 : ℝ) 1 := fun i _ =>
    ⟨pow_nonneg (hy i).1 _, pow_le_one₀ (hy i).1 (hy i).2⟩
  simp only [eval_monomial, one_mul, Finsupp.prod]
  calc _ ≤ ∑ i ∈ s.support, |x i ^ s i - y i ^ s i| :=
        Finset.abs_prod_sub_prod_le_of_mem_Icc s.support hxp hyp
    _ ≤ ∑ i ∈ s.support, (s i : ℝ) * |x i - y i| := sum_le_sum fun i _ => hpow i
    _ ≤ ∑ i ∈ s.support, (s.degree : ℝ) * |x i - y i| := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finsupp.le_degree i s) (abs_nonneg _)
    _ = (s.degree : ℝ) * ∑ i ∈ s.support, |x i - y i| := by rw [mul_sum]
    _ ≤ (s.degree : ℝ) * ∑ i, |x i - y i| :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun i _ _ => abs_nonneg _) (Nat.cast_nonneg _)

/-- **A real polynomial is Lipschitz on the unit cube in the `ℓ¹` distance**, with the constant
`∑ₛ |cₛ| deg(s)` over its monomials. -/
theorem abs_eval_sub_eval_le (p : MvPolynomial σ ℝ) {x y : σ → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    |eval x p - eval y p| ≤
      (∑ s ∈ p.support, |p.coeff s| * s.degree) * ∑ i, |x i - y i| := by
  have hp : ∀ x : σ → ℝ, eval x p = ∑ s ∈ p.support, p.coeff s * eval x (monomial s 1) := by
    intro x
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [eval_monomial, eval_monomial, one_mul]
  rw [hp x, hp y, ← sum_sub_distrib]
  calc _ ≤ ∑ s ∈ p.support,
        |p.coeff s * eval x (monomial s 1) - p.coeff s * eval y (monomial s 1)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ p.support, |p.coeff s| * (s.degree * ∑ i, |x i - y i|) := by
        refine sum_le_sum fun s _ => ?_
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_eval_monomial_sub_le s hx hy) (abs_nonneg _)
    _ = (∑ s ∈ p.support, |p.coeff s| * s.degree) * ∑ i, |x i - y i| := by
        rw [sum_mul]
        refine sum_congr rfl fun s _ => ?_
        ring

end MvPolynomial
