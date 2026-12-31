/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Homogenization of multivariate polynomials

A polynomial `p` in the variables `σ` of total degree at most `n` becomes a homogeneous polynomial
of degree `n` in the variables `Option σ` when every monomial `c x^m` is multiplied by
`x₀ ^ (n - |m|)`, the new variable `x₀` being `none` (`MvPolynomial.homogenize`). Setting
`x₀ = 1` gives back `p` (`MvPolynomial.eval_homogenize_of_eq_one`). This is the multivariate
analogue of Mathlib's `Polynomial.homogenize`, which homogenizes a univariate polynomial into
`MvPolynomial (Fin 2) R`; the arguments are in the same order.

This is the homogenization of a polynomial system with the digit `n₀ = 1` used for the
representations of the four-port price (GUIDE.md §11.14): a constant `c` becomes `c n₀²`, and a
linear term `λ` becomes `n₀ λ`.

## Main declarations

* `MvPolynomial.homogenizeMonomial m n`: the monomial `x₀ ^ (n - |m|) x^m`
  (`homogenizeMonomial_single`, `homogenizeMonomial_of_degree_eq`);
* `MvPolynomial.homogenize p n`;
* `MvPolynomial.isHomogeneous_homogenize`: it is homogeneous of degree `n` if `p` has total
  degree at most `n`;
* `MvPolynomial.eval_homogenize_of_eq_one`: its value at `x₀ = 1`;
* `MvPolynomial.support_homogenize_subset`: its monomials are the homogenized monomials of `p`.
-/

@[expose] public section

open Finset

namespace MvPolynomial

variable {σ R : Type*}

/-- The monomial `m` homogenized to degree `n`: `x₀ ^ (n - |m|) x^m`, with `x₀ = none`. -/
noncomputable def homogenizeMonomial (m : σ →₀ ℕ) (n : ℕ) : Option σ →₀ ℕ :=
  Finsupp.single none (n - m.degree) + m.mapDomain some

/-- The exponent of the new variable in a homogenized monomial. -/
@[simp]
theorem homogenizeMonomial_none (m : σ →₀ ℕ) (n : ℕ) :
    homogenizeMonomial m n none = n - m.degree := by
  unfold homogenizeMonomial
  rw [add_apply, Finsupp.single_eq_same, Finsupp.mapDomain_of_notMem_range] <;> simp

/-- The exponent of an old variable in a homogenized monomial. -/
@[simp]
theorem homogenizeMonomial_some (m : σ →₀ ℕ) (n : ℕ) (i : σ) :
    homogenizeMonomial m n (some i) = m i := by
  unfold homogenizeMonomial
  rw [add_apply, Finsupp.single_apply]
  simp [Finsupp.mapDomain_apply_of_injective (Option.some_injective σ)]

/-- A monomial of degree at most `n` homogenizes to a monomial of degree `n`. -/
theorem degree_homogenizeMonomial {m : σ →₀ ℕ} {n : ℕ} (h : m.degree ≤ n) :
    (homogenizeMonomial m n).degree = n := by
  unfold homogenizeMonomial
  rw [map_add, Finsupp.degree_single, Finsupp.degree_mapDomain]
  omega

/-- A monomial of degree `n` homogenizes to itself, in the old variables. -/
theorem homogenizeMonomial_of_degree_eq {m : σ →₀ ℕ} {n : ℕ} (h : m.degree = n) :
    homogenizeMonomial m n = m.mapDomain some := by
  simp [homogenizeMonomial, h]

/-- The power `x_i ^ k` homogenized to degree `n`: `x₀ ^ (n - k) x_i ^ k`. -/
theorem homogenizeMonomial_single (i : σ) (k n : ℕ) :
    homogenizeMonomial (Finsupp.single i k) n =
      Finsupp.single none (n - k) + Finsupp.single (some i) k := by
  simp [homogenizeMonomial, Finsupp.mapDomain_single]

variable [CommSemiring R]

/-- The **homogenization** of `p` to degree `n`: every monomial `c x^m` of `p` multiplied by
`x₀ ^ (n - |m|)`, the new variable `x₀` being `none`. -/
noncomputable def homogenize (p : MvPolynomial σ R) (n : ℕ) : MvPolynomial (Option σ) R :=
  ∑ m ∈ p.support, monomial (homogenizeMonomial m n) (p.coeff m)

/-- The monomials of the homogenization are the homogenized monomials of `p`. -/
theorem support_homogenize_subset [DecidableEq σ] (p : MvPolynomial σ R) (n : ℕ) :
    (p.homogenize n).support ⊆ p.support.image (homogenizeMonomial · n) := by
  refine support_sum.trans fun d hd => ?_
  obtain ⟨m, hm, hd⟩ := Finset.mem_biUnion.1 hd
  exact Finset.mem_image.2 ⟨m, hm, (Finset.mem_singleton.1 (support_monomial_subset hd)).symm⟩

/-- The homogenization of a polynomial of total degree at most `n` is homogeneous of degree `n`. -/
theorem isHomogeneous_homogenize {p : MvPolynomial σ R} {n : ℕ} (h : p.totalDegree ≤ n) :
    (p.homogenize n).IsHomogeneous n :=
  IsHomogeneous.sum _ _ _ fun _ hm =>
    isHomogeneous_monomial _ (degree_homogenizeMonomial ((le_totalDegree hm).trans h))

/-- At a point with `x₀ = 1`, the homogenization of `p` takes the value of `p` at the old
variables. -/
theorem eval_homogenize_of_eq_one (p : MvPolynomial σ R) (n : ℕ) {x : Option σ → R}
    (hx : x none = 1) : eval x (p.homogenize n) = eval (x ∘ some) p := by
  conv_rhs => rw [p.as_sum]
  rw [homogenize, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial, eval_monomial, homogenizeMonomial,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _)]
  simp [hx]

end MvPolynomial
