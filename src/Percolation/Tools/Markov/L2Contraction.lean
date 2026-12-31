/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Markov.Oscillation

/-!
# Quadratic contraction of a Markov kernel under a regeneration bound

Mathlib-only tool. Outline: `GUIDE.md` §1.5.

Let `T : Matrix X X ℝ` be a kernel on a finite type `X` whose rows have sum one (`T *ᵥ 1 = 1`), let
`π : X → ℝ` be nonnegative invariant weights (`π ᵥ* T = π`) of total mass one, and suppose that
every row of `T` dominates `q * π` (`∀ x y, q * π y ≤ T x y`, a Doeblin regeneration bound toward
the stationary law itself).
The kernel need not be reversible, and nothing is assumed about the signs of its entries beyond
this bound.

* `sum_mul_mul_mulVec_le`: for every `π`-centred function `f` (`π ⬝ᵥ f = 0`), the Dirichlet-form
  identity on `T - q • π` yields
  `∑ x, π x * (f x * (T *ᵥ f) x) ≤ (1 - q) * ∑ x, π x * f x ^ 2`.
-/

@[expose] public section

open Finset Matrix

namespace Percolation.Markov

variable {X : Type*} [Fintype X] {T : Matrix X X ℝ}

/-- **Regeneration quadratic contraction.** If `π` is a probability distribution invariant under a
matrix `T` with row sums one and every row of `T` dominates `q * π`, then
`⟨f, T f⟩_π ≤ (1 - q) ⟨f, f⟩_π` for every `π`-centred function `f`. Reversibility of `T` is not
assumed. -/
theorem sum_mul_mul_mulVec_le {π : X → ℝ} {q : ℝ} (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1)
    (h1 : T *ᵥ 1 = 1) (hπ : π ᵥ* T = π) (hm : ∀ x y, q * π y ≤ T x y) {f : X → ℝ}
    (hf : π ⬝ᵥ f = 0) :
    ∑ x, π x * (f x * (T *ᵥ f) x) ≤ (1 - q) * ∑ x, π x * f x ^ 2 := by
  have hT : ∀ x, ∑ y, T x y = 1 := fun x => by simpa [mulVec, dotProduct] using congrFun h1 x
  have hf0 : ∑ x, π x * f x = 0 := hf
  have hdir : 0 ≤ ∑ x, π x * ∑ y, (T x y - q * π y) * (f x - f y) ^ 2 :=
    sum_nonneg fun x _ => mul_nonneg (hπ0 x) <|
      sum_nonneg fun y _ => mul_nonneg (sub_nonneg.2 (hm x y)) (sq_nonneg _)
  have hrow : ∀ x, ∑ y, (T x y - q * π y) * (f x - f y) ^ 2 =
      (1 - q) * f x ^ 2 - 2 * (f x * (T *ᵥ f) x) + (T *ᵥ (f ^ 2)) x -
        q * ∑ y, π y * f y ^ 2 := fun x => by
    have hexp : ∀ y, (T x y - q * π y) * (f x - f y) ^ 2 =
        f x ^ 2 * T x y - q * f x ^ 2 * π y - 2 * f x * (T x y * f y) +
          2 * q * f x * (π y * f y) + T x y * f y ^ 2 - q * (π y * f y ^ 2) :=
      fun _ => by ring
    simp only [hexp, sum_sub_distrib, sum_add_distrib, ← mul_sum, hT, hπ1, hf0, mulVec,
      dotProduct, Pi.pow_apply]
    ring
  have hTsq : ∑ x, π x * (T *ᵥ (f ^ 2)) x = ∑ x, π x * f x ^ 2 :=
    (dotProduct_mulVec π T (f ^ 2)).trans (congrArg (· ⬝ᵥ f ^ 2) hπ)
  have hsum : ∑ x, π x * ∑ y, (T x y - q * π y) * (f x - f y) ^ 2 =
      2 * ((1 - q) * (∑ x, π x * f x ^ 2) - ∑ x, π x * (f x * (T *ᵥ f) x)) := by
    simp only [hrow, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul, hπ1, hTsq]
    have e1 : ∑ x, π x * ((1 - q) * f x ^ 2) = (1 - q) * ∑ x, π x * f x ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    have e2 : ∑ x, π x * (2 * (f x * (T *ᵥ f) x)) = 2 * ∑ x, π x * (f x * (T *ᵥ f) x) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [e1, e2]
    ring
  rw [hsum] at hdir
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right hdir zero_lt_two)

end Percolation.Markov
