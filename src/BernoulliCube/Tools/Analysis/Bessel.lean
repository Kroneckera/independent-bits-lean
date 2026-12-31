/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Bessel's inequality for finite sums

Mathlib-only tool. `sum_sq_sum_mul_le_of_orthogonal` is Bessel's inequality for an orthogonal family
of functions on a finite type with equal square sums, written with sums instead of the inner product
of `EuclideanSpace` (Mathlib's `Orthonormal.sum_inner_products_le`).
-/

@[expose] public section

namespace BernoulliCube

open Finset

/-- **Bessel's inequality** for an orthogonal family `u a` (`a ∈ s`) of functions on a finite
type, all of square sum `c > 0`: the squared inner products of `g` with the family add up to at
most `c ∑ g²`. -/
theorem sum_sq_sum_mul_le_of_orthogonal {X ι : Type*} [Fintype X] [DecidableEq ι] (s : Finset ι)
    (u : ι → X → ℝ) {c : ℝ} (hc : 0 < c)
    (horth : ∀ a ∈ s, ∀ b ∈ s, ∑ x, u a x * u b x = if a = b then c else 0) (g : X → ℝ) :
    ∑ a ∈ s, (∑ x, g x * u a x) ^ 2 ≤ c * ∑ x, g x ^ 2 := by
  classical
  let e : s → EuclideanSpace ℝ X := fun a => (√c)⁻¹ • WithLp.toLp 2 (u a)
  have hinner : ∀ (a : s) (y : X → ℝ), inner ℝ (e a) (WithLp.toLp 2 y) =
      (√c)⁻¹ * ∑ x, y x * u a x := fun a y => by
    simp only [e, real_inner_smul_left, EuclideanSpace.inner_toLp_toLp, dotProduct,
      Pi.star_apply, star_trivial]
  have he : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    rw [show e ⟨b, hb⟩ = (√c)⁻¹ • WithLp.toLp 2 (u b) from rfl, real_inner_smul_right, hinner,
      horth b hb a ha]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, ite_eq_left rfl, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hc.le,
        inv_mul_cancel₀ hc.ne']
    · rw [ite_eq_right (Ne.symm hab), ite_eq_right fun h => hab (congrArg Subtype.val h),
        mul_zero, mul_zero]
  have hB := he.sum_inner_products_le (WithLp.toLp 2 g) (s := univ)
  simp only [hinner, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt hc.le, ← mul_sum,
    EuclideanSpace.real_norm_sq_eq] at hB
  rw [← sum_coe_sort s]
  exact (inv_mul_le_iff₀ hc).1 hB

end BernoulliCube
