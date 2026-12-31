/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Percolation.Lattice.SignedPermReal
public import Percolation.Lattice.Subcritical.Expansion.Interface
public import Percolation.Tools.Analysis.Calculus.Segment

/-!
# Homogeneity and derivative bounds of the norm of a lattice kernel

Outline: `GUIDE.md` §12.14a.

The first section holds for every seminorm `p` on a real normed space: `D^k p` is homogeneous of
degree `1 - k` (`Seminorm.iteratedFDeriv_smul`), `Dp(v) v = p v` (`Seminorm.fderiv_self`), the
Hessian vanishes in the radial direction (`Seminorm.hessian_self_left`), and `Dp(v) h ≤ p h`
(`Seminorm.fderiv_le_apply`).

For the norm `ξ` of a `KernelExpansion` with scale `E` these give bounds at every `v ≠ 0`, not only
on a shell:

* `KernelExpansion.mul_norm_le_norm`, `KernelExpansion.norm_le_mul_norm`: comparison with the sup
  norm;
* `KernelExpansion.norm_iteratedFDeriv_norm_le`: `‖D^k ξ(v)‖ ≤ E / ‖v‖ ^ (k - 1)` for `1 ≤ k ≤ 3`;
* `KernelExpansion.norm_hessian_ge`: the lower bound for `D²ξ(v)[h, h]` by the part of `h` that is
  orthogonal to `v`.
-/

@[expose] public section

open Filter Finset
open scoped Topology

/-! ### Derivatives of seminorms -/

namespace Seminorm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (p : Seminorm ℝ V) {v h : V}

/-- The `k`-th derivative of a seminorm is homogeneous of degree `1 - k`. -/
theorem iteratedFDeriv_smul {t : ℝ} (ht : 0 < t) (k : ℕ) (v : V) :
    iteratedFDeriv ℝ k p (t • v) = (t ^ k)⁻¹ • t • iteratedFDeriv ℝ k p v := by
  let u : ℝˣ := Units.mk0 t ht.ne'
  have hcomp : (p : V → ℝ) ∘ (ContinuousLinearEquiv.smulLeft u : V ≃L[ℝ] V) =
      (ContinuousLinearEquiv.smulLeft u : ℝ ≃L[ℝ] ℝ) ∘ p := by
    ext w
    change p (t • w) = t * p w
    rw [map_smul_eq_mul, Real.norm_of_nonneg ht.le]
  have h1 := (ContinuousLinearEquiv.smulLeft u : V ≃L[ℝ] V).iteratedFDerivWithin_comp_right p
    uniqueDiffOn_univ (Set.mem_univ (u • v)) k
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, hcomp,
    ContinuousLinearEquiv.iteratedFDeriv_comp_left] at h1
  rw [eq_inv_smul_iff₀ (pow_ne_zero k ht.ne')]
  ext m
  have h2 := congrArg (fun F => F m) h1
  change t * iteratedFDeriv ℝ k p v m = iteratedFDeriv ℝ k p (t • v) (fun i => t • m i) at h2
  rw [ContinuousMultilinearMap.map_smul_univ, prod_const, card_univ, Fintype.card_fin] at h2
  exact h2.symm

/-- The derivative of a seminorm is constant on rays. -/
theorem fderiv_smul {t : ℝ} (ht : 0 < t) (v : V) : fderiv ℝ p (t • v) = fderiv ℝ p v := by
  ext h
  have h1 := congrArg (fun F => F ![h]) (p.iteratedFDeriv_smul ht 1 v)
  simpa [iteratedFDeriv_one_apply, ht.ne'] using h1

/-- **Euler's identity** for a seminorm. -/
theorem fderiv_self (hd : DifferentiableAt ℝ p v) : fderiv ℝ p v v = p v := by
  have h1 : HasDerivAt (fun r : ℝ => p (v + r • v)) (fderiv ℝ p v v) 0 := by
    simpa using DifferentiableAt.hasDerivAt_add_smul (f := p) (x := v) (h := v) (t := 0) (by simpa)
  have h2 : HasDerivAt (fun r : ℝ => (1 + r) * p v) (p v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const (p v)
  refine (h1.congr_of_eventuallyEq ?_).unique h2
  filter_upwards [Ioi_mem_nhds (neg_one_lt_zero : (-1 : ℝ) < 0)] with r hr
  have hr0 : 0 ≤ 1 + r := by linarith [Set.mem_Ioi.1 hr]
  rw [show v + r • v = (1 + r) • v by rw [add_smul, one_smul], map_smul_eq_mul,
    Real.norm_of_nonneg hr0]

/-- The Hessian of a seminorm vanishes in the radial direction. -/
theorem hessian_self_left (hd : ContDiffAt ℝ 2 p v) (h : V) :
    iteratedFDeriv ℝ 2 p v ![v, h] = 0 := by
  have h1 : HasDerivAt (fun r : ℝ => fderiv ℝ p (v + r • v) h)
      (iteratedFDeriv ℝ 2 p v ![v, h]) 0 := by
    simpa using ContDiffAt.hasDerivAt_fderiv_add_smul (f := p) (x := v) (h := v) (t := 0)
      (by simpa) h
  refine (h1.congr_of_eventuallyEq ?_).unique (hasDerivAt_const (0 : ℝ) (fderiv ℝ p v h))
  filter_upwards [Ioi_mem_nhds (neg_one_lt_zero : (-1 : ℝ) < 0)] with r hr
  rw [show v + r • v = (1 + r) • v by rw [add_smul, one_smul],
    p.fderiv_smul (by linarith [Set.mem_Ioi.1 hr])]

/-- The derivative of a seminorm is at most the seminorm. -/
theorem fderiv_le_apply (hd : DifferentiableAt ℝ p v) (h : V) : fderiv ℝ p v h ≤ p h := by
  have h1 : HasDerivAt (fun r : ℝ => p (v + r • h)) (fderiv ℝ p v h) 0 := by
    simpa using DifferentiableAt.hasDerivAt_add_smul (f := p) (x := v) (h := h) (t := 0) (by simpa)
  refine le_of_tendsto h1.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 < r := hr
  rw [smul_eq_mul, inv_mul_le_iff₀ hr0, zero_add, zero_smul, add_zero, sub_le_iff_le_add']
  exact (map_add_le_add p v (r • h)).trans_eq (by rw [map_smul_eq_mul, Real.norm_of_nonneg hr0.le])

/-- The absolute value of the derivative of a seminorm is at most the seminorm. -/
theorem abs_fderiv_le_apply (hd : DifferentiableAt ℝ p v) (h : V) : |fderiv ℝ p v h| ≤ p h := by
  refine abs_le'.2 ⟨p.fderiv_le_apply hd h, ?_⟩
  simpa using p.fderiv_le_apply hd (-h)

/-- A seminorm lies above its tangents. -/
theorem fderiv_le_sub (hd : DifferentiableAt ℝ p v) (h : V) :
    fderiv ℝ p v h ≤ p (v + h) - p v := by
  have h1 := p.fderiv_le_apply hd (v + h)
  rw [map_add, p.fderiv_self hd] at h1
  linarith

end Seminorm

namespace Percolation.Lattice

/-! ### The orthogonal part of a vector -/

/-- The sum of the squares of the coordinates of a nonzero vector is positive. -/
theorem sum_sq_pos_of_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) :
    0 < ∑ j, v j ^ 2 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  exact sum_pos' (fun j _ => sq_nonneg _) ⟨j, mem_univ _, sq_pos_of_ne_zero hj⟩

/-- The part of `h` that is orthogonal to `v`: for `c * ∑ vⱼ² = ∑ vⱼ hⱼ` the vector `h - c • v` is
orthogonal to `v`. -/
theorem sum_mul_sub_smul_eq_zero {ι : Type*} [Fintype ι] {v h : ι → ℝ} {c : ℝ}
    (hc : c * ∑ j, v j ^ 2 = ∑ j, v j * h j) : ∑ j, v j * (h - c • v) j = 0 := by
  have h1 : ∑ j, v j * (h - c • v) j = ∑ j, v j * h j - c * ∑ j, v j ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  rw [h1, hc, sub_self]

/-- The squared length of the part of `h` that is orthogonal to `v ≠ 0`. -/
theorem sum_sq_sub_smul_eq {ι : Type*} [Fintype ι] {v h : ι → ℝ} (hv : v ≠ 0) {c : ℝ}
    (hc : c * ∑ j, v j ^ 2 = ∑ j, v j * h j) :
    ∑ j, (h - c • v) j ^ 2 = ∑ j, h j ^ 2 - (∑ j, v j * h j) ^ 2 / ∑ j, v j ^ 2 := by
  have hS : ∑ j, v j ^ 2 ≠ 0 := (sum_sq_pos_of_ne_zero hv).ne'
  have h1 : ∑ j, (h - c • v) j ^ 2 =
      ∑ j, h j ^ 2 - c * ∑ j, v j * h j - c * ∑ j, v j * (h - c • v) j := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  rw [h1, sum_mul_sub_smul_eq_zero hc, mul_zero, sub_zero, ← hc]
  field_simp

namespace KernelExpansion


variable {d : ℕ} {K : Site d → ℝ} (E : KernelExpansion d K) {v : Fin d → ℝ}

/-! ### Comparison with the sup norm -/

/-- The norm is invariant under the signed coordinate permutations of `ℝ^d`. -/
@[simp] theorem norm_signedPermLIE (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (v : Fin d → ℝ) :
    E.norm (signedPermLIE σ ε v) = E.norm v :=
  E.norm_signedPerm σ ε v

/-- The norm takes the same value at all coordinate unit vectors. -/
theorem norm_single_eq (i j : Fin d) : E.norm (Pi.single i 1) = E.norm (Pi.single j 1) := by
  rw [← E.norm_signedPermLIE (Equiv.swap i j) 1 (Pi.single i 1)]
  congr 1
  ext k
  simp [signedPermLIE_apply, Pi.single_apply, Equiv.swap_apply_eq_iff]

/-- The norm is at most `d * ξ(eᵢ) * ‖v‖`. -/
theorem norm_le_mul_norm (i : Fin d) (v : Fin d → ℝ) :
    E.norm v ≤ d * E.norm (Pi.single i 1) * ‖v‖ := by
  calc E.norm v ≤ ∑ j, |v j| * E.norm (Pi.single j 1) := E.norm.le_sum_abs_mul v
    _ ≤ ∑ _j : Fin d, ‖v‖ * E.norm (Pi.single i 1) := sum_le_sum fun j _ => by
        rw [E.norm_single_eq j i]
        exact mul_le_mul_of_nonneg_right (norm_le_pi_norm v j) (E.norm_single_pos i).le
    _ = d * E.norm (Pi.single i 1) * ‖v‖ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- The norm is at least `ξ(eᵢ) * ‖v‖`. -/
theorem mul_norm_le_norm (i : Fin d) (v : Fin d → ℝ) :
    E.norm (Pi.single i 1) * ‖v‖ ≤ E.norm v := by
  have hcoord : ∀ j : Fin d, E.norm (Pi.single i 1) * |v j| ≤ E.norm v := fun j => by
    have hsum : (2 * v j) • Pi.single j (1 : ℝ) =
        v + signedPermLIE (Equiv.refl _) (fun k => if k = j then 1 else -1) v := by
      ext k
      by_cases hk : k = j
      · subst hk
        simp [signedPermLIE_apply, two_mul]
      · simp [signedPermLIE_apply, hk]
    have h1 := map_add_le_add E.norm v
      (signedPermLIE (Equiv.refl _) (fun k => if k = j then 1 else -1) v)
    rw [← hsum, map_smul_eq_mul, E.norm_signedPermLIE, E.norm_single_eq j i, Real.norm_eq_abs,
      abs_mul, abs_two] at h1
    linarith
  rw [← le_div_iff₀' (E.norm_single_pos i)]
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (apply_nonneg E.norm v)
    (E.norm_single_pos i).le)).2 fun j => ?_
  rw [le_div_iff₀' (E.norm_single_pos i)]
  exact hcoord j

/-- The norm is positive away from the origin. -/
theorem norm_pos_of_ne_zero (hv : v ≠ 0) : 0 < E.norm v := by
  obtain ⟨i, -⟩ := Function.ne_iff.1 hv
  exact (mul_pos (E.norm_single_pos i) (norm_pos_iff.2 hv)).trans_le (E.mul_norm_le_norm i v)

/-! ### Smoothness and upper bounds for the derivatives -/

/-- The norm is three times continuously differentiable away from the origin. -/
theorem norm_contDiffAt (hv : v ≠ 0) : ContDiffAt ℝ 3 E.norm v :=
  E.norm_contDiffOn.contDiffAt (isOpen_ne.mem_nhds hv)

/-- The norm is differentiable away from the origin. -/
theorem norm_differentiableAt (hv : v ≠ 0) : DifferentiableAt ℝ E.norm v :=
  (E.norm_contDiffAt hv).differentiableAt three_ne_zero

/-- The derivatives of the norm are homogeneous: `D^k ξ` has degree `1 - k`. -/
theorem iteratedFDeriv_norm_smul {t : ℝ} (ht : 0 < t) (k : ℕ) (v : Fin d → ℝ) :
    iteratedFDeriv ℝ k E.norm (t • v) = (t ^ k)⁻¹ • t • iteratedFDeriv ℝ k E.norm v :=
  E.norm.iteratedFDeriv_smul ht k v

/-- The gradient of the norm is constant on rays. -/
theorem fderiv_norm_smul {t : ℝ} (ht : 0 < t) (v : Fin d → ℝ) :
    fderiv ℝ E.norm (t • v) = fderiv ℝ E.norm v :=
  E.norm.fderiv_smul ht v

/-- The Hessian of the norm is homogeneous of degree `-1`. -/
theorem norm_hessian_smul {t : ℝ} (ht : 0 < t) (v : Fin d → ℝ) :
    iteratedFDeriv ℝ 2 E.norm (t • v) = t⁻¹ • iteratedFDeriv ℝ 2 E.norm v := by
  rw [E.iteratedFDeriv_norm_smul ht, smul_smul, sq, mul_inv, inv_mul_cancel_right₀ ht.ne']

/-- The bounds for the derivatives at every nonzero vector:
`‖D^k ξ(v)‖ ≤ E / ‖v‖ ^ (k - 1)` for `1 ≤ k ≤ 3`. -/
theorem norm_iteratedFDeriv_norm_le (hv : v ≠ 0) {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    ‖iteratedFDeriv ℝ k E.norm v‖ ≤ E.scale / ‖v‖ ^ (k - 1) := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hw : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
  have h1 := E.iteratedFDeriv_norm_smul hvn k (‖v‖⁻¹ • v)
  rw [smul_inv_smul₀ hvn.ne'] at h1
  have h2 := E.norm_iteratedFDeriv_le (‖v‖⁻¹ • v) (by rw [hw]; norm_num) (by rw [hw]; norm_num) k
    hk3
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  rw [h1, norm_smul, norm_smul, norm_inv, norm_pow, norm_norm, Nat.add_sub_cancel, pow_succ,
    mul_inv, mul_assoc, inv_mul_cancel_left₀ hvn.ne', div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The gradient of the norm is bounded by the scale. -/
theorem norm_fderiv_norm_le (hv : v ≠ 0) : ‖fderiv ℝ E.norm v‖ ≤ E.scale := by
  simpa [norm_iteratedFDeriv_one] using
    E.norm_iteratedFDeriv_norm_le hv le_rfl (by norm_num : 1 ≤ 3)

/-- The Hessian of the norm at `v` is at most `E / ‖v‖`. -/
theorem norm_hessian_le (hv : v ≠ 0) : ‖iteratedFDeriv ℝ 2 E.norm v‖ ≤ E.scale / ‖v‖ := by
  simpa using E.norm_iteratedFDeriv_norm_le hv one_le_two (by norm_num : 2 ≤ 3)

/-- The third derivative of the norm at `v` is at most `E / ‖v‖ ^ 2`. -/
theorem norm_thirdDeriv_le (hv : v ≠ 0) :
    ‖iteratedFDeriv ℝ 3 E.norm v‖ ≤ E.scale / ‖v‖ ^ 2 := by
  simpa using E.norm_iteratedFDeriv_norm_le hv (by norm_num : 1 ≤ 3) le_rfl

/-! ### The Hessian as a quadratic form -/

/-- The Hessian of the norm is symmetric. -/
theorem norm_hessian_symm (hv : v ≠ 0) (a b : Fin d → ℝ) :
    iteratedFDeriv ℝ 2 E.norm v ![a, b] = iteratedFDeriv ℝ 2 E.norm v ![b, a] := by
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  exact ((E.norm_contDiffAt hv).of_le (by norm_num)).isSymmSndFDerivAt (n := 2) (by simp) a b

/-- The Hessian of the norm on multiples of two vectors. -/
theorem norm_hessian_smul_smul (v a b : Fin d → ℝ) (r s : ℝ) :
    iteratedFDeriv ℝ 2 E.norm v ![r • a, s • b] =
      r * s * iteratedFDeriv ℝ 2 E.norm v ![a, b] := by
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_smul, smul_apply, smul_eq_mul]
  ring

/-- The Hessian of the norm vanishes in the radial direction. -/
theorem norm_hessian_self_left (hv : v ≠ 0) (h : Fin d → ℝ) :
    iteratedFDeriv ℝ 2 E.norm v ![v, h] = 0 :=
  E.norm.hessian_self_left ((E.norm_contDiffAt hv).of_le (by norm_num)) h

/-- The Hessian of the norm vanishes in the radial direction, second argument. -/
theorem norm_hessian_self_right (hv : v ≠ 0) (h : Fin d → ℝ) :
    iteratedFDeriv ℝ 2 E.norm v ![h, v] = 0 :=
  (E.norm_hessian_symm hv h v).trans (E.norm_hessian_self_left hv h)

/-- The Hessian does not change when a radial vector is subtracted from both arguments. -/
theorem norm_hessian_sub_smul_self (hv : v ≠ 0) (h : Fin d → ℝ) (c : ℝ) :
    iteratedFDeriv ℝ 2 E.norm v ![h - c • v, h - c • v] =
      iteratedFDeriv ℝ 2 E.norm v ![h, h] := by
  have h1 := E.norm_hessian_self_left hv
  have h2 := E.norm_hessian_self_right hv
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h1 h2 ⊢
  simp only [map_sub, map_smul, sub_apply, smul_apply, h1, h2, smul_zero, sub_zero]

/-- **Curvature of the norm** at every nonzero vector: `D²ξ(v)[h, h]` is at least `(E * ‖v‖)⁻¹`
times the squared Euclidean length of the part of `h` that is orthogonal to `v`. -/
theorem norm_hessian_ge (hv : v ≠ 0) (h : Fin d → ℝ) :
    (E.scale * ‖v‖)⁻¹ * (∑ j, h j ^ 2 - (∑ j, v j * h j) ^ 2 / ∑ j, v j ^ 2) ≤
      iteratedFDeriv ℝ 2 E.norm v ![h, h] := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c * ∑ j, v j ^ 2 = ∑ j, v j * h j :=
    ⟨_, div_mul_cancel₀ _ (sum_sq_pos_of_ne_zero hv).ne'⟩
  have hw : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
  have h2 := E.norm_hessian_transverse (‖v‖⁻¹ • v) (by rw [hw]; norm_num) (by rw [hw]; norm_num)
    (h - c • v) (by
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [← mul_sum, sum_mul_sub_smul_eq_zero hc, mul_zero])
  have h3 : iteratedFDeriv ℝ 2 E.norm v = ‖v‖⁻¹ • iteratedFDeriv ℝ 2 E.norm (‖v‖⁻¹ • v) := by
    rw [← E.norm_hessian_smul hvn, smul_inv_smul₀ hvn.ne']
  rw [← sum_sq_sub_smul_eq hv hc, ← E.norm_hessian_sub_smul_self hv h c, h3, mul_inv,
    mul_comm E.scale⁻¹, mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hvn.le)

/-- The Hessian of the norm is positive semidefinite. -/
theorem norm_hessian_nonneg (hv : v ≠ 0) (h : Fin d → ℝ) :
    0 ≤ iteratedFDeriv ℝ 2 E.norm v ![h, h] := by
  refine le_trans (mul_nonneg (inv_nonneg.2 (mul_nonneg E.scale_pos.le (norm_nonneg v)))
    (sub_nonneg.2 (div_le_of_le_mul₀ (sum_nonneg fun j _ => sq_nonneg (v j))
      (sum_nonneg fun j _ => sq_nonneg (h j)) ?_))) (E.norm_hessian_ge hv h)
  rw [mul_comm]
  exact sum_mul_sq_le_sq_mul_sq univ v h

/-- The curvature in a coordinate direction `eₖ` is at least `1 / (2 * E * ‖v‖)`, if another
coordinate of `v` is at least as large as the `k`-th one. -/
theorem norm_hessian_single_ge (hv : v ≠ 0) {i k : Fin d} (hik : i ≠ k) (h : |v k| ≤ |v i|) :
    (2 * E.scale * ‖v‖)⁻¹ ≤ iteratedFDeriv ℝ 2 E.norm v ![Pi.single k 1, Pi.single k 1] := by
  have h1 := E.norm_hessian_ge hv (Pi.single k 1)
  have h2 : ∑ j, (Pi.single k (1 : ℝ) : Fin d → ℝ) j ^ 2 = 1 := by simp [Pi.single_apply]
  have h3 : ∑ j, v j * (Pi.single k (1 : ℝ) : Fin d → ℝ) j = v k := by simp [Pi.single_apply]
  have hsum : v k ^ 2 + v i ^ 2 ≤ ∑ j, v j ^ 2 := by
    rw [← sum_pair hik.symm (f := fun j => v j ^ 2)]
    exact sum_le_univ_sum_of_nonneg fun j => sq_nonneg (v j)
  have hsq : v k ^ 2 ≤ v i ^ 2 := sq_le_sq.2 h
  have hratio : v k ^ 2 / ∑ j, v j ^ 2 ≤ 1 / 2 :=
    div_le_of_le_mul₀ (sum_nonneg fun j _ => sq_nonneg (v j)) (by norm_num) (by linarith)
  rw [h2, h3] at h1
  refine le_trans ?_ h1
  rw [mul_assoc, mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith)
    (inv_nonneg.2 (mul_nonneg E.scale_pos.le (norm_nonneg v)))

end KernelExpansion

end Percolation.Lattice
