/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Percolation.Tools.Renewal.Transform

/-!
# Fourier inversion on `ℤ ^ ι` and Gaussian integrals

Outline: `GUIDE.md` §1.15.

* `Percolation.Renewal.setIntegral_cube_exp_phase`: orthogonality of the characters on the cube
  `[-π, π] ^ ι`.
* `Percolation.Renewal.setIntegral_cube_tsum_mul_exp`: Fourier inversion for an absolutely
  summable function on `ι → ℤ`.
* `Percolation.Renewal.integral_exp_neg_mul_sum_sq` and
  `Percolation.Renewal.integral_exp_neg_mul_sum_sq_mul_exp_phase`: the Gaussian integral over
  `ι → ℝ` and its Fourier transform at lattice vectors.
-/

@[expose] public section

open Finset MeasureTheory

namespace Percolation.Renewal

variable {ι : Type*} [Fintype ι]

/-- Orthogonality of the characters `e ^ (i k x)` on `[-π, π]`. -/
theorem setIntegral_Icc_exp_int_mul (k : ℤ) :
    ∫ x in Set.Icc (-Real.pi) Real.pi, Complex.exp (x * k * Complex.I) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, ← two_mul, Complex.real_smul, mul_one]
  · have hc : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
    have h := integral_exp_mul_complex (a := -Real.pi) (b := Real.pi) hc
    rw [show (fun x : ℝ => Complex.exp (x * k * Complex.I)) =
      fun x : ℝ => Complex.exp (k * Complex.I * x) by ext x; ring_nf, h, div_eq_zero_iff]
    left
    rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨k, by push_cast; ring⟩

/-- The exponential of the phase is a product over the coordinates. -/
theorem exp_phase_eq_prod (θ : ι → ℝ) (y : ι → ℤ) :
    Complex.exp (phase θ y * Complex.I) = ∏ i, Complex.exp (θ i * y i * Complex.I) := by
  rw [← Complex.exp_sum, ← sum_mul, phase]
  push_cast
  rfl

/-- **Orthogonality of the characters** on the cube `[-π, π] ^ ι`. -/
theorem setIntegral_cube_exp_phase [DecidableEq (ι → ℤ)] (y : ι → ℤ) :
    ∫ θ in Set.Icc (fun _ : ι => -Real.pi) fun _ => Real.pi,
      Complex.exp (phase θ y * Complex.I) =
      if y = 0 then (((2 * Real.pi) ^ Fintype.card ι : ℝ) : ℂ) else 0 := by
  simp_rw [exp_phase_eq_prod]
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (f := fun i (x : ℝ) => Complex.exp (x * y i * Complex.I))]
  simp_rw [setIntegral_Icc_exp_int_mul]
  split_ifs with hy
  · subst hy
    simp [card_univ]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- **Fourier inversion** for an absolutely summable function on `ι → ℤ`. -/
theorem setIntegral_cube_tsum_mul_exp {a : (ι → ℤ) → ℂ} (ha : Summable fun z => ‖a z‖)
    (y : ι → ℤ) :
    ∫ θ in Set.Icc (fun _ : ι => -Real.pi) fun _ => Real.pi,
      (∑' z, a z * Complex.exp (phase θ z * Complex.I)) * Complex.exp (-(phase θ y * Complex.I)) =
      ((2 * Real.pi) ^ Fintype.card ι : ℝ) * a y := by
  classical
  set Q : Set (ι → ℝ) := Set.Icc (fun _ => -Real.pi) fun _ => Real.pi with hQ
  have hterm : ∀ (θ : ι → ℝ) (z : ι → ℤ), a z * Complex.exp (phase θ z * Complex.I) *
      Complex.exp (-(phase θ y * Complex.I)) =
      a z * Complex.exp (phase θ (z - y) * Complex.I) := fun θ z => by
    rw [mul_assoc, ← Complex.exp_add, sub_eq_add_neg, phase_add_right, phase_neg_right]
    push_cast
    ring_nf
  have hnorm : ∀ (θ : ι → ℝ) (z : ι → ℤ),
      ‖a z * Complex.exp (phase θ (z - y) * Complex.I)‖ = ‖a z‖ := fun θ z =>
    norm_mul_exp_phase _ _ _
  have hint : ∀ z : ι → ℤ, Integrable
      (fun θ : ι → ℝ => a z * Complex.exp (phase θ (z - y) * Complex.I))
      (volume.restrict Q) := fun z =>
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
  have hsum := hasSum_integral_of_summable_integral_norm hint (by
    simp_rw [hnorm, integral_const]
    exact ha.const_smul _)
  simp_rw [← tsum_mul_right, hterm]
  rw [← hsum.tsum_eq, tsum_eq_single y fun z hz => ?_]
  · rw [integral_const_mul, setIntegral_cube_exp_phase, sub_self, ite_eq_left rfl, mul_comm]
  · rw [integral_const_mul, setIntegral_cube_exp_phase, ite_eq_right (sub_ne_zero.2 hz), mul_zero]

section Gaussian

variable {b : ℝ}

/-- The Gaussian `e ^ (-b |θ| ^ 2)` times a character is a product over the coordinates. -/
private theorem gaussian_mul_exp_phase_eq (b : ℝ) (θ : ι → ℝ) (y : ι → ℤ) :
    ((Real.exp (-(b * ∑ i, θ i ^ 2)) : ℝ) : ℂ) * Complex.exp (-(phase θ y * Complex.I)) =
      Complex.exp (-(b : ℂ) * ∑ i, (θ i : ℂ) ^ 2 + ∑ i, (-(y i * Complex.I)) * θ i) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add, phase]
  congr 1
  push_cast
  rw [neg_mul, sum_mul, ← sum_neg_distrib]
  exact congrArg _ (sum_congr rfl fun i _ => by ring)

theorem integrable_exp_neg_mul_sum_sq (hb : 0 < b) :
    Integrable fun θ : ι → ℝ => Real.exp (-(b * ∑ i, θ i ^ 2)) := by
  have h : (fun θ : ι → ℝ => Real.exp (-(b * ∑ i, θ i ^ 2))) =
      fun θ => ∏ i, Real.exp (-b * θ i ^ 2) := by
    ext θ
    rw [← Real.exp_sum, mul_sum, ← sum_neg_distrib]
    simp_rw [neg_mul]
  rw [h]
  exact Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq hb

/-- The Gaussian integral over `ι → ℝ`. -/
theorem integral_exp_neg_mul_sum_sq (b : ℝ) :
    ∫ θ : ι → ℝ, Real.exp (-(b * ∑ i, θ i ^ 2)) = √(Real.pi / b) ^ Fintype.card ι := by
  have h : ∀ θ : ι → ℝ, Real.exp (-(b * ∑ i, θ i ^ 2)) = ∏ i, Real.exp (-b * θ i ^ 2) := by
    intro θ
    rw [← Real.exp_sum, mul_sum, ← sum_neg_distrib]
    simp_rw [neg_mul]
  simp_rw [h]
  rw [integral_fintype_prod_volume_eq_pow fun x : ℝ => Real.exp (-b * x ^ 2), integral_gaussian]

/-- The Fourier transform of the Gaussian over `ι → ℝ`, at lattice vectors. -/
theorem integral_exp_neg_mul_sum_sq_mul_exp_phase (hb : 0 < b) (y : ι → ℤ) :
    ∫ θ : ι → ℝ, ((Real.exp (-(b * ∑ i, θ i ^ 2)) : ℝ) : ℂ) *
      Complex.exp (-(phase θ y * Complex.I)) =
      ((√(Real.pi / b) ^ Fintype.card ι * Real.exp (-(∑ i, (y i : ℝ) ^ 2) / (4 * b)) : ℝ) : ℂ) := by
  simp_rw [gaussian_mul_exp_phase_eq]
  rw [GaussianFourier.integral_cexp_neg_mul_sum_add (by simpa using hb)]
  have hpos : 0 ≤ Real.pi / b := by positivity
  have h1 : ((Real.pi : ℂ) / b) ^ ((Fintype.card ι : ℂ) / 2) =
      ((√(Real.pi / b) ^ Fintype.card ι : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hpos, Complex.ofReal_cpow hpos]
    push_cast
    congr 1
    ring
  rw [h1, Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2
  push_cast
  congr 1
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [neg_sq, mul_pow, Complex.I_sq]
  ring

end Gaussian

end Percolation.Renewal
