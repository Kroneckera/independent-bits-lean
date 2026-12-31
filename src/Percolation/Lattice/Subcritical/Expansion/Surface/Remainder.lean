/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.Surface.Transform

/-!
# The transform of one step near the origin

Outline: `GUIDE.md` §12.14a. Let `F` be the transform of the kernel of one renewal step at a tilt
that supports the decay norm at `(1, s₀)`, and let `E = cutLength (m + 1) p`. The second derivative
of `F` is at most `E ^ 7`, so for `‖(z, b)‖ ≤ 1 / E ^ 10` the derivative of `F` in the first
coordinate differs from its value `γ` at the origin by at most `γ / 2`. Away from the origin, in the
imaginary directions, the aperiodicity of the step kernel keeps `F` away from one.

* `Percolation.Expansion.IsSlopeTilt.norm_fderiv_stepTransform_sub_le`: the variation of `DF`.
* `Percolation.Expansion.IsSlopeTilt.norm_deriv_stepTransform_sub_le`: `|∂F / ∂z - γ| ≤ γ / 2`.
* `Percolation.Expansion.IsSlopeTilt.le_re_one_sub_stepTransform_cons`: a lower bound for
  `Re (1 - F(z, b))` in terms of the imaginary parts.
-/

@[expose] public section

open Finset Metric Set

namespace Percolation.Expansion

open Percolation.Lattice

variable {m : ℕ} {p : unitInterval} {s₀ : Fin m → ℝ} {t₀ : Fin (m + 1) → ℝ}

/-- A point with both parts at most `1 / E ^ 10` lies in the tube of radius `3 / E ^ 2`. -/
theorem cons_mem_laplaceTube (hl : 0 < invCorrLength (m + 1) p) {z : ℂ} {b : Fin m → ℂ}
    (hz : ‖z‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹) (hb : ‖b‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹) :
    (Fin.cons z b : Fin (m + 1) → ℂ) ∈
      laplaceTube (m + 1) (3 * (cutLength (m + 1) p ^ 2)⁻¹) := by
  have hE := cutLength_pos (m + 1) p
  refine closedLaplaceTube_subset_laplaceTube _ ?_
    (mem_closedLaplaceTube_of_norm_le ((norm_cons_le_iff (by positivity)).2 ⟨hz, hb⟩))
  have h1 := inv_cutLength_pow_le hl (show 2 ≤ 10 by omega)
  have h2 : 0 < (cutLength (m + 1) p ^ 2)⁻¹ := by positivity
  linarith

namespace IsSlopeTilt

variable (h : IsSlopeTilt p s₀ t₀)
include h

/-- The derivative of `F` varies by at most `E ^ 7 ‖ζ‖` near the origin. -/
theorem norm_fderiv_stepTransform_sub_le {ζ : Fin (m + 1) → ℂ}
    (hζ : ‖ζ‖ ≤ (cutLength (m + 1) p ^ 2)⁻¹) :
    ‖fderiv ℂ (stepTransform p t₀) ζ - fderiv ℂ (stepTransform p t₀) 0‖ ≤
      cutLength (m + 1) p ^ 7 * ‖ζ‖ := by
  have hr : 0 < (cutLength (m + 1) p ^ 2)⁻¹ := inv_pos.2 (pow_pos (cutLength_pos _ p) 2)
  have hsub : ∀ w ∈ closedBall (0 : Fin (m + 1) → ℂ) (cutLength (m + 1) p ^ 2)⁻¹,
      w ∈ closedLaplaceTube (m + 1) (cutLength (m + 1) p ^ 2)⁻¹ := fun w hw =>
    mem_closedLaplaceTube_of_norm_le (mem_closedBall_zero_iff.1 hw)
  have hmvt := (convex_closedBall (0 : Fin (m + 1) → ℂ) _).norm_image_sub_le_of_norm_fderiv_le
    (f := fderiv ℂ (stepTransform p t₀)) (C := cutLength (m + 1) p ^ 7) (𝕜 := ℂ)
    (fun w hw => ((h.contDiffAt_stepTransform (closedLaplaceTube_subset_laplaceTube _
      (by linarith) (hsub w hw))).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)
    (fun w hw => by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact h.norm_iteratedFDeriv_two_stepTransform_le (hsub w hw))
    (mem_closedBall_self hr.le) (mem_closedBall_zero_iff.2 hζ)
  rwa [sub_zero] at hmvt

/-- The Lipschitz constant of `F` on the closed tube of radius `1 / E ^ 2` is `E ^ 4`. -/
theorem norm_stepTransform_sub_le {ζ ζ' : Fin (m + 1) → ℂ}
    (hζ : ζ ∈ closedLaplaceTube (m + 1) (cutLength (m + 1) p ^ 2)⁻¹)
    (hζ' : ζ' ∈ closedLaplaceTube (m + 1) (cutLength (m + 1) p ^ 2)⁻¹) :
    ‖stepTransform p t₀ ζ - stepTransform p t₀ ζ'‖ ≤ cutLength (m + 1) p ^ 4 * ‖ζ - ζ'‖ := by
  have hr : 0 < (cutLength (m + 1) p ^ 2)⁻¹ := inv_pos.2 (pow_pos (cutLength_pos _ p) 2)
  exact (convex_closedLaplaceTube (m + 1) _).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
    (fun w hw => (h.contDiffAt_stepTransform (closedLaplaceTube_subset_laplaceTube _
      (by linarith) hw)).differentiableAt (by simp))
    (fun w hw => h.norm_fderiv_stepTransform_le hw) hζ' hζ

/-- The Lipschitz constant of `G` on the closed tube of radius `1 / E ^ 2` is `E ^ 5`. -/
theorem norm_endTransform_sub_le {ζ ζ' : Fin (m + 1) → ℂ}
    (hζ : ζ ∈ closedLaplaceTube (m + 1) (cutLength (m + 1) p ^ 2)⁻¹)
    (hζ' : ζ' ∈ closedLaplaceTube (m + 1) (cutLength (m + 1) p ^ 2)⁻¹) :
    ‖endTransform p t₀ ζ - endTransform p t₀ ζ'‖ ≤ cutLength (m + 1) p ^ 5 * ‖ζ - ζ'‖ := by
  have hr : 0 < (cutLength (m + 1) p ^ 2)⁻¹ := inv_pos.2 (pow_pos (cutLength_pos _ p) 2)
  exact (convex_closedLaplaceTube (m + 1) _).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
    (fun w hw => (h.contDiffAt_endTransform (closedLaplaceTube_subset_laplaceTube _
      (by linarith) hw)).differentiableAt (by simp))
    (fun w hw => h.norm_fderiv_endTransform_le hw) hζ' hζ

/-! ### The derivative in the first coordinate -/

/-- The derivative of `F` along the first coordinate. -/
theorem hasDerivAt_stepTransform_cons {z : ℂ} {b : Fin m → ℂ}
    (hzb : (Fin.cons z b : Fin (m + 1) → ℂ) ∈
      laplaceTube (m + 1) (3 * (cutLength (m + 1) p ^ 2)⁻¹)) :
    HasDerivAt (fun w => stepTransform p t₀ (Fin.cons w b))
      (fderiv ℂ (stepTransform p t₀) (Fin.cons z b) (Fin.cons 1 0)) z :=
  ((h.contDiffAt_stepTransform hzb).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z
    (hasFDerivAt_cons_left z b).hasDerivAt

/-- **The derivative of `F` in the first coordinate is close to the drift** `γ`. -/
theorem norm_deriv_stepTransform_sub_le {z : ℂ} {b : Fin m → ℂ}
    (hz : ‖z‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹) (hb : ‖b‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹) :
    ‖deriv (fun w => stepTransform p t₀ (Fin.cons w b)) z - stepDrift p t₀‖ ≤
      stepDrift p t₀ / 2 := by
  have hl := h.rate_pos
  have hE := cutLength_pos (m + 1) p
  have hzb : ‖(Fin.cons z b : Fin (m + 1) → ℂ)‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹ :=
    (norm_cons_le_iff (by positivity)).2 ⟨hz, hb⟩
  have h0 : fderiv ℂ (stepTransform p t₀) 0 (Fin.cons 1 0) = stepDrift p t₀ := by
    rw [h.fderiv_stepTransform_zero]
    simp
  have h1 : ‖(Fin.cons 1 0 : Fin (m + 1) → ℂ)‖ ≤ 1 :=
    (norm_cons_le_iff zero_le_one).2 ⟨norm_one.le, by simp⟩
  rw [(h.hasDerivAt_stepTransform_cons (cons_mem_laplaceTube hl hz hb)).deriv, ← h0,
    ← _root_.sub_apply]
  calc ‖(fderiv ℂ (stepTransform p t₀) (Fin.cons z b) - fderiv ℂ (stepTransform p t₀) 0)
          (Fin.cons 1 0)‖
      ≤ cutLength (m + 1) p ^ 7 * (cutLength (m + 1) p ^ 10)⁻¹ * 1 :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
          ((h.norm_fderiv_stepTransform_sub_le
            (hzb.trans (inv_cutLength_pow_le hl (by omega)))).trans
              (mul_le_mul_of_nonneg_left hzb (by positivity))) h1 (norm_nonneg _) (by positivity))
    _ = 1 * (cutLength (m + 1) p ^ 3)⁻¹ := by field_simp
    _ ≤ (2 * cutLength (m + 1) p ^ 2)⁻¹ :=
        mul_inv_cutLength_pow_le hl two_pos (by norm_num) le_rfl
    _ = (cutLength (m + 1) p ^ 2)⁻¹ / 2 := by rw [mul_inv, div_eq_inv_mul]
    _ ≤ stepDrift p t₀ / 2 := div_le_div_of_nonneg_right h.inv_le_stepDrift two_pos.le

/-- The real part of the derivative of `F` in the first coordinate is at least `γ / 2`. -/
theorem le_re_deriv_stepTransform {z : ℂ} {b : Fin m → ℂ}
    (hz : ‖z‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹) (hb : ‖b‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹) :
    stepDrift p t₀ / 2 ≤ (deriv (fun w => stepTransform p t₀ (Fin.cons w b)) z).re := by
  have h1 := (Complex.abs_re_le_norm _).trans (h.norm_deriv_stepTransform_sub_le hz hb)
  rw [Complex.sub_re, Complex.ofReal_re] at h1
  linarith [(abs_le.1 h1).1]

/-- The real part of the derivative of `F` in the first coordinate is at most `2 E ^ 3`. -/
theorem re_deriv_stepTransform_le {z : ℂ} {b : Fin m → ℂ}
    (hz : ‖z‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹) (hb : ‖b‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹) :
    (deriv (fun w => stepTransform p t₀ (Fin.cons w b)) z).re ≤ 2 * cutLength (m + 1) p ^ 3 := by
  have h1 := (Complex.abs_re_le_norm _).trans (h.norm_deriv_stepTransform_sub_le hz hb)
  rw [Complex.sub_re, Complex.ofReal_re] at h1
  linarith [(abs_le.1 h1).2, h.stepDrift_le, h.stepDrift_pos]

/-- The derivative of `F` in the first coordinate is at least `1 / (2 E ^ 2)`. -/
theorem le_norm_deriv_stepTransform {z : ℂ} {b : Fin m → ℂ}
    (hz : ‖z‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹) (hb : ‖b‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹) :
    (2 * cutLength (m + 1) p ^ 2)⁻¹ ≤
      ‖deriv (fun w => stepTransform p t₀ (Fin.cons w b)) z‖ := by
  refine le_trans ?_ ((h.le_re_deriv_stepTransform hz hb).trans (Complex.re_le_norm _))
  rw [mul_inv, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right h.inv_le_stepDrift two_pos.le

/-- The derivative of `F` in the first coordinate does not vanish near the origin. -/
theorem deriv_stepTransform_ne_zero {z : ℂ} {b : Fin m → ℂ}
    (hz : ‖z‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹) (hb : ‖b‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹) :
    deriv (fun w => stepTransform p t₀ (Fin.cons w b)) z ≠ 0 := by
  have hE := cutLength_pos (m + 1) p
  exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (h.le_norm_deriv_stepTransform hz hb))

/-- The derivative of `F` in the first coordinate commutes with conjugation. -/
theorem deriv_stepTransform_star {z : ℂ} {b : Fin m → ℂ}
    (hz : ‖z‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹) (hb : ‖b‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹) :
    deriv (fun w => stepTransform p t₀ (Fin.cons w (star b))) (star z) =
      star (deriv (fun w => stepTransform p t₀ (Fin.cons w b)) z) := by
  have hstar : ∀ (w : ℂ) (c : Fin m → ℂ),
      star (Fin.cons w c : Fin (m + 1) → ℂ) = Fin.cons (star w) (star c) := fun w c => by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  have hzb := cons_mem_laplaceTube h.rate_pos hz hb
  have hzb' := cons_mem_laplaceTube h.rate_pos (z := star z) (b := star b)
    ((norm_star z).trans_le hz) ((norm_star b).trans_le hb)
  have h1 : (Fin.cons 1 0 : Fin (m + 1) → ℂ) = star (Fin.cons 1 0) := by
    rw [hstar, star_one, star_zero]
  rw [(h.hasDerivAt_stepTransform_cons hzb').deriv, (h.hasDerivAt_stepTransform_cons hzb).deriv,
    ← hstar]
  nth_rw 1 [h1]
  exact fderiv_laplaceShift_star (cutLength_pos (m + 1) p) h.tube_radius_le (h.summable_step true)
    (laplaceTube_subset_closedLaplaceTube _ _ hzb) _

/-! ### Imaginary directions -/

/-- **The transform of one step is not one away from the origin**: if the real parts of `(z, b)` are
at most `η ≤ 1 / E ^ 2`, then `Re (1 - F(z, b))` is at least `|(θ₀, θ)| ^ 2 / E ^ 3 - E ^ 4 η`,
where `(θ₀, θ) ∈ [-π, π] ^ (m + 1)` are the imaginary parts. -/
theorem le_re_one_sub_stepTransform_cons {z : ℂ} {b₀ θ : Fin m → ℝ} {η : ℝ}
    (hη : η ≤ (cutLength (m + 1) p ^ 2)⁻¹) (hx : |z.re| ≤ η) (hb₀ : ‖b₀‖ ≤ η)
    (hθ₀ : |z.im| ≤ Real.pi) (hθ : ∀ j, |θ j| ≤ Real.pi) :
    (cutLength (m + 1) p ^ 3)⁻¹ * (z.im ^ 2 + ∑ j, θ j ^ 2) - cutLength (m + 1) p ^ 4 * η ≤
      (1 - stepTransform p t₀ (Fin.cons z (ofRealVec b₀ + Complex.I • ofRealVec θ))).re := by
  have hE := cutLength_pos (m + 1) p
  have hr : 0 < (cutLength (m + 1) p ^ 2)⁻¹ := by positivity
  set ζ : Fin (m + 1) → ℂ := Fin.cons z (ofRealVec b₀ + Complex.I • ofRealVec θ) with hζ
  set ζ₀ : Fin (m + 1) → ℂ := Complex.I • ofRealVec (Fin.cons z.im θ) with hζ₀
  have hsub : ζ - ζ₀ = ofRealVec (Fin.cons z.re b₀) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [hζ, hζ₀, Pi.sub_apply, Fin.cons_zero, Pi.smul_apply, ofRealVec_apply, smul_eq_mul]
      rw [sub_eq_iff_eq_add, mul_comm]
      exact (Complex.re_add_im z).symm
    · simp [hζ, hζ₀]
  have hnorm : ‖ζ - ζ₀‖ ≤ η := by
    rw [hsub, norm_ofRealVec]
    exact (norm_cons_le_iff ((abs_nonneg _).trans hx)).2 ⟨hx, hb₀⟩
  have hζ₀t : ζ₀ ∈ closedLaplaceTube (m + 1) (cutLength (m + 1) p ^ 2)⁻¹ := fun i => by
    simpa [hζ₀] using hr.le
  have hζt : ζ ∈ closedLaplaceTube (m + 1) (cutLength (m + 1) p ^ 2)⁻¹ := fun i => by
    have h1 : (ζ i).re = ((ζ - ζ₀) i).re := by simp [hζ₀]
    rw [h1]
    exact (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm _ i).trans (hnorm.trans hη))
  have hre := (Complex.re_le_norm _).trans
    ((h.norm_stepTransform_sub_le hζt hζ₀t).trans (mul_le_mul_of_nonneg_left hnorm (by positivity)))
  have hf := h.le_re_one_sub_stepTransform (θ := Fin.cons z.im θ) (Fin.cases hθ₀ hθ)
  rw [Fin.sum_univ_succ] at hf
  simp only [Fin.cons_zero, Fin.cons_succ] at hf
  rw [Complex.sub_re] at hre hf ⊢
  linarith

end IsSlopeTilt

end Percolation.Expansion
