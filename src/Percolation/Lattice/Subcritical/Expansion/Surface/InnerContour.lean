/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.Surface.Phase
public import Percolation.Tools.Analysis.Complex.PeriodicContour

/-!
# The pole of the transform for small frequencies

Outline: `GUIDE.md` §12.14a. Let `s` be a real slope of the patch, let `x₀ = R(β(s))`, which is
real, and let `E = cutLength (m + 1) p`. The Fourier inversion integrates `G / (1 - F)` over the
vertical line `Re z = x₀ - 1 / E ^ 116`. On this line the kernel of one step has mass less than one.
For the transverse frequencies `θ` with `|θ| ≤ 1 / E ^ 52` the line moves to
`Re z = x₀ + 1 / E ^ 30`. The only pole between the lines is `z₀ = R(β(s) + i θ)`: for large
imaginary parts `F ≠ 1` by aperiodicity, and for small ones by the uniqueness of the critical
surface.

* `Percolation.Expansion.IsSlopeTilt.le_norm_stepTransform_sub`: `F` expands distances in the first
  coordinate by at least `γ / 2`.
* `Percolation.Expansion.TiltSurfaceData.subcritical_left`: subcriticality on the left line.
* `Percolation.Expansion.TiltSurfaceData.inner_contour`: the pole, and the bound `E ^ 36` for
  `G / (1 - F)` on the right line.
-/

@[expose] public section

open Finset Metric Set

namespace Percolation.Expansion

open Percolation.Lattice

variable {m : ℕ} {p : unitInterval} {s₀ : Fin m → ℝ}

namespace IsSlopeTilt

variable {t₀ : Fin (m + 1) → ℝ} (h : IsSlopeTilt p s₀ t₀)
include h

/-- **Expansion in the first coordinate**: near the origin `F(z, b) - F(w, b)` is at least
`γ ‖z - w‖ / 2`. -/
theorem le_norm_stepTransform_sub {z w : ℂ} {b : Fin m → ℂ}
    (hz : ‖z‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹) (hw : ‖w‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹)
    (hb : ‖b‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹) :
    stepDrift p t₀ / 2 * ‖z - w‖ ≤
      ‖stepTransform p t₀ (Fin.cons z b) - stepTransform p t₀ (Fin.cons w b)‖ := by
  have hd : ∀ u ∈ closedBall (0 : ℂ) (cutLength (m + 1) p ^ 10)⁻¹,
      HasDerivAt (fun u => stepTransform p t₀ (Fin.cons u b) - stepDrift p t₀ * u)
        (deriv (fun u => stepTransform p t₀ (Fin.cons u b)) u - stepDrift p t₀) u := fun u hu => by
    have h1 := h.hasDerivAt_stepTransform_cons
      (cons_mem_laplaceTube h.rate_pos (mem_closedBall_zero_iff.1 hu) hb)
    rw [h1.deriv]
    simpa only [mul_one] using h1.fun_sub ((hasDerivAt_id' u).const_mul (stepDrift p t₀ : ℂ))
  have hmvt := (convex_closedBall (0 : ℂ) _).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hd u hu).differentiableAt)
    (fun u hu => by
      rw [(hd u hu).deriv]
      exact h.norm_deriv_stepTransform_sub_le (mem_closedBall_zero_iff.1 hu) hb)
    (mem_closedBall_zero_iff.2 hw) (mem_closedBall_zero_iff.2 hz)
  have hγ : ‖(stepDrift p t₀ : ℂ) * (z - w)‖ = stepDrift p t₀ * ‖z - w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h.stepDrift_pos.le]
  have htri := norm_sub_le (stepTransform p t₀ (Fin.cons z b) - stepTransform p t₀ (Fin.cons w b))
    ((stepTransform p t₀ (Fin.cons z b) - stepDrift p t₀ * z) -
      (stepTransform p t₀ (Fin.cons w b) - stepDrift p t₀ * w))
  rw [show stepTransform p t₀ (Fin.cons z b) - stepTransform p t₀ (Fin.cons w b) -
      ((stepTransform p t₀ (Fin.cons z b) - stepDrift p t₀ * z) -
        (stepTransform p t₀ (Fin.cons w b) - stepDrift p t₀ * w)) =
      stepDrift p t₀ * (z - w) by ring, hγ] at htri
  linarith

omit h in
/-- A point with small real parts lies in the closed tube of the transforms. -/
theorem cons_mem_closedLaplaceTube {z : ℂ} {b₀ θ : Fin m → ℝ} {η : ℝ}
    (hη : η ≤ (cutLength (m + 1) p ^ 2)⁻¹) (hx : |z.re| ≤ η) (hb₀ : ‖b₀‖ ≤ η) :
    (Fin.cons z (ofRealVec b₀ + Complex.I • ofRealVec θ) : Fin (m + 1) → ℂ) ∈
      closedLaplaceTube (m + 1) (3 * (cutLength (m + 1) p ^ 2)⁻¹) := fun i => by
  have hr : 0 < (cutLength (m + 1) p ^ 2)⁻¹ := inv_pos.2 (pow_pos (cutLength_pos _ p) 2)
  have hη' : η ≤ 3 * (cutLength (m + 1) p ^ 2)⁻¹ := by linarith
  refine Fin.cases (hx.trans hη') (fun j => ?_) i
  have h1 : ((Fin.cons z (ofRealVec b₀ + Complex.I • ofRealVec θ) : Fin (m + 1) → ℂ) j.succ).re =
      b₀ j := by simp
  rw [h1]
  exact ((norm_le_pi_norm b₀ j).trans hb₀).trans hη'

end IsSlopeTilt

namespace TiltSurfaceData

variable (T : TiltSurfaceData m p s₀)
include T

/-- At the real slopes the displacement of the last coordinates is a real point. -/
theorem ofRealVec_re_β {s : Fin m → ℝ} (hs : s ∈ ball s₀ (cutLength (m + 1) p ^ 130)⁻¹) :
    ofRealVec (fun j => (T.β (ofRealVec s) j).re) = T.β (ofRealVec s) :=
  ofRealVec_re (T.β_real s (ofRealVec_mem_ball_iff.2 hs)).1

/-- The real parts of the displacement of the last coordinates are at most `1 / E ^ 122`. -/
theorem norm_re_β_le {s : Fin m → ℝ} (hs : s ∈ ball s₀ (cutLength (m + 1) p ^ 130)⁻¹) :
    ‖fun j => (T.β (ofRealVec s) j).re‖ ≤ (cutLength (m + 1) p ^ 122)⁻¹ := by
  rw [← norm_ofRealVec, T.ofRealVec_re_β hs]
  exact T.norm_β_ofRealVec_le (ofRealVec_mem_ball_iff.2 hs)

/-- At the real slopes the displacement of the first coordinate is real. -/
theorem ofReal_re_R_β {s : Fin m → ℝ} (hs : s ∈ ball s₀ (cutLength (m + 1) p ^ 130)⁻¹) :
    (((T.R (T.β (ofRealVec s))).re : ℝ) : ℂ) = T.R (T.β (ofRealVec s)) :=
  Complex.ext rfl (by rw [Complex.ofReal_im, (T.β_real s (ofRealVec_mem_ball_iff.2 hs)).2.1])

/-- The real part of the displacement of the first coordinate is at most `1 / E ^ 114`. -/
theorem abs_re_R_β_le {s : Fin m → ℝ} (hs : s ∈ ball s₀ (cutLength (m + 1) p ^ 130)⁻¹) :
    |(T.R (T.β (ofRealVec s))).re| ≤ (cutLength (m + 1) p ^ 114)⁻¹ :=
  (Complex.abs_re_le_norm _).trans (T.β_real s (ofRealVec_mem_ball_iff.2 hs)).2.2.2

/-- **Subcriticality on the left line**: for the displacement `(x₀ - 1 / E ^ 116, β(s))` of the base
tilt the kernel of one step has mass less than one. -/
theorem subcritical_left : ∀ s : Fin m → ℝ, s ∈ ball s₀ (cutLength (m + 1) p ^ 130)⁻¹ →
    let E₀ := cutLength (m + 1) p
    let a := (T.R (T.β (ofRealVec s))).re - (E₀ ^ 116)⁻¹
    let b₀ : Fin m → ℝ := fun j => (T.β (ofRealVec s) j).re
    (∀ i, |(Fin.cons a b₀ : Fin (m + 1) → ℝ) i| < (2 * ((m + 1 : ℕ) : ℝ) * E₀)⁻¹) ∧
    ∑' y : Site (m + 1), renewalStep p T.t₀ true y *
      Real.exp (∑ i, (Fin.cons a b₀ : Fin (m + 1) → ℝ) i * (y i : ℝ)) < 1 := by
  intro s hs E₀ a b₀
  have h := T.isCriticalSurface
  have hl := h.rate_pos
  have hE : 0 < E₀ := cutLength_pos (m + 1) p
  have hb₀ := T.ofRealVec_re_β hs
  have hb₀n := T.norm_re_β_le hs
  have hx₀ := T.ofReal_re_R_β hs
  have hx₀n := T.abs_re_R_β_le hs
  set x₀ := (T.R (T.β (ofRealVec s))).re
  have h114 : 0 < (E₀ ^ 114)⁻¹ := by positivity
  have h116 : (E₀ ^ 116)⁻¹ ≤ (E₀ ^ 114)⁻¹ := inv_cutLength_pow_le hl (by omega)
  have h122 : (E₀ ^ 122)⁻¹ ≤ (E₀ ^ 114)⁻¹ := inv_cutLength_pow_le hl (by omega)
  have h116' : 0 < (E₀ ^ 116)⁻¹ := by positivity
  have hsmall : ∀ x ∈ Icc a x₀, |x| ≤ 2 * (E₀ ^ 114)⁻¹ := fun x hx => by
    have h1 := abs_le.1 hx₀n
    exact abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  constructor
  · have h2 : 2 * (E₀ ^ 114)⁻¹ < (2 * ((m + 1 : ℕ) : ℝ) * E₀)⁻¹ := by
      refine (mul_inv_cutLength_pow_le_inv (a := 2) hl (by norm_num) (by omega)).trans_lt
        (inv_strictAnti₀ (by positivity) ?_)
      have hd : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 m.succ_pos
      calc 2 * ((m + 1 : ℕ) : ℝ) * E₀ < 6 * ((m + 1 : ℕ) : ℝ) * E₀ := by gcongr; norm_num
        _ ≤ E₀ * E₀ := mul_le_mul_of_nonneg_right (six_mul_dim_le_cutLength h.one_le hl) hE.le
        _ = E₀ ^ 2 := (sq E₀).symm
    refine fun i => Fin.cases ?_ (fun j => ?_) i
    · exact (hsmall a ⟨le_rfl, by linarith⟩).trans_lt h2
    · exact ((norm_le_pi_norm b₀ j).trans hb₀n).trans_lt (by linarith)
  · have hb10 : ‖ofRealVec b₀‖ ≤ (E₀ ^ 10)⁻¹ :=
      (norm_ofRealVec b₀).trans_le (hb₀n.trans (inv_cutLength_pow_le hl (by omega)))
    have hx10 : ∀ x ∈ Icc a x₀, ‖(x : ℂ)‖ ≤ (E₀ ^ 10)⁻¹ := fun x hx =>
      (Complex.norm_real x).trans_le ((hsmall x hx).trans
        (mul_inv_cutLength_pow_le_inv hl (by norm_num) (by omega)))
    have hd : ∀ x ∈ Icc a x₀, HasDerivAt
        (fun x : ℝ => (stepTransform p T.t₀ (Fin.cons (x : ℂ) (ofRealVec b₀))).re)
        (deriv (fun z => stepTransform p T.t₀ (Fin.cons z (ofRealVec b₀))) (x : ℂ)).re x :=
      fun x hx => (h.hasDerivAt_stepTransform_cons (cons_mem_laplaceTube hl (hx10 x hx)
        hb10)).differentiableAt.hasDerivAt.real_of_complex
    have hmono := strictMonoOn_of_deriv_pos (convex_Icc a x₀)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt) fun x hx => by
        have hx' := interior_subset hx
        rw [(hd x hx').deriv]
        exact (half_pos h.stepDrift_pos).trans_le
          (h.le_re_deriv_stepTransform (hx10 x hx') hb10)
    have hax : a < x₀ := sub_lt_self x₀ h116'
    have hlt : (stepTransform p T.t₀ (Fin.cons (a : ℂ) (ofRealVec b₀))).re <
        (stepTransform p T.t₀ (Fin.cons (x₀ : ℂ) (ofRealVec b₀))).re :=
      hmono ⟨le_rfl, hax.le⟩ ⟨hax.le, le_rfl⟩ hax
    have hcons : (Fin.cons (a : ℂ) (ofRealVec b₀) : Fin (m + 1) → ℂ) =
        ofRealVec (Fin.cons a b₀) := by
      ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
    have hone : stepTransform p T.t₀ (Fin.cons (x₀ : ℂ) (ofRealVec b₀)) = 1 := by
      rw [hx₀, hb₀]
      exact h.eq_one _ (T.norm_β_lt (T.ball_subset_closedBall (ofRealVec_mem_ball_iff.2 hs))).le
    rwa [hone, Complex.one_re, hcons, stepTransform, laplaceShift_ofRealVec,
      Complex.ofReal_re] at hlt

/-- For imaginary parts above `1 / (2 E ^ 10)` the transform `F` is not one between the lines. -/
private theorem inv_le_re_one_sub_of_lt_abs_im {s θ : Fin m → ℝ}
    (hs : s ∈ ball s₀ (cutLength (m + 1) p ^ 130)⁻¹) (hθ : ∀ j, |θ j| ≤ Real.pi) {z : ℂ}
    (hx : |z.re| ≤ 2 * (cutLength (m + 1) p ^ 30)⁻¹) (hy : |z.im| ≤ Real.pi)
    (hy' : (cutLength (m + 1) p ^ 10)⁻¹ / 2 < |z.im|) :
    (cutLength (m + 1) p ^ 24)⁻¹ ≤ (1 - stepTransform p T.t₀
      (Fin.cons z (T.β (ofRealVec s) + Complex.I • ofRealVec θ))).re := by
  have hl := T.rate_pos
  have hE := cutLength_pos (m + 1) p
  have hb₀ := T.ofRealVec_re_β hs
  have hb₀n := T.norm_re_β_le hs
  have h1 := T.isSlopeTilt.le_re_one_sub_stepTransform_cons
    (mul_inv_cutLength_pow_le_inv hl (by norm_num) (by omega)) hx
    (hb₀n.trans ((inv_cutLength_pow_le hl (show 30 ≤ 122 by omega)).trans
      (le_mul_of_one_le_left (by positivity) one_le_two))) hy hθ
  rw [hb₀] at h1
  have hsq : ((cutLength (m + 1) p ^ 10)⁻¹ / 2) ^ 2 ≤ z.im ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hy'.le 2).trans_eq (sq_abs _)
  have h2 : (4 * cutLength (m + 1) p ^ 23)⁻¹ ≤
      (cutLength (m + 1) p ^ 3)⁻¹ * (z.im ^ 2 + ∑ j, θ j ^ 2) :=
    calc (4 * cutLength (m + 1) p ^ 23)⁻¹
        = (cutLength (m + 1) p ^ 3)⁻¹ * ((cutLength (m + 1) p ^ 10)⁻¹ / 2) ^ 2 := by
          field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (hsq.trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))) (by positivity)
  have h3 : cutLength (m + 1) p ^ 4 * (2 * (cutLength (m + 1) p ^ 30)⁻¹) =
      2 * (cutLength (m + 1) p ^ 26)⁻¹ := by field_simp
  have h4 := mul_inv_cutLength_pow_le_inv (c := 2) hl (by norm_num) (show 24 + 1 ≤ 26 by omega)
  have h5 := mul_inv_cutLength_pow_le (c := 2) (k := 4) hl (by norm_num) (by norm_num)
    (show 23 + 1 ≤ 24 by omega)
  linarith

/-! ### Small frequencies -/

omit T in
/-- The frequencies with `|θ| ≤ 1 / E ^ 52` have sup norm at most `1 / E ^ 52`. -/
private theorem norm_ofRealVec_le_of_sum_sq_le {θ : Fin m → ℝ}
    (hθ : ∑ j, θ j ^ 2 ≤ (cutLength (m + 1) p ^ 52)⁻¹ ^ 2) :
    ‖ofRealVec θ‖ ≤ (cutLength (m + 1) p ^ 52)⁻¹ := by
  rw [norm_ofRealVec]
  exact le_of_sq_le_sq ((norm_sq_le_sum_sq θ).trans hθ)
    (inv_nonneg.2 (pow_nonneg (cutLength_pos _ p).le _))

/-- For small frequencies the pole `R(β(s) + i θ)` stays within `1 / E ^ 45` of `x₀ = R(β(s))`. -/
theorem norm_R_point_sub_le {s θ : Fin m → ℝ} (hs : s ∈ ball s₀ (cutLength (m + 1) p ^ 130)⁻¹)
    (hθ : ∑ j, θ j ^ 2 ≤ (cutLength (m + 1) p ^ 52)⁻¹ ^ 2) :
    ‖T.R (T.β (ofRealVec s) + Complex.I • ofRealVec θ) - (T.R (T.β (ofRealVec s))).re‖ ≤
      (cutLength (m + 1) p ^ 45)⁻¹ := by
  have hE := cutLength_pos (m + 1) p
  have hsC := ofRealVec_mem_ball_iff.2 hs
  have hθn := norm_ofRealVec_le_of_sum_sq_le hθ
  have h1 := T.isCriticalSurface.norm_sub_le _ _
    (T.norm_point_lt hsC (hθn.trans (inv_cutLength_pow_le T.rate_pos (by omega)))).le
    (T.norm_β_lt (T.ball_subset_closedBall hsC)).le
  rw [add_sub_cancel_left, norm_smul, Complex.norm_I, one_mul] at h1
  rw [T.ofReal_re_R_β hs]
  exact (h1.trans (mul_le_mul_of_nonneg_left hθn (by positivity))).trans_eq (by field_simp)

/-- For small frequencies the pole does not lie to the left of `x₀ = R(β(s))`. -/
theorem re_R_β_le_re_R_point {s θ : Fin m → ℝ} (hs : s ∈ ball s₀ (cutLength (m + 1) p ^ 130)⁻¹)
    (hθ : ∑ j, θ j ^ 2 ≤ (cutLength (m + 1) p ^ 52)⁻¹ ^ 2) :
    (T.R (T.β (ofRealVec s))).re ≤
      (T.R (T.β (ofRealVec s) + Complex.I • ofRealVec θ)).re := by
  have hE := cutLength_pos (m + 1) p
  have h1 := T.hreal_phase s (ofRealVec_mem_ball_iff.2 hs) θ hθ
  have h2 : ∑ j, ofRealVec s j * ofRealVec θ j = ((∑ j, s j * θ j : ℝ) : ℂ) := by simp
  simp only [TiltSurface.φ, Complex.add_re, Complex.sub_re] at h1
  rw [h2, Complex.re_mul_ofReal, Complex.I_re, zero_mul, add_zero] at h1
  exact sub_nonneg.1 ((mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)).trans h1)

/-- The points between the two lines have small real parts. -/
private theorem abs_re_le_of_mem_periodRect {s : Fin m → ℝ}
    (hs : s ∈ ball s₀ (cutLength (m + 1) p ^ 130)⁻¹) {z : ℂ}
    (hz : z ∈ periodRect ((T.R (T.β (ofRealVec s))).re - (cutLength (m + 1) p ^ 116)⁻¹)
      ((T.R (T.β (ofRealVec s))).re + (cutLength (m + 1) p ^ 30)⁻¹)) :
    |z.re| ≤ 2 * (cutLength (m + 1) p ^ 30)⁻¹ := by
  have h1 := abs_le.1 (T.abs_re_R_β_le hs)
  have h2 := inv_cutLength_pow_le T.rate_pos (show 30 ≤ 114 by omega)
  have h3 := inv_cutLength_pow_le T.rate_pos (show 30 ≤ 116 by omega)
  exact abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2.1]⟩

omit T in
/-- A point with small real and imaginary parts is small. -/
private theorem norm_le_of_abs_re_le (hl : 0 < invCorrLength (m + 1) p) {z : ℂ}
    (hx : |z.re| ≤ 2 * (cutLength (m + 1) p ^ 30)⁻¹)
    (hy : |z.im| ≤ (cutLength (m + 1) p ^ 10)⁻¹ / 2) : ‖z‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹ := by
  have h1 := mul_inv_cutLength_pow_le_inv (c := 4) hl (by norm_num) (show 10 + 1 ≤ 30 by omega)
  linarith [Complex.norm_le_abs_re_add_abs_im z]

/-- On the right line `1 - F` is at least `1 / E ^ 33` for small frequencies. -/
private theorem inv_le_norm_one_sub {s θ : Fin m → ℝ}
    (hs : s ∈ ball s₀ (cutLength (m + 1) p ^ 130)⁻¹)
    (hθ : ∑ j, θ j ^ 2 ≤ (cutLength (m + 1) p ^ 52)⁻¹ ^ 2) (hθpi : ∀ j, |θ j| ≤ Real.pi) {z : ℂ}
    (hx : z.re = (T.R (T.β (ofRealVec s))).re + (cutLength (m + 1) p ^ 30)⁻¹)
    (hx' : |z.re| ≤ 2 * (cutLength (m + 1) p ^ 30)⁻¹) (hy : |z.im| ≤ Real.pi) :
    (cutLength (m + 1) p ^ 33)⁻¹ ≤ ‖1 - stepTransform p T.t₀
      (Fin.cons z (T.β (ofRealVec s) + Complex.I • ofRealVec θ))‖ := by
  have h := T.isCriticalSurface
  have hl := h.rate_pos
  have hE := cutLength_pos (m + 1) p
  rcases le_or_gt |z.im| ((cutLength (m + 1) p ^ 10)⁻¹ / 2) with hy' | hy'
  · set b := T.β (ofRealVec s) + Complex.I • ofRealVec θ with hb
    have hb17 : ‖b‖ ≤ (cutLength (m + 1) p ^ 17)⁻¹ :=
      (T.norm_point_lt (ofRealVec_mem_ball_iff.2 hs)
        ((norm_ofRealVec_le_of_sum_sq_le hθ).trans (inv_cutLength_pow_le hl (by omega)))).le
    have h1 := h.le_norm_stepTransform_sub (norm_le_of_abs_re_le hl hx' hy') (h.norm_le b hb17)
      (hb17.trans (inv_cutLength_pow_le hl (by omega)))
    rw [h.eq_one b hb17, norm_sub_rev (stepTransform p T.t₀ _)] at h1
    refine le_trans ?_ h1
    have h2 : (cutLength (m + 1) p ^ 30)⁻¹ / 2 ≤ ‖z - T.R b‖ := by
      have h3 := Complex.re_le_norm (z - T.R b)
      have h4 := mul_inv_cutLength_pow_le_inv (c := 2) hl (by norm_num)
        (show 30 + 1 ≤ 45 by omega)
      have h5 := (Complex.re_le_norm _).trans (T.norm_R_point_sub_le hs hθ)
      rw [Complex.sub_re, Complex.ofReal_re, ← hb] at h5
      rw [Complex.sub_re, hx] at h3
      linarith
    calc (cutLength (m + 1) p ^ 33)⁻¹ ≤ (4 * cutLength (m + 1) p ^ 32)⁻¹ := by
          simpa using mul_inv_cutLength_pow_le (c := 1) (k := 4) hl (by norm_num) (by norm_num)
            (show 32 + 1 ≤ 33 by omega)
      _ = (cutLength (m + 1) p ^ 2)⁻¹ / 2 * ((cutLength (m + 1) p ^ 30)⁻¹ / 2) := by
          field_simp; norm_num
      _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right h.inv_le_stepDrift two_pos.le) h2
          (by positivity) (half_pos h.stepDrift_pos).le
  · exact (inv_cutLength_pow_le hl (show 24 ≤ 33 by omega)).trans
      ((T.inv_le_re_one_sub_of_lt_abs_im hs hθpi hx' hy hy').trans (Complex.re_le_norm _))

/-- **The pole for small frequencies.** For `|θ| ≤ 1 / E ^ 52` the only solution of
`F(z, β(s) + i θ) = 1` in the period rectangle between the two lines is the simple one
`z₀ = R(β(s) + i θ)`, and `G / (1 - F)` is at most `E ^ 36` on the right line. -/
theorem inner_contour : ∀ s : Fin m → ℝ, s ∈ ball s₀ (cutLength (m + 1) p ^ 130)⁻¹ →
    ∀ θ' : Fin m → ℝ, ∑ j, θ' j ^ 2 ≤ (cutLength (m + 1) p ^ 52)⁻¹ ^ 2 →
      let E₀ := cutLength (m + 1) p
      let b : Fin m → ℂ := T.β (ofRealVec s) + Complex.I • ofRealVec θ'
      let a : ℝ := (T.R (T.β (ofRealVec s))).re - (E₀ ^ 116)⁻¹
      let b_right : ℝ := (T.R (T.β (ofRealVec s))).re + (E₀ ^ 30)⁻¹
      let z₀ : ℂ := T.R b
      a < z₀.re ∧ z₀.re < b_right ∧ |z₀.im| < Real.pi ∧
      T.F (Fin.cons z₀ b) = 1 ∧ deriv (fun z => T.F (Fin.cons z b)) z₀ ≠ 0 ∧
      (∀ z ∈ periodRect a b_right, z ≠ z₀ → T.F (Fin.cons z b) ≠ 1) ∧
      (∀ θ₀ ∈ Icc (-Real.pi) Real.pi,
        ‖T.G (Fin.cons (b_right + θ₀ * Complex.I) b) /
          (1 - T.F (Fin.cons (b_right + θ₀ * Complex.I) b))‖ ≤ E₀ ^ 36) := by
  intro s hs θ' hθ' E₀ b a b_right z₀
  have h := T.isCriticalSurface
  have hl := h.rate_pos
  have hE : 0 < E₀ := cutLength_pos (m + 1) p
  have hθn := norm_ofRealVec_le_of_sum_sq_le hθ'
  have hone : ∀ k, (E₀ ^ k)⁻¹ ≤ 1 := fun k =>
    inv_le_one_of_one_le₀ (one_le_pow₀ (one_lt_cutLength hl).le)
  have hpi : (1 : ℝ) < Real.pi := one_lt_two.trans_le Real.two_le_pi
  have hθpi : ∀ j, |θ' j| ≤ Real.pi := fun j =>
    ((norm_le_pi_norm θ' j).trans ((norm_ofRealVec θ').symm.trans_le
      (hθn.trans (hone 52)))).trans hpi.le
  have hb17 : ‖b‖ ≤ (E₀ ^ 17)⁻¹ :=
    (T.norm_point_lt (ofRealVec_mem_ball_iff.2 hs)
      (hθn.trans (inv_cutLength_pow_le hl (by omega)))).le
  have hz₀ : ‖z₀ - (T.R (T.β (ofRealVec s))).re‖ ≤ (E₀ ^ 45)⁻¹ := T.norm_R_point_sub_le hs hθ'
  have ha : a < z₀.re :=
    (sub_lt_self _ (by positivity)).trans_le (T.re_R_β_le_re_R_point hs hθ')
  have hb_right : z₀.re < b_right := by
    have h1 := (Complex.re_le_norm _).trans_lt
      (hz₀.trans_lt (inv_cutLength_pow_lt hl (show 30 < 45 by omega)))
    rw [Complex.sub_re, Complex.ofReal_re] at h1
    exact sub_lt_iff_lt_add'.1 h1
  have him : |z₀.im| ≤ (E₀ ^ 45)⁻¹ := by
    simpa using (Complex.abs_im_le_norm _).trans hz₀
  refine ⟨ha, hb_right, him.trans_lt ((hone 45).trans_lt hpi), h.eq_one b hb17,
    h.deriv_stepTransform_ne_zero (h.norm_le b hb17)
      (hb17.trans (inv_cutLength_pow_le hl (by omega))), fun z hz hne hF => ?_, fun θ₀ hθ₀ => ?_⟩
  · have hx := T.abs_re_le_of_mem_periodRect hs hz
    rcases le_or_gt |z.im| ((E₀ ^ 10)⁻¹ / 2) with hy | hy
    · exact hne (h.eq_of_eq_one b hb17 z (norm_le_of_abs_re_le hl hx hy) hF)
    · have h1 := T.inv_le_re_one_sub_of_lt_abs_im hs hθpi hx (abs_le.2 hz.2.2) hy
      rw [show stepTransform p T.t₀ (Fin.cons z b) = 1 from hF, sub_self, Complex.zero_re] at h1
      exact absurd h1 (not_le.2 (by positivity))
  · set z : ℂ := b_right + θ₀ * Complex.I with hz
    have hzre : z.re = b_right := by
      rw [hz, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
        add_zero]
    have hzR : z ∈ periodRect a b_right :=
      mem_periodRect.2 ⟨(ha.trans hb_right).le.trans_eq hzre.symm, hzre.le,
        by simpa [hz] using hθ₀.1, by simpa [hz] using hθ₀.2⟩
    have hx := T.abs_re_le_of_mem_periodRect hs hzR
    have hG : ‖T.G (Fin.cons z b)‖ ≤ E₀ ^ 3 := by
      refine h.norm_endTransform_le ?_
      change (Fin.cons z (T.β (ofRealVec s) + Complex.I • ofRealVec θ') : Fin (m + 1) → ℂ) ∈ _
      rw [← T.ofRealVec_re_β hs]
      exact IsSlopeTilt.cons_mem_closedLaplaceTube
        (mul_inv_cutLength_pow_le_inv hl (by norm_num) (by omega)) hx
        ((T.norm_re_β_le hs).trans ((inv_cutLength_pow_le hl (show 30 ≤ 122 by omega)).trans
          (le_mul_of_one_le_left (by positivity) one_le_two)))
    have hden : (E₀ ^ 33)⁻¹ ≤ ‖1 - T.F (Fin.cons z b)‖ :=
      T.inv_le_norm_one_sub hs hθ' hθpi hzre hx (abs_le.2 hzR.2.2)
    rw [norm_div]
    exact (div_le_div₀ (by positivity) hG (by positivity) hden).trans_eq (by field_simp)

end TiltSurfaceData

end Percolation.Expansion
