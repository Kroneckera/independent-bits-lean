/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.Surface.Slope

/-!
# The local rate

Outline: `GUIDE.md` §12.14a. On the patch of radius `1 / E ^ 130` around the slope `s₀`, where
`E = cutLength (m + 1) p`, the tilt `t(s) = t₀ + (R(β(s)), β(s))` depends analytically on the slope,
and the local rate is `Ξ(s) = t(s) · (1, s)`. It is the real part of a holomorphic function on the
ball of radius `1 / E ^ 59`, bounded there by `E ^ 3`. Because `β` inverts the gradient of `-R`, the
gradient of `Ξ` is the vector of the last coordinates of `t(s)`.

* `Percolation.Expansion.TiltSurfaceData.complexRate`: the holomorphic extension of the rate.
* `Percolation.Expansion.TiltSurfaceData.fderiv_rate`: the gradient of the rate.
* `Percolation.Expansion.TiltSurfaceData.rate_iteratedFDeriv_le`: derivatives up to order three.
* `Percolation.Expansion.TiltSurfaceData.iteratedFDeriv_two_complexRate`: the second derivative in
  terms of the derivative of `β`.
* `Percolation.Expansion.TiltSurfaceData.tiltHeight_pos`: the base tilt is positive on the patch.
-/

@[expose] public section

open Finset Metric Set

namespace Percolation.Expansion

open Percolation.Lattice

variable {m : ℕ} {p : unitInterval} {s₀ : Fin m → ℝ}

/-- The powers of the renewal scale up to the order `1000` are below the scale of the patches. -/
theorem cutLength_pow_le_patchScale (hl : 0 < invCorrLength (m + 1) p) {n : ℕ} (hn : n ≤ 1000) :
    cutLength (m + 1) p ^ n ≤ patchScale m p := by
  rw [patchScale_def]
  refine pow_le_pow_right₀ (one_lt_cutLength hl).le (hn.trans ?_)
  exact Nat.le_mul_of_pos_right 1000 (by positivity)

namespace TiltSurfaceData

variable (T : TiltSurfaceData m p s₀)

/-- The holomorphic extension `(t₀ + (R(β(s)), β(s))) · (1, s)` of the local rate. -/
noncomputable def complexRate (s : Fin m → ℂ) : ℂ :=
  (T.t₀ 0 : ℂ) + ∑ j : Fin m, (T.t₀ j.succ : ℂ) * s j + T.R (T.β s) + ∑ j, T.β s j * s j

/-- The local rate is the real part of its holomorphic extension. -/
theorem sum_tLoc_mul_eq (u : Fin m → ℝ) :
    ∑ i, T.tLoc u i * (Fin.cons (1 : ℝ) u : Fin (m + 1) → ℝ) i =
      (T.complexRate (ofRealVec u)).re := by
  rw [Fin.sum_univ_succ]
  simp only [TiltSurface.tLoc, complexRate, Pi.add_apply, Fin.cons_zero, Fin.cons_succ, mul_one,
    Complex.add_re, Complex.ofReal_re, Complex.re_sum, ofRealVec_apply, Complex.re_mul_ofReal,
    add_mul, sum_add_distrib]
  ring

/-! ### The complex extension -/

/-- The derivatives of the ingredients of the rate. -/
private theorem differentiableAt_β {s : Fin m → ℂ}
    (hs : s ∈ ball (ofRealVec s₀) (cutLength (m + 1) p ^ 59)⁻¹) : DifferentiableAt ℂ T.β s :=
  (T.β_contDiffOn.contDiffAt (isOpen_ball.mem_nhds hs)).differentiableAt (by simp)

/-- The extension of the rate is analytic on the domain of the slope map. -/
theorem contDiffOn_complexRate :
    ContDiffOn ℂ ⊤ T.complexRate (ball (ofRealVec s₀) (cutLength (m + 1) p ^ 59)⁻¹) := by
  have hcoord : ∀ j : Fin m, ContDiffOn ℂ ⊤ (fun s : Fin m → ℂ => s j)
      (ball (ofRealVec s₀) (cutLength (m + 1) p ^ 59)⁻¹) := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).contDiff.contDiffOn
  have hR := T.R_smooth.comp T.β_contDiffOn fun s hs =>
    mem_ball_zero_iff.2 (T.norm_β_lt (Metric.ball_subset_closedBall hs))
  exact ((contDiffOn_const.add (ContDiffOn.sum fun j _ => contDiffOn_const.mul (hcoord j))).add
    hR).add (ContDiffOn.sum fun j _ => (contDiffOn_pi.1 T.β_contDiffOn j).mul (hcoord j))

/-- The extension of the rate is at most `E ^ 3`. -/
theorem norm_complexRate_le {s : Fin m → ℂ}
    (hs : s ∈ ball (ofRealVec s₀) (cutLength (m + 1) p ^ 59)⁻¹) :
    ‖T.complexRate s‖ ≤ cutLength (m + 1) p ^ 3 := by
  have hl := T.rate_pos
  have hE := cutLength_pos (m + 1) p
  have hE1 := one_lt_cutLength hl
  have hs' := Metric.ball_subset_closedBall hs
  have ht : ‖T.t₀‖ ≤ cutLength (m + 1) p := T.ht₀.norm_le.trans (invCorrLength_le_cutLength hl)
  have hsn : ‖s‖ ≤ 4 := by
    have h1 := norm_add_le (s - ofRealVec s₀) (ofRealVec s₀)
    have h2 := (mem_ball_iff_norm.1 hs).le.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hE1.le))
    rw [sub_add_cancel, norm_ofRealVec] at h1
    linarith [T.isCriticalSurface.norm_slope_le]
  have hβ : ‖T.β s‖ ≤ 1 := (T.norm_β_le s hs').trans (inv_le_one_of_one_le₀ (one_le_pow₀ hE1.le))
  have hR : ‖T.R (T.β s)‖ ≤ 1 := (T.isCriticalSurface.norm_le _ (T.norm_β_lt hs').le).trans
    (inv_le_one_of_one_le₀ (one_le_pow₀ hE1.le))
  have htail : ‖ofRealVec (Fin.tail T.t₀)‖ ≤ cutLength (m + 1) p := by
    rw [norm_ofRealVec]
    exact (pi_norm_le_iff_of_nonneg hE.le).2 fun j => (norm_le_pi_norm T.t₀ j.succ).trans ht
  have h0 : ‖(T.t₀ 0 : ℂ)‖ ≤ cutLength (m + 1) p :=
    (Complex.norm_real _).trans_le ((norm_le_pi_norm T.t₀ 0).trans ht)
  have h1 : ‖∑ j : Fin m, (T.t₀ j.succ : ℂ) * s j‖ ≤ m * (cutLength (m + 1) p * 4) :=
    (norm_sum_mul_le (ofRealVec (Fin.tail T.t₀)) s).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul htail hsn (norm_nonneg _) hE.le) (Nat.cast_nonneg m))
  have h2 : ‖∑ j, T.β s j * s j‖ ≤ m * (1 * 4) :=
    (norm_sum_mul_le (T.β s) s).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hβ hsn (norm_nonneg _) zero_le_one) (Nat.cast_nonneg m))
  have hdim := six_mul_dim_le_cutLength T.isCriticalSurface.one_le hl
  push_cast at hdim
  have hm : (0 : ℝ) ≤ m * (cutLength (m + 1) p - 1) :=
    mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.2 hE1.le)
  calc ‖T.complexRate s‖ ≤ cutLength (m + 1) p + m * (cutLength (m + 1) p * 4) + 1 +
        m * (1 * 4) := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add h0 h1)) hR)) h2)
    _ ≤ 8 * (m + 1) * cutLength (m + 1) p := by linarith
    _ ≤ 2 * cutLength (m + 1) p * cutLength (m + 1) p :=
        mul_le_mul_of_nonneg_right (by linarith) hE.le
    _ = 2 * cutLength (m + 1) p ^ 2 := by ring
    _ ≤ cutLength (m + 1) p ^ 3 := mul_cutLength_pow_le hl (by norm_num) le_rfl

/-- **The gradient of the extension of the rate** is the vector of the last coordinates of the
tilt. -/
theorem fderiv_complexRate {s : Fin m → ℂ}
    (hs : s ∈ ball (ofRealVec s₀) (cutLength (m + 1) p ^ 59)⁻¹) (v : Fin m → ℂ) :
    fderiv ℂ T.complexRate s v = ∑ j : Fin m, ((T.t₀ j.succ : ℂ) + T.β s j) * v j := by
  have hs' := Metric.ball_subset_closedBall hs
  have hβ := (T.differentiableAt_β hs).hasFDerivAt
  have hR := (((T.isCriticalSurface.contDiffAt (T.norm_β_lt hs')).differentiableAt
    (by simp)).hasFDerivAt).comp s hβ
  have hlin := (HasFDerivAt.fun_sum (u := Finset.univ) fun (j : Fin m) _ =>
    (hasFDerivAt_apply (𝕜 := ℂ) j s).const_mul (T.t₀ j.succ : ℂ)).const_add (T.t₀ 0 : ℂ)
  have hdot := HasFDerivAt.fun_sum (u := Finset.univ) fun (j : Fin m) _ =>
    (hasFDerivAt_pi'.1 hβ j).fun_mul (hasFDerivAt_apply (𝕜 := ℂ) j s)
  have h1 := congrArg (fun L : (Fin m → ℂ) →L[ℂ] ℂ => L v) ((hlin.fun_add hR).fun_add hdot).fderiv
  change fderiv ℂ T.complexRate s v = _ at h1
  simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, sum_add_distrib] at h1
  rw [h1, T.fderiv_R_β s hs']
  simp only [add_mul, sum_add_distrib]
  ring

/-- **The second derivative of the extension of the rate** in terms of the derivative of the slope
map. -/
theorem iteratedFDeriv_two_complexRate {s : Fin m → ℂ}
    (hs : s ∈ ball (ofRealVec s₀) (cutLength (m + 1) p ^ 59)⁻¹) (v w : Fin m → ℂ) :
    iteratedFDeriv ℂ 2 T.complexRate s ![v, w] = ∑ j, fderiv ℂ T.β s v j * w j := by
  have hβ := (T.differentiableAt_β hs).hasFDerivAt
  have hΞ := (((T.contDiffOn_complexRate.contDiffAt (isOpen_ball.mem_nhds hs)).fderiv_right
    (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have h1 := (ContinuousLinearMap.apply ℂ ℂ w).hasFDerivAt.comp s hΞ
  have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun (j : Fin m) _ =>
    ((hasFDerivAt_pi'.1 hβ j).const_add (T.t₀ j.succ : ℂ)).mul_const (w j)
  have heq : (ContinuousLinearMap.apply ℂ ℂ w ∘ fderiv ℂ T.complexRate) =ᶠ[nhds s]
      fun u => ∑ j : Fin m, ((T.t₀ j.succ : ℂ) + T.β u j) * w j := by
    filter_upwards [isOpen_ball.mem_nhds hs] with u hu
    exact T.fderiv_complexRate hu w
  rw [iteratedFDeriv_two_apply]
  refine (congrArg (fun L : (Fin m → ℂ) →L[ℂ] ℂ => L v)
    (h1.unique (h2.congr_of_eventuallyEq heq))).trans ?_
  simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]

/-! ### The real rate -/

/-- The extension of the rate is analytic at the real points of the patch. -/
theorem contDiffAt_complexRate {s : Fin m → ℝ} (hs : s ∈ ball s₀ (cutLength (m + 1) p ^ 130)⁻¹) :
    ContDiffAt ℂ ⊤ T.complexRate (ofRealVec s) :=
  T.contDiffOn_complexRate.contDiffAt
    (isOpen_ball.mem_nhds (T.ball_subset_ball (ofRealVec_mem_ball_iff.2 hs)))

/-- The local tilt depends analytically on the slope. -/
theorem tLoc_smooth : ContDiffOn ℝ ⊤ T.tLoc (ball s₀ (cutLength (m + 1) p ^ 130)⁻¹) := by
  have hβ : ContDiffOn ℝ ⊤ (fun u => T.β (ofRealVec u)) (ball s₀ (cutLength (m + 1) p ^ 130)⁻¹) :=
    (T.β_smooth.restrict_scalars ℝ).comp (ofRealVecCLM m).contDiff.contDiffOn fun u hu =>
      ofRealVec_mem_ball_iff.2 hu
  have hR := (T.R_smooth.restrict_scalars ℝ).comp hβ fun u hu => mem_ball_zero_iff.2
    (T.norm_β_lt (T.ball_subset_closedBall (ofRealVec_mem_ball_iff.2 hu)))
  refine contDiffOn_const.add (contDiffOn_pi.2 fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Complex.reCLM.contDiff.comp_contDiffOn hR
  · exact Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_pi.1 hβ j)

/-- **The gradient of the local rate** is the vector of the last coordinates of the local tilt. -/
theorem fderiv_rate : ∀ s' ∈ ball s₀ (cutLength (m + 1) p ^ 130)⁻¹, ∀ h : Fin m → ℝ,
    fderiv ℝ (fun u : Fin m → ℝ =>
        ∑ i, T.tLoc u i * (Fin.cons (1 : ℝ) u : Fin (m + 1) → ℝ) i) s' h =
      ∑ j : Fin m, T.tLoc s' j.succ * h j := fun s' hs' h => by
  simp only [T.sum_tLoc_mul_eq]
  rw [fderiv_re_ofRealVec ((T.contDiffAt_complexRate hs').differentiableAt (by simp)),
    T.fderiv_complexRate (T.ball_subset_ball (ofRealVec_mem_ball_iff.2 hs')), Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [ofRealVec_apply, Complex.re_mul_ofReal, Complex.add_re, Complex.ofReal_re]
  rfl

/-- **The derivatives of the local rate** up to the order three are at most `patchScale m p`. -/
theorem rate_iteratedFDeriv_le : ∀ s' ∈ ball s₀ (cutLength (m + 1) p ^ 130)⁻¹, ∀ k ≤ 3,
    ‖iteratedFDeriv ℝ k (fun u : Fin m → ℝ =>
        ∑ i, T.tLoc u i * (Fin.cons (1 : ℝ) u : Fin (m + 1) → ℝ) i) s'‖ ≤ patchScale m p := by
  intro s' hs' k hk
  have hl := T.rate_pos
  have hE := cutLength_pos (m + 1) p
  have hr : 0 < (cutLength (m + 1) p ^ 59)⁻¹ := by positivity
  have hsub : closedBall (ofRealVec s') ((cutLength (m + 1) p ^ 59)⁻¹ / 2) ⊆
      ball (ofRealVec s₀) (cutLength (m + 1) p ^ 59)⁻¹ := by
    refine closedBall_subset_ball' ?_
    have h1 := mem_ball.1 (ofRealVec_mem_ball_iff.2 hs')
    have h2 := mul_inv_cutLength_pow_le_inv (c := 2) hl (by norm_num)
      (show 59 + 1 ≤ 130 by omega)
    linarith
  simp only [T.sum_tLoc_mul_eq]
  refine (norm_iteratedFDeriv_re_ofRealVec_le (T.contDiffAt_complexRate hs') (by simp)).trans
    ((norm_iteratedFDeriv_le_of_contDiffOn (half_pos hr) (by positivity)
      ((T.contDiffOn_complexRate.mono hsub).of_le (by simp))
      fun s hs => T.norm_complexRate_le (hsub hs)).trans ?_)
  have hconst : (k : ℝ) ^ k * 2 ^ k ≤ 27 * 8 := by interval_cases k <;> norm_num
  calc (k : ℝ) ^ k * cutLength (m + 1) p ^ 3 / ((cutLength (m + 1) p ^ 59)⁻¹ / 2) ^ k
      = (k : ℝ) ^ k * 2 ^ k * cutLength (m + 1) p ^ (3 + 59 * k) := by
        rw [div_pow, inv_pow, pow_add, pow_mul]
        field_simp
    _ ≤ 27 * 8 * cutLength (m + 1) p ^ (3 + 59 * k) :=
        mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = 27 * (8 * cutLength (m + 1) p ^ (3 + 59 * k)) := mul_assoc _ _ _
    _ ≤ 27 * cutLength (m + 1) p ^ (4 + 59 * k) := mul_le_mul_of_nonneg_left
        (mul_cutLength_pow_le hl (by norm_num) (by omega)) (by norm_num)
    _ ≤ cutLength (m + 1) p ^ (5 + 59 * k) :=
        mul_cutLength_pow_le hl (by norm_num) (by omega)
    _ ≤ patchScale m p := cutLength_pow_le_patchScale hl (by omega)

/-- **The base tilt is positive on the directions of the patch.** -/
theorem tiltHeight_pos : ∀ s' ∈ ball s₀ (cutLength (m + 1) p ^ 130)⁻¹,
    0 < ∑ i, T.t₀ i * (Fin.cons (1 : ℝ) s' : Fin (m + 1) → ℝ) i := by
  intro s' hs'
  have hl := T.rate_pos
  have hE := cutLength_pos (m + 1) p
  have hbase : (cutLength (m + 1) p)⁻¹ ≤
      ∑ i, T.t₀ i * (Fin.cons (1 : ℝ) s₀ : Fin (m + 1) → ℝ) i := by
    rw [T.isCriticalSurface.dot_eq]
    have h1 : (1 : ℝ) ≤ ‖(Fin.cons (1 : ℝ) s₀ : Fin (m + 1) → ℝ)‖ := by
      simpa using norm_le_pi_norm (Fin.cons (1 : ℝ) s₀ : Fin (m + 1) → ℝ) 0
    exact (inv_cutLength_le_invCorrLength hl).trans ((le_mul_of_one_le_right hl.le h1).trans
      (invCorrLength_mul_norm_le_decayNorm p _))
  have hdiff : |∑ j : Fin m, T.t₀ j.succ * (s' j - s₀ j)| ≤
      (cutLength (m + 1) p ^ 128)⁻¹ := by
    have hterm : ∀ j ∈ Finset.univ, |T.t₀ j.succ * (s' j - s₀ j)| ≤
        cutLength (m + 1) p * (cutLength (m + 1) p ^ 130)⁻¹ := fun j _ => by
      rw [abs_mul]
      exact mul_le_mul ((T.ht₀.abs_apply_le j.succ).trans (invCorrLength_le_cutLength hl))
        ((norm_le_pi_norm (s' - s₀) j).trans (mem_ball_iff_norm.1 hs').le) (abs_nonneg _) hE.le
    have hm : (m : ℝ) ≤ cutLength (m + 1) p :=
      (Nat.cast_le.2 (Nat.le_succ m)).trans (dim_le_cutLength hl)
    calc |∑ j : Fin m, T.t₀ j.succ * (s' j - s₀ j)|
        ≤ m * (cutLength (m + 1) p * (cutLength (m + 1) p ^ 130)⁻¹) := by
          simpa using (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul univ _ _ hterm)
      _ ≤ cutLength (m + 1) p * (cutLength (m + 1) p * (cutLength (m + 1) p ^ 130)⁻¹) :=
          mul_le_mul_of_nonneg_right hm (by positivity)
      _ = (cutLength (m + 1) p ^ 128)⁻¹ := by field_simp
  have hlt := inv_cutLength_pow_lt hl (show 1 < 128 by omega)
  rw [pow_one] at hlt
  rw [Fin.sum_univ_succ] at hbase ⊢
  simp only [Fin.cons_zero, Fin.cons_succ, mul_sub, sum_sub_distrib] at hbase hdiff ⊢
  linarith [(abs_le.1 hdiff).1]

end TiltSurfaceData

end Percolation.Expansion
