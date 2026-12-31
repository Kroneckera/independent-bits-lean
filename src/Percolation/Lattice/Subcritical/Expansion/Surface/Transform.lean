/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.Tilt.Coercivity
public import Percolation.Tools.Analysis.Complex.CauchyEstimates

/-!
# The transforms of the renewal kernels near a supporting tilt

Outline: `GUIDE.md` §12.14a. Let `t₀` be a tilt that supports the decay norm at `(1, s₀)`, where
`‖s₀‖ ≤ 3`, and let `E = cutLength (m + 1) p`. The Laplace transform `F` of the kernel of one step
and the product `G` of the transforms of the two end pieces are holomorphic on the tube of radius
`3 / E ^ 2`. This file collects their bounds: the values and the derivatives on the tube, and the
first and second derivative of `F` at the origin, where `F = 1`.

* `Percolation.Expansion.stepTransform`, `Percolation.Expansion.endTransform`: `F` and `G`.
* `Percolation.Expansion.stepDrift`: the first coordinate `γ` of the mean of one step.
* `Percolation.Expansion.IsSlopeTilt`: the assumptions on `p`, `s₀` and `t₀`.
* `Percolation.Expansion.IsSlopeTilt.fderiv_stepTransform_zero`: `DF(0) (z, b) = γ (z + s₀ · b)`.
* `Percolation.Expansion.IsSlopeTilt.le_re_hessian_stepTransform_zero`,
  `Percolation.Expansion.IsSlopeTilt.le_re_one_sub_stepTransform`: convexity and aperiodicity.
-/

@[expose] public section

open Finset Metric Set

namespace Percolation.Expansion

open Percolation.Lattice

variable {m : ℕ} {p : unitInterval}

/-- A constant factor at most `100` is absorbed by one power of the renewal scale. -/
theorem mul_cutLength_pow_le (hl : 0 < invCorrLength (m + 1) p) {c : ℝ} (hc : c ≤ 100) {a b : ℕ}
    (hab : a + 1 ≤ b) : c * cutLength (m + 1) p ^ a ≤ cutLength (m + 1) p ^ b := by
  have hE := cutLength_pos (m + 1) p
  calc c * cutLength (m + 1) p ^ a ≤ cutLength (m + 1) p * cutLength (m + 1) p ^ a :=
        mul_le_mul_of_nonneg_right (hc.trans (one_hundred_le_cutLength hl)) (by positivity)
    _ = cutLength (m + 1) p ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ cutLength (m + 1) p ^ b := pow_le_pow_right₀ (one_lt_cutLength hl).le hab

/-! ### The two transforms -/

section Transforms

variable {d : ℕ}

/-- The Laplace transform `F` of the kernel of one renewal step. -/
noncomputable def stepTransform (p : unitInterval) (t : Fin d → ℝ) : (Fin d → ℂ) → ℂ :=
  laplaceShift (renewalStep p t true)

/-- The product `G` of the Laplace transforms of the two end pieces of a cluster. -/
noncomputable def endTransform (p : unitInterval) (t : Fin d → ℝ) (ζ : Fin d → ℂ) : ℂ :=
  laplaceShift (renewalStep p t false) ζ * laplaceShift (tilted t ((tiltHeight t).direct p true)) ζ

/-- The defining formula of `Percolation.Expansion.stepTransform`. -/
theorem stepTransform_def (p : unitInterval) (t : Fin d → ℝ) :
    stepTransform p t = laplaceShift (renewalStep p t true) :=
  rfl

/-- The defining formula of `Percolation.Expansion.endTransform`. -/
theorem endTransform_apply (p : unitInterval) (t : Fin d → ℝ) (ζ : Fin d → ℂ) :
    endTransform p t ζ = laplaceShift (renewalStep p t false) ζ *
      laplaceShift (tilted t ((tiltHeight t).direct p true)) ζ :=
  rfl

/-- The transform `F` commutes with conjugation. -/
theorem stepTransform_star (p : unitInterval) (t : Fin d → ℝ) (ζ : Fin d → ℂ) :
    stepTransform p t (star ζ) = star (stepTransform p t ζ) :=
  laplaceShift_star _ ζ

/-- The transform `G` commutes with conjugation. -/
theorem endTransform_star (p : unitInterval) (t : Fin d → ℝ) (ζ : Fin d → ℂ) :
    endTransform p t (star ζ) = star (endTransform p t ζ) := by
  rw [endTransform, endTransform, laplaceShift_star, laplaceShift_star, star_mul']

end Transforms

/-- The first coordinate `γ` of the mean of one renewal step. -/
noncomputable def stepDrift (p : unitInterval) (t : Fin (m + 1) → ℝ) : ℝ :=
  ∑' y : Site (m + 1), (y 0 : ℝ) * renewalStep p t true y

/-- **The setting of the local analysis**: below criticality, in dimension at least two, the tilt
`t₀` lies in the Wulff shape and attains the decay norm at `(1, s₀)`, where `‖s₀‖ ≤ 3`. -/
structure IsSlopeTilt (p : unitInterval) (s₀ : Fin m → ℝ) (t₀ : Fin (m + 1) → ℝ) : Prop where
  /-- The dimension is at least two. -/
  one_le : 1 ≤ m
  /-- The bias is subcritical and positive. -/
  rate_pos : 0 < invCorrLength (m + 1) p
  /-- The slope lies in a fixed ball. -/
  norm_slope_le : ‖s₀‖ ≤ 3
  /-- The tilt lies in the Wulff shape. -/
  isSupportingTilt : IsSupportingTilt p 0 t₀
  /-- The tilt attains the decay norm at the direction `(1, s₀)`. -/
  dot_eq : ∑ i, t₀ i * (Fin.cons 1 s₀ : Fin (m + 1) → ℝ) i = decayNorm p (Fin.cons 1 s₀)

/-- Every slope of the ball has a supporting tilt. -/
theorem exists_isSlopeTilt (hm : 1 ≤ m) (hl : 0 < invCorrLength (m + 1) p) {s₀ : Fin m → ℝ}
    (hs₀ : ‖s₀‖ ≤ 3) : ∃ t₀, IsSlopeTilt p s₀ t₀ := by
  obtain ⟨t₀, ht₀, h⟩ := exists_mem_wulffShape_dot_eq p (Fin.cons 1 s₀)
  exact ⟨t₀, hm, hl, hs₀, mem_wulffShape_iff_isSupportingTilt_zero.1 ht₀, h⟩

namespace IsSlopeTilt

variable {s₀ : Fin m → ℝ} {t₀ : Fin (m + 1) → ℝ} (h : IsSlopeTilt p s₀ t₀)
include h

/-- The lower bound of the norm of the tilt that the renewal estimates need. -/
theorem le_mul_norm : invCorrLength (m + 1) p ≤ ((m + 1 : ℕ) : ℝ) * ‖t₀‖ :=
  invCorrLength_le_mul_norm_of_dot_eq (cons_one_ne_zero s₀) h.dot_eq

/-- The radius `3 / E ^ 2` is admissible for the Laplace transforms. -/
theorem tube_radius_le :
    2 * ((m + 1 : ℕ) : ℝ) * (3 * (cutLength (m + 1) p ^ 2)⁻¹) ≤ (cutLength (m + 1) p)⁻¹ := by
  have hE := cutLength_pos (m + 1) p
  calc 2 * ((m + 1 : ℕ) : ℝ) * (3 * (cutLength (m + 1) p ^ 2)⁻¹)
      = 6 * ((m + 1 : ℕ) : ℝ) * (cutLength (m + 1) p ^ 2)⁻¹ := by ring
    _ ≤ cutLength (m + 1) p * (cutLength (m + 1) p ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right (six_mul_dim_le_cutLength h.one_le h.rate_pos) (by positivity)
    _ = (cutLength (m + 1) p)⁻¹ := by field_simp

/-- The kernels of one step have an exponential moment. -/
theorem summable_step (c : Bool) : Summable fun y : Site (m + 1) =>
    Real.exp (supNorm y / cutLength (m + 1) p) * |renewalStep p t₀ c y| :=
  h.isSupportingTilt.summable_exp_mul_abs_renewalStep h.rate_pos h.le_mul_norm c

/-- The kernel of the last piece has an exponential moment. -/
theorem summable_direct : Summable fun y : Site (m + 1) =>
    Real.exp (supNorm y / cutLength (m + 1) p) *
      |tilted t₀ ((tiltHeight t₀).direct p true) y| := by
  simpa only [abs_of_nonneg (tilted_nonneg t₀ _ _)] using
    h.isSupportingTilt.summable_exp_mul_tilted_direct h.rate_pos h.le_mul_norm true

/-! ### Bounds on the tube -/

/-- The transform `F` is analytic on the tube of radius `3 / E ^ 2`. -/
theorem contDiffAt_stepTransform {ζ : Fin (m + 1) → ℂ}
    (hζ : ζ ∈ laplaceTube (m + 1) (3 * (cutLength (m + 1) p ^ 2)⁻¹)) :
    ContDiffAt ℂ ⊤ (stepTransform p t₀) ζ :=
  contDiffAt_laplaceShift (cutLength_pos (m + 1) p) h.tube_radius_le (h.summable_step true) hζ

/-- The transform `G` is analytic on the tube of radius `3 / E ^ 2`. -/
theorem contDiffAt_endTransform {ζ : Fin (m + 1) → ℂ}
    (hζ : ζ ∈ laplaceTube (m + 1) (3 * (cutLength (m + 1) p ^ 2)⁻¹)) :
    ContDiffAt ℂ ⊤ (endTransform p t₀) ζ :=
  (contDiffAt_laplaceShift (cutLength_pos (m + 1) p) h.tube_radius_le (h.summable_step false)
    hζ).mul (contDiffAt_laplaceShift (cutLength_pos (m + 1) p) h.tube_radius_le h.summable_direct
      hζ)

/-- The transforms of the kernels of one step are at most `E ^ 2` on the closed tube. -/
private theorem norm_laplaceShift_renewalStep_le (c : Bool) {ζ : Fin (m + 1) → ℂ}
    (hζ : ζ ∈ closedLaplaceTube (m + 1) (3 * (cutLength (m + 1) p ^ 2)⁻¹)) :
    ‖laplaceShift (renewalStep p t₀ c) ζ‖ ≤ cutLength (m + 1) p ^ 2 := by
  refine norm_laplaceShift_le (cutLength_pos (m + 1) p) h.tube_radius_le (h.summable_step c) ?_ hζ
  simp only [abs_of_nonneg (renewalStep_nonneg p t₀ c _)]
  exact (h.isSupportingTilt.tsum_exp_mul_renewalStep_le h.rate_pos h.le_mul_norm c).trans
    (stepLength_le_cutLength_sq h.rate_pos)

/-- The transform `F` is at most `E ^ 2` on the closed tube. -/
theorem norm_stepTransform_le {ζ : Fin (m + 1) → ℂ}
    (hζ : ζ ∈ closedLaplaceTube (m + 1) (3 * (cutLength (m + 1) p ^ 2)⁻¹)) :
    ‖stepTransform p t₀ ζ‖ ≤ cutLength (m + 1) p ^ 2 :=
  h.norm_laplaceShift_renewalStep_le true hζ

/-- The transform `G` is at most `E ^ 3` on the closed tube. -/
theorem norm_endTransform_le {ζ : Fin (m + 1) → ℂ}
    (hζ : ζ ∈ closedLaplaceTube (m + 1) (3 * (cutLength (m + 1) p ^ 2)⁻¹)) :
    ‖endTransform p t₀ ζ‖ ≤ cutLength (m + 1) p ^ 3 := by
  have hdirect : ‖laplaceShift (tilted t₀ ((tiltHeight t₀).direct p true)) ζ‖ ≤
      cutLength (m + 1) p := by
    refine norm_laplaceShift_le (cutLength_pos (m + 1) p) h.tube_radius_le h.summable_direct ?_ hζ
    simp only [abs_of_nonneg (tilted_nonneg t₀ _ _)]
    exact h.isSupportingTilt.tsum_exp_mul_tilted_direct_le h.rate_pos h.le_mul_norm true
  rw [endTransform, norm_mul, pow_succ]
  exact mul_le_mul (h.norm_laplaceShift_renewalStep_le false hζ) hdirect (norm_nonneg _)
    (by positivity)

omit h in
/-- The closed ball of radius `1 / E ^ 2` around a point of the closed tube of radius `1 / E ^ 2`
lies in the tube of radius `3 / E ^ 2`. -/
theorem mem_laplaceTube_of_mem_closedBall {ζ w : Fin (m + 1) → ℂ}
    (hζ : ζ ∈ closedLaplaceTube (m + 1) (cutLength (m + 1) p ^ 2)⁻¹)
    (hw : w ∈ closedBall ζ (cutLength (m + 1) p ^ 2)⁻¹) :
    w ∈ laplaceTube (m + 1) (3 * (cutLength (m + 1) p ^ 2)⁻¹) := fun i => by
  have hr : 0 < (cutLength (m + 1) p ^ 2)⁻¹ := inv_pos.2 (pow_pos (cutLength_pos _ p) 2)
  have h1 : |(w i).re - (ζ i).re| ≤ (cutLength (m + 1) p ^ 2)⁻¹ :=
    (Complex.abs_re_le_norm (w i - ζ i)).trans
      ((norm_le_pi_norm (w - ζ) i).trans (mem_closedBall_iff_norm.1 hw))
  have h2 := abs_add_le ((w i).re - (ζ i).re) (ζ i).re
  rw [sub_add_cancel] at h2
  linarith [hζ i]

/-- The derivative of `F` is at most `E ^ 4` on the closed tube of radius `1 / E ^ 2`. -/
theorem norm_fderiv_stepTransform_le {ζ : Fin (m + 1) → ℂ}
    (hζ : ζ ∈ closedLaplaceTube (m + 1) (cutLength (m + 1) p ^ 2)⁻¹) :
    ‖fderiv ℂ (stepTransform p t₀) ζ‖ ≤ cutLength (m + 1) p ^ 4 := by
  have hE := cutLength_pos (m + 1) p
  refine (norm_fderiv_le_of_differentiableOn (inv_pos.2 (pow_pos hE 2)) (by positivity)
    (fun w hw => ((h.contDiffAt_stepTransform (mem_laplaceTube_of_mem_closedBall hζ
      hw)).differentiableAt (by simp)).differentiableWithinAt) fun w hw =>
      h.norm_stepTransform_le (laplaceTube_subset_closedLaplaceTube _ _
        (mem_laplaceTube_of_mem_closedBall hζ hw))).trans_eq ?_
  rw [div_inv_eq_mul]
  ring

/-- The second derivative of `F` is at most `E ^ 7` on the closed tube of radius `1 / E ^ 2`. -/
theorem norm_iteratedFDeriv_two_stepTransform_le {ζ : Fin (m + 1) → ℂ}
    (hζ : ζ ∈ closedLaplaceTube (m + 1) (cutLength (m + 1) p ^ 2)⁻¹) :
    ‖iteratedFDeriv ℂ 2 (stepTransform p t₀) ζ‖ ≤ cutLength (m + 1) p ^ 7 := by
  have hE := cutLength_pos (m + 1) p
  refine (norm_iteratedFDeriv_two_le_of_contDiffOn (inv_pos.2 (pow_pos hE 2)) (by positivity)
    (fun w hw => ((h.contDiffAt_stepTransform (mem_laplaceTube_of_mem_closedBall hζ
      hw)).of_le (by simp)).contDiffWithinAt) fun w hw =>
      h.norm_stepTransform_le (laplaceTube_subset_closedLaplaceTube _ _
        (mem_laplaceTube_of_mem_closedBall hζ hw))).trans ?_
  calc 4 * cutLength (m + 1) p ^ 2 / (cutLength (m + 1) p ^ 2)⁻¹ ^ 2
      = 4 * cutLength (m + 1) p ^ 6 := by rw [inv_pow, div_inv_eq_mul]; ring
    _ ≤ cutLength (m + 1) p ^ 7 := mul_cutLength_pow_le h.rate_pos (by norm_num) le_rfl

/-- The derivative of `G` is at most `E ^ 5` on the closed tube of radius `1 / E ^ 2`. -/
theorem norm_fderiv_endTransform_le {ζ : Fin (m + 1) → ℂ}
    (hζ : ζ ∈ closedLaplaceTube (m + 1) (cutLength (m + 1) p ^ 2)⁻¹) :
    ‖fderiv ℂ (endTransform p t₀) ζ‖ ≤ cutLength (m + 1) p ^ 5 := by
  have hE := cutLength_pos (m + 1) p
  refine (norm_fderiv_le_of_differentiableOn (inv_pos.2 (pow_pos hE 2)) (by positivity)
    (fun w hw => ((h.contDiffAt_endTransform (mem_laplaceTube_of_mem_closedBall hζ
      hw)).differentiableAt (by simp)).differentiableWithinAt) fun w hw =>
      h.norm_endTransform_le (laplaceTube_subset_closedLaplaceTube _ _
        (mem_laplaceTube_of_mem_closedBall hζ hw))).trans_eq ?_
  rw [div_inv_eq_mul]
  ring

/-! ### The origin -/

omit h in
/-- The origin lies in the tube. -/
theorem zero_mem_laplaceTube :
    (0 : Fin (m + 1) → ℂ) ∈ laplaceTube (m + 1) (3 * (cutLength (m + 1) p ^ 2)⁻¹) := fun _ => by
  have := cutLength_pos (m + 1) p
  simp only [Pi.zero_apply, Complex.zero_re, abs_zero]
  positivity

/-- **Criticality**: `F(0) = 1`. -/
theorem stepTransform_zero : stepTransform p t₀ 0 = 1 := by
  rw [stepTransform, laplaceShift_zero, h.isSupportingTilt.tsum_renewalStep_eq_one h.rate_pos
    (cons_one_ne_zero s₀) h.dot_eq, Complex.ofReal_one]

/-- The weight of the detours in the coercivity estimates is at least `1 / E`. -/
theorem inv_cutLength_le_pow_mul :
    (cutLength (m + 1) p)⁻¹ ≤ (p : ℝ) ^ 3 * (1 - p) ^ (6 * (m + 1)) := by
  have hp0 : (0 : ℝ) < p := pos_of_invCorrLength_pos h.rate_pos
  have hp1 : (0 : ℝ) < 1 - p := sub_pos.2 (lt_one_of_invCorrLength_pos h.rate_pos)
  exact inv_le_of_inv_le₀ (by positivity) (inv_p_one_sub_le_cutLength h.rate_pos)

/-- The value `G(0)` is at least `1 / E`: each end piece may be a single bond of height one. -/
theorem inv_cutLength_le_re_endTransform_zero :
    (cutLength (m + 1) p)⁻¹ ≤ (endTransform p t₀ 0).re := by
  have hl := h.rate_pos
  have hp1 := lt_one_of_invCorrLength_pos hl
  have hq : (0 : ℝ) < 1 - p := sub_pos.2 hp1
  have hp0 : (0 : ℝ) < p := pos_of_invCorrLength_pos hl
  have hE : ∀ y : Site (m + 1), 1 ≤ Real.exp (supNorm y / cutLength (m + 1) p) := fun y =>
    one_le_cutWeight p y
  obtain ⟨i, σ, hi⟩ :=
    exists_hasAxis_tiltHeight (ne_zero_of_invCorrLength_le_mul_norm hl h.le_mul_norm)
  have h1 : (p : ℝ) * (1 - p) ^ (2 * (m + 1)) ≤ ∑' y, renewalStep p t₀ false y :=
    (le_renewalStep_step hp1 hi false).trans
      ((h.isSupportingTilt.summable_renewalStep hl h.le_mul_norm false).le_tsum _
        fun y _ => renewalStep_nonneg p t₀ false y)
  have h2 : (p : ℝ) * (1 - p) ^ (4 * (m + 1)) ≤
      ∑' y, tilted t₀ ((tiltHeight t₀).direct p true) y := by
    have hs : Summable fun y => tilted t₀ ((tiltHeight t₀).direct p true) y :=
      (h.isSupportingTilt.summable_exp_mul_tilted_direct hl h.le_mul_norm true).of_nonneg_of_le
        (tilted_nonneg t₀ _) fun y => le_mul_of_one_le_left (tilted_nonneg t₀ _ y) (hE y)
    refine le_trans ?_ (hs.le_tsum ((σ : ℤ) • step i) fun y _ => tilted_nonneg t₀ _ y)
    have h3 :=
      (le_renewalStep_step hp1 hi true).trans (renewalStep_le_mul_tilted_direct p t₀ true _)
    rw [le_inv_mul_iff₀ (pow_pos hq _)] at h3
    exact (by ring : (p : ℝ) * (1 - p) ^ (4 * (m + 1)) =
      (1 - p) ^ (2 * (m + 1)) * (p * (1 - p) ^ (2 * (m + 1)))).trans_le h3
  rw [endTransform, laplaceShift_zero, laplaceShift_zero, ← Complex.ofReal_mul, Complex.ofReal_re]
  calc (cutLength (m + 1) p)⁻¹ ≤ (p : ℝ) ^ 3 * (1 - p) ^ (6 * (m + 1)) :=
        h.inv_cutLength_le_pow_mul
    _ ≤ (p : ℝ) ^ 2 * (1 - p) ^ (6 * (m + 1)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p.property.1 p.property.2 (by omega))
          (by positivity)
    _ = (p * (1 - p) ^ (2 * (m + 1))) * (p * (1 - p) ^ (4 * (m + 1))) := by ring
    _ ≤ _ := mul_le_mul h1 h2 (by positivity)
        (tsum_nonneg fun y => renewalStep_nonneg p t₀ false y)

/-- The mean of one step is `γ (1, s₀)` with `1 / E ^ 2 ≤ γ ≤ E ^ 3`. -/
private theorem stepDrift_props :
    (∀ i, ∑' y : Site (m + 1), (y i : ℝ) * renewalStep p t₀ true y =
      stepDrift p t₀ * (Fin.cons 1 s₀ : Fin (m + 1) → ℝ) i) ∧
      (cutLength (m + 1) p ^ 2)⁻¹ ≤ stepDrift p t₀ ∧
      stepDrift p t₀ ≤ cutLength (m + 1) p ^ 3 := by
  have hl := h.rate_pos
  have hE := cutLength_pos (m + 1) p
  have hq : (0 : ℝ) < 1 - p := sub_pos.2 (lt_one_of_invCorrLength_pos hl)
  obtain ⟨γ, hγ, hlo, hhi⟩ := h.isSupportingTilt.exists_tsum_mul_renewalStep_eq hl h.dot_eq
    (i₀ := 0) (Fin.cons_zero _ _)
  have hγ0 : γ = stepDrift p t₀ := by
    rw [stepDrift, hγ 0, Fin.cons_zero, mul_one]
  subst hγ0
  refine ⟨hγ, le_trans ?_ hlo, hhi.trans ?_⟩
  · have hnum : (cutLength (m + 1) p)⁻¹ ≤ (p : ℝ) * (1 - p) ^ (2 * (m + 1)) :=
      h.inv_cutLength_le_pow_mul.trans (mul_le_mul
        (pow_le_of_le_one p.property.1 p.property.2 three_ne_zero)
        (pow_le_pow_of_le_one hq.le (sub_le_self 1 p.property.1) (by omega)) (by positivity)
        p.property.1)
    have hd : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ h.one_le
    have hv : ‖(Fin.cons 1 s₀ : Fin (m + 1) → ℝ)‖ ≤ ((m + 1 : ℕ) : ℝ) ^ 4 :=
      (norm_cons_le_iff (by positivity)).2
        ⟨norm_one.trans_le (one_le_pow₀ (one_le_two.trans hd)), h.norm_slope_le.trans
          ((by norm_num : (3 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ zero_le_two hd 4))⟩
    have hden : ((m + 1 : ℕ) : ℝ) ^ 2 * ‖(Fin.cons 1 s₀ : Fin (m + 1) → ℝ)‖ ≤
        cutLength (m + 1) p :=
      calc ((m + 1 : ℕ) : ℝ) ^ 2 * ‖(Fin.cons 1 s₀ : Fin (m + 1) → ℝ)‖
          ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_left hv (by positivity)
        _ = ((m + 1 : ℕ) : ℝ) ^ 6 := by ring
        _ ≤ cutLength (m + 1) p := dim_pow_six_le_cutLength hl
    calc (cutLength (m + 1) p ^ 2)⁻¹ = (cutLength (m + 1) p)⁻¹ / cutLength (m + 1) p := by
          field_simp
      _ ≤ _ := div_le_div₀ ((inv_nonneg.2 hE.le).trans hnum) hnum
          (mul_pos (by positivity) (norm_pos_iff.2 (cons_one_ne_zero s₀))) hden
  · calc cutLength (m + 1) p * stepLength (m + 1) p
        ≤ cutLength (m + 1) p * cutLength (m + 1) p ^ 2 :=
          mul_le_mul_of_nonneg_left (stepLength_le_cutLength_sq hl) hE.le
      _ = cutLength (m + 1) p ^ 3 := by ring

/-- The lower bound `1 / E ^ 2` for the drift. -/
theorem inv_le_stepDrift : (cutLength (m + 1) p ^ 2)⁻¹ ≤ stepDrift p t₀ :=
  h.stepDrift_props.2.1

/-- The upper bound `E ^ 3` for the drift. -/
theorem stepDrift_le : stepDrift p t₀ ≤ cutLength (m + 1) p ^ 3 :=
  h.stepDrift_props.2.2

/-- The drift is positive. -/
theorem stepDrift_pos : 0 < stepDrift p t₀ :=
  (inv_pos.2 (pow_pos (cutLength_pos (m + 1) p) 2)).trans_le h.inv_le_stepDrift

/-- **The gradient of `F` at the origin** is `γ (1, s₀)`. -/
theorem fderiv_stepTransform_zero (z : ℂ) (b : Fin m → ℂ) :
    fderiv ℂ (stepTransform p t₀) 0 (Fin.cons z b) =
      stepDrift p t₀ * (z + ∑ j, (s₀ j : ℂ) * b j) := by
  have hcoord : ∀ i, ∑' y : Site (m + 1), (renewalStep p t₀ true y : ℂ) *
      ((Fin.cons z b : Fin (m + 1) → ℂ) i * (y i : ℂ)) = (Fin.cons z b : Fin (m + 1) → ℂ) i *
        (stepDrift p t₀ * ((Fin.cons 1 s₀ : Fin (m + 1) → ℝ) i : ℂ)) := fun i => by
    rw [← Complex.ofReal_mul, ← h.stepDrift_props.1 i, Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun y => ?_
    push_cast
    ring
  have hs : ∀ i, Summable fun y : Site (m + 1) => (renewalStep p t₀ true y : ℂ) *
      ((Fin.cons z b : Fin (m + 1) → ℂ) i * (y i : ℂ)) := fun i => by
    refine ((Complex.ofRealCLM.summable (summable_apply_mul (cutLength_pos (m + 1) p)
      (h.summable_step true) i)).mul_left ((Fin.cons z b : Fin (m + 1) → ℂ) i)).congr fun y => ?_
    simp only [Complex.ofRealCLM_apply]
    push_cast
    ring
  rw [stepTransform, fderiv_laplaceShift (cutLength_pos (m + 1) p) h.tube_radius_le
    (h.summable_step true) (laplaceTube_subset_closedLaplaceTube _ _ zero_mem_laplaceTube)]
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, Complex.exp_zero, mul_one, mul_sum]
  rw [Summable.tsum_finsetSum fun i _ => hs i, sum_congr rfl fun i _ => hcoord i,
    Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Complex.ofReal_one, mul_one, mul_add, mul_sum]
  exact congrArg₂ (· + ·) (mul_comm _ _) (sum_congr rfl fun j _ => by ring)

/-- **Strict convexity of `F` at the origin** in real directions. -/
theorem le_re_hessian_stepTransform_zero (u : Fin (m + 1) → ℝ) :
    (cutLength (m + 1) p ^ 2)⁻¹ * ∑ i, u i ^ 2 ≤
      (iteratedFDeriv ℂ 2 (stepTransform p t₀) 0 ![ofRealVec u, ofRealVec u]).re := by
  have hE := cutLength_pos (m + 1) p
  have hreal : iteratedFDeriv ℂ 2 (stepTransform p t₀) 0 ![ofRealVec u, ofRealVec u] =
      ((∑' y : Site (m + 1), renewalStep p t₀ true y * (∑ i, u i * (y i : ℝ)) ^ 2 : ℝ) : ℂ) := by
    rw [stepTransform, iteratedFDeriv_laplaceShift hE h.tube_radius_le (h.summable_step true)
      (laplaceTube_subset_closedLaplaceTube _ _ zero_mem_laplaceTube), Complex.ofReal_tsum]
    refine tsum_congr fun y => ?_
    simp [Fin.prod_univ_two, sq]
  have hdim : 5 * ((m + 1 : ℕ) : ℝ) ≤ cutLength (m + 1) p := by
    linarith [six_mul_dim_le_cutLength h.one_le h.rate_pos, Nat.cast_nonneg (α := ℝ) (m + 1)]
  have hcoef : (cutLength (m + 1) p ^ 2)⁻¹ ≤
      (p : ℝ) ^ 3 * (1 - p) ^ (6 * (m + 1)) / (5 * ((m + 1 : ℕ) : ℝ)) :=
    calc (cutLength (m + 1) p ^ 2)⁻¹ = (cutLength (m + 1) p)⁻¹ / cutLength (m + 1) p := by
          field_simp
      _ ≤ _ := div_le_div₀ ((inv_nonneg.2 hE.le).trans h.inv_cutLength_le_pow_mul)
          h.inv_cutLength_le_pow_mul (by positivity) hdim
  rw [hreal, Complex.ofReal_re]
  exact (mul_le_mul_of_nonneg_right hcoef (sum_nonneg fun _ _ => sq_nonneg _)).trans
    (h.isSupportingTilt.mul_sum_sq_le_tsum_renewalStep_mul_sq h.rate_pos h.le_mul_norm u)

/-- **Aperiodicity of `F`**: the real part of `1 - F` on the imaginary directions. -/
theorem le_re_one_sub_stepTransform {θ : Fin (m + 1) → ℝ} (hθ : ∀ i, |θ i| ≤ Real.pi) :
    (cutLength (m + 1) p ^ 3)⁻¹ * ∑ i, θ i ^ 2 ≤
      (1 - stepTransform p t₀ (Complex.I • ofRealVec θ)).re := by
  have hl := h.rate_pos
  have hE := cutLength_pos (m + 1) p
  have hζ : Complex.I • ofRealVec θ ∈
      closedLaplaceTube (m + 1) (3 * (cutLength (m + 1) p ^ 2)⁻¹) := fun i => by
    simp only [Pi.smul_apply, ofRealVec_apply, smul_eq_mul, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, abs_zero]
    positivity
  have hsum := h.isSupportingTilt.summable_renewalStep hl h.le_mul_norm true
  have hterm : ∀ y : Site (m + 1), ((renewalStep p t₀ true y : ℂ) *
      Complex.exp (∑ i, (Complex.I • ofRealVec θ) i * (y i : ℂ))).re =
        renewalStep p t₀ true y * Real.cos (∑ i, θ i * (y i : ℝ)) := fun y => by
    have harg : ∑ i, (Complex.I • ofRealVec θ) i * (y i : ℂ) =
        ((∑ i, θ i * (y i : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, ofRealVec_apply, smul_eq_mul]
      ring
    rw [harg, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hre : (1 - stepTransform p t₀ (Complex.I • ofRealVec θ)).re =
      ∑' y : Site (m + 1), renewalStep p t₀ true y * (1 - Real.cos (∑ i, θ i * (y i : ℝ))) := by
    have hs := (summable_norm_laplaceShift hE h.tube_radius_le (h.summable_step true) hζ).of_norm
    have hcos : Summable fun y : Site (m + 1) =>
        renewalStep p t₀ true y * Real.cos (∑ i, θ i * (y i : ℝ)) :=
      (Complex.hasSum_re hs.hasSum).summable.congr hterm
    calc (1 - stepTransform p t₀ (Complex.I • ofRealVec θ)).re
        = ∑' y : Site (m + 1), renewalStep p t₀ true y -
            ∑' y : Site (m + 1), renewalStep p t₀ true y * Real.cos (∑ i, θ i * (y i : ℝ)) := by
          rw [Complex.sub_re, Complex.one_re, stepTransform, laplaceShift, Complex.re_tsum hs,
            tsum_congr hterm, h.isSupportingTilt.tsum_renewalStep_eq_one hl (cons_one_ne_zero s₀)
              h.dot_eq]
      _ = ∑' y : Site (m + 1), renewalStep p t₀ true y *
            (1 - Real.cos (∑ i, θ i * (y i : ℝ))) := by
          rw [← hsum.tsum_sub hcos]
          exact tsum_congr fun y => (mul_one_sub _ _).symm
  have hpi : 5 * ((m + 1 : ℕ) : ℝ) * Real.pi ^ 2 ≤ 2 * cutLength (m + 1) p ^ 2 := by
    have h16 : Real.pi ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
    calc 5 * ((m + 1 : ℕ) : ℝ) * Real.pi ^ 2
        ≤ 5 * cutLength (m + 1) p * 4 ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (dim_le_cutLength hl) (by norm_num)) h16
            (by positivity) (by positivity)
      _ = 80 * cutLength (m + 1) p ^ 1 := by ring
      _ ≤ cutLength (m + 1) p ^ 2 := mul_cutLength_pow_le hl (by norm_num) le_rfl
      _ ≤ 2 * cutLength (m + 1) p ^ 2 := le_mul_of_one_le_left (by positivity) one_le_two
  have hcoef : (cutLength (m + 1) p ^ 3)⁻¹ ≤ 2 * ((p : ℝ) ^ 3 * (1 - p) ^ (6 * (m + 1))) /
      (5 * ((m + 1 : ℕ) : ℝ) * Real.pi ^ 2) :=
    calc (cutLength (m + 1) p ^ 3)⁻¹
        = 2 * (cutLength (m + 1) p)⁻¹ / (2 * cutLength (m + 1) p ^ 2) := by field_simp
      _ ≤ _ := div_le_div₀ (mul_nonneg zero_le_two ((inv_nonneg.2 hE.le).trans
            h.inv_cutLength_le_pow_mul))
          (mul_le_mul_of_nonneg_left h.inv_cutLength_le_pow_mul zero_le_two) (by positivity) hpi
  rw [hre]
  exact (mul_le_mul_of_nonneg_right hcoef (sum_nonneg fun _ _ => sq_nonneg _)).trans
    (h.isSupportingTilt.mul_sum_sq_le_tsum_renewalStep_mul_one_sub_cos hl h.le_mul_norm hθ)

end IsSlopeTilt

end Percolation.Expansion
