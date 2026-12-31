/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.Surface.Remainder
public import Percolation.Tools.Analysis.Complex.ImplicitFunction

/-!
# The critical surface

Outline: `GUIDE.md` §12.14a. Let `F` be the transform of the kernel of one renewal step at a tilt
that supports the decay norm at `(1, s₀)`, and let `E = cutLength (m + 1) p`. Since `F(0) = 1` and
`∂F / ∂z` is close to `γ > 0` near the origin, the equation `F(R(b), b) = 1` defines a holomorphic
function `R` on the ball of radius `1 / E ^ 17`, with values of modulus at most `1 / E ^ 10`.
Differentiating the equation once and twice gives `DR(0) b = - s₀ · b` and
`D ^ 2 F(0) [w, w] + γ D ^ 2 R(0) [b, b] = 0` with `w = (- s₀ · b, b)`. So the convexity of `F`
makes `R` strictly concave in the real directions.

* `Percolation.Expansion.IsCriticalSurface`: the properties that determine `R`.
* `Percolation.Expansion.IsSlopeTilt.exists_isCriticalSurface`: the existence of `R`.
* `Percolation.Expansion.IsCriticalSurface.fderiv_zero`: the gradient at the origin.
* `Percolation.Expansion.IsCriticalSurface.norm_iteratedFDeriv_le`: derivatives up to order three.
* `Percolation.Expansion.IsCriticalSurface.le_re_neg_hessian`: strict concavity near the origin.
-/

@[expose] public section

open Finset Metric Set

namespace Percolation.Expansion

open Percolation.Lattice

variable {m : ℕ} {p : unitInterval} {s₀ : Fin m → ℝ} {t₀ : Fin (m + 1) → ℝ}

/-- **The critical surface** `z = R(b)` of the transform `F` of one renewal step: the solution of
`F(R(b), b) = 1` with small values for `‖b‖ ≤ 1 / E ^ 17`. -/
structure IsCriticalSurface (p : unitInterval) (s₀ : Fin m → ℝ) (t₀ : Fin (m + 1) → ℝ)
    (R : (Fin m → ℂ) → ℂ) : Prop extends IsSlopeTilt p s₀ t₀ where
  /-- The surface passes through the origin. -/
  zero : R 0 = 0
  /-- The surface is analytic. -/
  contDiffOn : ContDiffOn ℂ ⊤ R (ball 0 (cutLength (m + 1) p ^ 17)⁻¹)
  /-- The values are small. -/
  norm_le : ∀ b : Fin m → ℂ, ‖b‖ ≤ (cutLength (m + 1) p ^ 17)⁻¹ →
    ‖R b‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹
  /-- The points of the surface solve the equation. -/
  eq_one : ∀ b : Fin m → ℂ, ‖b‖ ≤ (cutLength (m + 1) p ^ 17)⁻¹ →
    stepTransform p t₀ (Fin.cons (R b) b) = 1
  /-- There are no other small solutions. -/
  eq_of_eq_one : ∀ b : Fin m → ℂ, ‖b‖ ≤ (cutLength (m + 1) p ^ 17)⁻¹ →
    ∀ z : ℂ, ‖z‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹ → stepTransform p t₀ (Fin.cons z b) = 1 → z = R b
  /-- The Lipschitz constant is `E ^ 7`. -/
  norm_sub_le : ∀ b₁ b₂ : Fin m → ℂ, ‖b₁‖ ≤ (cutLength (m + 1) p ^ 17)⁻¹ →
    ‖b₂‖ ≤ (cutLength (m + 1) p ^ 17)⁻¹ → ‖R b₁ - R b₂‖ ≤ cutLength (m + 1) p ^ 7 * ‖b₁ - b₂‖

/-! ### Existence -/

namespace IsSlopeTilt

variable (h : IsSlopeTilt p s₀ t₀)
include h

/-- Division by the drift inverts the derivative of `F` in the first coordinate up to `1 / 2`. -/
private theorem norm_newton_sub_id_le {z : ℂ} {b : Fin m → ℂ}
    (hz : ‖z‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹) (hb : ‖b‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹) :
    ‖((stepDrift p t₀ : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ).comp
        (fderiv ℂ (fun w => stepTransform p t₀ (Fin.cons w b) - 1) z) -
      ContinuousLinearMap.id ℂ ℂ‖ ≤ 1 / 2 := by
  have hγ := h.stepDrift_pos
  have hγ' : (stepDrift p t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγ.ne'
  set D := deriv (fun w => stepTransform p t₀ (Fin.cons w b)) z with hD
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
  have hw : (((stepDrift p t₀ : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ).comp
      (fderiv ℂ (fun w => stepTransform p t₀ (Fin.cons w b) - 1) z) -
        ContinuousLinearMap.id ℂ ℂ) w = (stepDrift p t₀ : ℂ)⁻¹ * (D - stepDrift p t₀) * w := by
    have h1 : fderiv ℂ (fun w => stepTransform p t₀ (Fin.cons w b) - 1) z w = D * w := by
      rw [fderiv_eq_smul_deriv, deriv_sub_const, smul_eq_mul, mul_comm]
    rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, h1, _root_.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    field_simp
  rw [hw, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hγ.le]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg w)
  calc (stepDrift p t₀)⁻¹ * ‖D - stepDrift p t₀‖
      ≤ (stepDrift p t₀)⁻¹ * (stepDrift p t₀ / 2) :=
        mul_le_mul_of_nonneg_left (h.norm_deriv_stepTransform_sub_le hz hb) (inv_nonneg.2 hγ.le)
    _ = 1 / 2 := by field_simp

/-- At `z = 0` the equation holds up to `1 / (2 E ^ 12)`. -/
private theorem norm_stepTransform_cons_zero_sub_le {b : Fin m → ℂ}
    (hb : ‖b‖ ≤ (cutLength (m + 1) p ^ 17)⁻¹) :
    ‖stepTransform p t₀ (Fin.cons 0 b) - 1‖ ≤
      (cutLength (m + 1) p ^ 10)⁻¹ / (2 * cutLength (m + 1) p ^ 2) := by
  have hl := h.rate_pos
  have hE := cutLength_pos (m + 1) p
  have hn : ‖(Fin.cons 0 b : Fin (m + 1) → ℂ)‖ ≤ (cutLength (m + 1) p ^ 17)⁻¹ :=
    (norm_cons_le_iff (by positivity)).2 ⟨by rw [norm_zero]; positivity, hb⟩
  have h1 := h.norm_stepTransform_sub_le (ζ := Fin.cons 0 b) (ζ' := 0)
    (mem_closedLaplaceTube_of_norm_le (hn.trans (inv_cutLength_pow_le hl (by omega))))
    (mem_closedLaplaceTube_of_norm_le (by rw [norm_zero]; positivity))
  rw [h.stepTransform_zero, sub_zero] at h1
  calc ‖stepTransform p t₀ (Fin.cons 0 b) - 1‖
      ≤ cutLength (m + 1) p ^ 4 * (cutLength (m + 1) p ^ 17)⁻¹ :=
        h1.trans (mul_le_mul_of_nonneg_left hn (by positivity))
    _ = 1 * (cutLength (m + 1) p ^ 13)⁻¹ := by field_simp
    _ ≤ (2 * cutLength (m + 1) p ^ 12)⁻¹ :=
        mul_inv_cutLength_pow_le hl two_pos (by norm_num) le_rfl
    _ = _ := by field_simp

/-- The derivative of `F` in the last coordinates is at most `E ^ 4`. -/
private theorem norm_fderiv_cons_right_le {z : ℂ} {b : Fin m → ℂ}
    (hz : ‖z‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹) (hb : ‖b‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹) :
    ‖fderiv ℂ (fun c => stepTransform p t₀ (Fin.cons z c) - 1) b‖ ≤ cutLength (m + 1) p ^ 4 := by
  have hE := cutLength_pos (m + 1) p
  have hd := (((h.contDiffAt_stepTransform (cons_mem_laplaceTube h.rate_pos hz hb)).differentiableAt
    (by simp)).hasFDerivAt.comp b (hasFDerivAt_cons_right z b)).sub_const 1
  have hn : ‖(Fin.cons z b : Fin (m + 1) → ℂ)‖ ≤ (cutLength (m + 1) p ^ 2)⁻¹ :=
    ((norm_cons_le_iff (by positivity)).2 ⟨hz, hb⟩).trans
      (inv_cutLength_pow_le h.rate_pos (by omega))
  refine (congrArg norm hd.fderiv).trans_le ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_consInrCLM_le m)).trans
    (h.norm_fderiv_stepTransform_le (mem_closedLaplaceTube_of_norm_le hn))

/-- **Existence of the critical surface.** -/
theorem exists_isCriticalSurface : ∃ R, IsCriticalSurface p s₀ t₀ R := by
  have hl := h.rate_pos
  have hE := cutLength_pos (m + 1) p
  have hγ' : (stepDrift p t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.stepDrift_pos.ne'
  have hb10 : ∀ b ∈ closedBall (0 : Fin m → ℂ) (cutLength (m + 1) p ^ 17)⁻¹,
      ‖b‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹ := fun b hb =>
    (mem_closedBall_zero_iff.1 hb).trans (inv_cutLength_pow_le hl (by omega))
  let L : ℂ →L[ℂ] ℂ := (stepDrift p t₀ : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ
  have hLunit : IsUnit L := by
    refine ⟨⟨L, (stepDrift p t₀ : ℂ) • ContinuousLinearMap.id ℂ ℂ, ?_, ?_⟩, rfl⟩ <;>
      refine ContinuousLinearMap.ext fun z => ?_
    · exact inv_mul_cancel_left₀ hγ' z
    · exact mul_inv_cancel_left₀ hγ' z
  have hL : ‖L‖ ≤ cutLength (m + 1) p ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    refine (norm_mul (stepDrift p t₀ : ℂ)⁻¹ z).trans_le
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg z))
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg h.stepDrift_pos.le]
    exact inv_le_of_inv_le₀ (by positivity) h.inv_le_stepDrift
  have hU : ContDiffOn ℂ ⊤ (fun q : ℂ × (Fin m → ℂ) => stepTransform p t₀ (Fin.cons q.1 q.2) - 1)
      (consCLM m ⁻¹' laplaceTube (m + 1) (3 * (cutLength (m + 1) p ^ 2)⁻¹)) := fun q hq =>
    (((h.contDiffAt_stepTransform hq).comp q (consCLM m).contDiff.contDiffAt).sub
      contDiffAt_const).contDiffWithinAt
  obtain ⟨R, hR0, hR, huniq, hlip, hcd, -, -⟩ :=
    exists_implicit_quant
      (H := fun q : ℂ × (Fin m → ℂ) => stepTransform p t₀ (Fin.cons q.1 q.2) - 1)
      (r_z := (cutLength (m + 1) p ^ 10)⁻¹) (r_w := (cutLength (m + 1) p ^ 17)⁻¹)
      (M_L := cutLength (m + 1) p ^ 2) (M_w := cutLength (m + 1) p ^ 4)
      (by positivity) (by positivity) (by positivity) (by positivity)
      ⟨_, (isOpen_laplaceTube _ _).preimage (consCLM m).continuous,
        fun q hq => cons_mem_laplaceTube hl (mem_closedBall_zero_iff.1 hq.1) (hb10 _ hq.2), hU⟩
      (by
        have h0 : (Fin.cons 0 0 : Fin (m + 1) → ℂ) = 0 := map_zero (consCLM m)
        rw [h0, h.stepTransform_zero, sub_self]) L hLunit hL
      (fun z hz b hb => h.norm_newton_sub_id_le (mem_closedBall_zero_iff.1 hz) (hb10 b hb))
      (fun b hb => h.norm_stepTransform_cons_zero_sub_le (mem_closedBall_zero_iff.1 hb))
      (fun z hz b hb => h.norm_fderiv_cons_right_le (mem_closedBall_zero_iff.1 hz) (hb10 b hb))
  refine ⟨R, h, hR0, hcd,
    fun b hb => mem_closedBall_zero_iff.1 (hR b (mem_closedBall_zero_iff.2 hb)).1,
    fun b hb => sub_eq_zero.1 (hR b (mem_closedBall_zero_iff.2 hb)).2,
    fun b hb z hz hz1 => huniq b (mem_closedBall_zero_iff.2 hb) z (mem_closedBall_zero_iff.2 hz)
      (sub_eq_zero.2 hz1), fun b₁ b₂ hb₁ hb₂ => ?_⟩
  refine (hlip b₁ (mem_closedBall_zero_iff.2 hb₁) b₂ (mem_closedBall_zero_iff.2 hb₂)).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  calc 2 * cutLength (m + 1) p ^ 2 * cutLength (m + 1) p ^ 4
      = 2 * cutLength (m + 1) p ^ 6 := by ring
    _ ≤ cutLength (m + 1) p ^ 7 := mul_cutLength_pow_le hl (by norm_num) le_rfl

end IsSlopeTilt

/-! ### Symmetry and derivatives -/

namespace IsCriticalSurface

variable {R : (Fin m → ℂ) → ℂ} (h : IsCriticalSurface p s₀ t₀ R)
include h

/-- The points of the surface lie in the tube of the transforms. -/
theorem cons_mem_laplaceTube {b : Fin m → ℂ} (hb : ‖b‖ ≤ (cutLength (m + 1) p ^ 17)⁻¹) :
    (Fin.cons (R b) b : Fin (m + 1) → ℂ) ∈
      laplaceTube (m + 1) (3 * (cutLength (m + 1) p ^ 2)⁻¹) :=
  Expansion.cons_mem_laplaceTube h.rate_pos (h.norm_le b hb)
    (hb.trans (inv_cutLength_pow_le h.rate_pos (by omega)))

/-- The surface is analytic at the points of the open ball. -/
theorem contDiffAt {b : Fin m → ℂ} (hb : ‖b‖ < (cutLength (m + 1) p ^ 17)⁻¹) :
    ContDiffAt ℂ ⊤ R b :=
  h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hb))

/-- The surface is symmetric under conjugation. -/
theorem apply_star {b : Fin m → ℂ} (hb : ‖b‖ ≤ (cutLength (m + 1) p ^ 17)⁻¹) :
    R (star b) = star (R b) := by
  refine (h.eq_of_eq_one (star b) ((norm_star b).trans_le hb) (star (R b))
    ((norm_star _).trans_le (h.norm_le b hb)) ?_).symm
  have hstar : (Fin.cons (star (R b)) (star b) : Fin (m + 1) → ℂ) = star (Fin.cons (R b) b) := by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [hstar, stepTransform_star, h.eq_one b hb, star_one]

/-- The surface is real at the real points. -/
theorem im_apply_ofRealVec {u : Fin m → ℝ} (hu : ‖u‖ ≤ (cutLength (m + 1) p ^ 17)⁻¹) :
    (R (ofRealVec u)).im = 0 := by
  have h1 := congrArg Complex.im (h.apply_star (b := ofRealVec u) ((norm_ofRealVec u).trans_le hu))
  rw [star_ofRealVec, Complex.star_def, Complex.conj_im] at h1
  linarith

/-- The derivative of the surface is symmetric under conjugation. -/
theorem fderiv_star {b : Fin m → ℂ} (hb : ‖b‖ < (cutLength (m + 1) p ^ 17)⁻¹) (v : Fin m → ℂ) :
    fderiv ℂ R (star b) (star v) = star (fderiv ℂ R b v) := by
  let c : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) := ContinuousLinearMap.pi fun j =>
    Complex.conjCLE.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) j)
  have hs : HasFDerivAt R ((fderiv ℂ R (star b)).restrictScalars ℝ) (c b) :=
    ((h.contDiffAt ((norm_star b).trans_lt hb)).differentiableAt
      (by simp)).hasFDerivAt.restrictScalars ℝ
  have h1 := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp b (hs.comp b c.hasFDerivAt)
  have heq : (Complex.conjCLE.toContinuousLinearMap ∘ R ∘ c) =ᶠ[nhds b] R := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hb)] with d hd
    exact (congrArg star (h.apply_star (mem_ball_zero_iff.1 hd).le)).trans (star_star (R d))
  have h2 := (h1.congr_of_eventuallyEq heq.symm).unique
    (((h.contDiffAt hb).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ)
  have h3 : star (fderiv ℂ R (star b) (star v)) = fderiv ℂ R b v :=
    congrArg (fun T : (Fin m → ℂ) →L[ℝ] ℂ => T v) h2
  rw [← h3, star_star]

/-- The derivative of the equation `F(R(b), b) = 1` in the direction `v`. -/
theorem fderiv_stepTransform_cons_eq_zero {b : Fin m → ℂ}
    (hb : ‖b‖ < (cutLength (m + 1) p ^ 17)⁻¹) (v : Fin m → ℂ) :
    fderiv ℂ (stepTransform p t₀) (Fin.cons (R b) b) (Fin.cons (fderiv ℂ R b v) v) = 0 := by
  have hψ : HasFDerivAt (fun c => (Fin.cons (R c) c : Fin (m + 1) → ℂ))
      ((consCLM m).comp ((fderiv ℂ R b).prod (ContinuousLinearMap.id ℂ _))) b :=
    (consCLM m).hasFDerivAt.comp b
      (((h.contDiffAt hb).differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_id b))
  have hF := HasFDerivAt.comp (f := fun c => (Fin.cons (R c) c : Fin (m + 1) → ℂ)) b
    ((h.contDiffAt_stepTransform (h.cons_mem_laplaceTube hb.le)).differentiableAt
      (by simp)).hasFDerivAt hψ
  have hconst : (stepTransform p t₀ ∘ fun c => Fin.cons (R c) c) =ᶠ[nhds b] fun _ => 1 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hb)] with c hc
    exact h.eq_one c (mem_ball_zero_iff.1 hc).le
  have h0 := hF.unique ((hasFDerivAt_const (1 : ℂ) b).congr_of_eventuallyEq hconst)
  exact congrArg (fun T : (Fin m → ℂ) →L[ℂ] ℂ => T v) h0

/-- **The gradient of the critical surface at the origin** is `- s₀`. -/
theorem fderiv_zero (v : Fin m → ℂ) : fderiv ℂ R 0 v = -∑ j, (s₀ j : ℂ) * v j := by
  have hE := cutLength_pos (m + 1) p
  have h0 : (Fin.cons (R 0) 0 : Fin (m + 1) → ℂ) = 0 := by
    rw [h.zero]
    exact map_zero (consCLM m)
  have h1 := h.fderiv_stepTransform_cons_eq_zero (b := 0) (by rw [norm_zero]; positivity) v
  rw [h0, h.fderiv_stepTransform_zero, mul_eq_zero,
    or_iff_right (Complex.ofReal_ne_zero.2 h.stepDrift_pos.ne')] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-- **Bounds for the derivatives of the critical surface** on the ball of radius
`1 / (2 E ^ 17)`. -/
theorem norm_iteratedFDeriv_le {b : Fin m → ℂ} (hb : ‖b‖ ≤ (cutLength (m + 1) p ^ 17)⁻¹ / 2) :
    ‖iteratedFDeriv ℂ 2 R b‖ ≤ cutLength (m + 1) p ^ 25 ∧
      ‖iteratedFDeriv ℂ 3 R b‖ ≤ cutLength (m + 1) p ^ 43 := by
  have hl := h.rate_pos
  have hE := cutLength_pos (m + 1) p
  have hr : 0 < (cutLength (m + 1) p ^ 17)⁻¹ := by positivity
  have hsub : ∀ c ∈ closedBall b ((cutLength (m + 1) p ^ 17)⁻¹ / 3),
      ‖c‖ < (cutLength (m + 1) p ^ 17)⁻¹ := fun c hc => by
    have h1 := norm_add_le (c - b) b
    rw [sub_add_cancel] at h1
    linarith [mem_closedBall_iff_norm.1 hc]
  have hcd : ∀ {n : ℕ}, ContDiffOn ℂ n R (closedBall b ((cutLength (m + 1) p ^ 17)⁻¹ / 3)) :=
    fun c hc => ((h.contDiffAt (hsub c hc)).of_le (by simp)).contDiffWithinAt
  constructor
  · refine (norm_iteratedFDeriv_two_le_of_contDiffOn (by positivity) (by positivity) hcd
      fun c hc => h.norm_le c (hsub c hc).le).trans ?_
    calc 4 * (cutLength (m + 1) p ^ 10)⁻¹ / ((cutLength (m + 1) p ^ 17)⁻¹ / 3) ^ 2
        = 36 * cutLength (m + 1) p ^ 24 := by field_simp; ring
      _ ≤ cutLength (m + 1) p ^ 25 := mul_cutLength_pow_le hl (by norm_num) le_rfl
  · refine (norm_iteratedFDeriv_three_le_of_contDiffOn (by positivity) (by positivity) hcd
      fun c hc => h.norm_le c (hsub c hc).le).trans ?_
    calc 27 * (cutLength (m + 1) p ^ 10)⁻¹ / ((cutLength (m + 1) p ^ 17)⁻¹ / 3) ^ 3
        = 27 * (27 * cutLength (m + 1) p ^ 41) := by field_simp; ring
      _ ≤ 27 * cutLength (m + 1) p ^ 42 := mul_le_mul_of_nonneg_left
          (mul_cutLength_pow_le hl (by norm_num) le_rfl) (by norm_num)
      _ ≤ cutLength (m + 1) p ^ 43 := mul_cutLength_pow_le hl (by norm_num) le_rfl

/-! ### Concavity -/

/-- The second derivative of the equation `F(R(b), b) = 1` at the origin. -/
private theorem hessian_stepTransform_add_eq_zero (v : Fin m → ℂ) :
    iteratedFDeriv ℂ 2 (stepTransform p t₀) 0
        ![Fin.cons (-∑ j, (s₀ j : ℂ) * v j) v, Fin.cons (-∑ j, (s₀ j : ℂ) * v j) v] +
      stepDrift p t₀ * iteratedFDeriv ℂ 2 R 0 ![v, v] = 0 := by
  have hE := cutLength_pos (m + 1) p
  have h0r : ‖(0 : Fin m → ℂ)‖ < (cutLength (m + 1) p ^ 17)⁻¹ := by rw [norm_zero]; positivity
  have hψ0 : (Fin.cons (R 0) 0 : Fin (m + 1) → ℂ) = 0 := by
    rw [h.zero]
    exact map_zero (consCLM m)
  have hR := h.contDiffAt h0r
  have hψ : HasFDerivAt (fun c => (Fin.cons (R c) c : Fin (m + 1) → ℂ))
      ((consCLM m).comp ((fderiv ℂ R 0).prod (ContinuousLinearMap.id ℂ _))) 0 :=
    (consCLM m).hasFDerivAt.comp 0
      ((hR.differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_id 0))
  have hF2 : HasFDerivAt (fderiv ℂ (stepTransform p t₀))
      (fderiv ℂ (fderiv ℂ (stepTransform p t₀)) 0) (Fin.cons (R 0) 0) := by
    rw [hψ0]
    exact (((h.contDiffAt_stepTransform IsSlopeTilt.zero_mem_laplaceTube).fderiv_right (m := 1)
      (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have hR2 : HasFDerivAt (fderiv ℂ R) (fderiv ℂ (fderiv ℂ R) 0) 0 :=
    ((hR.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have hL : HasFDerivAt (fun c => (Fin.cons (fderiv ℂ R c v) v : Fin (m + 1) → ℂ))
      ((consCLM m).comp (((ContinuousLinearMap.apply ℂ ℂ v).comp
        (fderiv ℂ (fderiv ℂ R) 0)).prod 0)) 0 :=
    (consCLM m).hasFDerivAt.comp 0
      (((ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt.comp 0 hR2).prodMk (hasFDerivAt_const v 0))
  have hzero : (fun c => fderiv ℂ (stepTransform p t₀) (Fin.cons (R c) c)
      (Fin.cons (fderiv ℂ R c v) v)) =ᶠ[nhds 0] fun _ => 0 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h0r)] with c hc
    exact h.fderiv_stepTransform_cons_eq_zero (mem_ball_zero_iff.1 hc) v
  have hcomp := HasFDerivAt.comp (f := fun c => (Fin.cons (R c) c : Fin (m + 1) → ℂ)) 0 hF2 hψ
  have hmain := (hcomp.clm_apply hL).unique
    ((hasFDerivAt_const (0 : ℂ) 0).congr_of_eventuallyEq hzero)
  have hv : fderiv ℂ (stepTransform p t₀) (Fin.cons (R 0) 0)
        (Fin.cons (fderiv ℂ (fderiv ℂ R) 0 v v) 0) +
      fderiv ℂ (fderiv ℂ (stepTransform p t₀)) 0 (Fin.cons (fderiv ℂ R 0 v) v)
        (Fin.cons (fderiv ℂ R 0 v) v) = 0 :=
    congrArg (fun T : (Fin m → ℂ) →L[ℂ] ℂ => T v) hmain
  rw [hψ0, h.fderiv_stepTransform_zero, h.fderiv_zero] at hv
  simp only [Pi.zero_apply, mul_zero, sum_const_zero, add_zero] at hv
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination hv

/-- The critical surface is strictly concave at the origin in the real directions. -/
theorem le_re_neg_hessian_zero (u : Fin m → ℝ) : (cutLength (m + 1) p ^ 6)⁻¹ * ∑ j, u j ^ 2 ≤
    (-iteratedFDeriv ℂ 2 R 0 ![ofRealVec u, ofRealVec u]).re := by
  have hE := cutLength_pos (m + 1) p
  have hγ := h.stepDrift_pos
  set w : Fin (m + 1) → ℝ := Fin.cons (-∑ j, s₀ j * u j) u with hw
  have hw' : (Fin.cons (-∑ j, (s₀ j : ℂ) * ofRealVec u j) (ofRealVec u) : Fin (m + 1) → ℂ) =
      ofRealVec w := by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [hw]
  have heq := h.hessian_stepTransform_add_eq_zero (ofRealVec u)
  rw [hw'] at heq
  have hF := h.le_re_hessian_stepTransform_zero w
  rw [eq_neg_of_add_eq_zero_left heq, ← mul_neg, Complex.re_ofReal_mul] at hF
  have hsum : ∑ j, u j ^ 2 ≤ ∑ i, w i ^ 2 := by
    rw [Fin.sum_univ_succ]
    simp only [hw, Fin.cons_zero, Fin.cons_succ]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hS : 0 ≤ ∑ j, u j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine le_of_mul_le_mul_left (le_trans ?_ hF) hγ
  calc stepDrift p t₀ * ((cutLength (m + 1) p ^ 6)⁻¹ * ∑ j, u j ^ 2)
      ≤ cutLength (m + 1) p ^ 3 * ((cutLength (m + 1) p ^ 6)⁻¹ * ∑ j, u j ^ 2) :=
        mul_le_mul_of_nonneg_right h.stepDrift_le (by positivity)
    _ = (cutLength (m + 1) p ^ 3)⁻¹ * ∑ j, u j ^ 2 := by field_simp
    _ ≤ (cutLength (m + 1) p ^ 2)⁻¹ * ∑ i, w i ^ 2 :=
        mul_le_mul (inv_cutLength_pow_le h.rate_pos (by omega)) hsum hS (by positivity)

/-- The second derivative of the critical surface varies by at most `E ^ 43 ‖b‖`. -/
theorem norm_hessian_sub_le {b : Fin m → ℂ} (hb : ‖b‖ ≤ (cutLength (m + 1) p ^ 17)⁻¹ / 2)
    (v w : Fin m → ℂ) :
    ‖iteratedFDeriv ℂ 2 R b ![v, w] - iteratedFDeriv ℂ 2 R 0 ![v, w]‖ ≤
      cutLength (m + 1) p ^ 43 * ‖b‖ * (‖v‖ * ‖w‖) := by
  have hE := cutLength_pos (m + 1) p
  have hr : 0 < (cutLength (m + 1) p ^ 17)⁻¹ := by positivity
  have h1 := Convex.norm_iteratedFDeriv_sub_le (𝕜 := ℂ) (k := 2)
    (M := cutLength (m + 1) p ^ 43)
    (convex_closedBall (0 : Fin m → ℂ) ((cutLength (m + 1) p ^ 17)⁻¹ / 2))
    (fun c hc => (h.contDiffAt ((mem_closedBall_zero_iff.1 hc).trans_lt
      (half_lt_self hr))).of_le (by simp))
    (fun c hc => (h.norm_iteratedFDeriv_le (mem_closedBall_zero_iff.1 hc)).2)
    (mem_closedBall_self (by positivity)) (mem_closedBall_zero_iff.2 hb)
  rw [sub_zero] at h1
  have h2 := (iteratedFDeriv ℂ 2 R b - iteratedFDeriv ℂ 2 R 0).le_opNorm ![v, w]
  rw [Fin.prod_univ_two] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right h1 (by positivity))

/-- **Strict concavity of the critical surface** in the real directions at the points with
`‖b‖ ≤ 1 / E ^ 51`. -/
theorem le_re_neg_hessian {b : Fin m → ℂ} (hb : ‖b‖ ≤ (cutLength (m + 1) p ^ 51)⁻¹)
    (u : Fin m → ℝ) : (cutLength (m + 1) p ^ 7)⁻¹ * ∑ j, u j ^ 2 ≤
      (-iteratedFDeriv ℂ 2 R b ![ofRealVec u, ofRealVec u]).re := by
  have hl := h.rate_pos
  have hE := cutLength_pos (m + 1) p
  have hS : 0 ≤ ∑ j, u j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hb' : ‖b‖ ≤ (cutLength (m + 1) p ^ 17)⁻¹ / 2 := by
    have h1 := mul_inv_cutLength_pow_le_inv (c := 2) hl (by norm_num) (show 17 + 1 ≤ 51 by omega)
    linarith
  have hdiff := (Complex.re_le_norm _).trans (h.norm_hessian_sub_le hb' (ofRealVec u) (ofRealVec u))
  rw [Complex.sub_re, norm_ofRealVec, ← sq] at hdiff
  have hsmall : cutLength (m + 1) p ^ 43 * ‖b‖ * ‖u‖ ^ 2 ≤
      (cutLength (m + 1) p ^ 8)⁻¹ * ∑ j, u j ^ 2 :=
    calc cutLength (m + 1) p ^ 43 * ‖b‖ * ‖u‖ ^ 2
        ≤ cutLength (m + 1) p ^ 43 * (cutLength (m + 1) p ^ 51)⁻¹ * ∑ j, u j ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) (norm_sq_le_sum_sq u)
            (by positivity) (by positivity)
      _ = (cutLength (m + 1) p ^ 8)⁻¹ * ∑ j, u j ^ 2 := by field_simp
  have hcoef : (cutLength (m + 1) p ^ 7)⁻¹ + (cutLength (m + 1) p ^ 8)⁻¹ ≤
      (cutLength (m + 1) p ^ 6)⁻¹ := by
    have h1 := inv_cutLength_pow_le hl (show 7 ≤ 8 by omega)
    have h2 := mul_inv_cutLength_pow_le_inv (c := 2) hl (by norm_num) (show 6 + 1 ≤ 7 by omega)
    linarith
  have h0 := h.le_re_neg_hessian_zero u
  have h1 := mul_le_mul_of_nonneg_right hcoef hS
  rw [add_mul] at h1
  rw [Complex.neg_re] at h0 ⊢
  linarith

end IsCriticalSurface

end Percolation.Expansion
