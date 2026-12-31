/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.Surface.Critical

/-!
# The slope map and the tilt surface

Outline: `GUIDE.md` §12.14a. Let `R` be the critical surface at the slope `s₀` and let
`E = cutLength (m + 1) p`. The gradient of `-R` is `s₀` at the origin, and its derivative there is
coercive on `ℂ ^ m`, because `-D ^ 2 R(0)` is symmetric and positive definite on `ℝ ^ m`. So the
equation `-DR(β(s)) = s` defines a holomorphic map `β` on the ball of radius `1 / E ^ 59` around
`s₀`.

* `Percolation.Expansion.TiltSurface`: the base tilt with the maps `R` and `β`, and the functions
  `F`, `G`, `tLoc`, `A`, `φ`, `Q` defined by them.
* `Percolation.Expansion.TiltSurfaceData`: a tilt surface with the equations and bounds that
  determine it.
* `Percolation.Expansion.IsCriticalSurface.nonempty_tiltSurfaceData`: the existence of `β`.
* `Percolation.Expansion.TiltSurfaceData.hessian_fderiv_β`: `D ^ 2 R(β(s)) [Dβ(s) v, w] = - v · w`.
-/

@[expose] public section

open Finset Metric Set

namespace Percolation.Expansion

open Percolation.Lattice

variable {m : ℕ} {p : unitInterval} {s₀ : Fin m → ℝ} {t₀ : Fin (m + 1) → ℝ}

/-- The dot product of two complex vectors is bounded by the dimension and the sup norms. -/
theorem norm_sum_mul_le (a b : Fin m → ℂ) : ‖∑ j, a j * b j‖ ≤ m * (‖a‖ * ‖b‖) := by
  have hterm : ∀ j ∈ Finset.univ, ‖a j * b j‖ ≤ ‖a‖ * ‖b‖ := fun j _ => (norm_mul _ _).trans_le
    (mul_le_mul (norm_le_pi_norm a j) (norm_le_pi_norm b j) (norm_nonneg _) (norm_nonneg _))
  simpa using (norm_sum_le _ _).trans (sum_le_card_nsmul univ _ _ hterm)

/-! ### The coercivity of the second derivative -/

/-- The coordinates of a linear form on `ℂ ^ m`. -/
private noncomputable def coordCLM (m : ℕ) : ((Fin m → ℂ) →L[ℂ] ℂ) →L[ℂ] (Fin m → ℂ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1)

private theorem coordCLM_apply (T : (Fin m → ℂ) →L[ℂ] ℂ) (j : Fin m) :
    coordCLM m T j = T (Pi.single j 1) :=
  rfl

/-- A linear form in terms of its coordinates. -/
private theorem apply_eq_sum_coordCLM (T : (Fin m → ℂ) →L[ℂ] ℂ) (v : Fin m → ℂ) :
    T v = ∑ j, v j * coordCLM m T j := by
  have hv : v = ∑ j, v j • Pi.single j (1 : ℂ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, coordCLM_apply]

namespace IsCriticalSurface

variable {R : (Fin m → ℂ) → ℂ} (h : IsCriticalSurface p s₀ t₀ R)
include h

/-- **Coercivity of the second derivative of `R` at the origin** on `ℂ ^ m`. -/
private theorem norm_le_mul_norm_hessian (v : Fin m → ℂ) :
    ‖v‖ ≤ cutLength (m + 1) p ^ 7 * ‖coordCLM m (fderiv ℂ (fderiv ℂ R) 0 v)‖ := by
  have hl := h.rate_pos
  have hE := cutLength_pos (m + 1) p
  rcases eq_or_ne v 0 with rfl | hv
  · rw [norm_zero]; positivity
  have h0 : ‖(0 : Fin m → ℂ)‖ < (cutLength (m + 1) p ^ 17)⁻¹ := by rw [norm_zero]; positivity
  set B := fderiv ℂ (fderiv ℂ R) 0
  have hsymm : ∀ x y, B x y = B y x := fun x y =>
    ((h.contDiffAt h0).isSymmSndFDerivAt (by simp)).eq x y
  set a : Fin m → ℝ := fun j => (v j).re
  set b : Fin m → ℝ := fun j => (v j).im
  have hvab : v = ofRealVec a + Complex.I • ofRealVec b := (ofRealVec_re_add_I_smul_im v).symm
  have hstar : star v = ofRealVec a - Complex.I • ofRealVec b := by
    rw [hvab, star_add, star_smul, star_ofRealVec, star_ofRealVec, Complex.star_def, Complex.conj_I,
      neg_smul, sub_eq_add_neg]
  have hpair : B v (star v) = B (ofRealVec a) (ofRealVec a) + B (ofRealVec b) (ofRealVec b) := by
    rw [hstar, map_sub, map_smul, hvab, map_add, map_smul]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [hsymm (ofRealVec b) (ofRealVec a)]
    linear_combination -B (ofRealVec b) (ofRealVec b) * Complex.I_sq
  have hdiag : ∀ u : Fin m → ℝ, (cutLength (m + 1) p ^ 6)⁻¹ * ∑ j, u j ^ 2 ≤
      -(B (ofRealVec u) (ofRealVec u)).re := fun u => by
    simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.neg_re] using h.le_re_neg_hessian_zero u
  have hsq : ‖v‖ ^ 2 ≤ ∑ j, a j ^ 2 + ∑ j, b j ^ 2 := by
    have hS : 0 ≤ ∑ j, a j ^ 2 + ∑ j, b j ^ 2 := by positivity
    rw [← Real.le_sqrt (norm_nonneg v) hS]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    rw [Real.le_sqrt (norm_nonneg _) hS, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq,
      ← sq]
    exact add_le_add (single_le_sum (f := fun j => a j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j))
      (single_le_sum (f := fun j => b j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j))
  have hlow : (cutLength (m + 1) p ^ 6)⁻¹ * ‖v‖ ^ 2 ≤ -(B v (star v)).re := by
    rw [hpair, Complex.add_re]
    calc (cutLength (m + 1) p ^ 6)⁻¹ * ‖v‖ ^ 2
        ≤ (cutLength (m + 1) p ^ 6)⁻¹ * ∑ j, a j ^ 2 +
            (cutLength (m + 1) p ^ 6)⁻¹ * ∑ j, b j ^ 2 := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ _ := by linarith [hdiag a, hdiag b]
  have hup : -(B v (star v)).re ≤ m * (‖v‖ * ‖coordCLM m (B v)‖) := by
    rw [apply_eq_sum_coordCLM (B v)]
    simpa only [norm_star] using
      ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans (norm_sum_mul_le (star v) _)
  have hm : (m : ℝ) ≤ cutLength (m + 1) p :=
    (Nat.cast_le.2 (Nat.le_succ m)).trans (dim_le_cutLength hl)
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 hv)
  calc ‖v‖ * ‖v‖ = cutLength (m + 1) p ^ 6 * ((cutLength (m + 1) p ^ 6)⁻¹ * ‖v‖ ^ 2) := by
        field_simp
    _ ≤ cutLength (m + 1) p ^ 6 *
          (cutLength (m + 1) p * (‖v‖ * ‖coordCLM m (B v)‖)) :=
        mul_le_mul_of_nonneg_left (hlow.trans (hup.trans
          (mul_le_mul_of_nonneg_right hm (by positivity)))) (by positivity)
    _ = cutLength (m + 1) p ^ 7 * ‖coordCLM m (B v)‖ * ‖v‖ := by ring

/-- The second derivative of `R` at the origin has an inverse of norm at most `E ^ 7`. -/
private theorem exists_inverse_hessian : ∃ L : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ),
    IsUnit L ∧ ‖L‖ ≤ cutLength (m + 1) p ^ 7 ∧
      L.comp (-(coordCLM m).comp (fderiv ℂ (fderiv ℂ R) 0)) = ContinuousLinearMap.id ℂ _ := by
  have hE := cutLength_pos (m + 1) p
  set T : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) := -(coordCLM m).comp (fderiv ℂ (fderiv ℂ R) 0)
  have hT : ∀ v, ‖v‖ ≤ cutLength (m + 1) p ^ 7 * ‖T v‖ := fun v =>
    (h.norm_le_mul_norm_hessian v).trans_eq (congrArg (cutLength (m + 1) p ^ 7 * ·)
      (norm_neg (coordCLM m (fderiv ℂ (fderiv ℂ R) 0 v))).symm)
  have hinj : Function.Injective T.toLinearMap := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h1 := hT v
    rw [show T v = 0 from hv, norm_zero, mul_zero] at h1
    exact norm_le_zero_iff.1 h1
  let e : (Fin m → ℂ) ≃L[ℂ] (Fin m → ℂ) :=
    (LinearEquiv.ofInjectiveEndo T.toLinearMap hinj).toContinuousLinearEquiv
  have he : ∀ v, e v = T v := fun _ => rfl
  refine ⟨e.symm.toContinuousLinearMap, ⟨(ContinuousLinearEquiv.unitsEquiv ℂ _).symm e.symm, rfl⟩,
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_,
    ContinuousLinearMap.ext fun v => ?_⟩
  · have h1 := hT (e.symm w)
    rwa [← he, e.apply_symm_apply] at h1
  · exact e.symm_apply_apply v

end IsCriticalSurface

/-! ### The tilt surface -/

/-- **A tilt surface**: a base tilt `t₀` with a surface `R` over the displacements of its last
coordinates and a map `β` from slopes to displacements. -/
structure TiltSurface (m : ℕ) (p : unitInterval) where
  /-- The base tilt. -/
  t₀ : Fin (m + 1) → ℝ
  /-- The displacement of the first coordinate, as a function of the others. -/
  R : (Fin m → ℂ) → ℂ
  /-- The displacement of the last coordinates, as a function of the slope. -/
  β : (Fin m → ℂ) → (Fin m → ℂ)

namespace TiltSurface

variable (S : TiltSurface m p)

/-- The transform of the kernel of one renewal step at the base tilt. -/
noncomputable def F : (Fin (m + 1) → ℂ) → ℂ :=
  stepTransform p S.t₀

/-- The product of the transforms of the two end pieces at the base tilt. -/
noncomputable def G : (Fin (m + 1) → ℂ) → ℂ :=
  endTransform p S.t₀

/-- The tilt `t₀ + (R(β(s)), β(s))` of a real slope `s`. -/
noncomputable def tLoc (s : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  S.t₀ + Fin.cons (S.R (S.β (ofRealVec s))).re fun j => (S.β (ofRealVec s) j).re

/-- The amplitude `A(s, θ) = G(R(b), b) / ∂F(R(b), b)` at the point `b = β(s) + i θ`. -/
noncomputable def A (q : (Fin m → ℂ) × (Fin m → ℂ)) : ℂ :=
  S.G (Fin.cons (S.R (S.β q.1 + Complex.I • q.2)) (S.β q.1 + Complex.I • q.2)) /
    deriv (fun z => S.F (Fin.cons z (S.β q.1 + Complex.I • q.2)))
      (S.R (S.β q.1 + Complex.I • q.2))

/-- The phase `φ(s, θ) = R(β(s) + i θ) - R(β(s)) + i s · θ`. -/
noncomputable def φ (q : (Fin m → ℂ) × (Fin m → ℂ)) : ℂ :=
  S.R (S.β q.1 + Complex.I • q.2) - S.R (S.β q.1) + Complex.I * ∑ j, q.1 j * q.2 j

/-- The quadratic part `Q(s) [u, v] = - D ^ 2 R(β(s)) [u, v]` of the phase. -/
noncomputable def Q (s u v : Fin m → ℂ) : ℂ :=
  -iteratedFDeriv ℂ 2 S.R (S.β s) ![u, v]

/-- The defining formula of `Percolation.Expansion.TiltSurface.F`. -/
theorem hF_def : S.F = laplaceShift (renewalStep p S.t₀ true) :=
  rfl

/-- The defining formula of `Percolation.Expansion.TiltSurface.G`. -/
theorem hG_def : S.G = fun ζ => laplaceShift (renewalStep p S.t₀ false) ζ *
    laplaceShift (tilted S.t₀ ((tiltHeight S.t₀).direct p true)) ζ :=
  rfl

/-- The defining formula of `Percolation.Expansion.TiltSurface.tLoc`. -/
theorem htLoc_def : S.tLoc = fun s =>
    S.t₀ + Fin.cons (S.R (S.β (ofRealVec s))).re fun j => (S.β (ofRealVec s) j).re :=
  rfl

/-- The defining formula of `Percolation.Expansion.TiltSurface.A`. -/
theorem hA_def : S.A = fun q =>
    S.G (Fin.cons (S.R (S.β q.1 + Complex.I • q.2)) (S.β q.1 + Complex.I • q.2)) /
      deriv (fun z => S.F (Fin.cons z (S.β q.1 + Complex.I • q.2)))
        (S.R (S.β q.1 + Complex.I • q.2)) :=
  rfl

/-- The defining formula of `Percolation.Expansion.TiltSurface.φ`. -/
theorem hφ_def : S.φ = fun q =>
    S.R (S.β q.1 + Complex.I • q.2) - S.R (S.β q.1) + Complex.I * ∑ j, q.1 j * q.2 j :=
  rfl

/-- The defining formula of `Percolation.Expansion.TiltSurface.Q`. -/
theorem hQ_def : S.Q = fun s u v => -iteratedFDeriv ℂ 2 S.R (S.β s) ![u, v] :=
  rfl

end TiltSurface

/-- **The local analytic tilt surface at the slope `s₀`**: `R` is the critical surface of the base
tilt, and `β` inverts the gradient of `-R` on the ball of radius `1 / E ^ 59` around `s₀`. -/
structure TiltSurfaceData (m : ℕ) (p : unitInterval) (s₀ : Fin m → ℝ) extends TiltSurface m p where
  /-- The surface solves `F(R(b), b) = 1`. -/
  isCriticalSurface : IsCriticalSurface p s₀ t₀ R
  /-- The base point has no displacement. -/
  β_center : β (ofRealVec s₀) = 0
  /-- The slope map is analytic. -/
  β_contDiffOn : ContDiffOn ℂ ⊤ β (ball (ofRealVec s₀) (cutLength (m + 1) p ^ 59)⁻¹)
  /-- The displacements are small. -/
  norm_β_le : ∀ s ∈ closedBall (ofRealVec s₀) (cutLength (m + 1) p ^ 59)⁻¹,
    ‖β s‖ ≤ (cutLength (m + 1) p ^ 51)⁻¹
  /-- The surface has the gradient `- s` at `β(s)`. -/
  fderiv_R_β : ∀ s ∈ closedBall (ofRealVec s₀) (cutLength (m + 1) p ^ 59)⁻¹,
    ∀ v : Fin m → ℂ, fderiv ℂ R (β s) v = -∑ j, s j * v j
  /-- The Lipschitz constant is `E ^ 8`. -/
  norm_β_sub_le : ∀ s₁ ∈ closedBall (ofRealVec s₀) (cutLength (m + 1) p ^ 59)⁻¹,
    ∀ s₂ ∈ closedBall (ofRealVec s₀) (cutLength (m + 1) p ^ 59)⁻¹,
      ‖β s₁ - β s₂‖ ≤ cutLength (m + 1) p ^ 8 * ‖s₁ - s₂‖
  /-- The slope map commutes with conjugation. -/
  β_star : ∀ s ∈ closedBall (ofRealVec s₀) (cutLength (m + 1) p ^ 59)⁻¹, β (star s) = star (β s)

/-- The map `(b, w) ↦ -DR(b) - s₀ - w` in coordinates. Its zeros are the pairs `(β(s₀ + w), w)`. -/
private noncomputable def gradientMap (R : (Fin m → ℂ) → ℂ) (s₀ : Fin m → ℝ)
    (q : (Fin m → ℂ) × (Fin m → ℂ)) : Fin m → ℂ :=
  -coordCLM m (fderiv ℂ R q.1) - ofRealVec s₀ - q.2

namespace IsCriticalSurface

variable {R : (Fin m → ℂ) → ℂ} (h : IsCriticalSurface p s₀ t₀ R)
include h

/-- The gradient map at `b = 0`. -/
private theorem gradientMap_zero (w : Fin m → ℂ) : gradientMap R s₀ (0, w) = -w := by
  ext j
  simp [gradientMap, coordCLM_apply, h.fderiv_zero, Pi.single_apply]

/-- The gradient map is analytic. -/
private theorem contDiffOn_gradientMap : ContDiffOn ℂ ⊤ (gradientMap R s₀)
    (ball 0 (cutLength (m + 1) p ^ 17)⁻¹ ×ˢ univ) := fun q hq => by
  have h1 := (h.contDiffAt (mem_ball_zero_iff.1 hq.1)).fderiv_right (m := ⊤) (by simp)
  exact ((((coordCLM m).contDiff.contDiffAt.comp q (h1.comp q contDiffAt_fst)).neg.sub
    contDiffAt_const).sub contDiffAt_snd).contDiffWithinAt

/-- The gradient map commutes with conjugation. -/
private theorem gradientMap_star {b : Fin m → ℂ} (hb : ‖b‖ < (cutLength (m + 1) p ^ 17)⁻¹)
    (w : Fin m → ℂ) : gradientMap R s₀ (star b, star w) = star (gradientMap R s₀ (b, w)) := by
  ext j
  have h1 := h.fderiv_star hb (Pi.single j 1)
  rw [← Pi.single_star, star_one] at h1
  simp [gradientMap, coordCLM_apply, h1]

/-- The inverse of the second derivative at the origin inverts the derivative of the gradient map
up to `1 / 2` for `‖b‖ ≤ 1 / E ^ 51`. -/
private theorem norm_comp_fderiv_gradientMap_sub_id_le {L : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)}
    (hL : ‖L‖ ≤ cutLength (m + 1) p ^ 7)
    (hLT : L.comp (-(coordCLM m).comp (fderiv ℂ (fderiv ℂ R) 0)) = ContinuousLinearMap.id ℂ _)
    {b : Fin m → ℂ} (hb : ‖b‖ ≤ (cutLength (m + 1) p ^ 51)⁻¹) (w : Fin m → ℂ) :
    ‖L.comp (fderiv ℂ (fun b' => gradientMap R s₀ (b', w)) b) - ContinuousLinearMap.id ℂ _‖ ≤
      1 / 2 := by
  have hl := h.rate_pos
  have hE := cutLength_pos (m + 1) p
  have hb17 : ‖b‖ < (cutLength (m + 1) p ^ 17)⁻¹ :=
    hb.trans_lt (inv_cutLength_pow_lt hl (by omega))
  have hb' : ‖b‖ ≤ (cutLength (m + 1) p ^ 17)⁻¹ / 2 := by
    have h1 := mul_inv_cutLength_pow_le_inv (c := 2) hl (by norm_num) (show 17 + 1 ≤ 51 by omega)
    linarith
  have hd : HasFDerivAt (fun b' => gradientMap R s₀ (b', w))
      (-(coordCLM m).comp (fderiv ℂ (fderiv ℂ R) b)) b :=
    ((((coordCLM m).hasFDerivAt.comp b ((((h.contDiffAt hb17).fderiv_right (m := 1)
      (by simp)).differentiableAt one_ne_zero).hasFDerivAt)).neg).sub_const _).sub_const _
  have hdiff : ‖-(coordCLM m).comp (fderiv ℂ (fderiv ℂ R) b) -
      -(coordCLM m).comp (fderiv ℂ (fderiv ℂ R) 0)‖ ≤ cutLength (m + 1) p ^ 43 * ‖b‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have h1 := h.norm_hessian_sub_le hb' v (Pi.single j 1)
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, Pi.norm_single, norm_one, mul_one,
      norm_sub_rev] at h1
    refine (congrArg norm ?_).trans_le h1
    simp only [_root_.sub_apply, _root_.neg_apply, ContinuousLinearMap.comp_apply, Pi.sub_apply,
      Pi.neg_apply, coordCLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hd.fderiv, ← hLT, ← ContinuousLinearMap.comp_sub]
  calc ‖L.comp (-(coordCLM m).comp (fderiv ℂ (fderiv ℂ R) b) -
          -(coordCLM m).comp (fderiv ℂ (fderiv ℂ R) 0))‖
      ≤ cutLength (m + 1) p ^ 7 * (cutLength (m + 1) p ^ 43 * (cutLength (m + 1) p ^ 51)⁻¹) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hL (hdiff.trans
          (mul_le_mul_of_nonneg_left hb (by positivity))) (norm_nonneg _) (by positivity))
    _ = 1 * (cutLength (m + 1) p ^ 1)⁻¹ := by field_simp
    _ ≤ (2 * cutLength (m + 1) p ^ 0)⁻¹ :=
        mul_inv_cutLength_pow_le hl two_pos (by norm_num) le_rfl
    _ = 1 / 2 := by norm_num

/-- **Existence of the slope map.** -/
theorem nonempty_tiltSurfaceData : Nonempty (TiltSurfaceData m p s₀) := by
  have hl := h.rate_pos
  have hE := cutLength_pos (m + 1) p
  have hr : ∀ b ∈ closedBall (0 : Fin m → ℂ) (cutLength (m + 1) p ^ 51)⁻¹,
      ‖b‖ < (cutLength (m + 1) p ^ 17)⁻¹ := fun b hb =>
    (mem_closedBall_zero_iff.1 hb).trans_lt (inv_cutLength_pow_lt hl (by omega))
  obtain ⟨L, hLunit, hL, hLT⟩ := h.exists_inverse_hessian
  have hH0w : ∀ w ∈ closedBall (0 : Fin m → ℂ) (cutLength (m + 1) p ^ 59)⁻¹,
      ‖gradientMap R s₀ (0, w)‖ ≤
        (cutLength (m + 1) p ^ 51)⁻¹ / (2 * cutLength (m + 1) p ^ 7) := fun w hw => by
    rw [h.gradientMap_zero, norm_neg]
    calc ‖w‖ ≤ 1 * (cutLength (m + 1) p ^ 59)⁻¹ := by
          rw [one_mul]; exact mem_closedBall_zero_iff.1 hw
      _ ≤ (2 * cutLength (m + 1) p ^ 58)⁻¹ :=
          mul_inv_cutLength_pow_le hl two_pos (by norm_num) le_rfl
      _ = _ := by field_simp
  have hDw : ∀ b w : Fin m → ℂ, ‖fderiv ℂ (fun w' => gradientMap R s₀ (b, w')) w‖ ≤ 1 :=
    fun b w => by
      have hd : HasFDerivAt (fun w' => gradientMap R s₀ (b, w'))
          (-ContinuousLinearMap.id ℂ (Fin m → ℂ)) w :=
        (hasFDerivAt_id w).const_sub (-coordCLM m (fderiv ℂ R b) - ofRealVec s₀)
      rw [hd.fderiv, norm_neg]
      exact ContinuousLinearMap.norm_id_le
  obtain ⟨β, hβ0, hβ, huniq, hlip, hcd, -, -⟩ :=
    exists_implicit_quant (H := gradientMap R s₀) (r_z := (cutLength (m + 1) p ^ 51)⁻¹)
      (r_w := (cutLength (m + 1) p ^ 59)⁻¹) (M_L := cutLength (m + 1) p ^ 7) (M_w := 1)
      (by positivity) (by positivity) (by positivity) zero_le_one
      ⟨_, isOpen_ball.prod isOpen_univ, fun q hq =>
        ⟨mem_ball_zero_iff.2 (hr q.1 hq.1), mem_univ _⟩, h.contDiffOn_gradientMap⟩
      (by rw [h.gradientMap_zero, neg_zero]) L hLunit hL
      (fun b hb w _ => h.norm_comp_fderiv_gradientMap_sub_id_le hL hLT
        (mem_closedBall_zero_iff.1 hb) w) hH0w fun b _ w _ => hDw b w
  have hmem : ∀ s ∈ closedBall (ofRealVec s₀) (cutLength (m + 1) p ^ 59)⁻¹,
      s - ofRealVec s₀ ∈ closedBall (0 : Fin m → ℂ) (cutLength (m + 1) p ^ 59)⁻¹ := fun s hs =>
    mem_closedBall_zero_iff.2 (mem_closedBall_iff_norm.1 hs)
  exact ⟨{
    t₀ := t₀
    R := R
    β := fun s => β (s - ofRealVec s₀)
    isCriticalSurface := h
    β_center := by simp only [sub_self, hβ0]
    β_contDiffOn := hcd.comp (contDiffOn_id.sub contDiffOn_const) fun s hs =>
      mem_ball_zero_iff.2 (mem_ball_iff_norm.1 hs)
    norm_β_le := fun s hs => mem_closedBall_zero_iff.1 (hβ _ (hmem s hs)).1
    fderiv_R_β := fun s hs v => by
      have hcoord : ∀ j, coordCLM m (fderiv ℂ R (β (s - ofRealVec s₀))) j = -s j := fun j => by
        have h1 := congrFun (hβ _ (hmem s hs)).2 j
        simp only [gradientMap, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at h1
        linear_combination -h1
      rw [apply_eq_sum_coordCLM, ← sum_neg_distrib]
      exact sum_congr rfl fun j _ => by rw [hcoord]; ring
    norm_β_sub_le := fun s₁ hs₁ s₂ hs₂ => by
      have h1 := hlip _ (hmem s₁ hs₁) _ (hmem s₂ hs₂)
      rw [sub_sub_sub_cancel_right, mul_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_cutLength_pow_le hl (by norm_num) le_rfl) (norm_nonneg _))
    β_star := fun s hs => by
      have hs' : star s ∈ closedBall (ofRealVec s₀) (cutLength (m + 1) p ^ 59)⁻¹ := by
        rw [mem_closedBall_iff_norm, ← star_ofRealVec s₀, ← star_sub, norm_star]
        exact mem_closedBall_iff_norm.1 hs
      obtain ⟨h1, h2⟩ := hβ _ (hmem s hs)
      refine (huniq _ (hmem _ hs') (star (β (s - ofRealVec s₀)))
        (mem_closedBall_zero_iff.2 ((norm_star _).trans_le (mem_closedBall_zero_iff.1 h1))) ?_).symm
      rw [show star s - ofRealVec s₀ = star (s - ofRealVec s₀) by rw [star_sub, star_ofRealVec],
        h.gradientMap_star (hr _ h1), h2, star_zero] }⟩

end IsCriticalSurface

namespace TiltSurfaceData

variable (T : TiltSurfaceData m p s₀)
include T

/-- The bias is subcritical and positive. -/
theorem rate_pos : 0 < invCorrLength (m + 1) p :=
  T.isCriticalSurface.rate_pos

/-- The setting at the slope `s₀`: the base tilt attains the decay norm at `(1, s₀)`. -/
theorem isSlopeTilt : IsSlopeTilt p s₀ T.t₀ :=
  T.isCriticalSurface.toIsSlopeTilt

/-- The base tilt lies in the Wulff shape. -/
theorem ht₀ : IsSupportingTilt p 0 T.t₀ :=
  T.isCriticalSurface.isSupportingTilt

/-- The lower bound of the norm of the base tilt that the renewal estimates need. -/
theorem le_mul_norm_t₀ : invCorrLength (m + 1) p ≤ ((m + 1 : ℕ) : ℝ) * ‖T.t₀‖ :=
  T.isCriticalSurface.le_mul_norm

/-- The surface passes through the origin. -/
theorem R_zero : T.R 0 = 0 :=
  T.isCriticalSurface.zero

/-- The surface is analytic on the ball of radius `1 / E ^ 17`. -/
theorem R_smooth : ContDiffOn ℂ ⊤ T.R (ball 0 (cutLength (m + 1) p ^ 17)⁻¹) :=
  T.isCriticalSurface.contDiffOn

/-- The points of the surface are small solutions of `F(R(b), b) = 1`. -/
theorem R_eq_one : ∀ b ∈ closedBall (0 : Fin m → ℂ) (cutLength (m + 1) p ^ 17)⁻¹,
    ‖T.R b‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹ ∧ T.F (Fin.cons (T.R b) b) = 1 := fun b hb =>
  ⟨T.isCriticalSurface.norm_le b (mem_closedBall_zero_iff.1 hb),
    T.isCriticalSurface.eq_one b (mem_closedBall_zero_iff.1 hb)⟩

/-! ### The slope map on the complex ball -/

/-- The patch of radius `1 / E ^ 130` lies in the domain of the slope map. -/
theorem ball_subset_ball : ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹ ⊆
    ball (ofRealVec s₀) (cutLength (m + 1) p ^ 59)⁻¹ :=
  Metric.ball_subset_ball (inv_cutLength_pow_le T.rate_pos (by omega))

/-- The patch of radius `1 / E ^ 130` lies in the closed domain of the slope map. -/
theorem ball_subset_closedBall : ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹ ⊆
    closedBall (ofRealVec s₀) (cutLength (m + 1) p ^ 59)⁻¹ :=
  T.ball_subset_ball.trans Metric.ball_subset_closedBall

/-- The slope map is analytic on the patch. -/
theorem β_smooth : ContDiffOn ℂ ⊤ T.β (ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹) :=
  T.β_contDiffOn.mono T.ball_subset_ball

/-- The displacements stay in the inner half of the domain of the surface. -/
theorem norm_β_lt {s : Fin m → ℂ}
    (hs : s ∈ closedBall (ofRealVec s₀) (cutLength (m + 1) p ^ 59)⁻¹) :
    ‖T.β s‖ < (cutLength (m + 1) p ^ 17)⁻¹ :=
  (T.norm_β_le s hs).trans_lt (inv_cutLength_pow_lt T.rate_pos (by omega))

/-- **The second derivative of the surface inverts the derivative of the slope map**:
`D ^ 2 R(β(s)) [Dβ(s) v, w] = - v · w`. -/
theorem hessian_fderiv_β {s : Fin m → ℂ}
    (hs : s ∈ ball (ofRealVec s₀) (cutLength (m + 1) p ^ 59)⁻¹) (v w : Fin m → ℂ) :
    iteratedFDeriv ℂ 2 T.R (T.β s) ![fderiv ℂ T.β s v, w] = -∑ j, v j * w j := by
  have hβ := ((T.β_contDiffOn.contDiffAt (isOpen_ball.mem_nhds hs)).differentiableAt
    (by simp)).hasFDerivAt
  have hR := (((T.isCriticalSurface.contDiffAt
    (T.norm_β_lt (Metric.ball_subset_closedBall hs))).fderiv_right (m := 1)
      (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have h1 := (ContinuousLinearMap.apply ℂ ℂ w).hasFDerivAt.comp s (hR.comp s hβ)
  let ℓ : (Fin m → ℂ) →L[ℂ] ℂ :=
    -∑ j, (w j) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j
  have hℓ : ∀ u, ℓ u = -∑ j, u j * w j := fun u => by
    simp only [ℓ, _root_.neg_apply, _root_.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
  have heq : (ContinuousLinearMap.apply ℂ ℂ w ∘ fderiv ℂ T.R ∘ T.β) =ᶠ[nhds s] ℓ := by
    filter_upwards [isOpen_ball.mem_nhds hs] with u hu
    exact (T.fderiv_R_β u (Metric.ball_subset_closedBall hu) w).trans (hℓ u).symm
  have h2 := h1.unique (ℓ.hasFDerivAt.congr_of_eventuallyEq heq)
  rw [iteratedFDeriv_two_apply, ← hℓ]
  exact congrArg (fun L : (Fin m → ℂ) →L[ℂ] ℂ => L v) h2

/-- The points `β(s) + i θ` of the patch lie in the inner half of the domain of the surface. -/
theorem norm_β_add_smul_le {s θ : Fin m → ℂ}
    (hs : s ∈ ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹)
    (hθ : ‖θ‖ ≤ (cutLength (m + 1) p ^ 30)⁻¹) :
    ‖T.β s + Complex.I • θ‖ ≤ (cutLength (m + 1) p ^ 17)⁻¹ / 2 := by
  have h1 := T.norm_β_le s (T.ball_subset_closedBall hs)
  have h2 := inv_cutLength_pow_le T.rate_pos (show 30 ≤ 51 by omega)
  have h3 := mul_inv_cutLength_pow_le_inv (c := 4) T.rate_pos (by norm_num)
    (show 17 + 1 ≤ 30 by omega)
  have h4 : ‖Complex.I • θ‖ = ‖θ‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  linarith [norm_add_le (T.β s) (Complex.I • θ)]

/-- The displacements of the patch lie in the inner half of the domain of the surface. -/
theorem norm_β_le_half {s : Fin m → ℂ}
    (hs : s ∈ ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹) :
    ‖T.β s‖ ≤ (cutLength (m + 1) p ^ 17)⁻¹ / 2 := by
  simpa using T.norm_β_add_smul_le hs (θ := 0)
    (by rw [norm_zero]; exact inv_nonneg.2 (pow_nonneg (cutLength_pos _ p).le _))

/-! ### The slope map at the real points -/

/-- At the real points of the patch the displacements are at most `1 / E ^ 122`. -/
theorem norm_β_ofRealVec_le {s : Fin m → ℝ}
    (hs : ofRealVec s ∈ ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹) :
    ‖T.β (ofRealVec s)‖ ≤ (cutLength (m + 1) p ^ 122)⁻¹ := by
  have hE := cutLength_pos (m + 1) p
  have h1 := T.norm_β_sub_le _ (T.ball_subset_closedBall hs) (ofRealVec s₀)
    (mem_closedBall_self (by positivity))
  rw [T.β_center, sub_zero] at h1
  calc ‖T.β (ofRealVec s)‖
      ≤ cutLength (m + 1) p ^ 8 * (cutLength (m + 1) p ^ 130)⁻¹ :=
        h1.trans (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hs).le (by positivity))
    _ = (cutLength (m + 1) p ^ 122)⁻¹ := by field_simp

/-- At the real points of the patch the displacements are real. -/
theorem im_β {s : Fin m → ℝ}
    (hs : ofRealVec s ∈ closedBall (ofRealVec s₀) (cutLength (m + 1) p ^ 59)⁻¹) (j : Fin m) :
    (T.β (ofRealVec s) j).im = 0 := by
  have h1 := T.β_star _ hs
  rw [star_ofRealVec] at h1
  have h2 := congrArg Complex.im (congrFun h1 j)
  rw [Pi.star_apply, Complex.star_def, Complex.conj_im] at h2
  linarith

/-- At the real points of the patch the displacement of the first coordinate is real, and both
displacements are small. -/
theorem β_real (s : Fin m → ℝ)
    (hs : ofRealVec s ∈ ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹) :
    (∀ j, (T.β (ofRealVec s) j).im = 0) ∧ (T.R (T.β (ofRealVec s))).im = 0 ∧
      ‖T.β (ofRealVec s)‖ ≤ (cutLength (m + 1) p ^ 122)⁻¹ ∧
      ‖T.R (T.β (ofRealVec s))‖ ≤ (cutLength (m + 1) p ^ 114)⁻¹ := by
  have hl := T.rate_pos
  have hE := cutLength_pos (m + 1) p
  have him := T.im_β (T.ball_subset_closedBall hs)
  have hβ := T.norm_β_ofRealVec_le hs
  have hβ17 := hβ.trans (inv_cutLength_pow_le hl (show 17 ≤ 122 by omega))
  refine ⟨him, ?_, hβ, ?_⟩
  · rw [← ofRealVec_re him] at hβ17 ⊢
    exact T.isCriticalSurface.im_apply_ofRealVec ((norm_ofRealVec _).symm.trans_le hβ17)
  · have h1 := T.isCriticalSurface.norm_sub_le _ 0 hβ17 (by rw [norm_zero]; positivity)
    rw [T.R_zero, sub_zero, sub_zero] at h1
    calc ‖T.R (T.β (ofRealVec s))‖
        ≤ cutLength (m + 1) p ^ 7 * (cutLength (m + 1) p ^ 122)⁻¹ :=
          h1.trans (mul_le_mul_of_nonneg_left hβ (by positivity))
      _ = (cutLength (m + 1) p ^ 115)⁻¹ := by field_simp
      _ ≤ (cutLength (m + 1) p ^ 114)⁻¹ := inv_cutLength_pow_le hl (by omega)

end TiltSurfaceData

end Percolation.Expansion
