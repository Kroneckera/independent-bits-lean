/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.Surface.Rate

/-!
# Strict convexity of the local rate

Outline: `GUIDE.md` §12.14a. Let `Ξ` be the local rate at the slope `s₀`, and let `v = Dβ(s) h` for
a real slope `s` of the patch and a real vector `h`. Then `D ^ 2 Ξ(s) [h, h] = v · h`. Since `β`
inverts the gradient of `-R`, this is `- D ^ 2 R(β(s)) [v, v]`, which is at least `|v| ^ 2 / E ^ 7`.
On the other hand the coordinates of `h = - D ^ 2 R(β(s)) v` are at most `E ^ 25 ‖v‖`.

* `Percolation.Expansion.TiltSurfaceData.rate_hessian_ge`: the lower bound for `D ^ 2 Ξ`.
-/

@[expose] public section

open Finset Metric Set

namespace Percolation.Expansion

open Percolation.Lattice

variable {m : ℕ} {p : unitInterval} {s₀ : Fin m → ℝ}

namespace TiltSurfaceData

variable (T : TiltSurfaceData m p s₀)

/-- The derivative of the slope map at a real point maps real vectors to real vectors. -/
theorem im_fderiv_β {s : Fin m → ℝ} (hs : s ∈ ball s₀ (cutLength (m + 1) p ^ 130)⁻¹)
    (h : Fin m → ℝ) (j : Fin m) : (fderiv ℂ T.β (ofRealVec s) (ofRealVec h) j).im = 0 := by
  have hβ := T.β_smooth.contDiffAt (isOpen_ball.mem_nhds (ofRealVec_mem_ball_iff.2 hs))
  have hj := hasFDerivAt_pi'.1 (hβ.differentiableAt (by simp)).hasFDerivAt j
  have h1 := im_fderiv_ofRealVec_eq_zero (f := fun b => T.β b j)
    ((contDiffAt_pi.1 hβ j).of_le (by simp)) (by
      filter_upwards [isOpen_ball.mem_nhds hs] with u hu
      exact T.im_β (T.ball_subset_closedBall (ofRealVec_mem_ball_iff.2 hu)) j) h
  rwa [hj.fderiv] at h1

/-- The slope is controlled by the displacement: `|h j| ≤ E ^ 25 ‖Dβ(s) h‖`. -/
theorem norm_apply_le_mul_norm_fderiv_β {s : Fin m → ℂ}
    (hs : s ∈ ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹) (h : Fin m → ℂ) (j : Fin m) :
    ‖h j‖ ≤ cutLength (m + 1) p ^ 25 * ‖fderiv ℂ T.β s h‖ := by
  have h1 := T.hessian_fderiv_β (T.ball_subset_ball hs) h (Pi.single j 1)
  have h2 := (iteratedFDeriv ℂ 2 T.R (T.β s)).le_opNorm ![fderiv ℂ T.β s h, Pi.single j 1]
  have h3 : ∑ k, h k * (Pi.single j 1 : Fin m → ℂ) k = h j := by simp [Pi.single_apply]
  rw [h1, h3, norm_neg, Fin.prod_univ_two] at h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.norm_single, norm_one, mul_one] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right
    (T.isCriticalSurface.norm_iteratedFDeriv_le (T.norm_β_le_half hs)).1 (norm_nonneg _))

/-- **Strict convexity of the local rate** on the patch. -/
theorem rate_hessian_ge : ∀ s' ∈ ball s₀ (cutLength (m + 1) p ^ 130)⁻¹, ∀ h : Fin m → ℝ,
    (patchScale m p)⁻¹ * ∑ j : Fin m, h j ^ 2 ≤
      iteratedFDeriv ℝ 2 (fun u : Fin m → ℝ =>
        ∑ i, T.tLoc u i * (Fin.cons (1 : ℝ) u : Fin (m + 1) → ℝ) i) s' ![h, h] := by
  intro s' hs' h
  have hl := T.rate_pos
  have hE := cutLength_pos (m + 1) p
  have hs := ofRealVec_mem_ball_iff.2 hs'
  set v := fderiv ℂ T.β (ofRealVec s') (ofRealVec h) with hv
  set w : Fin m → ℝ := fun j => (v j).re
  have hvw : ofRealVec w = v := ofRealVec_re (T.im_fderiv_β hs' h)
  have hW : 0 ≤ ∑ j, w j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hval : iteratedFDeriv ℝ 2 (fun u : Fin m → ℝ =>
      ∑ i, T.tLoc u i * (Fin.cons (1 : ℝ) u : Fin (m + 1) → ℝ) i) s' ![h, h] =
        (-iteratedFDeriv ℂ 2 T.R (T.β (ofRealVec s')) ![ofRealVec w, ofRealVec w]).re := by
    have hvec : (fun i => ofRealVec ((![h, h] : Fin 2 → Fin m → ℝ) i)) =
        ![ofRealVec h, ofRealVec h] := by
      ext i j; fin_cases i <;> rfl
    simp only [T.sum_tLoc_mul_eq]
    rw [iteratedFDeriv_re_ofRealVec (T.contDiffAt_complexRate hs') (by simp), hvec,
      T.iteratedFDeriv_two_complexRate (T.ball_subset_ball hs), hvw, hv,
      T.hessian_fderiv_β (T.ball_subset_ball hs), neg_neg]
    exact congrArg Complex.re (sum_congr rfl fun j _ => mul_comm _ _)
  have hlow := T.isCriticalSurface.le_re_neg_hessian
    (T.norm_β_le _ (T.ball_subset_closedBall hs)) w
  have hh : ∑ j, h j ^ 2 ≤ cutLength (m + 1) p ^ 51 * ∑ j, w j ^ 2 := by
    have hterm : ∀ j ∈ Finset.univ, h j ^ 2 ≤ cutLength (m + 1) p ^ 50 * ∑ j, w j ^ 2 :=
      fun j _ => by
        have h1 := T.norm_apply_le_mul_norm_fderiv_β hs (ofRealVec h) j
        rw [ofRealVec_apply, Complex.norm_real, ← hv, ← hvw, norm_ofRealVec] at h1
        calc h j ^ 2 = ‖h j‖ ^ 2 := (sq_abs _).symm
          _ ≤ (cutLength (m + 1) p ^ 25 * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = cutLength (m + 1) p ^ 50 * ‖w‖ ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq w) (by positivity)
    have hm : (m : ℝ) ≤ cutLength (m + 1) p :=
      (Nat.cast_le.2 (Nat.le_succ m)).trans (dim_le_cutLength hl)
    calc ∑ j, h j ^ 2 ≤ m * (cutLength (m + 1) p ^ 50 * ∑ j, w j ^ 2) := by
          simpa using sum_le_card_nsmul univ _ _ hterm
      _ ≤ cutLength (m + 1) p * (cutLength (m + 1) p ^ 50 * ∑ j, w j ^ 2) :=
          mul_le_mul_of_nonneg_right hm (by positivity)
      _ = cutLength (m + 1) p ^ 51 * ∑ j, w j ^ 2 := by ring
  rw [hval]
  calc (patchScale m p)⁻¹ * ∑ j, h j ^ 2
      ≤ (cutLength (m + 1) p ^ 58)⁻¹ * (cutLength (m + 1) p ^ 51 * ∑ j, w j ^ 2) :=
        mul_le_mul (inv_anti₀ (by positivity) (cutLength_pow_le_patchScale hl (by omega))) hh
          (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = (cutLength (m + 1) p ^ 7)⁻¹ * ∑ j, w j ^ 2 := by field_simp
    _ ≤ _ := hlow

end TiltSurfaceData

end Percolation.Expansion
