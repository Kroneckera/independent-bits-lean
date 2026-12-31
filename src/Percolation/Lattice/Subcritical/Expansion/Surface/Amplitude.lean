/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.Surface.Phase

/-!
# The amplitude of the oscillatory integral

Outline: `GUIDE.md` §12.14a. The residue of `G / (1 - F)` at the pole `z = R(b)` is, up to the sign,
the amplitude `A(s, θ) = G(R(b), b) / ∂F(R(b), b)` with `b = β(s) + i θ`. Near the origin the
denominator is close to the drift `γ > 0`, so `A` is analytic and at most `E ^ 6`, where
`E = cutLength (m + 1) p`. At `θ = 0` and a real slope it is real and at least `1 / E ^ 6`, because
`G(0) ≥ 1 / E`. All functions are real at the real points, so for real slopes a change of the sign
of a real frequency conjugates the amplitude and the phase.

* `Percolation.Expansion.TiltSurfaceData.hA_smooth`,
  `Percolation.Expansion.TiltSurfaceData.hA_bound`: analyticity and the upper bound.
* `Percolation.Expansion.TiltSurfaceData.hreal_A0`: the lower bound at the frequency zero.
* `Percolation.Expansion.TiltSurfaceData.hreal_conj`: the symmetry under conjugation.
-/

@[expose] public section

open Finset Metric Set

namespace Percolation.Expansion

open Percolation.Lattice

variable {m : ℕ} {p : unitInterval} {s₀ : Fin m → ℝ}

namespace IsCriticalSurface

variable {t₀ : Fin (m + 1) → ℝ} {R : (Fin m → ℂ) → ℂ} (h : IsCriticalSurface p s₀ t₀ R)
include h

/-- The residue `G / ∂F` on the critical surface is at most `E ^ 6`. -/
theorem norm_residue_le {b : Fin m → ℂ} (hb : ‖b‖ ≤ (cutLength (m + 1) p ^ 17)⁻¹) :
    ‖endTransform p t₀ (Fin.cons (R b) b) /
      deriv (fun z => stepTransform p t₀ (Fin.cons z b)) (R b)‖ ≤ cutLength (m + 1) p ^ 6 := by
  have hl := h.rate_pos
  have hE := cutLength_pos (m + 1) p
  have hb10 := hb.trans (inv_cutLength_pow_le hl (show 10 ≤ 17 by omega))
  rw [norm_div]
  calc ‖endTransform p t₀ (Fin.cons (R b) b)‖ /
        ‖deriv (fun z => stepTransform p t₀ (Fin.cons z b)) (R b)‖
      ≤ cutLength (m + 1) p ^ 3 / (2 * cutLength (m + 1) p ^ 2)⁻¹ :=
        div_le_div₀ (by positivity) (h.norm_endTransform_le
          (laplaceTube_subset_closedLaplaceTube _ _ (h.cons_mem_laplaceTube hb))) (by positivity)
            (h.le_norm_deriv_stepTransform (h.norm_le b hb) hb10)
    _ = 2 * cutLength (m + 1) p ^ 5 := by field_simp
    _ ≤ cutLength (m + 1) p ^ 6 := mul_cutLength_pow_le hl (by norm_num) le_rfl

/-- The residue on the critical surface commutes with conjugation. -/
theorem residue_star {b : Fin m → ℂ} (hb : ‖b‖ ≤ (cutLength (m + 1) p ^ 17)⁻¹) :
    endTransform p t₀ (Fin.cons (R (star b)) (star b)) /
        deriv (fun z => stepTransform p t₀ (Fin.cons z (star b))) (R (star b)) =
      star (endTransform p t₀ (Fin.cons (R b) b) /
        deriv (fun z => stepTransform p t₀ (Fin.cons z b)) (R b)) := by
  have hstar : (Fin.cons (star (R b)) (star b) : Fin (m + 1) → ℂ) = star (Fin.cons (R b) b) := by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [h.apply_star hb, h.deriv_stepTransform_star (h.norm_le b hb)
    (hb.trans (inv_cutLength_pow_le h.rate_pos (by omega))), hstar, endTransform_star, star_div₀]

/-- **The residue at a small real point of the surface** is at least `1 / E ^ 6`. -/
theorem inv_le_re_residue {b : Fin m → ℂ} (hb : ‖b‖ ≤ (cutLength (m + 1) p ^ 17)⁻¹)
    (hstar : star b = b) : (cutLength (m + 1) p ^ 6)⁻¹ ≤
      (endTransform p t₀ (Fin.cons (R b) b) /
        deriv (fun z => stepTransform p t₀ (Fin.cons z b)) (R b)).re := by
  have hl := h.rate_pos
  have hE := cutLength_pos (m + 1) p
  have hb10 := hb.trans (inv_cutLength_pow_le hl (show 10 ≤ 17 by omega))
  have hRb := h.norm_le b hb
  have hn : ‖(Fin.cons (R b) b : Fin (m + 1) → ℂ)‖ ≤ (cutLength (m + 1) p ^ 10)⁻¹ :=
    (norm_cons_le_iff (by positivity)).2 ⟨hRb, hb10⟩
  set D := deriv (fun z => stepTransform p t₀ (Fin.cons z b)) (R b)
  -- the denominator is real
  have hD : D = (D.re : ℂ) := by
    have h1 := h.deriv_stepTransform_star hRb hb10
    rw [← h.apply_star hb, hstar] at h1
    exact (Complex.conj_eq_iff_re.1 h1.symm).symm
  have hDpos : 0 < D.re :=
    (half_pos h.stepDrift_pos).trans_le (h.le_re_deriv_stepTransform hRb hb10)
  -- the numerator is close to its value at the origin
  have hG : (cutLength (m + 1) p)⁻¹ / 2 ≤ (endTransform p t₀ (Fin.cons (R b) b)).re := by
    have h1 := (Complex.abs_re_le_norm _).trans (h.norm_endTransform_sub_le
      (ζ := Fin.cons (R b) b) (ζ' := 0)
      (mem_closedLaplaceTube_of_norm_le (hn.trans (inv_cutLength_pow_le hl (by omega))))
      (mem_closedLaplaceTube_of_norm_le (by rw [norm_zero]; positivity)))
    have h2 : cutLength (m + 1) p ^ 5 * ‖(Fin.cons (R b) b : Fin (m + 1) → ℂ) - 0‖ ≤
        (cutLength (m + 1) p ^ 5)⁻¹ := by
      rw [sub_zero]
      exact (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq (by field_simp)
    have h3 := mul_inv_cutLength_pow_le_inv (c := 2) hl (by norm_num) (show 1 + 1 ≤ 5 by omega)
    rw [pow_one] at h3
    rw [Complex.sub_re] at h1
    linarith [(abs_le.1 h1).1, h.inv_cutLength_le_re_endTransform_zero]
  rw [hD, Complex.div_ofReal_re]
  calc (cutLength (m + 1) p ^ 6)⁻¹ ≤ (4 * cutLength (m + 1) p ^ 4)⁻¹ := by
        simpa using mul_inv_cutLength_pow_le (c := 1) (k := 4) hl (by norm_num) (by norm_num)
          (show 4 + 1 ≤ 6 by omega)
    _ = (cutLength (m + 1) p)⁻¹ / 2 / (2 * cutLength (m + 1) p ^ 3) := by field_simp; norm_num
    _ ≤ _ := div_le_div₀ ((by positivity : (0 : ℝ) ≤ (cutLength (m + 1) p)⁻¹ / 2).trans hG) hG
        hDpos (h.re_deriv_stepTransform_le hRb hb10)

end IsCriticalSurface

namespace TiltSurfaceData

variable (T : TiltSurfaceData m p s₀)
include T

/-- The amplitude is the residue on the critical surface at the point `β(s) + i θ`. -/
theorem A_apply (s θ : Fin m → ℂ) : T.A (s, θ) =
    endTransform p T.t₀ (Fin.cons (T.R (T.β s + Complex.I • θ)) (T.β s + Complex.I • θ)) /
      deriv (fun z => stepTransform p T.t₀ (Fin.cons z (T.β s + Complex.I • θ)))
        (T.R (T.β s + Complex.I • θ)) :=
  rfl

/-- **The amplitude is analytic.** -/
theorem hA_smooth : ContDiffOn ℂ ⊤ T.A (ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹ ×ˢ
    ball 0 (cutLength (m + 1) p ^ 30)⁻¹) := by
  have h := T.isCriticalSurface
  have hb : ∀ q ∈ ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹ ×ˢ
      ball (0 : Fin m → ℂ) (cutLength (m + 1) p ^ 30)⁻¹,
      ‖T.β q.1 + Complex.I • q.2‖ ≤ (cutLength (m + 1) p ^ 17)⁻¹ := fun q hq =>
    (T.norm_point_lt hq.1 (mem_ball_zero_iff.1 hq.2).le).le
  have hζ : ∀ q ∈ ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹ ×ˢ
      ball (0 : Fin m → ℂ) (cutLength (m + 1) p ^ 30)⁻¹,
      ContDiffAt ℂ ⊤ (fun q : (Fin m → ℂ) × (Fin m → ℂ) => (Fin.cons
        (T.R (T.β q.1 + Complex.I • q.2)) (T.β q.1 + Complex.I • q.2) : Fin (m + 1) → ℂ)) q :=
    fun q hq => (consCLM m).contDiff.contDiffAt.comp q
      ((T.contDiffAt_R_point hq).prodMk (T.contDiffAt_point hq.1))
  have hderiv : ∀ q ∈ ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹ ×ˢ
      ball (0 : Fin m → ℂ) (cutLength (m + 1) p ^ 30)⁻¹,
      deriv (fun z => stepTransform p T.t₀ (Fin.cons z (T.β q.1 + Complex.I • q.2)))
          (T.R (T.β q.1 + Complex.I • q.2)) =
        fderiv ℂ (stepTransform p T.t₀) (Fin.cons (T.R (T.β q.1 + Complex.I • q.2))
          (T.β q.1 + Complex.I • q.2)) (Fin.cons 1 0) := fun q hq =>
    (h.hasDerivAt_stepTransform_cons (h.cons_mem_laplaceTube (hb q hq))).deriv
  have hnum : ContDiffOn ℂ ⊤ (fun q : (Fin m → ℂ) × (Fin m → ℂ) => endTransform p T.t₀
      (Fin.cons (T.R (T.β q.1 + Complex.I • q.2)) (T.β q.1 + Complex.I • q.2)))
      (ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹ ×ˢ
        ball 0 (cutLength (m + 1) p ^ 30)⁻¹) := fun q hq =>
    (ContDiffAt.comp q (h.contDiffAt_endTransform (h.cons_mem_laplaceTube (hb q hq)))
      (hζ q hq)).contDiffWithinAt
  have hden : ContDiffOn ℂ ⊤ (fun q : (Fin m → ℂ) × (Fin m → ℂ) =>
      fderiv ℂ (stepTransform p T.t₀) (Fin.cons (T.R (T.β q.1 + Complex.I • q.2))
        (T.β q.1 + Complex.I • q.2)) (Fin.cons 1 0))
      (ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹ ×ˢ
        ball 0 (cutLength (m + 1) p ^ 30)⁻¹) := fun q hq =>
    ((ContDiffAt.comp (g := fderiv ℂ (stepTransform p T.t₀)) q ((h.contDiffAt_stepTransform
      (h.cons_mem_laplaceTube (hb q hq))).fderiv_right (m := ⊤) (by simp)) (hζ q hq)).clm_apply
        contDiffAt_const).contDiffWithinAt
  refine (hnum.div hden fun q hq => ?_).congr fun q hq =>
    congrArg (endTransform p T.t₀ _ / ·) (hderiv q hq)
  rw [← hderiv q hq]
  exact h.deriv_stepTransform_ne_zero (h.norm_le _ (hb q hq))
    ((hb q hq).trans (inv_cutLength_pow_le h.rate_pos (by omega)))

/-- **The amplitude is at most `E ^ 6`.** -/
theorem hA_bound : ∀ s ∈ ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹,
    ∀ θ ∈ ball (0 : Fin m → ℂ) (cutLength (m + 1) p ^ 30)⁻¹,
      ‖T.A (s, θ)‖ ≤ cutLength (m + 1) p ^ 6 := fun _ hs _ hθ =>
  T.isCriticalSurface.norm_residue_le (T.norm_point_lt hs (mem_ball_zero_iff.1 hθ).le).le

/-- A change of the sign of a real frequency conjugates the point `β(s) + i θ`. -/
theorem star_point {s : Fin m → ℝ}
    (hs : ofRealVec s ∈ ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹) (θ : Fin m → ℝ) :
    star (T.β (ofRealVec s) + Complex.I • ofRealVec θ) =
      T.β (ofRealVec s) + Complex.I • fun j => (-(θ j) : ℂ) := by
  rw [star_add, ← T.β_star _ (T.ball_subset_closedBall hs), star_ofRealVec, star_smul,
    star_ofRealVec, Complex.star_def, Complex.conj_I]
  ext j
  simp

/-- **The amplitude at the frequency zero** is real and at least `1 / E ^ 6` at the real slopes. -/
theorem hreal_A0 : ∀ s : Fin m → ℝ,
    ofRealVec s ∈ ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹ →
      (T.A (ofRealVec s, 0)).im = 0 ∧
        (cutLength (m + 1) p ^ 6)⁻¹ ≤ (T.A (ofRealVec s, 0)).re := by
  intro s hs
  have hb := (T.norm_β_lt (T.ball_subset_closedBall hs)).le
  have hstar : star (T.β (ofRealVec s)) = T.β (ofRealVec s) := by
    rw [← T.β_star _ (T.ball_subset_closedBall hs), star_ofRealVec]
  have hA : T.A (ofRealVec s, 0) = endTransform p T.t₀
      (Fin.cons (T.R (T.β (ofRealVec s))) (T.β (ofRealVec s))) /
        deriv (fun z => stepTransform p T.t₀ (Fin.cons z (T.β (ofRealVec s))))
          (T.R (T.β (ofRealVec s))) := by
    rw [T.A_apply, smul_zero, add_zero]
  rw [hA]
  refine ⟨?_, T.isCriticalSurface.inv_le_re_residue hb hstar⟩
  have h1 := T.isCriticalSurface.residue_star hb
  rw [hstar] at h1
  exact Complex.conj_eq_iff_im.1 h1.symm

/-- **Symmetry under conjugation**: for real slopes a change of the sign of a real frequency
conjugates the amplitude and the phase. -/
theorem hreal_conj : ∀ s : Fin m → ℝ,
    ofRealVec s ∈ ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹ → ∀ θ : Fin m → ℝ,
      ‖ofRealVec θ‖ < (cutLength (m + 1) p ^ 30)⁻¹ →
        T.A (ofRealVec s, fun j => (-(θ j) : ℂ)) = star (T.A (ofRealVec s, ofRealVec θ)) ∧
        T.φ (ofRealVec s, fun j => (-(θ j) : ℂ)) = star (T.φ (ofRealVec s, ofRealVec θ)) := by
  intro s hs θ hθ
  have hb := (T.norm_point_lt hs hθ.le).le
  have hstar : star (T.β (ofRealVec s)) = T.β (ofRealVec s) := by
    rw [← T.β_star _ (T.ball_subset_closedBall hs), star_ofRealVec]
  constructor
  · rw [T.A_apply, T.A_apply, ← T.star_point hs θ]
    exact T.isCriticalSurface.residue_star hb
  · have h0 := T.isCriticalSurface.apply_star (T.norm_β_lt (T.ball_subset_closedBall hs)).le
    rw [hstar] at h0
    simp only [TiltSurface.φ]
    rw [← T.star_point hs θ, T.isCriticalSurface.apply_star hb, star_add, star_sub, ← h0]
    simp

end TiltSurfaceData

end Percolation.Expansion
