/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.Surface.Slope

/-!
# The phase of the oscillatory integral

Outline: `GUIDE.md` §12.14a. The phase `φ(s, θ) = R(β(s) + i θ) - R(β(s)) + i s · θ` of a tilt
surface has no linear part, because `β` inverts the gradient of `-R`. Its quadratic part is
`Q(s) [θ, θ] / 2` with `Q(s) = - D ^ 2 R(β(s))`, and the third derivative of `R` bounds the rest by
`E ^ 43 ‖θ‖ ^ 3`, where `E = cutLength (m + 1) p`. Since `R` is strictly concave in the real
directions, the real part of the phase grows quadratically for real frequencies.

* `Percolation.Expansion.TiltSurfaceData.hQ_re`, `Percolation.Expansion.TiltSurfaceData.hQ_bound`:
  the bounds for the quadratic part.
* `Percolation.Expansion.TiltSurfaceData.hφ_cubic`: the cubic remainder.
* `Percolation.Expansion.TiltSurfaceData.hreal_phase`: the lower bound for real frequencies.
-/

@[expose] public section

open Finset Metric Set

namespace Percolation.Expansion

open Percolation.Lattice

variable {m : ℕ} {p : unitInterval} {s₀ : Fin m → ℝ}

namespace TiltSurfaceData

variable (T : TiltSurfaceData m p s₀)
include T

/-! ### The quadratic part -/

/-- The quadratic part is homogeneous of degree two. -/
theorem hQ_smul (s : Fin m → ℂ) (w : ℂ) (u : Fin m → ℂ) :
    T.Q s (w • u) (w • u) = w ^ 2 * T.Q s u u := by
  have h := (iteratedFDeriv ℂ 2 T.R (T.β s)).map_smul_univ (fun _ => w) ![u, u]
  have hvec : (fun i : Fin 2 => w • (![u, u] : Fin 2 → Fin m → ℂ) i) = ![w • u, w • u] := by
    ext i j; fin_cases i <;> rfl
  rw [hvec, Fin.prod_univ_two, smul_eq_mul] at h
  rw [TiltSurface.Q, TiltSurface.Q, h]
  ring

/-- The quadratic part is even. -/
theorem hQ_neg (s u : Fin m → ℂ) : T.Q s (-u) (-u) = T.Q s u u := by
  simpa using T.hQ_smul s (-1) u

/-- The quadratic part depends analytically on the slope. -/
theorem hQ_smooth (u v : Fin m → ℂ) :
    ContDiffOn ℂ ⊤ (fun s => T.Q s u v) (ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹) :=
  fun s hs => by
    have hR := (T.isCriticalSurface.contDiffAt
      (T.norm_β_lt (T.ball_subset_closedBall hs))).iteratedFDeriv_right (i := 2) (m := ⊤) (by simp)
    exact (((ContinuousMultilinearMap.apply ℂ (fun _ : Fin 2 => Fin m → ℂ) ℂ
      ![u, v]).contDiff.contDiffAt.comp s (hR.comp s
        (T.β_smooth.contDiffAt (isOpen_ball.mem_nhds hs)))).neg).contDiffWithinAt

/-- **The quadratic part is positive definite** in the real directions. -/
theorem hQ_re : ∀ s ∈ ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹, ∀ u : Fin m → ℝ,
    (cutLength (m + 1) p ^ 7)⁻¹ * ∑ j, u j ^ 2 ≤ (T.Q s (ofRealVec u) (ofRealVec u)).re :=
  fun s hs u =>
    T.isCriticalSurface.le_re_neg_hessian (T.norm_β_le s (T.ball_subset_closedBall hs)) u

/-- The quadratic part is bounded in the real directions. -/
theorem hQ_bound : ∀ s ∈ ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹, ∀ u : Fin m → ℝ,
    ‖T.Q s (ofRealVec u) (ofRealVec u)‖ ≤ cutLength (m + 1) p ^ 25 * ∑ j, u j ^ 2 := by
  intro s hs u
  have h := (iteratedFDeriv ℂ 2 T.R (T.β s)).le_opNorm ![ofRealVec u, ofRealVec u]
  rw [Fin.prod_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_ofRealVec, ← sq] at h
  rw [TiltSurface.Q, norm_neg]
  exact h.trans (mul_le_mul (T.isCriticalSurface.norm_iteratedFDeriv_le (T.norm_β_le_half hs)).1
    (norm_sq_le_sum_sq u) (sq_nonneg _) (pow_nonneg (cutLength_pos _ p).le _))

/-- The quadratic part is real at the real slopes in the real directions. -/
theorem hreal_Q : ∀ s : Fin m → ℝ, ofRealVec s ∈ ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹ →
    ∀ u : Fin m → ℝ, (T.Q (ofRealVec s) (ofRealVec u) (ofRealVec u)).im = 0 := by
  intro s hs u
  have hβ := T.norm_β_lt (T.ball_subset_closedBall hs)
  rw [← ofRealVec_re (T.β_real s hs).1] at hβ
  have hvec : (fun i => ofRealVec ((![u, u] : Fin 2 → Fin m → ℝ) i)) =
      ![ofRealVec u, ofRealVec u] := by
    ext i j; fin_cases i <;> rfl
  have h := im_iteratedFDeriv_ofRealVec_eq_zero (k := 2) (T.isCriticalSurface.contDiffAt hβ)
    (by simp) (by
      rw [norm_ofRealVec] at hβ
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hβ)] with x hx
      exact T.isCriticalSurface.im_apply_ofRealVec (mem_ball_zero_iff.1 hx).le) ![u, u]
  rw [hvec, ofRealVec_re (T.β_real s hs).1] at h
  rw [TiltSurface.Q, Complex.neg_im, h, neg_zero]

/-! ### The phase -/

/-- The point `β(s) + i θ` depends analytically on `(s, θ)`. -/
theorem contDiffAt_point {q : (Fin m → ℂ) × (Fin m → ℂ)}
    (hq : q.1 ∈ ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹) :
    ContDiffAt ℂ ⊤ (fun q : (Fin m → ℂ) × (Fin m → ℂ) => T.β q.1 + Complex.I • q.2) q :=
  ((T.β_smooth.contDiffAt (isOpen_ball.mem_nhds hq)).comp q contDiffAt_fst).add
    (contDiffAt_snd.const_smul Complex.I)

/-- The points `β(s) + i θ` of the patch lie in the domain of the surface. -/
theorem norm_point_lt {s θ : Fin m → ℂ}
    (hs : s ∈ ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹)
    (hθ : ‖θ‖ ≤ (cutLength (m + 1) p ^ 30)⁻¹) :
    ‖T.β s + Complex.I • θ‖ < (cutLength (m + 1) p ^ 17)⁻¹ :=
  (T.norm_β_add_smul_le hs hθ).trans_lt
    (half_lt_self (inv_pos.2 (pow_pos (cutLength_pos _ p) 17)))

/-- The value `R(β(s) + i θ)` depends analytically on `(s, θ)`. -/
theorem contDiffAt_R_point {q : (Fin m → ℂ) × (Fin m → ℂ)}
    (hq : q ∈ ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹ ×ˢ
      ball 0 (cutLength (m + 1) p ^ 30)⁻¹) :
    ContDiffAt ℂ ⊤ (fun q : (Fin m → ℂ) × (Fin m → ℂ) => T.R (T.β q.1 + Complex.I • q.2)) q :=
  (T.isCriticalSurface.contDiffAt (T.norm_point_lt hq.1 (mem_ball_zero_iff.1 hq.2).le)).comp q
    (T.contDiffAt_point hq.1)

/-- **The phase is analytic.** -/
theorem hφ_smooth : ContDiffOn ℂ ⊤ T.φ (ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹ ×ˢ
    ball 0 (cutLength (m + 1) p ^ 30)⁻¹) := fun q hq => by
  have hR : ContDiffAt ℂ ⊤ (fun q : (Fin m → ℂ) × (Fin m → ℂ) => T.R (T.β q.1)) q :=
    (T.isCriticalSurface.contDiffAt (T.norm_β_lt (T.ball_subset_closedBall hq.1))).comp q
      ((T.β_smooth.contDiffAt (isOpen_ball.mem_nhds hq.1)).comp q contDiffAt_fst)
  have hdot : ContDiffAt ℂ ⊤
      (fun q : (Fin m → ℂ) × (Fin m → ℂ) => Complex.I * ∑ j, q.1 j * q.2 j) q :=
    contDiffAt_const.mul (ContDiffAt.sum fun j _ =>
      (contDiffAt_pi.1 contDiffAt_fst j).mul (contDiffAt_pi.1 contDiffAt_snd j))
  exact (((T.contDiffAt_R_point hq).sub hR).add hdot).contDiffWithinAt

/-- **The cubic remainder of the phase**: `|φ(s, θ) - Q(s) [θ, θ] / 2| ≤ E ^ 43 ‖θ‖ ^ 3`. -/
theorem hφ_cubic : ∀ s ∈ ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹,
    ∀ θ ∈ ball (0 : Fin m → ℂ) (cutLength (m + 1) p ^ 30)⁻¹,
      ‖T.φ (s, θ) - (1 / 2 : ℂ) * T.Q s θ θ‖ ≤ cutLength (m + 1) p ^ 43 * ‖θ‖ ^ 3 := by
  intro s hs θ hθ
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ‖T.β s + t • (Complex.I • θ)‖ ≤
      (cutLength (m + 1) p ^ 17)⁻¹ / 2 := fun t ht => by
    rw [smul_comm]
    refine T.norm_β_add_smul_le hs ?_
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg θ) ht.2).trans (mem_ball_zero_iff.1 hθ).le
  have hr := half_lt_self (inv_pos.2 (pow_pos (cutLength_pos (m + 1) p) 17))
  have h := norm_sub_taylor_le (n := 2) (f := T.R) (x := T.β s) (y := Complex.I • θ)
    (fun t ht => (T.isCriticalSurface.contDiffAt ((hseg t ht).trans_lt hr)).of_le (by simp))
    (fun t ht => (T.isCriticalSurface.norm_iteratedFDeriv_le (hseg t ht)).2)
  have h1 : fderiv ℂ T.R (T.β s) (Complex.I • θ) = -(Complex.I * ∑ j, s j * θ j) := by
    rw [map_smul, T.fderiv_R_β s (T.ball_subset_closedBall hs), smul_eq_mul, mul_neg]
  have h2 : iteratedFDeriv ℂ 2 T.R (T.β s) (fun _ => Complex.I • θ) = T.Q s θ θ := by
    have hvec : (fun _ : Fin 2 => Complex.I • θ) = ![Complex.I • θ, Complex.I • θ] := by
      ext i j; fin_cases i <;> rfl
    have h3 := T.hQ_smul s Complex.I θ
    rw [Complex.I_sq, neg_one_mul, TiltSurface.Q, neg_inj] at h3
    rw [hvec, h3]
  rw [sum_range_succ, sum_range_succ, sum_range_one, iteratedFDeriv_zero_apply,
    iteratedFDeriv_one_apply, h1, h2, norm_smul, Complex.norm_I, one_mul] at h
  refine (congrArg norm ?_).trans_le h
  simp only [TiltSurface.φ, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, inv_one, one_smul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  ring

/-- **The real part of the phase grows quadratically** for real slopes and frequencies. -/
theorem hreal_phase : ∀ s : Fin m → ℝ,
    ofRealVec s ∈ ball (ofRealVec s₀) (cutLength (m + 1) p ^ 130)⁻¹ → ∀ θ : Fin m → ℝ,
      ∑ j, θ j ^ 2 ≤ (cutLength (m + 1) p ^ 52)⁻¹ ^ 2 →
        (cutLength (m + 1) p ^ 8)⁻¹ * ∑ j, θ j ^ 2 ≤ (T.φ (ofRealVec s, ofRealVec θ)).re := by
  intro s hs θ hθ
  have hl := T.rate_pos
  have hE := cutLength_pos (m + 1) p
  have hS : 0 ≤ ∑ j, θ j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hθn : ‖ofRealVec θ‖ ≤ (cutLength (m + 1) p ^ 52)⁻¹ := by
    rw [norm_ofRealVec]
    exact le_of_sq_le_sq ((norm_sq_le_sum_sq θ).trans hθ) (by positivity)
  have hcub := (Complex.abs_re_le_norm _).trans (T.hφ_cubic _ hs (ofRealVec θ)
    (mem_ball_zero_iff.2 (hθn.trans_lt (inv_cutLength_pow_lt hl (by omega)))))
  have hrest : cutLength (m + 1) p ^ 43 * ‖ofRealVec θ‖ ^ 3 ≤
      (cutLength (m + 1) p ^ 9)⁻¹ * ∑ j, θ j ^ 2 :=
    calc cutLength (m + 1) p ^ 43 * ‖ofRealVec θ‖ ^ 3
        = cutLength (m + 1) p ^ 43 * ‖ofRealVec θ‖ * ‖θ‖ ^ 2 := by rw [norm_ofRealVec]; ring
      _ ≤ cutLength (m + 1) p ^ 43 * (cutLength (m + 1) p ^ 52)⁻¹ * ∑ j, θ j ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hθn (by positivity)) (norm_sq_le_sum_sq θ)
            (sq_nonneg _) (by positivity)
      _ = (cutLength (m + 1) p ^ 9)⁻¹ * ∑ j, θ j ^ 2 := by field_simp
  have hhalf : ((1 / 2 : ℂ) * T.Q (ofRealVec s) (ofRealVec θ) (ofRealVec θ)).re =
      (T.Q (ofRealVec s) (ofRealVec θ) (ofRealVec θ)).re / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    ring
  have hcoef : 2 * (cutLength (m + 1) p ^ 8)⁻¹ + 2 * (cutLength (m + 1) p ^ 9)⁻¹ ≤
      (cutLength (m + 1) p ^ 7)⁻¹ := by
    have h1 := inv_cutLength_pow_le hl (show 8 ≤ 9 by omega)
    have h2 := mul_inv_cutLength_pow_le_inv (c := 4) hl (by norm_num) (show 7 + 1 ≤ 8 by omega)
    linarith
  have h1 := mul_le_mul_of_nonneg_right hcoef hS
  have h2 := T.hQ_re _ hs θ
  rw [Complex.sub_re, hhalf] at hcub
  rw [add_mul, mul_assoc, mul_assoc] at h1
  linarith [(abs_le.1 hcub).1]

end TiltSurfaceData

end Percolation.Expansion
