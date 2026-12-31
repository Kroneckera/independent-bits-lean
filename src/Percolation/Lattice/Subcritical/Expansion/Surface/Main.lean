/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.Surface.Amplitude
public import Percolation.Lattice.Subcritical.Expansion.Surface.InnerContour
public import Percolation.Lattice.Subcritical.Expansion.Surface.RateHessian

/-!
# Existence of the local analytic tilt surface

Outline: `GUIDE.md` §12.14a. Every slope `s₀` with `‖s₀‖ ≤ 3` has a tilt surface: the base tilt
supports the decay norm at `(1, s₀)`, the critical surface `R` solves `F(R(b), b) = 1`, and the
slope map `β` inverts the gradient of `-R`. For the transverse frequencies `θ` with
`|θ| > 1 / E ^ 52`, where `E = cutLength (m + 1) p`, the aperiodicity of the step kernel keeps `F`
away from one, and the integral of `G / (1 - F)` moves to the right by `1 / E ^ 115` without a pole.

* `Percolation.Expansion.exists_tiltSurfaceData`: **the existence of the tilt surface**.
* `Percolation.Expansion.TiltSurfaceData.outer_contour`: the bounds for large frequencies.
-/

@[expose] public section

open Finset Metric Set

namespace Percolation.Expansion

open Percolation.Lattice

variable {m : ℕ} {p : unitInterval}

/-- **Existence of the local analytic tilt surface** at every slope `s₀` with `‖s₀‖ ≤ 3`. -/
theorem exists_tiltSurfaceData (hm : 1 ≤ m) (hl : 0 < invCorrLength (m + 1) p) (s₀ : Fin m → ℝ)
    (hs₀ : ‖s₀‖ ≤ 3) : Nonempty (TiltSurfaceData m p s₀) := by
  obtain ⟨t₀, ht₀⟩ := exists_isSlopeTilt hm hl hs₀
  obtain ⟨R, hR⟩ := ht₀.exists_isCriticalSurface
  exact hR.nonempty_tiltSurfaceData

namespace TiltSurfaceData

variable {s₀ : Fin m → ℝ} (T : TiltSurfaceData m p s₀)
include T

/-- **Large frequencies.** For `|θ| > 1 / E ^ 52` the real part of `1 - F` is at least
`1 / E ^ 108` in the period rectangle between the lines `Re z = x₀ - 1 / E ^ 116` and
`Re z = x₀ + 1 / E ^ 115`, and `G / (1 - F)` is at most `E ^ 111` on the right line. -/
theorem outer_contour : ∀ s : Fin m → ℝ, s ∈ ball s₀ (cutLength (m + 1) p ^ 130)⁻¹ →
    ∀ θ' : Fin m → ℝ, (∀ j, |θ' j| ≤ Real.pi) →
      (cutLength (m + 1) p ^ 52)⁻¹ ^ 2 < ∑ j, θ' j ^ 2 →
      let E₀ := cutLength (m + 1) p
      let b : Fin m → ℂ := T.β (ofRealVec s) + Complex.I • ofRealVec θ'
      let a : ℝ := (T.R (T.β (ofRealVec s))).re - (E₀ ^ 116)⁻¹
      let b_out : ℝ := (T.R (T.β (ofRealVec s))).re + (E₀ ^ 115)⁻¹
      (∀ z ∈ periodRect a b_out, (E₀ ^ 108)⁻¹ ≤ (1 - T.F (Fin.cons z b)).re) ∧
      (∀ θ₀ ∈ Icc (-Real.pi) Real.pi,
        ‖T.G (Fin.cons (b_out + θ₀ * Complex.I) b) /
          (1 - T.F (Fin.cons (b_out + θ₀ * Complex.I) b))‖ ≤ E₀ ^ 111) := by
  intro s hs θ' hθpi hθ' E₀ b a b_out
  have h := T.isCriticalSurface
  have hl := h.rate_pos
  have hE : 0 < E₀ := cutLength_pos (m + 1) p
  have hb₀ := T.ofRealVec_re_β hs
  have hb₀n := T.norm_re_β_le hs
  have hx₀n := T.abs_re_R_β_le hs
  set x₀ := (T.R (T.β (ofRealVec s))).re
  have h115 : (E₀ ^ 115)⁻¹ ≤ (E₀ ^ 114)⁻¹ := inv_cutLength_pow_le hl (by omega)
  have h116 : (E₀ ^ 116)⁻¹ ≤ (E₀ ^ 114)⁻¹ := inv_cutLength_pow_le hl (by omega)
  have hη : 2 * (E₀ ^ 114)⁻¹ ≤ (E₀ ^ 2)⁻¹ :=
    mul_inv_cutLength_pow_le_inv hl (by norm_num) (by omega)
  have hb₀' : ‖fun j => (T.β (ofRealVec s) j).re‖ ≤ 2 * (E₀ ^ 114)⁻¹ :=
    hb₀n.trans ((inv_cutLength_pow_le hl (by omega)).trans
      (le_mul_of_one_le_left (by positivity) one_le_two))
  have hrect : ∀ z ∈ periodRect a b_out, |z.re| ≤ 2 * (E₀ ^ 114)⁻¹ := fun z hz => by
    have h1 := abs_le.1 hx₀n
    have h2 : x₀ - (E₀ ^ 116)⁻¹ ≤ z.re := hz.1
    have h3 : z.re ≤ x₀ + (E₀ ^ 115)⁻¹ := hz.2.1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hge : ∀ z ∈ periodRect a b_out, (E₀ ^ 108)⁻¹ ≤ (1 - T.F (Fin.cons z b)).re :=
    fun z hz => by
      have h1 := h.le_re_one_sub_stepTransform_cons hη (hrect z hz) hb₀' (abs_le.2 hz.2.2) hθpi
      rw [hb₀] at h1
      have h2 : (E₀ ^ 107)⁻¹ ≤ (E₀ ^ 3)⁻¹ * (z.im ^ 2 + ∑ j, θ' j ^ 2) :=
        calc (E₀ ^ 107)⁻¹ = (E₀ ^ 3)⁻¹ * (E₀ ^ 52)⁻¹ ^ 2 := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left
              (hθ'.le.trans (le_add_of_nonneg_left (sq_nonneg _))) (by positivity)
      have h3 : E₀ ^ 4 * (2 * (E₀ ^ 114)⁻¹) = 2 * (E₀ ^ 110)⁻¹ := by field_simp
      have h4 : 2 * (E₀ ^ 110)⁻¹ ≤ (E₀ ^ 108)⁻¹ :=
        mul_inv_cutLength_pow_le_inv hl (by norm_num) (by omega)
      have h5 : 2 * (E₀ ^ 108)⁻¹ ≤ (E₀ ^ 107)⁻¹ :=
        mul_inv_cutLength_pow_le_inv hl (by norm_num) (by omega)
      change _ ≤ (1 - stepTransform p T.t₀ (Fin.cons z b)).re
      change (E₀ ^ 3)⁻¹ * _ - E₀ ^ 4 * _ ≤ (1 - stepTransform p T.t₀ (Fin.cons z b)).re at h1
      linarith
  refine ⟨hge, fun θ₀ hθ₀ => ?_⟩
  set z : ℂ := b_out + θ₀ * Complex.I with hz
  have hzre : z.re = b_out := by simp [hz]
  have hzR : z ∈ periodRect a b_out := by
    refine mem_periodRect.2 ⟨?_, hzre.le, ?_, ?_⟩
    · rw [hzre]
      change x₀ - (E₀ ^ 116)⁻¹ ≤ x₀ + (E₀ ^ 115)⁻¹
      linarith [show 0 < (E₀ ^ 116)⁻¹ by positivity, show 0 < (E₀ ^ 115)⁻¹ by positivity]
    · simpa [hz] using hθ₀.1
    · simpa [hz] using hθ₀.2
  have hG : ‖T.G (Fin.cons z b)‖ ≤ E₀ ^ 3 := by
    refine h.norm_endTransform_le ?_
    change (Fin.cons z (T.β (ofRealVec s) + Complex.I • ofRealVec θ') : Fin (m + 1) → ℂ) ∈ _
    rw [← hb₀]
    exact IsSlopeTilt.cons_mem_closedLaplaceTube hη (hrect z hzR) hb₀'
  rw [norm_div]
  exact (div_le_div₀ (by positivity) hG (by positivity)
    ((hge z hzR).trans (Complex.re_le_norm _))).trans_eq (by field_simp)

end TiltSurfaceData

end Percolation.Expansion
