/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.Patch.ContourLines

/-!
# Extracting the oscillatory integral

Outline: `GUIDE.md` §12.14a. The inner and outer frequency regions use different shifts.
The combined error estimate follows by integrating the bounds on both contours.
-/

@[expose] public section

open Finset MeasureTheory Metric Set

namespace Percolation.Expansion

open Percolation.Lattice

variable {m : ℕ} {p : unitInterval} {s₀ : Fin m → ℝ}

private lemma contour_outer_le (T : TiltSurfaceData m p s₀) {sr : Fin m → ℝ}
    (hsr : sr ∈ ball s₀ ((cutLength (m + 1) p ^ 130)⁻¹)) {n : ℕ}
    {k : Fin m → ℤ} {θ' : Fin m → ℝ}
    (hθ'_pi : ∀ j, |θ' j| ≤ Real.pi)
    (hθ'_gt : ((cutLength (m + 1) p ^ 52)⁻¹) ^ 2 < euclidSq θ') :
    let E₀ := cutLength (m + 1) p
    let a : ℝ := (T.R (T.β (ofRealVec sr))).re - (E₀ ^ 116)⁻¹
    ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ θ₀ in Set.Icc (-Real.pi) Real.pi,
          T.G (Fin.cons (a + θ₀ * Complex.I)
              (T.β (ofRealVec sr) + Complex.I • ofRealVec θ')) /
            (1 - T.F (Fin.cons (a + θ₀ * Complex.I)
              (T.β (ofRealVec sr) + Complex.I • ofRealVec θ'))) *
            Complex.exp (-((n : ℂ) * (a + θ₀ * Complex.I)))) *
        Complex.exp ((n : ℂ) * T.R (T.β (ofRealVec sr)) -
          (∑ j, (θ' j : ℂ) * (k j : ℂ)) * Complex.I)‖ ≤
      E₀ ^ 111 * Real.exp (-((n : ℝ) / E₀ ^ 115)) := by
  have hl := T.rate_pos
  intro E₀ a
  have hE0 : 0 < E₀ := cutLength_pos (m + 1) p
  have hE100 : (100 : ℝ) ≤ E₀ := one_hundred_le_cutLength hl
  have hβ_real := T.β_real sr (ofRealVec_mem_ball_iff.mpr hsr)
  let b : Fin m → ℂ := T.β (ofRealVec sr) + Complex.I • ofRealVec θ'
  let b_out : ℝ := (T.R (T.β (ofRealVec sr))).re + (E₀ ^ 115)⁻¹
  obtain ⟨hre_ge, hbd⟩ := T.outer_contour sr hsr θ' hθ'_pi hθ'_gt
  have hE1 : (1 : ℝ) ≤ E₀ := by linarith
  have hb_le : b_out ≤ (T.R (T.β (ofRealVec sr))).re + (E₀ ^ 30)⁻¹ := by
    dsimp only [b_out]
    have hpow : E₀ ^ 30 ≤ E₀ ^ 115 := pow_le_pow_right₀ hE1 (by omega)
    gcongr
  obtain ⟨U, hUopen, hrectU, hGdiff, hFdiff⟩ := laplace_holo_line T hsr θ' hb_le
  have hab : a ≤ b_out := by
    have h1 : (0 : ℝ) < (E₀ ^ 116)⁻¹ := by positivity
    have h2 : (0 : ℝ) < (E₀ ^ 115)⁻¹ := by positivity
    linarith
  let h : ℂ → ℂ := fun z =>
    T.G (Fin.cons z b) / (1 - T.F (Fin.cons z b)) * Complex.exp (-((n : ℂ) * z))
  have hper : ∀ z : ℂ, h (z + 2 * Real.pi * Complex.I) = h z := fun z => by
    simp only [h, (laplace_periodic_line T b z).1, (laplace_periodic_line T b z).2]
    congr 1
    rw [show -((n : ℂ) * (z + 2 * Real.pi * Complex.I)) =
        -((n : ℂ) * z) - (n : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_sub, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow, div_one]
  have hdiff : DifferentiableOn ℂ h (periodRect a b_out) := by
    intro z hz
    have h1F : 1 - T.F (Fin.cons z b) ≠ 0 := by
      intro h0
      have hre0 : (1 - T.F (Fin.cons z b)).re = 0 := by rw [h0]; simp
      have hpos : (0 : ℝ) < (E₀ ^ 108)⁻¹ := by positivity
      linarith [hre_ge z hz]
    have hU_nhds := hUopen.mem_nhds (hrectU hz)
    have hGz := hGdiff.differentiableAt hU_nhds
    have hFz := hFdiff.differentiableAt hU_nhds
    have hExp : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (-((n : ℂ) * w))) z :=
      ((differentiableAt_const _ |>.mul differentiableAt_id).neg).cexp
    exact ((hGz.div ((differentiableAt_const _).sub hFz) h1F).mul hExp).differentiableWithinAt
  have hshift := periodic_vertical_shift_holo hab hper hdiff
  change ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ θ₀ in Set.Icc (-Real.pi) Real.pi, h (a + θ₀ * Complex.I)) * _‖ ≤ _
  rw [hshift, norm_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg Real.two_pi_pos.le]
  have hvol_lt : volume (Set.Icc (-Real.pi) Real.pi) < ⊤ := isCompact_Icc.measure_lt_top
  have hvol_real : volume.real (Set.Icc (-Real.pi) Real.pi) = 2 * Real.pi := by
    rw [Measure.real, Real.volume_Icc, sub_neg_eq_add, ← two_mul,
      ENNReal.toReal_ofReal Real.two_pi_pos.le]
  have hint_bd : ‖∫ θ₀ in Set.Icc (-Real.pi) Real.pi, h (b_out + θ₀ * Complex.I)‖ ≤
      (E₀ ^ 111 * Real.exp (-(n : ℝ) * b_out)) * (2 * Real.pi) := by
    rw [← hvol_real]
    refine norm_setIntegral_le_of_norm_le_const hvol_lt fun θ₀ hθ₀ => ?_
    simp only [h, norm_mul, Complex.norm_exp]
    have hre : (-((n : ℂ) * ((b_out : ℂ) + (θ₀ : ℂ) * Complex.I))).re = -(n : ℝ) * b_out := by
      simp [Complex.mul_re]
    rw [hre]
    exact mul_le_mul_of_nonneg_right (hbd θ₀ hθ₀) (Real.exp_nonneg _)
  have hR_eq : T.R (T.β (ofRealVec sr)) = ((T.R (T.β (ofRealVec sr))).re : ℂ) :=
    Complex.ext rfl (by simp [hβ_real.2.1])
  have hcexp_norm : ‖Complex.exp ((n : ℂ) * T.R (T.β (ofRealVec sr)) -
      (∑ j, (θ' j : ℂ) * (k j : ℂ)) * Complex.I)‖ =
      Real.exp ((n : ℝ) * (T.R (T.β (ofRealVec sr))).re) := by
    rw [hR_eq, Complex.norm_exp]
    congr 1
    have hsum_im : (∑ j, (θ' j : ℂ) * (k j : ℂ)).im = 0 := by
      rw [Complex.im_sum]
      exact sum_eq_zero fun j _ => by simp
    simp [Complex.mul_re, hsum_im]
  calc (2 * Real.pi)⁻¹ * ‖∫ θ₀ in Set.Icc (-Real.pi) Real.pi, h (b_out + θ₀ * Complex.I)‖ *
        ‖Complex.exp ((n : ℂ) * T.R (T.β (ofRealVec sr)) -
          (∑ j, (θ' j : ℂ) * (k j : ℂ)) * Complex.I)‖
      ≤ (2 * Real.pi)⁻¹ * ((E₀ ^ 111 * Real.exp (-(n : ℝ) * b_out)) * (2 * Real.pi)) *
          Real.exp ((n : ℝ) * (T.R (T.β (ofRealVec sr))).re) := by
        rw [hcexp_norm]
        gcongr
    _ = E₀ ^ 111 * Real.exp (-((n : ℝ) / E₀ ^ 115)) := by
        rw [mul_comm (E₀ ^ 111 * _), ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul,
          mul_assoc, ← Real.exp_add]
        congr 2
        simp only [b_out]
        ring

private lemma integrableOn_contour_J (T : TiltSurfaceData m p s₀) {sr : Fin m → ℝ}
    (hsr : sr ∈ ball s₀ ((cutLength (m + 1) p ^ 130)⁻¹)) (n : ℕ) (k : Fin m → ℤ) :
    let E₀ := cutLength (m + 1) p
    let a : ℝ := (T.R (T.β (ofRealVec sr))).re - (E₀ ^ 116)⁻¹
    IntegrableOn (fun θ' : Fin m → ℝ =>
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ θ₀ in Set.Icc (-Real.pi) Real.pi,
          T.G (Fin.cons (a + θ₀ * Complex.I)
              (T.β (ofRealVec sr) + Complex.I • ofRealVec θ')) /
            (1 - T.F (Fin.cons (a + θ₀ * Complex.I)
              (T.β (ofRealVec sr) + Complex.I • ofRealVec θ'))) *
            Complex.exp (-((n : ℂ) * (a + θ₀ * Complex.I)))) *
      Complex.exp ((n : ℂ) * T.R (T.β (ofRealVec sr)) -
        (∑ j, (θ' j : ℂ) * (k j : ℂ)) * Complex.I))
      (Set.Icc (fun _ : Fin m => -Real.pi) (fun _ => Real.pi)) := by
  have hl := T.rate_pos
  intro E₀ a
  have hE0 : 0 < E₀ := cutLength_pos (m + 1) p
  set Q : Set (Fin m → ℝ) := Set.Icc (fun _ : Fin m => -Real.pi) (fun _ => Real.pi)
  let b₀ : Fin m → ℝ := fun j => (T.β (ofRealVec sr) j).re
  let u : Fin (m + 1) → ℝ := Fin.cons a b₀
  have hsub := T.subcritical_left sr hsr
  have hH_lap := (renewalConv_laplace_props hl T (fun i => (hsub.1 i).le) hsub.2).2
  have hβ_real := T.β_real sr (ofRealVec_mem_ball_iff.mpr hsr)
  let r_tube : ℝ := (2 * ((m + 1 : ℕ) : ℝ) * E₀)⁻¹
  have hr : 2 * ((m + 1 : ℕ) : ℝ) * r_tube ≤ E₀⁻¹ := by
    have hd0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos m)
    have heq : 2 * ((m + 1 : ℕ) : ℝ) * r_tube = E₀⁻¹ := by simp only [r_tube]; field_simp
    exact heq.le
  have hFc : ContinuousOn T.F (laplaceTube (m + 1) r_tube) := by
    rw [T.hF_def]
    exact (contDiffOn_laplaceShift hE0 hr (T.isSlopeTilt.summable_step true)).continuousOn
  have hGc : ContinuousOn T.G (laplaceTube (m + 1) r_tube) := by
    rw [T.hG_def]
    exact (contDiffOn_laplaceShift hE0 hr (T.isSlopeTilt.summable_step false)).continuousOn.mul
      (contDiffOn_laplaceShift hE0 hr T.isSlopeTilt.summable_direct).continuousOn
  let ζp : ℝ × (Fin m → ℝ) → Fin (m + 1) → ℂ := fun p' =>
    Fin.cons ((a : ℂ) + (p'.1 : ℂ) * Complex.I)
      (T.β (ofRealVec sr) + Complex.I • ofRealVec p'.2)
  have hζp_cont : Continuous ζp := by
    refine continuous_pi fun i => Fin.cases ?_ ?_ i
    · simp only [ζp, Fin.cons_zero]; fun_prop
    · intro j; simp only [ζp, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ofRealVec]; fun_prop
  have hζp_mem : ∀ p' : ℝ × (Fin m → ℝ), ζp p' ∈ laplaceTube (m + 1) r_tube := fun p' i => by
    refine Fin.cases ?_ ?_ i
    · simpa only [ζp, Fin.cons_zero, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        using hsub.1 0
    · intro j
      have hre : (ζp p' j.succ).re = (T.β (ofRealVec sr) j).re := by
        simp [ζp, ofRealVec]
      rw [hre]
      simpa only [Fin.cons_succ] using hsub.1 j.succ
  have h1F_ne : ∀ p' : ℝ × (Fin m → ℝ), 1 - T.F (ζp p') ≠ 0 := fun p' => by
    have heq : ζp p' = fun i =>
        (u i : ℂ) + ((Fin.cons p'.1 p'.2 : Fin (m + 1) → ℝ) i : ℂ) * Complex.I := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [ζp, u]
      · intro j
        have hβj : ((b₀ j : ℝ) : ℂ) = T.β (ofRealVec sr) j :=
          Complex.ext rfl (by simp [hβ_real.1 j])
        simp only [ζp, u, b₀, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          ofRealVec, hβj]
        ring
    rw [heq]
    exact (hH_lap (Fin.cons p'.1 p'.2)).1
  let g : ℝ × (Fin m → ℝ) → ℂ := fun p' =>
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (T.G (ζp p') / (1 - T.F (ζp p')) *
        Complex.exp (-((n : ℂ) * ((a : ℂ) + (p'.1 : ℂ) * Complex.I)))) *
      Complex.exp ((n : ℂ) * T.R (T.β (ofRealVec sr)) -
        (∑ j, (p'.2 j : ℂ) * (k j : ℂ)) * Complex.I)
  have hg_cont : Continuous g := by
    have hG_comp : Continuous fun p' => T.G (ζp p') := hGc.comp_continuous hζp_cont hζp_mem
    have hF_comp : Continuous fun p' => T.F (ζp p') := hFc.comp_continuous hζp_cont hζp_mem
    have hdiv : Continuous fun p' => T.G (ζp p') / (1 - T.F (ζp p')) :=
      hG_comp.div (continuous_const.sub hF_comp) h1F_ne
    exact (continuous_const.mul (hdiv.mul (by fun_prop))).mul (by fun_prop)
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (-Real.pi) Real.pi)
  have : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, Real.volume_Icc, ENNReal.ofReal_lt_top]⟩
  have hg_int : Integrable g (μ₀.prod (volume.restrict Q)) := by
    rw [Measure.prod_restrict]
    exact hg_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine hg_int.integral_prod_right.congr (Filter.Eventually.of_forall fun θ' => ?_)
  simp only [g, ζp]
  rw [integral_mul_const, integral_const_mul]

private lemma integrableOn_contour_K (T : TiltSurfaceData m p s₀) {sr : Fin m → ℝ}
    (hsr : sr ∈ ball s₀ ((cutLength (m + 1) p ^ 130)⁻¹)) (n : ℕ) :
    let E₀ := cutLength (m + 1) p
    IntegrableOn (fun θ' : Fin m → ℝ =>
      T.A (ofRealVec sr, ofRealVec θ') *
        Complex.exp (-((n : ℂ) * T.φ (ofRealVec sr, ofRealVec θ'))))
      {θ' : Fin m → ℝ | euclidSq θ' ≤ ((E₀ ^ 52)⁻¹) ^ 2} := by
  have hl := T.rate_pos
  intro E₀
  have hE0 : 0 < E₀ := cutLength_pos (m + 1) p
  have hE100 : (100 : ℝ) ≤ E₀ := one_hundred_le_cutLength hl
  set Q : Set (Fin m → ℝ) := Set.Icc (fun _ : Fin m => -Real.pi) (fun _ => Real.pi)
  set S_in : Set (Fin m → ℝ) := {θ' : Fin m → ℝ | euclidSq θ' ≤ ((E₀ ^ 52)⁻¹) ^ 2}
  have hS_in_sub : S_in ⊆ Q := by
    intro θ' hθ'
    have hδ : (E₀ ^ 52)⁻¹ ≤ Real.pi := by
      have h1 : (E₀ ^ 52)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [hE100]))
      linarith only [h1, Real.two_le_pi]
    have habs : ∀ j : Fin m, |θ' j| ≤ Real.pi := fun j => by
      have hsq : θ' j ^ 2 ≤ ((E₀ ^ 52)⁻¹) ^ 2 :=
        (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ j)).trans hθ'
      have hle : |θ' j| ≤ (E₀ ^ 52)⁻¹ := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (E₀ ^ 52)⁻¹)]
        exact Real.sqrt_le_sqrt hsq
      exact hle.trans hδ
    exact ⟨fun j => (abs_le.1 (habs j)).1, fun j => (abs_le.1 (habs j)).2⟩
  have hK_cont : ContinuousOn (fun θ' : Fin m → ℝ =>
      T.A (ofRealVec sr, ofRealVec θ') *
        Complex.exp (-((n : ℂ) * T.φ (ofRealVec sr, ofRealVec θ')))) S_in := by
    have hmap : Continuous (fun θ' : Fin m → ℝ => (ofRealVec sr, ofRealVec θ')) :=
      continuous_const.prodMk (continuous_pi fun j =>
        Complex.continuous_ofReal.comp (continuous_apply j))
    have hmaps : MapsTo (fun θ' : Fin m → ℝ => (ofRealVec sr, ofRealVec θ')) S_in
        (ball (ofRealVec s₀) ((E₀ ^ 130)⁻¹) ×ˢ ball 0 ((E₀ ^ 30)⁻¹)) := by
      intro θ' hθ'
      refine ⟨ofRealVec_mem_ball_iff.mpr hsr, ?_⟩
      rw [mem_ball_zero_iff, norm_ofRealVec]
      have hle : ‖θ'‖ ≤ (E₀ ^ 52)⁻¹ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs,
          ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (E₀ ^ 52)⁻¹)]
        exact Real.sqrt_le_sqrt ((single_le_sum (fun _ _ => sq_nonneg _) (mem_univ j)).trans hθ')
      refine hle.trans_lt (inv_strictAnti₀ (by positivity) ?_)
      exact pow_lt_pow_right₀ (by linarith only [hE100]) (by omega)
    exact (T.hA_smooth.continuousOn.comp hmap.continuousOn hmaps).mul
      (Complex.continuous_exp.continuousOn.comp
        (continuousOn_const.mul (T.hφ_smooth.continuousOn.comp hmap.continuousOn hmaps)).neg
        (mapsTo_univ _ _))
  exact hK_cont.integrableOn_compact
    (isCompact_Icc.of_isClosed_subset
      (isClosed_le (by unfold euclidSq; fun_prop) continuous_const) hS_in_sub)

/-- Shifting the inner 1D periodic contour across the simple pole `R (β sr + i θ')` inside
`{euclidSq θ' ≤ δ ^ 2}` and across the pole-free strip outside leaves the oscillatory Gaussian
integral up to `E₀ ^ 115 * exp (-n / E₀ ^ 115)`. -/
theorem contour_shift_to_gaussian (T : TiltSurfaceData m p s₀) {sr : Fin m → ℝ}
    (hsr : sr ∈ ball s₀ ((cutLength (m + 1) p ^ 130)⁻¹)) {n : ℕ} (hn : 1 ≤ n)
    {k : Fin m → ℤ} (hksr : (fun j => (k j : ℝ) / n) = sr) :
    let E₀ := cutLength (m + 1) p
    let x : Site (m + 1) := Fin.cons (n : ℤ) k
    ‖((Real.exp (∑ i, T.tLoc sr i * (x i : ℝ)) * twoPoint p 0 x : ℝ) : ℂ) -
      ((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ *
        ∫ θ' in {θ' : Fin m → ℝ | euclidSq θ' ≤ ((E₀ ^ 52)⁻¹) ^ 2},
          T.A (ofRealVec sr, ofRealVec θ') *
            Complex.exp (-((n : ℂ) * T.φ (ofRealVec sr, ofRealVec θ')))‖ ≤
      E₀ ^ 115 * Real.exp (-((n : ℝ) / E₀ ^ 115)) := by
  have hm := T.isSlopeTilt.one_le
  have hl := T.rate_pos
  let _ := hm
  intro E₀ x
  have hE0 : 0 < E₀ := cutLength_pos (m + 1) p
  have hE100 : (100 : ℝ) ≤ E₀ := one_hundred_le_cutLength hl
  set a : ℝ := (T.R (T.β (ofRealVec sr))).re - (E₀ ^ 116)⁻¹
  set Q : Set (Fin m → ℝ) := Set.Icc (fun _ : Fin m => -Real.pi) (fun _ => Real.pi)
  set S_in : Set (Fin m → ℝ) := {θ' : Fin m → ℝ | euclidSq θ' ≤ ((E₀ ^ 52)⁻¹) ^ 2}
  set S_out : Set (Fin m → ℝ) := Q \ S_in
  let J : (Fin m → ℝ) → ℂ := fun θ' =>
    (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ θ₀ in Set.Icc (-Real.pi) Real.pi,
        T.G (Fin.cons (a + θ₀ * Complex.I)
            (T.β (ofRealVec sr) + Complex.I • ofRealVec θ')) /
          (1 - T.F (Fin.cons (a + θ₀ * Complex.I)
            (T.β (ofRealVec sr) + Complex.I • ofRealVec θ'))) *
          Complex.exp (-((n : ℂ) * (a + θ₀ * Complex.I)))) *
    Complex.exp ((n : ℂ) * T.R (T.β (ofRealVec sr)) -
      (∑ j, (θ' j : ℂ) * (k j : ℂ)) * Complex.I)
  let K : (Fin m → ℝ) → ℂ := fun θ' =>
    T.A (ofRealVec sr, ofRealVec θ') *
      Complex.exp (-((n : ℂ) * T.φ (ofRealVec sr, ofRealVec θ')))
  have hS_in_sub : S_in ⊆ Q := by
    intro θ' hθ'
    have hδ : (E₀ ^ 52)⁻¹ ≤ Real.pi := by
      have h1 : (E₀ ^ 52)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [hE100]))
      linarith only [h1, Real.two_le_pi]
    have habs : ∀ j : Fin m, |θ' j| ≤ Real.pi := fun j => by
      have hsq : θ' j ^ 2 ≤ ((E₀ ^ 52)⁻¹) ^ 2 :=
        (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ j)).trans hθ'
      have hle : |θ' j| ≤ (E₀ ^ 52)⁻¹ := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (E₀ ^ 52)⁻¹)]
        exact Real.sqrt_le_sqrt hsq
      exact hle.trans hδ
    exact ⟨fun j => (abs_le.1 (habs j)).1, fun j => (abs_le.1 (habs j)).2⟩
  have hS_in_meas : MeasurableSet S_in := by
    have hcont : Continuous (euclidSq (m := m)) := by unfold euclidSq; fun_prop
    exact (isClosed_le hcont continuous_const).measurableSet
  have hS_out_meas : MeasurableSet S_out := measurableSet_Icc.diff hS_in_meas
  have hJ_int : IntegrableOn J Q := integrableOn_contour_J T hsr n k
  have hK_int : IntegrableOn K S_in := integrableOn_contour_K T hsr n
  have hsplit_int : (∫ θ' in Q, J θ') - (∫ θ' in S_in, K θ') =
      (∫ θ' in S_in, (J θ' - K θ')) + ∫ θ' in S_out, J θ' := by
    have hQ_eq : Q = S_in ∪ S_out := (Set.union_sdiff_cancel hS_in_sub).symm
    have hdisj : Disjoint S_in S_out := disjoint_sdiff_self_right
    have hJ_split : ∫ θ' in Q, J θ' = (∫ θ' in S_in, J θ') + ∫ θ' in S_out, J θ' := by
      conv_lhs => rw [hQ_eq]
      exact setIntegral_union hdisj hS_out_meas (hJ_int.mono_set hS_in_sub)
        (hJ_int.mono_set sdiff_subset)
    rw [hJ_split, integral_sub (hJ_int.mono_set hS_in_sub) hK_int]
    ring
  rw [fourier_inversion_renewal T hsr hn hksr]
  have hrew : ((Real.exp (∑ i, (T.tLoc sr i - T.t₀ i) * (x i : ℝ)) *
        tilted T.t₀ ((tiltHeight T.t₀).direct p false) x : ℝ) : ℂ) +
      ((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ * (∫ θ' in Q, J θ') -
      ((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ * (∫ θ' in S_in, K θ') =
      ((Real.exp (∑ i, (T.tLoc sr i - T.t₀ i) * (x i : ℝ)) *
        tilted T.t₀ ((tiltHeight T.t₀).direct p false) x : ℝ) : ℂ) +
      ((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ * (∫ θ' in S_in, (J θ' - K θ')) +
      ((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ * (∫ θ' in S_out, J θ') := by
    rw [add_sub_assoc, ← mul_sub, hsplit_int, mul_add, add_assoc]
  change ‖((Real.exp (∑ i, (T.tLoc sr i - T.t₀ i) * (x i : ℝ)) *
        tilted T.t₀ ((tiltHeight T.t₀).direct p false) x : ℝ) : ℂ) +
      ((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ * (∫ θ' in Q, J θ') -
      ((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ * (∫ θ' in S_in, K θ')‖ ≤ _
  rw [hrew]
  have hvolQ_lt : volume Q < ⊤ := isCompact_Icc.measure_lt_top
  have hvol_in : volume.real S_in ≤ (2 * Real.pi) ^ m := by
    rw [← volume_real_cube_pi (m := m)]
    exact measureReal_mono hS_in_sub hvolQ_lt.ne
  have hvol_out : volume.real S_out ≤ (2 * Real.pi) ^ m := by
    rw [← volume_real_cube_pi (m := m)]
    exact measureReal_mono sdiff_subset hvolQ_lt.ne
  have hterm1 := norm_tilted_direct_term_le T hsr hn hksr
  have hterm2 : ‖((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ * ∫ θ' in S_in, (J θ' - K θ')‖ ≤
      E₀ ^ 36 * Real.exp (-((n : ℝ) / E₀ ^ 115)) := by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg Real.two_pi_pos.le]
    have hbd := norm_setIntegral_le_of_norm_le_const
      (lt_of_le_of_lt (measure_mono hS_in_sub) hvolQ_lt)
      (fun θ' hθ' => contour_inner_diff_le T hsr hn hksr hθ')
    calc ((2 * Real.pi) ^ m)⁻¹ * ‖∫ θ' in S_in, (J θ' - K θ')‖
        ≤ ((2 * Real.pi) ^ m)⁻¹ * ((E₀ ^ 36 * Real.exp (-((n : ℝ) / E₀ ^ 115))) *
            volume.real S_in) := by gcongr
      _ ≤ ((2 * Real.pi) ^ m)⁻¹ * ((E₀ ^ 36 * Real.exp (-((n : ℝ) / E₀ ^ 115))) *
            (2 * Real.pi) ^ m) := by gcongr
      _ = E₀ ^ 36 * Real.exp (-((n : ℝ) / E₀ ^ 115)) := by
          rw [mul_comm (_ * Real.exp _), ← mul_assoc,
            inv_mul_cancel₀ (pow_pos Real.two_pi_pos m).ne', one_mul]
  have hterm3 : ‖((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ * ∫ θ' in S_out, J θ'‖ ≤
      E₀ ^ 111 * Real.exp (-((n : ℝ) / E₀ ^ 115)) := by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg Real.two_pi_pos.le]
    have hbd := norm_setIntegral_le_of_norm_le_const
      (lt_of_le_of_lt (measure_mono sdiff_subset) hvolQ_lt)
      (fun θ' (hθ' : θ' ∈ S_out) => contour_outer_le T hsr (n := n) (k := k)
        (fun j => abs_le.2 ⟨hθ'.1.1 j, hθ'.1.2 j⟩)
        (lt_of_not_ge fun hle => hθ'.2 hle))
    calc ((2 * Real.pi) ^ m)⁻¹ * ‖∫ θ' in S_out, J θ'‖
        ≤ ((2 * Real.pi) ^ m)⁻¹ * ((E₀ ^ 111 * Real.exp (-((n : ℝ) / E₀ ^ 115))) *
            volume.real S_out) := by gcongr
      _ ≤ ((2 * Real.pi) ^ m)⁻¹ * ((E₀ ^ 111 * Real.exp (-((n : ℝ) / E₀ ^ 115))) *
            (2 * Real.pi) ^ m) := by gcongr
      _ = E₀ ^ 111 * Real.exp (-((n : ℝ) / E₀ ^ 115)) := by
          rw [mul_comm (_ * Real.exp _), ← mul_assoc,
            inv_mul_cancel₀ (pow_pos Real.two_pi_pos m).ne', one_mul]
  have hconst : (6 : ℝ) + E₀ ^ 36 + E₀ ^ 111 ≤ E₀ ^ 115 := by
    have h6 : (6 : ℝ) ≤ E₀ ^ 111 := by
      calc (6 : ℝ) ≤ 100 ^ 111 := by norm_num
        _ ≤ E₀ ^ 111 := pow_le_pow_left₀ (by norm_num) hE100 111
    have h36 : E₀ ^ 36 ≤ E₀ ^ 111 := pow_le_pow_right₀ (by linarith) (by omega)
    have h3 : (3 : ℝ) * E₀ ^ 111 ≤ E₀ ^ 115 := by
      have h4 : (3 : ℝ) ≤ E₀ ^ 4 := by
        calc (3 : ℝ) ≤ 100 ^ 4 := by norm_num
          _ ≤ E₀ ^ 4 := pow_le_pow_left₀ (by norm_num) hE100 4
      calc (3 : ℝ) * E₀ ^ 111 ≤ E₀ ^ 4 * E₀ ^ 111 := by gcongr
        _ = E₀ ^ 115 := by rw [← pow_add]
    linarith
  have htri : ‖((Real.exp (∑ i, (T.tLoc sr i - T.t₀ i) * (x i : ℝ)) *
          tilted T.t₀ ((tiltHeight T.t₀).direct p false) x : ℝ) : ℂ) +
        ((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ * (∫ θ' in S_in, (J θ' - K θ')) +
        ((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ * (∫ θ' in S_out, J θ')‖ ≤
      (6 + E₀ ^ 36 + E₀ ^ 111) * Real.exp (-((n : ℝ) / E₀ ^ 115)) := by
    have h1 := norm_add_le (((Real.exp (∑ i, (T.tLoc sr i - T.t₀ i) * (x i : ℝ)) *
        tilted T.t₀ ((tiltHeight T.t₀).direct p false) x : ℝ) : ℂ) +
      ((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ * (∫ θ' in S_in, (J θ' - K θ')))
      (((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ * (∫ θ' in S_out, J θ'))
    have h2 := norm_add_le ((Real.exp (∑ i, (T.tLoc sr i - T.t₀ i) * (x i : ℝ)) *
        tilted T.t₀ ((tiltHeight T.t₀).direct p false) x : ℝ) : ℂ)
      (((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ * (∫ θ' in S_in, (J θ' - K θ')))
    linarith
  exact htri.trans (mul_le_mul_of_nonneg_right hconst (Real.exp_nonneg _))

end Percolation.Expansion
