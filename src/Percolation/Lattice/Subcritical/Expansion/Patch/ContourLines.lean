/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.Patch.Data
public import Percolation.Lattice.Subcritical.Expansion.Patch.Inversion
public import Percolation.Tools.Analysis.Complex.PeriodicContour

/-!
# Vertical contours and the pole contribution

Outline: `GUIDE.md` §12.14a. The residue of the inner pole yields the oscillatory amplitude.
The direct term and the shifted inner line have exponentially small contributions.
-/

@[expose] public section

open Finset MeasureTheory Metric Set

namespace Percolation.Expansion

open Percolation.Lattice

variable {m : ℕ} {p : unitInterval} {s₀ : Fin m → ℝ}

/-- The numerator and denominator are periodic along a vertical line. -/
theorem laplace_periodic_line (T : TiltSurfaceData m p s₀) (b : Fin m → ℂ) (z : ℂ) :
    T.F (Fin.cons (z + 2 * Real.pi * Complex.I) b) = T.F (Fin.cons z b) ∧
    T.G (Fin.cons (z + 2 * Real.pi * Complex.I) b) = T.G (Fin.cons z b) := by
  have hupd : (Fin.cons (z + 2 * Real.pi * Complex.I) b : Fin (m + 1) → ℂ) =
      Function.update (Fin.cons z b : Fin (m + 1) → ℂ) 0
        ((Fin.cons z b : Fin (m + 1) → ℂ) 0 + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp [Fin.succ_ne_zero]
  rw [hupd, T.hF_def, T.hG_def]
  exact ⟨laplaceShift_periodic _ _ 0 1, by
    dsimp only
    rw [laplaceShift_periodic _ _ 0 1, laplaceShift_periodic _ _ 0 1]⟩

/-- Holomorphy of both transforms on the strip used by the contour shift. -/
theorem laplace_holo_line (T : TiltSurfaceData m p s₀)
    {sr : Fin m → ℝ} (hsr : sr ∈ ball s₀ ((cutLength (m + 1) p ^ 130)⁻¹))
    (θ' : Fin m → ℝ) {b_hi : ℝ}
    (hb_hi : b_hi ≤ (T.R (T.β (ofRealVec sr))).re + (cutLength (m + 1) p ^ 30)⁻¹) :
    let E₀ := cutLength (m + 1) p
    let a : ℝ := (T.R (T.β (ofRealVec sr))).re - (E₀ ^ 116)⁻¹
    let b : Fin m → ℂ := T.β (ofRealVec sr) + Complex.I • ofRealVec θ'
    ∃ U : Set ℂ, IsOpen U ∧ periodRect a b_hi ⊆ U ∧
      DifferentiableOn ℂ (fun z => T.G (Fin.cons z b)) U ∧
      DifferentiableOn ℂ (fun z => T.F (Fin.cons z b)) U := by
  have hl := T.rate_pos
  intro E₀ a b
  have hE0 : 0 < E₀ := cutLength_pos (m + 1) p
  have hE100 : (100 : ℝ) ≤ E₀ := one_hundred_le_cutLength hl
  have hdim : ((m + 1 : ℕ) : ℝ) ^ 6 ≤ E₀ := dim_pow_six_le_cutLength hl
  have hdim1 : ((m + 1 : ℕ) : ℝ) ≤ E₀ := by
    have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    exact (le_self_pow₀ h1 (by norm_num : 6 ≠ 0)).trans hdim
  let r_tube : ℝ := (2 * ((m + 1 : ℕ) : ℝ) * E₀)⁻¹
  have hr : 2 * ((m + 1 : ℕ) : ℝ) * r_tube ≤ E₀⁻¹ := by
    have hd0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos m)
    have heq : 2 * ((m + 1 : ℕ) : ℝ) * r_tube = E₀⁻¹ := by
      simp only [r_tube]
      field_simp
    exact heq.le
  have hsub := (T.subcritical_left sr hsr).1
  have hβ_real := T.β_real sr (ofRealVec_mem_ball_iff.mpr hsr)
  have hb_hi_lt : b_hi < r_tube := by
    have hRre : (T.R (T.β (ofRealVec sr))).re ≤ (E₀ ^ 114)⁻¹ :=
      (Complex.re_le_norm _).trans hβ_real.2.2.2
    have h114 : (E₀ ^ 114)⁻¹ ≤ (E₀ ^ 30)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
    have hpow : 4 * ((m + 1 : ℕ) : ℝ) * E₀ < E₀ ^ 30 := by
      have h27 : (4 : ℝ) < E₀ ^ 28 := by
        calc (4 : ℝ) < 100 ^ 28 := by norm_num
          _ ≤ E₀ ^ 28 := pow_le_pow_left₀ (by norm_num) hE100 28
      calc 4 * ((m + 1 : ℕ) : ℝ) * E₀ ≤ 4 * E₀ * E₀ := by gcongr
        _ < E₀ ^ 28 * E₀ * E₀ := by gcongr
        _ = E₀ ^ 30 := by ring
    have h2lt : 2 * (E₀ ^ 30)⁻¹ < r_tube := by
      have hd0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos m)
      rw [show (2 : ℝ) * (E₀ ^ 30)⁻¹ = 2 / E₀ ^ 30 by ring,
        show r_tube = 1 / (2 * ((m + 1 : ℕ) : ℝ) * E₀) by simp [r_tube],
        div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  let f : ℂ → Fin (m + 1) → ℂ := fun z => Fin.cons z b
  have hf_diff : Differentiable ℂ f :=
    differentiable_pi.2 fun i =>
      Fin.cases (by simp [f]) (fun j => by simp [f]) i
  refine ⟨f ⁻¹' laplaceTube (m + 1) r_tube,
    (isOpen_laplaceTube (m + 1) r_tube).preimage hf_diff.continuous, ?_, ?_, ?_⟩
  · intro z hz i
    refine Fin.cases ?_ ?_ i
    · simp only [f, Fin.cons_zero]
      have ha_lt : |a| < r_tube := by simpa only [Fin.cons_zero] using hsub 0
      rw [abs_lt] at ha_lt ⊢
      exact ⟨ha_lt.1.trans_le hz.1, hz.2.1.trans_lt hb_hi_lt⟩
    · intro j
      have hre : (f z j.succ).re = (T.β (ofRealVec sr) j).re := by
        simp [f, b, ofRealVec]
      rw [hre]
      simpa only [Fin.cons_succ] using hsub j.succ
  · have hcd_f : DifferentiableOn ℂ (laplaceShift (renewalStep p T.t₀ false))
        (laplaceTube (m + 1) r_tube) :=
      (contDiffOn_laplaceShift hE0 hr (T.isSlopeTilt.summable_step false)).differentiableOn
        (by simp)
    have hcd_d : DifferentiableOn ℂ
        (laplaceShift (tilted T.t₀ ((tiltHeight T.t₀).direct p true)))
        (laplaceTube (m + 1) r_tube) :=
      (contDiffOn_laplaceShift hE0 hr T.isSlopeTilt.summable_direct).differentiableOn (by simp)
    rw [T.hG_def]
    exact (hcd_f.comp hf_diff.differentiableOn (mapsTo_preimage _ _)).mul
      (hcd_d.comp hf_diff.differentiableOn (mapsTo_preimage _ _))
  · have hcd_t : DifferentiableOn ℂ (laplaceShift (renewalStep p T.t₀ true))
        (laplaceTube (m + 1) r_tube) :=
      (contDiffOn_laplaceShift hE0 hr (T.isSlopeTilt.summable_step true)).differentiableOn (by simp)
    rw [T.hF_def]
    exact hcd_t.comp hf_diff.differentiableOn (mapsTo_preimage _ _)

/-- The contribution without a renewal point has an exponential tail. -/
theorem norm_tilted_direct_term_le (T : TiltSurfaceData m p s₀) {sr : Fin m → ℝ}
    (hsr : sr ∈ ball s₀ ((cutLength (m + 1) p ^ 130)⁻¹)) {n : ℕ} (hn : 1 ≤ n)
    {k : Fin m → ℤ} (hksr : (fun j => (k j : ℝ) / n) = sr) :
    let E₀ := cutLength (m + 1) p
    let x : Site (m + 1) := Fin.cons (n : ℤ) k
    ‖((Real.exp (∑ i, (T.tLoc sr i - T.t₀ i) * (x i : ℝ)) *
        tilted T.t₀ ((tiltHeight T.t₀).direct p false) x : ℝ) : ℂ)‖ ≤
      6 * Real.exp (-((n : ℝ) / E₀ ^ 115)) := by
  have hl := T.rate_pos
  intro E₀ x
  have hE0 : 0 < E₀ := cutLength_pos (m + 1) p
  have hE100 : (100 : ℝ) ≤ E₀ := one_hundred_le_cutLength hl
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hβ_real := T.β_real sr (ofRealVec_mem_ball_iff.mpr hsr)
  have hsr_norm : ‖sr‖ ≤ 4 := by
    have hdist : ‖sr - s₀‖ < (E₀ ^ 130)⁻¹ := by
      rw [← dist_eq_norm]
      exact mem_ball.1 hsr
    have hinv : (E₀ ^ 130)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    linarith only [norm_sub_norm_le sr s₀, T.isSlopeTilt.norm_slope_le, hdist, hinv]
  have hx_abs : ∀ i : Fin (m + 1), |(x i : ℝ)| ≤ 4 * (n : ℝ) := fun i => by
    refine Fin.cases ?_ ?_ i
    · simp only [x, Fin.cons_zero, Int.cast_natCast, abs_of_nonneg hn_pos.le]
      linarith
    · intro j
      have hkj : (k j : ℝ) = (n : ℝ) * sr j := by
        have h := congr_fun hksr j
        rw [← h, mul_div_cancel₀ _ hn_pos.ne']
      simp only [x, Fin.cons_succ, hkj, abs_mul, abs_of_nonneg hn_pos.le]
      calc (n : ℝ) * |sr j| ≤ (n : ℝ) * ‖sr‖ :=
            mul_le_mul_of_nonneg_left (norm_le_pi_norm sr j) hn_pos.le
        _ ≤ (n : ℝ) * 4 := mul_le_mul_of_nonneg_left hsr_norm hn_pos.le
        _ = 4 * (n : ℝ) := by ring
  have hdt_abs : ∀ i : Fin (m + 1), |T.tLoc sr i - T.t₀ i| ≤ (E₀ ^ 114)⁻¹ := fun i => by
    rw [T.htLoc_def]
    simp only [Pi.add_apply, add_sub_cancel_left]
    refine Fin.cases ?_ ?_ i
    · simpa only [Fin.cons_zero] using (Complex.abs_re_le_norm _).trans hβ_real.2.2.2
    · intro j
      simp only [Fin.cons_succ]
      have h1 : |(T.β (ofRealVec sr) j).re| ≤ (E₀ ^ 122)⁻¹ :=
        (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm _ j).trans hβ_real.2.2.1)
      exact h1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)))
  have hdot_le : ∑ i, (T.tLoc sr i - T.t₀ i) * (x i : ℝ) ≤ (n : ℝ) / E₀ := by
    have hdim1 : ((m + 1 : ℕ) : ℝ) ≤ E₀ := by
      have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      exact (le_self_pow₀ h1 (by norm_num : 6 ≠ 0)).trans (dim_pow_six_le_cutLength hl)
    have hsum_le : ∑ i : Fin (m + 1), (T.tLoc sr i - T.t₀ i) * (x i : ℝ) ≤
        ((m + 1 : ℕ) : ℝ) * (E₀ ^ 114)⁻¹ * (4 * (n : ℝ)) := by
      calc ∑ i : Fin (m + 1), (T.tLoc sr i - T.t₀ i) * (x i : ℝ)
          ≤ ∑ i : Fin (m + 1), |T.tLoc sr i - T.t₀ i| * |(x i : ℝ)| :=
            sum_le_sum fun i _ => (le_abs_self _).trans_eq (abs_mul _ _)
        _ ≤ ∑ _i : Fin (m + 1), (E₀ ^ 114)⁻¹ * (4 * (n : ℝ)) :=
            sum_le_sum fun i _ => mul_le_mul (hdt_abs i) (hx_abs i) (abs_nonneg _) (by positivity)
        _ = ((m + 1 : ℕ) : ℝ) * (E₀ ^ 114)⁻¹ * (4 * (n : ℝ)) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h4E : 4 * ((m + 1 : ℕ) : ℝ) ≤ E₀ ^ 113 := by
      have h4 : (4 : ℝ) ≤ E₀ ^ 112 := by
        calc (4 : ℝ) ≤ 100 ^ 112 := by norm_num
          _ ≤ E₀ ^ 112 := pow_le_pow_left₀ (by norm_num) hE100 112
      calc 4 * ((m + 1 : ℕ) : ℝ) ≤ E₀ ^ 112 * E₀ := by gcongr
        _ = E₀ ^ 113 := by ring
    refine hsum_le.trans ?_
    rw [show ((m + 1 : ℕ) : ℝ) * (E₀ ^ 114)⁻¹ * (4 * (n : ℝ)) =
        (4 * ((m + 1 : ℕ) : ℝ)) / E₀ ^ 114 * (n : ℝ) by ring]
    calc 4 * ((m + 1 : ℕ) : ℝ) / E₀ ^ 114 * (n : ℝ)
        ≤ E₀ ^ 113 / E₀ ^ 114 * (n : ℝ) := by gcongr
      _ = (n : ℝ) / E₀ := by field_simp
  have hdir := T.ht₀.tilted_direct_le_exp hl T.le_mul_norm_t₀ false x
  obtain ⟨hME, -⟩ := two_mul_decayScale_le_cutLength hl
  set M : ℝ := ((decayScale (m + 1) ⌈subcriticalScale (m + 1) p⌉₊ : ℕ) : ℝ)
  have hM0 : 0 < M := by
    have hd1 : 1 ≤ m + 1 := by omega
    have hβ := four_le_ceil_subcriticalScale hl
    have h1 := le_decayScale hd1 hβ
    have h2 : 0 < scaleBase (m + 1) ⌈subcriticalScale (m + 1) p⌉₊ ^ 4 :=
      pow_pos (by have := le_scaleBase hd1 hβ; omega) _
    change (0 : ℝ) < ((decayScale (m + 1) ⌈subcriticalScale (m + 1) p⌉₊ : ℕ) : ℝ)
    exact_mod_cast (show 0 < decayScale (m + 1) ⌈subcriticalScale (m + 1) p⌉₊ by omega)
  have hsup_ge : (n : ℝ) ≤ (supNorm x : ℝ) := by
    have h0 := natAbs_le_supNorm x 0
    simpa [x] using (Nat.cast_le (α := ℝ)).2 h0
  have hdecay : 2 * ((n : ℝ) / E₀) ≤ (supNorm x : ℝ) / M := by
    calc 2 * ((n : ℝ) / E₀) = 2 * (n : ℝ) / E₀ := by ring
      _ ≤ 2 * (n : ℝ) / (2 * M) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hME
      _ = (n : ℝ) / M := by field_simp
      _ ≤ (supNorm x : ℝ) / M := div_le_div_of_nonneg_right hsup_ge hM0.le
  rw [Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (tilted_nonneg T.t₀ _ x))]
  calc Real.exp (∑ i, (T.tLoc sr i - T.t₀ i) * (x i : ℝ)) *
        tilted T.t₀ ((tiltHeight T.t₀).direct p false) x
      ≤ Real.exp ((n : ℝ) / E₀) * (6 * Real.exp (-((supNorm x : ℝ) / M))) :=
        mul_le_mul (Real.exp_le_exp.2 hdot_le) hdir (tilted_nonneg T.t₀ _ x) (Real.exp_nonneg _)
    _ = 6 * Real.exp ((n : ℝ) / E₀ - (supNorm x : ℝ) / M) := by
        rw [mul_left_comm, ← Real.exp_add, sub_eq_add_neg]
    _ ≤ 6 * Real.exp (-((n : ℝ) / E₀ ^ 115)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
        have h115 : (n : ℝ) / E₀ ^ 115 ≤ (n : ℝ) / E₀ :=
          div_le_div_of_nonneg_left hn_pos.le hE0 (le_self_pow₀ (by linarith) (by norm_num))
        linarith

/-- Volume of the transverse frequency cube. -/
theorem volume_real_cube_pi :
    volume.real (Set.Icc (fun _ : Fin m => -Real.pi) (fun _ => Real.pi)) =
      (2 * Real.pi) ^ m := by
  rw [Measure.real, ← Set.pi_univ_Icc, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← ENNReal.ofReal_pow Real.two_pi_pos.le,
    ENNReal.toReal_ofReal (pow_nonneg Real.two_pi_pos.le m)]

/-- After subtracting the residue, the inner integral is exponentially small. -/
theorem contour_inner_diff_le (T : TiltSurfaceData m p s₀) {sr : Fin m → ℝ}
    (hsr : sr ∈ ball s₀ ((cutLength (m + 1) p ^ 130)⁻¹)) {n : ℕ} (hn : 1 ≤ n)
    {k : Fin m → ℤ} (hksr : (fun j => (k j : ℝ) / n) = sr)
    {θ' : Fin m → ℝ} (hθ' : euclidSq θ' ≤ ((cutLength (m + 1) p ^ 52)⁻¹) ^ 2) :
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
          (∑ j, (θ' j : ℂ) * (k j : ℂ)) * Complex.I) -
      T.A (ofRealVec sr, ofRealVec θ') *
        Complex.exp (-((n : ℂ) * T.φ (ofRealVec sr, ofRealVec θ')))‖ ≤
      E₀ ^ 36 * Real.exp (-((n : ℝ) / E₀ ^ 115)) := by
  have hl := T.rate_pos
  intro E₀ a
  have hE0 : 0 < E₀ := cutLength_pos (m + 1) p
  have hE100 : (100 : ℝ) ≤ E₀ := one_hundred_le_cutLength hl
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hβ_real := T.β_real sr (ofRealVec_mem_ball_iff.mpr hsr)
  let b : Fin m → ℂ := T.β (ofRealVec sr) + Complex.I • ofRealVec θ'
  let b_right : ℝ := (T.R (T.β (ofRealVec sr))).re + (E₀ ^ 30)⁻¹
  obtain ⟨ha_lt, hb_lt, him, hFz₀, hF'z₀, huniq, hbd⟩ := T.inner_contour sr hsr θ' hθ'
  have hopen := laplace_holo_line T hsr θ' (b_hi := b_right) le_rfl
  have hperF : ∀ z : ℂ, T.F (Fin.cons (z + 2 * Real.pi * Complex.I) b) = T.F (Fin.cons z b) :=
    fun z => (laplace_periodic_line T b z).1
  have hperG : ∀ z : ℂ, T.G (Fin.cons (z + 2 * Real.pi * Complex.I) b) = T.G (Fin.cons z b) :=
    fun z => (laplace_periodic_line T b z).2
  have hshift := periodic_vertical_shift_pole ha_lt hb_lt him hperG hperF hopen hFz₀ hF'z₀ huniq hn
  have hres : T.G (Fin.cons (T.R b) b) / deriv (fun z => T.F (Fin.cons z b)) (T.R b) *
        Complex.exp (-((n : ℂ) * T.R b)) *
        Complex.exp ((n : ℂ) * T.R (T.β (ofRealVec sr)) -
          (∑ j, (θ' j : ℂ) * (k j : ℂ)) * Complex.I) =
      T.A (ofRealVec sr, ofRealVec θ') *
        Complex.exp (-((n : ℂ) * T.φ (ofRealVec sr, ofRealVec θ'))) := by
    rw [T.hA_def, T.hφ_def, mul_assoc, ← Complex.exp_add]
    congr 2
    have hsum_k : (∑ j : Fin m, (θ' j : ℂ) * (k j : ℂ)) =
        (n : ℂ) * ∑ j : Fin m, (ofRealVec sr j) * (ofRealVec θ' j) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have hkj : (k j : ℝ) = (n : ℝ) * sr j := by
        have h := congr_fun hksr j
        rw [← h, mul_div_cancel₀ _ hn_pos.ne']
      have hkjC : (k j : ℂ) = (n : ℂ) * (sr j : ℂ) := by exact_mod_cast hkj
      simp only [ofRealVec, hkjC]
      ring
    rw [hsum_k]
    ring
  rw [hshift, add_mul, hres, add_sub_cancel_left]
  have hR_eq : T.R (T.β (ofRealVec sr)) = ((T.R (T.β (ofRealVec sr))).re : ℂ) :=
    Complex.ext rfl (by simp [hβ_real.2.1])
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
  have hvol_lt : volume (Set.Icc (-Real.pi) Real.pi) < ⊤ := isCompact_Icc.measure_lt_top
  have hvol_real : volume.real (Set.Icc (-Real.pi) Real.pi) = 2 * Real.pi := by
    rw [Measure.real, Real.volume_Icc, sub_neg_eq_add, ← two_mul,
      ENNReal.toReal_ofReal Real.two_pi_pos.le]
  have hint_bd : ‖∫ θ₀ in Set.Icc (-Real.pi) Real.pi,
      T.G (Fin.cons ((b_right : ℂ) + (θ₀ : ℂ) * Complex.I) b) /
        (1 - T.F (Fin.cons ((b_right : ℂ) + (θ₀ : ℂ) * Complex.I) b)) *
        Complex.exp (-((n : ℂ) * ((b_right : ℂ) + (θ₀ : ℂ) * Complex.I)))‖ ≤
      (E₀ ^ 36 * Real.exp (-(n : ℝ) * b_right)) * (2 * Real.pi) := by
    rw [← hvol_real]
    refine norm_setIntegral_le_of_norm_le_const hvol_lt fun θ₀ hθ₀ => ?_
    rw [norm_mul, Complex.norm_exp]
    have hre : (-((n : ℂ) * ((b_right : ℂ) + (θ₀ : ℂ) * Complex.I))).re = -(n : ℝ) * b_right := by
      simp [Complex.mul_re]
    rw [hre]
    exact mul_le_mul_of_nonneg_right (hbd θ₀ hθ₀) (Real.exp_nonneg _)
  have hcexp_norm : ‖Complex.exp ((n : ℂ) * T.R (T.β (ofRealVec sr)) -
      (∑ j, (θ' j : ℂ) * (k j : ℂ)) * Complex.I)‖ =
      Real.exp ((n : ℝ) * (T.R (T.β (ofRealVec sr))).re) := by
    rw [hR_eq, Complex.norm_exp]
    congr 1
    have hsum_im : (∑ j, (θ' j : ℂ) * (k j : ℂ)).im = 0 := by
      rw [Complex.im_sum]
      exact sum_eq_zero fun j _ => by simp
    simp [Complex.mul_re, hsum_im]
  calc (2 * Real.pi)⁻¹ * ‖∫ θ₀ in Set.Icc (-Real.pi) Real.pi, _‖ *
        ‖Complex.exp ((n : ℂ) * T.R (T.β (ofRealVec sr)) -
          (∑ j, (θ' j : ℂ) * (k j : ℂ)) * Complex.I)‖
      ≤ (2 * Real.pi)⁻¹ * ((E₀ ^ 36 * Real.exp (-(n : ℝ) * b_right)) * (2 * Real.pi)) *
          Real.exp ((n : ℝ) * (T.R (T.β (ofRealVec sr))).re) := by
        rw [hcexp_norm]
        gcongr
    _ = E₀ ^ 36 * Real.exp (-((n : ℝ) / E₀ ^ 30)) := by
        rw [mul_comm (E₀ ^ 36 * _), ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul,
          mul_assoc, ← Real.exp_add]
        congr 2
        simp only [b_right]
        ring
    _ ≤ E₀ ^ 36 * Real.exp (-((n : ℝ) / E₀ ^ 115)) := by
        have hE1 : (1 : ℝ) ≤ E₀ := by linarith
        have hpow : E₀ ^ 30 ≤ E₀ ^ 115 := pow_le_pow_right₀ hE1 (by omega)
        gcongr

end Percolation.Expansion
