/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.Patch.Data
public import Percolation.Tools.Analysis.Calculus.CompositionBounds
public import Percolation.Tools.Analysis.Gaussian.Amplitudes

/-!
# Logarithmic amplitudes of a patch

Outline: `GUIDE.md` §12.14a. The leading Gaussian integral stays positive. Taking its
logarithm and dividing the subleading integral by it preserve two derivatives on a smaller ball.
-/

@[expose] public section

open Finset MeasureTheory Metric Set

namespace Percolation.Expansion

open Percolation.Lattice

variable {m : ℕ} {p : unitInterval} {s₀ : Fin m → ℝ}

private lemma realPart_comp_ofRealVec_deriv_bounds {F : (Fin m → ℂ) → ℂ} {s' : Fin m → ℝ}
    {R M : ℝ} (hR : 0 < R) (hM0 : 0 ≤ M)
    (hF_cd : ContDiffOn ℂ 2 F (closedBall (ofRealVec s') R))
    (hF_bd : ∀ z ∈ closedBall (ofRealVec s') R, ‖F z‖ ≤ M) :
    let f : (Fin m → ℝ) → ℝ := fun u => (F (ofRealVec u)).re
    ‖f s'‖ ≤ M ∧ ‖fderiv ℝ f s'‖ ≤ M / R ∧ ‖iteratedFDeriv ℝ 2 f s'‖ ≤ 4 * M / R ^ 2 := by
  intro f
  have hd : DifferentiableOn ℂ F (closedBall (ofRealVec s') R) :=
    hF_cd.differentiableOn (by norm_num)
  have hc := hF_cd.contDiffAt (closedBall_mem_nhds _ hR)
  have hb (k : ℕ) (hk : k ≤ 2) :=
    norm_iteratedFDeriv_re_ofRealVec_le hc (k := k) (by exact_mod_cast hk)
  refine ⟨?_, ?_, ?_⟩
  · have h := hb 0 (by decide)
    rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero] at h
    exact h.trans (hF_bd _ (mem_closedBall_self hR.le))
  · have h := hb 1 (by decide)
    rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one] at h
    exact h.trans (norm_fderiv_le_of_differentiableOn hR hM0 hd hF_bd)
  · exact (hb 2 (by decide)).trans (norm_iteratedFDeriv_two_le_of_contDiffOn hR hM0 hF_cd hF_bd)

/-- Uniform bounds for the two Gaussian coefficients on the slope ball. -/
theorem lead_sublead_scale_bounds (T : TiltSurfaceData m p s₀) :
    let E₀ := cutLength (m + 1) p
    let D := T.toGaussianData
    ContDiffOn ℂ 2 (gaussianLead D.A D.Q) (ball (ofRealVec s₀) ((E₀ ^ 130)⁻¹)) ∧
    ContDiffOn ℂ 2 (gaussianSublead D.A D.φ D.Q) (ball (ofRealVec s₀) ((E₀ ^ 130)⁻¹)) ∧
    (∀ s ∈ ball (ofRealVec s₀) ((E₀ ^ 130)⁻¹),
      ‖gaussianLead D.A D.Q s‖ ≤ E₀ ^ (8 * m + 6) ∧
      ‖gaussianSublead D.A D.φ D.Q s‖ ≤ E₀ ^ (102 * m + 816)) ∧
    (∀ sr : Fin m → ℝ, sr ∈ ball s₀ ((E₀ ^ 130)⁻¹) →
      (gaussianLead D.A D.Q (ofRealVec sr)).im = 0 ∧
      (gaussianSublead D.A D.φ D.Q (ofRealVec sr)).im = 0 ∧
      (E₀ ^ (13 * m + 6))⁻¹ ≤ (gaussianLead D.A D.Q (ofRealVec sr)).re) := by
  have hl := T.rate_pos
  intro E₀ D
  have hE0 : 0 < E₀ := cutLength_pos (m + 1) p
  have hE100 : (100 : ℝ) ≤ E₀ := one_hundred_le_cutLength hl
  have hE1 : (1 : ℝ) ≤ E₀ := by linarith
  obtain ⟨hcd0, hcd1, ⟨M₀, M₁, _, _, hM₀_le, hM₁_le, hbd⟩, hreal⟩ := D.lead_and_sublead_props
  have hM₀_pow : M₀ ≤ E₀ ^ (8 * m + 6) := by
    have hbase : 1 / D.cQ + 1 ≤ E₀ ^ 8 := by
      change 1 / (E₀ ^ 7)⁻¹ + 1 ≤ E₀ ^ 8
      rw [div_inv_eq_mul, one_mul]
      have h1 : (1 : ℝ) ≤ E₀ ^ 7 := one_le_pow₀ hE1
      calc E₀ ^ 7 + 1 ≤ 2 * E₀ ^ 7 := by linarith
        _ ≤ E₀ * E₀ ^ 7 := by gcongr; linarith
        _ = E₀ ^ 8 := by ring
    have hbase_nn : 0 ≤ 1 / D.cQ + 1 := by have := D.hcQ; positivity
    refine hM₀_le.trans ?_
    calc D.mA * (1 / D.cQ + 1) ^ m ≤ E₀ ^ 6 * (E₀ ^ 8) ^ m := by
          change E₀ ^ 6 * (1 / D.cQ + 1) ^ m ≤ _
          gcongr
      _ = E₀ ^ (8 * m + 6) := by
          rw [← pow_mul, ← pow_add, show 6 + 8 * m = 8 * m + 6 by ring]
  have hM₁_pow : M₁ ≤ E₀ ^ (102 * m + 816) := by
    have hsum : 1 / D.cQ + 1 / D.δ + 1 / (E₀ ^ 30)⁻¹ + 1 ≤ 4 * E₀ ^ 52 := by
      change 1 / (E₀ ^ 7)⁻¹ + 1 / (E₀ ^ 52)⁻¹ + 1 / (E₀ ^ 30)⁻¹ + 1 ≤ 4 * E₀ ^ 52
      simp only [div_inv_eq_mul, one_mul]
      have h7 : E₀ ^ 7 ≤ E₀ ^ 52 := pow_le_pow_right₀ hE1 (by omega)
      have h30 : E₀ ^ 30 ≤ E₀ ^ 52 := pow_le_pow_right₀ hE1 (by omega)
      have h1 : (1 : ℝ) ≤ E₀ ^ 52 := one_le_pow₀ hE1
      linarith
    have hsum_nn : 0 ≤ 1 / D.cQ + 1 / D.δ + 1 / (E₀ ^ 30)⁻¹ + 1 := by
      have := D.hcQ; have := D.hδ; positivity
    have hbase_nn : 0 ≤ 4 * D.mA * D.mφ * (1 / D.cQ + 1 / D.δ + 1 / (E₀ ^ 30)⁻¹ + 1) := by
      have := D.hMA; have := D.hMφ; positivity
    have hbase : 4 * D.mA * D.mφ * (1 / D.cQ + 1 / D.δ + 1 / (E₀ ^ 30)⁻¹ + 1) ≤ E₀ ^ 102 := by
      calc 4 * D.mA * D.mφ * (1 / D.cQ + 1 / D.δ + 1 / (E₀ ^ 30)⁻¹ + 1)
          ≤ 4 * E₀ ^ 6 * E₀ ^ 43 * (4 * E₀ ^ 52) := by
            change 4 * E₀ ^ 6 * E₀ ^ 43 * _ ≤ _
            gcongr
        _ = 16 * E₀ ^ 101 := by ring
        _ ≤ E₀ * E₀ ^ 101 := by gcongr; linarith
        _ = E₀ ^ 102 := by ring
    refine hM₁_le.trans ?_
    calc (4 * D.mA * D.mφ * (1 / D.cQ + 1 / D.δ + 1 / (E₀ ^ 30)⁻¹ + 1)) ^ (m + 8)
        ≤ (E₀ ^ 102) ^ (m + 8) := pow_le_pow_left₀ hbase_nn hbase _
      _ = E₀ ^ (102 * m + 816) := by
          rw [← pow_mul, show 102 * (m + 8) = 102 * m + 816 by ring]
  refine ⟨hcd0, hcd1, fun s hs => ⟨(hbd s hs).1.trans hM₀_pow, (hbd s hs).2.trans hM₁_pow⟩,
    fun sr hsr => ?_⟩
  obtain ⟨him0, him1, hre_ge⟩ := hreal sr (ofRealVec_mem_ball_iff.mpr hsr)
  refine ⟨him0, him1, ?_⟩
  have h2pi_le : 2 * Real.pi * D.CQ ≤ E₀ ^ 26 := by
    change 2 * Real.pi * E₀ ^ 25 ≤ E₀ ^ 26
    have hpi : 2 * Real.pi ≤ E₀ := by linarith [Real.pi_le_four]
    calc 2 * Real.pi * E₀ ^ 25 ≤ E₀ * E₀ ^ 25 := by gcongr
      _ = E₀ ^ 26 := by ring
  have hrpow : (E₀ ^ (13 * m))⁻¹ ≤ (2 * Real.pi * D.CQ) ^ (-(m : ℝ) / 2) := by
    have hbase_pos : 0 < 2 * Real.pi * D.CQ := by
      change 0 < 2 * Real.pi * E₀ ^ 25
      positivity
    have h1 : (E₀ ^ 26) ^ (-(m : ℝ) / 2) ≤ (2 * Real.pi * D.CQ) ^ (-(m : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hbase_pos h2pi_le
        (by linarith [show (0 : ℝ) ≤ m by positivity])
    refine le_trans ?_ h1
    rw [← Real.rpow_natCast E₀ 26, ← Real.rpow_mul hE0.le]
    have hexp : ((26 : ℕ) : ℝ) * (-(m : ℝ) / 2) = -((13 * m : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_neg hE0.le, Real.rpow_natCast]
  refine le_trans ?_ hre_ge
  change (E₀ ^ (13 * m + 6))⁻¹ ≤ (E₀ ^ 6)⁻¹ * (2 * Real.pi * D.CQ) ^ (-(m : ℝ) / 2)
  calc (E₀ ^ (13 * m + 6))⁻¹ = (E₀ ^ 6)⁻¹ * (E₀ ^ (13 * m))⁻¹ := by
        rw [← mul_inv, ← pow_add, add_comm]
    _ ≤ (E₀ ^ 6)⁻¹ * (2 * Real.pi * D.CQ) ^ (-(m : ℝ) / 2) := by gcongr

private lemma amplitude_log_deriv_k2_log (hl : 0 < invCorrLength (m + 1) p)
    {f₀ : (Fin m → ℝ) → ℝ} {s' : Fin m → ℝ} (hf₀_at : ContDiffAt ℝ 2 f₀ s')
    (hf₀_pos : (cutLength (m + 1) p ^ (13 * m + 6))⁻¹ ≤ f₀ s')
    (hf₀_1 : ‖fderiv ℝ f₀ s'‖ ≤ cutLength (m + 1) p ^ (8 * m + 137))
    (hf₀_2 : ‖iteratedFDeriv ℝ 2 f₀ s'‖ ≤ cutLength (m + 1) p ^ (8 * m + 267)) :
    ‖iteratedFDeriv ℝ 2 (fun y => Real.log (f₀ y)) s'‖ ≤ patchScale m p := by
  set E₀ := cutLength (m + 1) p
  have hE0 : 0 < E₀ := cutLength_pos (m + 1) p
  have hE100 : (100 : ℝ) ≤ E₀ := one_hundred_le_cutLength hl
  have hE1 : (1 : ℝ) ≤ E₀ := by linarith only [hE100]
  have hf₀_gt : 0 < f₀ s' := (inv_pos.2 (pow_pos hE0 _)).trans_le hf₀_pos
  have hinv_le : (f₀ s')⁻¹ ≤ E₀ ^ (13 * m + 6) := by
    rw [← inv_inv (E₀ ^ (13 * m + 6))]
    exact inv_anti₀ (inv_pos.2 (pow_pos hE0 _)) hf₀_pos
  refine (norm_iteratedFDeriv_log_comp_le hf₀_at hf₀_gt).2.trans ?_
  have ht1 : (f₀ s')⁻¹ * ‖iteratedFDeriv ℝ 2 f₀ s'‖ ≤ E₀ ^ (42 * m + 286) := by
    calc (f₀ s')⁻¹ * ‖iteratedFDeriv ℝ 2 f₀ s'‖
        ≤ E₀ ^ (13 * m + 6) * E₀ ^ (8 * m + 267) := by gcongr
      _ = E₀ ^ (21 * m + 273) := by
          rw [← pow_add, show 13 * m + 6 + (8 * m + 267) = 21 * m + 273 by ring]
      _ ≤ E₀ ^ (42 * m + 286) := pow_le_pow_right₀ hE1 (by omega)
  have ht2 : (f₀ s')⁻¹ ^ 2 * ‖fderiv ℝ f₀ s'‖ ^ 2 ≤ E₀ ^ (42 * m + 286) := by
    calc (f₀ s')⁻¹ ^ 2 * ‖fderiv ℝ f₀ s'‖ ^ 2
        ≤ (E₀ ^ (13 * m + 6)) ^ 2 * (E₀ ^ (8 * m + 137)) ^ 2 := by gcongr
      _ = E₀ ^ (42 * m + 286) := by
          rw [← pow_mul, ← pow_mul, ← pow_add,
            show (13 * m + 6) * 2 + (8 * m + 137) * 2 = 42 * m + 286 by ring]
  calc (f₀ s')⁻¹ * ‖iteratedFDeriv ℝ 2 f₀ s'‖ + (f₀ s')⁻¹ ^ 2 * ‖fderiv ℝ f₀ s'‖ ^ 2
      ≤ 2 * E₀ ^ (42 * m + 286) := by linarith only [ht1, ht2]
    _ ≤ E₀ * E₀ ^ (42 * m + 286) := by gcongr; linarith only [hE100]
    _ = E₀ ^ (42 * m + 287) := by rw [← pow_succ']
    _ ≤ patchScale m p := by
        rw [patchScale]
        exact pow_le_pow_right₀ hE1 (le_patchExponent (by omega))

private lemma amplitude_log_deriv_k2_div (hl : 0 < invCorrLength (m + 1) p)
    {f₀ f₁ : (Fin m → ℝ) → ℝ} {s' : Fin m → ℝ}
    (hf₀_at : ContDiffAt ℝ 2 f₀ s') (hf₁_at : ContDiffAt ℝ 2 f₁ s')
    (hf₀_pos : (cutLength (m + 1) p ^ (13 * m + 6))⁻¹ ≤ f₀ s')
    (hf₀_1 : ‖fderiv ℝ f₀ s'‖ ≤ cutLength (m + 1) p ^ (8 * m + 137))
    (hf₀_2 : ‖iteratedFDeriv ℝ 2 f₀ s'‖ ≤ cutLength (m + 1) p ^ (8 * m + 267))
    (hf₁_0 : ‖f₁ s'‖ ≤ cutLength (m + 1) p ^ (102 * m + 816))
    (hf₁_1 : ‖fderiv ℝ f₁ s'‖ ≤ cutLength (m + 1) p ^ (102 * m + 947))
    (hf₁_2 : ‖iteratedFDeriv ℝ 2 f₁ s'‖ ≤ cutLength (m + 1) p ^ (102 * m + 1077)) :
    ‖iteratedFDeriv ℝ 2 (fun y => f₁ y / f₀ y) s'‖ ≤ patchScale m p := by
  set E₀ := cutLength (m + 1) p
  have hE0 : 0 < E₀ := cutLength_pos (m + 1) p
  have hE100 : (100 : ℝ) ≤ E₀ := one_hundred_le_cutLength hl
  have hE1 : (1 : ℝ) ≤ E₀ := by linarith only [hE100]
  have hf₀_gt : 0 < f₀ s' := (inv_pos.2 (pow_pos hE0 _)).trans_le hf₀_pos
  have hinv_le : (f₀ s')⁻¹ ≤ E₀ ^ (13 * m + 6) := by
    rw [← inv_inv (E₀ ^ (13 * m + 6))]
    exact inv_anti₀ (inv_pos.2 (pow_pos hE0 _)) hf₀_pos
  have hinv_at : ContDiffAt ℝ 2 (fun y => (f₀ y)⁻¹) s' := hf₀_at.inv hf₀_gt.ne'
  obtain ⟨hinv1, hinv2⟩ := norm_iteratedFDeriv_inv_comp_le hf₀_at hf₀_gt
  have hmul2 := (norm_iteratedFDeriv_mul_le_at hf₁_at hinv_at).2
  have hb₁_eq : (fun y => f₁ y / f₀ y) = fun y => f₁ y * (f₀ y)⁻¹ :=
    funext fun y => div_eq_mul_inv (f₁ y) (f₀ y)
  have hinv1_le : ‖fderiv ℝ (fun y => (f₀ y)⁻¹) s'‖ ≤ E₀ ^ (34 * m + 149) := by
    refine hinv1.trans ?_
    calc (f₀ s')⁻¹ ^ 2 * ‖fderiv ℝ f₀ s'‖
        ≤ (E₀ ^ (13 * m + 6)) ^ 2 * E₀ ^ (8 * m + 137) := by gcongr
      _ = E₀ ^ (34 * m + 149) := by
          rw [← pow_mul, ← pow_add, show (13 * m + 6) * 2 + (8 * m + 137) = 34 * m + 149 by ring]
  have hinv2_le : ‖iteratedFDeriv ℝ 2 (fun y => (f₀ y)⁻¹) s'‖ ≤ E₀ ^ (55 * m + 293) := by
    refine hinv2.trans ?_
    have ha : (f₀ s')⁻¹ ^ 2 * ‖iteratedFDeriv ℝ 2 f₀ s'‖ ≤ E₀ ^ (55 * m + 292) := by
      calc (f₀ s')⁻¹ ^ 2 * ‖iteratedFDeriv ℝ 2 f₀ s'‖
          ≤ (E₀ ^ (13 * m + 6)) ^ 2 * E₀ ^ (8 * m + 267) := by gcongr
        _ = E₀ ^ (34 * m + 279) := by
            rw [← pow_mul, ← pow_add,
              show (13 * m + 6) * 2 + (8 * m + 267) = 34 * m + 279 by ring]
        _ ≤ E₀ ^ (55 * m + 292) := pow_le_pow_right₀ hE1 (by omega)
    have hb : 2 * (f₀ s')⁻¹ ^ 3 * ‖fderiv ℝ f₀ s'‖ ^ 2 ≤ 2 * E₀ ^ (55 * m + 292) := by
      calc 2 * (f₀ s')⁻¹ ^ 3 * ‖fderiv ℝ f₀ s'‖ ^ 2
          ≤ 2 * (E₀ ^ (13 * m + 6)) ^ 3 * (E₀ ^ (8 * m + 137)) ^ 2 := by gcongr
        _ = 2 * E₀ ^ (55 * m + 292) := by
            rw [← pow_mul, ← pow_mul, mul_assoc, ← pow_add,
              show (13 * m + 6) * 3 + (8 * m + 137) * 2 = 55 * m + 292 by ring]
    calc (f₀ s')⁻¹ ^ 2 * ‖iteratedFDeriv ℝ 2 f₀ s'‖ + 2 * (f₀ s')⁻¹ ^ 3 * ‖fderiv ℝ f₀ s'‖ ^ 2
        ≤ 3 * E₀ ^ (55 * m + 292) := by linarith only [ha, hb]
      _ ≤ E₀ * E₀ ^ (55 * m + 292) := by gcongr; linarith only [hE100]
      _ = E₀ ^ (55 * m + 293) := by rw [← pow_succ']
  rw [hb₁_eq]
  refine hmul2.trans ?_
  rw [Real.norm_of_nonneg (inv_nonneg.2 hf₀_gt.le)]
  have ht1 : ‖iteratedFDeriv ℝ 2 f₁ s'‖ * (f₀ s')⁻¹ ≤ E₀ ^ (157 * m + 1109) := by
    calc ‖iteratedFDeriv ℝ 2 f₁ s'‖ * (f₀ s')⁻¹
        ≤ E₀ ^ (102 * m + 1077) * E₀ ^ (13 * m + 6) := by gcongr
      _ = E₀ ^ (115 * m + 1083) := by
          rw [← pow_add, show 102 * m + 1077 + (13 * m + 6) = 115 * m + 1083 by ring]
      _ ≤ E₀ ^ (157 * m + 1109) := pow_le_pow_right₀ hE1 (by omega)
  have ht2 : 2 * ‖fderiv ℝ f₁ s'‖ * ‖fderiv ℝ (fun y => (f₀ y)⁻¹) s'‖ ≤
      2 * E₀ ^ (157 * m + 1109) := by
    calc 2 * ‖fderiv ℝ f₁ s'‖ * ‖fderiv ℝ (fun y => (f₀ y)⁻¹) s'‖
        ≤ 2 * E₀ ^ (102 * m + 947) * E₀ ^ (34 * m + 149) := by gcongr
      _ = 2 * E₀ ^ (136 * m + 1096) := by
          rw [mul_assoc, ← pow_add,
            show 102 * m + 947 + (34 * m + 149) = 136 * m + 1096 by ring]
      _ ≤ 2 * E₀ ^ (157 * m + 1109) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hE1 (by omega)) (by norm_num)
  have ht3 : ‖f₁ s'‖ * ‖iteratedFDeriv ℝ 2 (fun y => (f₀ y)⁻¹) s'‖ ≤
      E₀ ^ (157 * m + 1109) := by
    calc ‖f₁ s'‖ * ‖iteratedFDeriv ℝ 2 (fun y => (f₀ y)⁻¹) s'‖
        ≤ E₀ ^ (102 * m + 816) * E₀ ^ (55 * m + 293) := by gcongr
      _ = E₀ ^ (157 * m + 1109) := by
          rw [← pow_add, show 102 * m + 816 + (55 * m + 293) = 157 * m + 1109 by ring]
  calc ‖iteratedFDeriv ℝ 2 f₁ s'‖ * (f₀ s')⁻¹ +
        2 * ‖fderiv ℝ f₁ s'‖ * ‖fderiv ℝ (fun y => (f₀ y)⁻¹) s'‖ +
        ‖f₁ s'‖ * ‖iteratedFDeriv ℝ 2 (fun y => (f₀ y)⁻¹) s'‖
      ≤ 4 * E₀ ^ (157 * m + 1109) := by linarith only [ht1, ht2, ht3]
    _ ≤ E₀ * E₀ ^ (157 * m + 1109) := by gcongr; linarith only [hE100]
    _ = E₀ ^ (157 * m + 1110) := by rw [← pow_succ']
    _ ≤ patchScale m p := by
        rw [patchScale]
        exact pow_le_pow_right₀ hE1 (le_patchExponent (by omega))

private lemma amplitude_log_deriv_bounds_at (hl : 0 < invCorrLength (m + 1) p)
    {f₀ f₁ : (Fin m → ℝ) → ℝ} {s' : Fin m → ℝ}
    (hf₀_at : ContDiffAt ℝ 2 f₀ s') (hf₁_at : ContDiffAt ℝ 2 f₁ s')
    (hf₀_pos : (cutLength (m + 1) p ^ (13 * m + 6))⁻¹ ≤ f₀ s')
    (hf₀_0 : ‖f₀ s'‖ ≤ cutLength (m + 1) p ^ (8 * m + 6))
    (hf₀_1 : ‖fderiv ℝ f₀ s'‖ ≤ cutLength (m + 1) p ^ (8 * m + 137))
    (hf₀_2 : ‖iteratedFDeriv ℝ 2 f₀ s'‖ ≤ cutLength (m + 1) p ^ (8 * m + 267))
    (hf₁_0 : ‖f₁ s'‖ ≤ cutLength (m + 1) p ^ (102 * m + 816))
    (hf₁_1 : ‖fderiv ℝ f₁ s'‖ ≤ cutLength (m + 1) p ^ (102 * m + 947))
    (hf₁_2 : ‖iteratedFDeriv ℝ 2 f₁ s'‖ ≤ cutLength (m + 1) p ^ (102 * m + 1077))
    {k : ℕ} (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun y => Real.log (f₀ y)) s'‖ ≤ patchScale m p ∧
    ‖iteratedFDeriv ℝ k (fun y => f₁ y / f₀ y) s'‖ ≤ patchScale m p := by
  set E₀ := cutLength (m + 1) p
  have hE0 : 0 < E₀ := cutLength_pos (m + 1) p
  have hE100 : (100 : ℝ) ≤ E₀ := one_hundred_le_cutLength hl
  have hE1 : (1 : ℝ) ≤ E₀ := by linarith only [hE100]
  have hf₀_gt : 0 < f₀ s' := (inv_pos.2 (pow_pos hE0 _)).trans_le hf₀_pos
  have hinv_le : (f₀ s')⁻¹ ≤ E₀ ^ (13 * m + 6) := by
    rw [← inv_inv (E₀ ^ (13 * m + 6))]
    exact inv_anti₀ (inv_pos.2 (pow_pos hE0 _)) hf₀_pos
  have hpow_le_patch : ∀ e : ℕ, e ≤ 200 * m + 2000 → E₀ ^ e ≤ patchScale m p := fun e he => by
    rw [patchScale]
    exact pow_le_pow_right₀ hE1 (le_patchExponent (by omega))
  interval_cases k
  · constructor
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      have hlog_abs : |Real.log (f₀ s')| ≤ E₀ ^ (13 * m + 6) := by
        rcases le_or_gt 1 (f₀ s') with hge | hlt
        · rw [abs_of_nonneg (Real.log_nonneg hge)]
          calc Real.log (f₀ s') ≤ f₀ s' := by linarith [Real.log_le_sub_one_of_pos hf₀_gt]
            _ ≤ E₀ ^ (8 * m + 6) := (le_abs_self _).trans hf₀_0
            _ ≤ E₀ ^ (13 * m + 6) := pow_le_pow_right₀ hE1 (by omega)
        · rw [abs_of_nonpos (Real.log_nonpos hf₀_gt.le hlt.le), ← Real.log_inv]
          calc Real.log (f₀ s')⁻¹ ≤ (f₀ s')⁻¹ := by
                linarith [Real.log_le_sub_one_of_pos (inv_pos.2 hf₀_gt)]
            _ ≤ E₀ ^ (13 * m + 6) := hinv_le
      exact hlog_abs.trans (hpow_le_patch _ (by omega))
    · rw [norm_iteratedFDeriv_zero, div_eq_mul_inv, norm_mul,
        Real.norm_of_nonneg (inv_nonneg.2 hf₀_gt.le)]
      calc ‖f₁ s'‖ * (f₀ s')⁻¹ ≤ E₀ ^ (102 * m + 816) * E₀ ^ (13 * m + 6) := by gcongr
        _ = E₀ ^ (115 * m + 822) := by
            rw [← pow_add, show 102 * m + 816 + (13 * m + 6) = 115 * m + 822 by ring]
        _ ≤ patchScale m p := hpow_le_patch _ (by omega)
  · have hinv_at : ContDiffAt ℝ 2 (fun y => (f₀ y)⁻¹) s' := hf₀_at.inv hf₀_gt.ne'
    have hlog1 := (norm_iteratedFDeriv_log_comp_le hf₀_at hf₀_gt).1
    have hinv1 := (norm_iteratedFDeriv_inv_comp_le hf₀_at hf₀_gt).1
    have hmul1 := (norm_iteratedFDeriv_mul_le_at hf₁_at hinv_at).1
    have hb₁_eq : (fun y => f₁ y / f₀ y) = fun y => f₁ y * (f₀ y)⁻¹ :=
      funext fun y => div_eq_mul_inv (f₁ y) (f₀ y)
    have hinv1_le : ‖fderiv ℝ (fun y => (f₀ y)⁻¹) s'‖ ≤ E₀ ^ (34 * m + 149) := by
      refine hinv1.trans ?_
      calc (f₀ s')⁻¹ ^ 2 * ‖fderiv ℝ f₀ s'‖
          ≤ (E₀ ^ (13 * m + 6)) ^ 2 * E₀ ^ (8 * m + 137) := by gcongr
        _ = E₀ ^ (34 * m + 149) := by
            rw [← pow_mul, ← pow_add, show (13 * m + 6) * 2 + (8 * m + 137) = 34 * m + 149 by ring]
    constructor
    · rw [norm_iteratedFDeriv_one]
      refine hlog1.trans ?_
      calc (f₀ s')⁻¹ * ‖fderiv ℝ f₀ s'‖ ≤ E₀ ^ (13 * m + 6) * E₀ ^ (8 * m + 137) := by gcongr
        _ = E₀ ^ (21 * m + 143) := by
            rw [← pow_add, show 13 * m + 6 + (8 * m + 137) = 21 * m + 143 by ring]
        _ ≤ patchScale m p := hpow_le_patch _ (by omega)
    · rw [norm_iteratedFDeriv_one, hb₁_eq]
      refine hmul1.trans ?_
      rw [Real.norm_of_nonneg (inv_nonneg.2 hf₀_gt.le)]
      have ht1 : ‖fderiv ℝ f₁ s'‖ * (f₀ s')⁻¹ ≤ E₀ ^ (136 * m + 965) := by
        calc ‖fderiv ℝ f₁ s'‖ * (f₀ s')⁻¹ ≤ E₀ ^ (102 * m + 947) * E₀ ^ (13 * m + 6) := by gcongr
          _ = E₀ ^ (115 * m + 953) := by
              rw [← pow_add, show 102 * m + 947 + (13 * m + 6) = 115 * m + 953 by ring]
          _ ≤ E₀ ^ (136 * m + 965) := pow_le_pow_right₀ hE1 (by omega)
      have ht2 : ‖f₁ s'‖ * ‖fderiv ℝ (fun y => (f₀ y)⁻¹) s'‖ ≤ E₀ ^ (136 * m + 965) := by
        calc ‖f₁ s'‖ * ‖fderiv ℝ (fun y => (f₀ y)⁻¹) s'‖
            ≤ E₀ ^ (102 * m + 816) * E₀ ^ (34 * m + 149) := by gcongr
          _ = E₀ ^ (136 * m + 965) := by
              rw [← pow_add, show 102 * m + 816 + (34 * m + 149) = 136 * m + 965 by ring]
      calc ‖fderiv ℝ f₁ s'‖ * (f₀ s')⁻¹ + ‖f₁ s'‖ * ‖fderiv ℝ (fun y => (f₀ y)⁻¹) s'‖
          ≤ 2 * E₀ ^ (136 * m + 965) := by linarith only [ht1, ht2]
        _ ≤ E₀ * E₀ ^ (136 * m + 965) := by gcongr; linarith only [hE100]
        _ = E₀ ^ (136 * m + 966) := by rw [← pow_succ']
        _ ≤ patchScale m p := hpow_le_patch _ (by omega)
  · exact ⟨amplitude_log_deriv_k2_log hl hf₀_at hf₀_pos hf₀_1 hf₀_2,
      amplitude_log_deriv_k2_div hl hf₀_at hf₁_at hf₀_pos hf₀_1 hf₀_2 hf₁_0 hf₁_1 hf₁_2⟩

/-- `C^2` smoothness and derivative bounds `≤ patchScale m p` on
`ball s₀ ((E₀ ^ 130)⁻¹ / 2)` for `b₀Loc s' = log (A₀ s').re` and
`b₁Loc s' = (A₁ s').re / (A₀ s').re`. -/
theorem amplitude_log_bounds (T : TiltSurfaceData m p s₀) :
    let E₀ := cutLength (m + 1) p
    let D := T.toGaussianData
    let b₀Loc : (Fin m → ℝ) → ℝ := fun s' => Real.log (gaussianLead D.A D.Q (ofRealVec s')).re
    let b₁Loc : (Fin m → ℝ) → ℝ := fun s' =>
      (gaussianSublead D.A D.φ D.Q (ofRealVec s')).re /
        (gaussianLead D.A D.Q (ofRealVec s')).re
    ContDiffOn ℝ 2 b₀Loc (ball s₀ ((E₀ ^ 130)⁻¹ / 2)) ∧
    ContDiffOn ℝ 2 b₁Loc (ball s₀ ((E₀ ^ 130)⁻¹ / 2)) ∧
    (∀ s' ∈ ball s₀ ((E₀ ^ 130)⁻¹ / 2), ∀ k ≤ 2,
      ‖iteratedFDeriv ℝ k b₀Loc s'‖ ≤ patchScale m p ∧
      ‖iteratedFDeriv ℝ k b₁Loc s'‖ ≤ patchScale m p) := by
  have hm := T.isSlopeTilt.one_le
  have hl := T.rate_pos
  let _ := hm
  intro E₀ D b₀Loc b₁Loc
  have hE0 : 0 < E₀ := cutLength_pos (m + 1) p
  have hE100 : (100 : ℝ) ≤ E₀ := one_hundred_le_cutLength hl
  obtain ⟨hcd0, hcd1, hbd, hreal⟩ := lead_sublead_scale_bounds T
  let f₀ : (Fin m → ℝ) → ℝ := fun s' => (gaussianLead D.A D.Q (ofRealVec s')).re
  let f₁ : (Fin m → ℝ) → ℝ := fun s' => (gaussianSublead D.A D.φ D.Q (ofRealVec s')).re
  have hr_sub : ball s₀ ((E₀ ^ 130)⁻¹ / 2) ⊆ ball s₀ ((E₀ ^ 130)⁻¹) :=
    ball_subset_ball (half_le_self (by positivity))
  have hf₀_cd : ContDiffOn ℝ 2 f₀ (ball s₀ ((E₀ ^ 130)⁻¹)) := by
    have h1 : ContDiffOn ℝ 2 (gaussianLead D.A D.Q ∘ (ofRealVecCLM m)) (ball s₀ ((E₀ ^ 130)⁻¹)) :=
      (hcd0.restrict_scalars ℝ).comp (ofRealVecCLM m).contDiff.contDiffOn
        fun s' hs' => by simpa only [ofRealVecCLM_apply] using ofRealVec_mem_ball_iff.mpr hs'
    exact Complex.reCLM.contDiff.comp_contDiffOn h1
  have hf₁_cd : ContDiffOn ℝ 2 f₁ (ball s₀ ((E₀ ^ 130)⁻¹)) := by
    have h1 : ContDiffOn ℝ 2 (gaussianSublead D.A D.φ D.Q ∘ (ofRealVecCLM m))
        (ball s₀ ((E₀ ^ 130)⁻¹)) :=
      (hcd1.restrict_scalars ℝ).comp (ofRealVecCLM m).contDiff.contDiffOn
        fun s' hs' => by simpa only [ofRealVecCLM_apply] using ofRealVec_mem_ball_iff.mpr hs'
    exact Complex.reCLM.contDiff.comp_contDiffOn h1
  have hf₀_pos : ∀ s' ∈ ball s₀ ((E₀ ^ 130)⁻¹), (E₀ ^ (13 * m + 6))⁻¹ ≤ f₀ s' :=
    fun s' hs' => (hreal s' hs').2.2
  have hb₀_cd : ContDiffOn ℝ 2 b₀Loc (ball s₀ ((E₀ ^ 130)⁻¹ / 2)) :=
    (hf₀_cd.mono hr_sub).log fun s' hs' =>
      ((inv_pos.2 (pow_pos hE0 _)).trans_le (hf₀_pos s' (hr_sub hs'))).ne'
  have hb₁_cd : ContDiffOn ℝ 2 b₁Loc (ball s₀ ((E₀ ^ 130)⁻¹ / 2)) :=
    (hf₁_cd.mono hr_sub).div (hf₀_cd.mono hr_sub) fun s' hs' =>
      ((inv_pos.2 (pow_pos hE0 _)).trans_le (hf₀_pos s' (hr_sub hs'))).ne'
  refine ⟨hb₀_cd, hb₁_cd, fun s' hs' k hk => ?_⟩
  set R : ℝ := (E₀ ^ 130)⁻¹ / 3
  have hR : 0 < R := by positivity
  have hcb_sub : closedBall (ofRealVec s') R ⊆ ball (ofRealVec s₀) ((E₀ ^ 130)⁻¹) := by
    intro z hz
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖z - ofRealVec s'‖ ≤ (E₀ ^ 130)⁻¹ / 3 := by
      rwa [mem_closedBall, dist_eq_norm] at hz
    have h2 : ‖ofRealVec s' - ofRealVec s₀‖ < (E₀ ^ 130)⁻¹ / 2 := by
      rw [← dist_eq_norm]
      exact mem_ball.1 (ofRealVec_mem_ball_iff.mpr hs')
    calc ‖z - ofRealVec s₀‖ = ‖(z - ofRealVec s') + (ofRealVec s' - ofRealVec s₀)‖ := by
          congr 1; abel
      _ ≤ ‖z - ofRealVec s'‖ + ‖ofRealVec s' - ofRealVec s₀‖ := norm_add_le _ _
      _ < (E₀ ^ 130)⁻¹ / 3 + (E₀ ^ 130)⁻¹ / 2 := by linarith
      _ < (E₀ ^ 130)⁻¹ := by linarith [show (0 : ℝ) < (E₀ ^ 130)⁻¹ by positivity]
  obtain ⟨hf₀_0, hf₀_1_raw, hf₀_2_raw⟩ := realPart_comp_ofRealVec_deriv_bounds hR (by positivity)
    (hcd0.mono hcb_sub) fun z hz => (hbd z (hcb_sub hz)).1
  obtain ⟨hf₁_0, hf₁_1_raw, hf₁_2_raw⟩ := realPart_comp_ofRealVec_deriv_bounds hR (by positivity)
    (hcd1.mono hcb_sub) fun z hz => (hbd z (hcb_sub hz)).2
  have hf₀_1 : ‖fderiv ℝ f₀ s'‖ ≤ E₀ ^ (8 * m + 137) := by
    refine hf₀_1_raw.trans ?_
    have heq : E₀ ^ (8 * m + 6) / R = 3 * E₀ ^ (8 * m + 136) := by
      simp only [R, div_div_eq_mul_div, div_inv_eq_mul]
      rw [mul_comm (E₀ ^ (8 * m + 6)), mul_assoc, ← pow_add,
        show 8 * m + 6 + 130 = 8 * m + 136 by ring]
    rw [heq]
    calc 3 * E₀ ^ (8 * m + 136) ≤ E₀ * E₀ ^ (8 * m + 136) := by gcongr; linarith
      _ = E₀ ^ (8 * m + 137) := by rw [← pow_succ']
  have hf₀_2 : ‖iteratedFDeriv ℝ 2 f₀ s'‖ ≤ E₀ ^ (8 * m + 267) := by
    refine hf₀_2_raw.trans ?_
    have heq : 4 * E₀ ^ (8 * m + 6) / R ^ 2 = 36 * E₀ ^ (8 * m + 266) := by
      simp only [R, div_pow, inv_pow, div_div_eq_mul_div, div_inv_eq_mul]
      rw [show (3 : ℝ) ^ 2 = 9 by norm_num, ← pow_mul]
      calc 4 * E₀ ^ (8 * m + 6) * 9 * E₀ ^ (130 * 2)
          = 36 * (E₀ ^ (8 * m + 6) * E₀ ^ (130 * 2)) := by ring
        _ = 36 * E₀ ^ (8 * m + 266) := by
            rw [← pow_add, show 8 * m + 6 + 130 * 2 = 8 * m + 266 by ring]
    rw [heq]
    calc 36 * E₀ ^ (8 * m + 266) ≤ E₀ * E₀ ^ (8 * m + 266) := by gcongr; linarith
      _ = E₀ ^ (8 * m + 267) := by rw [← pow_succ']
  have hf₁_1 : ‖fderiv ℝ f₁ s'‖ ≤ E₀ ^ (102 * m + 947) := by
    refine hf₁_1_raw.trans ?_
    have heq : E₀ ^ (102 * m + 816) / R = 3 * E₀ ^ (102 * m + 946) := by
      simp only [R, div_div_eq_mul_div, div_inv_eq_mul]
      rw [mul_comm (E₀ ^ (102 * m + 816)), mul_assoc, ← pow_add,
        show 102 * m + 816 + 130 = 102 * m + 946 by ring]
    rw [heq]
    calc 3 * E₀ ^ (102 * m + 946) ≤ E₀ * E₀ ^ (102 * m + 946) := by gcongr; linarith
      _ = E₀ ^ (102 * m + 947) := by rw [← pow_succ']
  have hf₁_2 : ‖iteratedFDeriv ℝ 2 f₁ s'‖ ≤ E₀ ^ (102 * m + 1077) := by
    refine hf₁_2_raw.trans ?_
    have heq : 4 * E₀ ^ (102 * m + 816) / R ^ 2 = 36 * E₀ ^ (102 * m + 1076) := by
      simp only [R, div_pow, inv_pow, div_div_eq_mul_div, div_inv_eq_mul]
      rw [show (3 : ℝ) ^ 2 = 9 by norm_num, ← pow_mul]
      calc 4 * E₀ ^ (102 * m + 816) * 9 * E₀ ^ (130 * 2)
          = 36 * (E₀ ^ (102 * m + 816) * E₀ ^ (130 * 2)) := by ring
        _ = 36 * E₀ ^ (102 * m + 1076) := by
            rw [← pow_add, show 102 * m + 816 + 130 * 2 = 102 * m + 1076 by ring]
    rw [heq]
    calc 36 * E₀ ^ (102 * m + 1076) ≤ E₀ * E₀ ^ (102 * m + 1076) := by gcongr; linarith
      _ = E₀ ^ (102 * m + 1077) := by rw [← pow_succ']
  exact amplitude_log_deriv_bounds_at hl
    (hf₀_cd.contDiffAt (isOpen_ball.mem_nhds (hr_sub hs')))
    (hf₁_cd.contDiffAt (isOpen_ball.mem_nhds (hr_sub hs')))
    (hf₀_pos s' (hr_sub hs')) hf₀_0 hf₀_1 hf₀_2 hf₁_0 hf₁_1 hf₁_2 hk

end Percolation.Expansion
