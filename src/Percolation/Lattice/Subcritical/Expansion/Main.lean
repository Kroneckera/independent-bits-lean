/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.Gluing.HomogeneousAmplitudes
public import Percolation.Lattice.Subcritical.Expansion.Gluing.Main
public import Percolation.Lattice.Subcritical.Expansion.Patch.Main

/-!
# Quantitative Ornstein–Zernike expansion in all directions

Outline: `GUIDE.md` §12.14a. After normalization by the rate of exponential decay the two
amplitudes are homogeneous on real space. The exponent in the common error scale depends
only on the dimension.
-/

@[expose] public section

namespace Percolation.Lattice

open Percolation.Expansion

variable {d : ℕ} {p : unitInterval}

/-- Every bounded transverse slope admits an analytic patch at a positive subcritical bias. -/
private theorem patches (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) :
    ∀ m, d = m + 1 → ∀ s₀ : Fin m → ℝ, ‖s₀‖ ≤ 3 → Nonempty (LocalPatch m p s₀) := by
  intro m h s₀ hs₀
  subst d
  have hl := invCorrLength_pos (Nat.succ_pos m) hp hpc
  obtain ⟨T⟩ := exists_tiltSurfaceData (by omega) hl s₀ hs₀
  exact T.exists_localPatch

/-- The inverse correlation norm is real analytic on punctured space. -/
theorem analyticOnNhd_decayNorm (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) :
    AnalyticOnNhd ℝ (decayNorm p) {v : Fin d → ℝ | v ≠ 0} :=
  analyticOnNhd_decayNorm_of_localPatches (patches hd hp hpc)

/-- The closed unit ball of the Wulff support function is strictly convex. -/
theorem strictConvex_wulffDecayNorm (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) :
    StrictConvex ℝ {v : Fin d → ℝ | wulffDecayNorm p v ≤ 1} :=
  strictConvex_wulffDecayNorm_of_analyticOnNhd (invCorrLength_pos (by omega) hp hpc)
    (analyticOnNhd_decayNorm hd hp hpc)

/-- Bond percolation realizes the quantitative kernel expansion with prefactor one. -/
theorem bondKernelExpansion (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) :
    ∃ E : KernelExpansion d (twoPoint p 0),
      E.norm = decayNorm p ∧ E.scale = expansionScale d p ∧ E.decayConst = 1 :=
  kernelExpansion_of_localPatches hd hp hpc (patches hd hp hpc)

/-- The same expansion with the full scale, including the reciprocal vacancy probability. -/
theorem bondKernelExpansion_fullScale (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) :
    ∃ E : KernelExpansion d (twoPoint p 0), E.norm = decayNorm p ∧
      E.scale = Real.exp (fullSubcriticalScale d p ^ expansionExponent d) ∧ E.decayConst = 1 := by
  obtain ⟨E, hnorm, hscale, hdec⟩ := bondKernelExpansion hd hp hpc
  refine ⟨E.monoScale (hscale.le.trans (expansionScale_le_exp_fullSubcriticalScale d p)),
    hnorm, rfl, hdec⟩

private theorem homogeneous_scale_bounds (hl : 0 < invCorrLength d p) :
    let A := expansionScale d p
    let E := Real.exp (subcriticalScale d p ^ (expansionExponent d + 3))
    (d : ℝ) ≤ A ∧ (invCorrLength d p)⁻¹ ≤ A ∧ A ≤ E ∧ 4000 * A ^ 5 ≤ E := by
  have hd := dim_pos_of_invCorrLength_pos hl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let d := m + 1
  let A := expansionScale d p
  let B := subcriticalScale d p
  let E := Real.exp (B ^ (expansionExponent d + 3))
  have hB : 2 ≤ B := two_le_subcriticalScale d p
  have h₀ : 0 < B := subcriticalScale_pos d p
  have hcut : cutLength d p ≤ A := by
    rw [cutLength_def, show A = Real.exp (B ^ expansionExponent d) from rfl]
    exact Real.exp_le_exp.mpr (pow_le_pow_right₀ (by linarith : 1 ≤ B)
      (by rw [expansionExponent_def]; omega))
  have hA : 100 ≤ A := (one_hundred_le_cutLength hl).trans hcut
  have hpow : A ^ 7 ≤ E := by
    change Real.exp (B ^ expansionExponent d) ^ 7 ≤ Real.exp (B ^ (expansionExponent d + 3))
    rw [← Real.exp_natCast_mul, pow_add, mul_comm, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (le_trans (by norm_num : ((7 : ℕ) : ℝ) ≤ 2 ^ 3)
      (pow_le_pow_left₀ two_pos.le hB _)) (pow_nonneg h₀.le _)
  refine ⟨(dim_le_cutLength hl).trans hcut, ?_, (le_self_pow₀ (by linarith : 1 ≤ A)
    (by decide : 7 ≠ 0)).trans hpow, ?_⟩
  · exact (inv_le_comm₀ hl (by linarith : 0 < A)).mpr
      ((inv_anti₀ (cutLength_pos d p) hcut).trans (inv_cutLength_le_invCorrLength hl))
  · have hsq : 4000 ≤ A ^ 2 := (by norm_num : (4000 : ℝ) ≤ 100 ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) hA _)
    exact (mul_le_mul_of_nonneg_right hsq (pow_nonneg (by linarith : 0 ≤ A) 5)).trans
      ((pow_add A 2 5).symm.le.trans hpow)

/-- **Ornstein–Zernike decay in all directions.** The decay norm is analytic away from zero,
with a uniform lower bound on transverse curvature. The leading logarithmic amplitude is
homogeneous of degree zero, the correction of degree minus one. Both have two bounded
continuous derivatives on the unit sphere, with a common quantitative remainder bound. -/
theorem ornsteinZernike_allDirections (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℕ, ∀ p : unitInterval, 0 < p → p < criticalBias d →
      let E := Real.exp (subcriticalScale d p ^ C)
      AnalyticOnNhd ℝ (wulffDecayNorm p) {v : Fin d → ℝ | v ≠ 0} ∧
      (∀ v : Fin d → ℝ, ‖v‖ = 1 → (∀ k ≤ 3, ‖iteratedFDeriv ℝ k (wulffDecayNorm p) v‖ ≤ E) ∧
        ∀ h : Fin d → ℝ, ∑ i, v i * h i = 0 →
          E⁻¹ * ∑ i, h i ^ 2 ≤ iteratedFDeriv ℝ 2 (wulffDecayNorm p) v ![h, h]) ∧
      ∃ a₀ a₁ : (Fin d → ℝ) → ℝ,
        (∀ r : ℝ, 0 < r → ∀ v, a₀ (r • v) = a₀ v ∧ a₁ (r • v) = r⁻¹ * a₁ v) ∧
        ContDiffOn ℝ 2 a₀ {v | v ≠ 0} ∧ ContDiffOn ℝ 2 a₁ {v | v ≠ 0} ∧
        (∀ v, ‖v‖ = 1 → ∀ k ≤ 2, ‖iteratedFDeriv ℝ k a₀ v‖ ≤ E ∧
          ‖iteratedFDeriv ℝ k a₁ v‖ ≤ E) ∧
        ∀ x : Site d, E ≤ (supNorm x : ℝ) →
          |Real.log (twoPoint p 0 x) + decayRate p x +
            ((d - 1 : ℝ) / 2) * Real.log (decayRate p x) -
            a₀ (fun i => x i) - a₁ (fun i => x i)| ≤ E / (supNorm x : ℝ) ^ 2 := by
  refine ⟨expansionExponent d + 3, fun p hp hpc => ?_⟩
  have : NeZero d := ⟨by omega⟩
  have hl := invCorrLength_pos (by omega) hp hpc
  obtain ⟨A, hN, hA, -⟩ := bondKernelExpansion hd hp hpc
  obtain ⟨hdA, hlA, hAE, hpow⟩ := homogeneous_scale_bounds hl
  rw [← hA] at hdA hlA hAE hpow
  have hpos (v : Fin d → ℝ) (hv : v ≠ 0) : 0 < A.norm v := hN.symm ▸ decayNorm_pos hl hv
  have hlow (v : Fin d → ℝ) (hv : ‖v‖ = 1) : (A.norm v)⁻¹ ≤ A.scale := by
    have h := invCorrLength_mul_norm_le_decayNorm p v
    rw [hv, mul_one, ← hN] at h
    exact (inv_anti₀ hl h).trans hlA
  obtain ⟨a₀, a₁, hsmul, h₀, h₁, hb, he⟩ := A.exists_homogeneous_amplitudes hdA hpos hlow
  rw [wulffDecayNorm_eq_decayNorm]
  refine ⟨analyticOnNhd_decayNorm hd hp hpc, ?_, a₀, a₁, hsmul, h₀, h₁,
    fun v hv k hk => ⟨(hb v hv k hk).1.trans hpow, (hb v hv k hk).2.trans hpow⟩, ?_⟩
  · intro v hv
    have h₁ : 1 / 4 ≤ ‖v‖ := by rw [hv]; norm_num
    have h₂ : ‖v‖ ≤ 4 := by rw [hv]; norm_num
    rw [← hN]
    exact ⟨fun k hk => (A.norm_iteratedFDeriv_le v h₁ h₂ k hk).trans hAE, fun h hvh =>
      (mul_le_mul_of_nonneg_right (inv_anti₀ A.scale_pos hAE)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
          (A.norm_hessian_transverse v h₁ h₂ h hvh)⟩
  · intro x hx
    have h := (he x (hAE.trans hx)).trans (div_le_div_of_nonneg_right hAE (sq_nonneg _))
    have hs : A.norm (siteVec x) = decayRate p x := by
      rw [hN]; exact decayNorm_intCast p x
    rw [hs] at h
    exact h

end Percolation.Lattice
