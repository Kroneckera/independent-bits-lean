/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.Surface.Slope
public import Percolation.Tools.Renewal.FourierInversion

/-!
# Laplace transform of the renewal convolution

Outline: `GUIDE.md` §12.14a. The negative axial shift makes the renewal kernel strictly
subcritical. Summing the renewal equation then gives a quotient of Laplace transforms.
-/

@[expose] public section

open Finset MeasureTheory Metric Set

namespace Percolation.Expansion

open Percolation.Lattice

variable {m : ℕ} {p : unitInterval} {s₀ : Fin m → ℝ}

open scoped ENNReal in
private lemma summable_exp_mul_tilted_reach_true (hl : 0 < invCorrLength (m + 1) p)
    (T : TiltSurfaceData m p s₀) {u : Fin (m + 1) → ℝ}
    (hu : ∀ i, |u i| ≤ (2 * ((m + 1 : ℕ) : ℝ) * cutLength (m + 1) p)⁻¹)
    (hF : ∑' y : Site (m + 1),
      renewalStep p T.t₀ true y * Real.exp (∑ i, u i * (y i : ℝ)) < 1) :
    Summable fun y : Site (m + 1) =>
      Real.exp (∑ i, u i * (y i : ℝ)) * tilted T.t₀ ((tiltHeight T.t₀).reach p true) y := by
  have hT_true := T.ht₀.tsum_tiltWeight_mul_reach_le hl T.le_mul_norm_t₀ hu hF
  have hsum := ENNReal.summable_toReal (hT_true.trans_lt ENNReal.ofReal_lt_top).ne
  refine hsum.congr fun y => ?_
  rw [ENNReal.toReal_mul, tiltWeight, ENNReal.toReal_ofReal (Real.exp_nonneg _), tilted]
  simp only [Pi.add_apply]
  have hexp : ∑ i, (T.t₀ i + u i) * (y i : ℝ) =
      (∑ i, u i * (y i : ℝ)) + (∑ i, T.t₀ i * (y i : ℝ)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [hexp, Real.exp_add, mul_assoc]

open DiscreteConvolution in
/-- Laplace transform of the renewal convolution along the displaced line. -/
theorem renewalConv_laplace_props (hl : 0 < invCorrLength (m + 1) p)
    (T : TiltSurfaceData m p s₀) {u : Fin (m + 1) → ℝ}
    (hu : ∀ i, |u i| ≤ (2 * ((m + 1 : ℕ) : ℝ) * cutLength (m + 1) p)⁻¹)
    (hF : ∑' y : Site (m + 1),
      renewalStep p T.t₀ true y * Real.exp (∑ i, u i * (y i : ℝ)) < 1) :
    let H : Site (m + 1) → ℝ :=
      renewalStep p T.t₀ false ⋆ᵣ₊ tilted T.t₀ ((tiltHeight T.t₀).reach p true)
    (Summable fun y : Site (m + 1) => ‖((Real.exp (∑ i, u i * (y i : ℝ)) * H y : ℝ) : ℂ)‖) ∧
    (∀ θ : Fin (m + 1) → ℝ,
      let ζ : Fin (m + 1) → ℂ := fun i => (u i : ℂ) + (θ i : ℂ) * Complex.I
      1 - T.F ζ ≠ 0 ∧ laplaceShift H ζ = T.G ζ / (1 - T.F ζ)) := by
  intro H
  have hp1 : p < 1 := lt_one_of_invCorrLength_pos hl
  have hE0 : 0 < cutLength (m + 1) p := cutLength_pos (m + 1) p
  have hreach_sum := summable_exp_mul_tilted_reach_true hl T hu hF
  have hf_false_sum := T.ht₀.summable_renewalStep_mul_exp hl T.le_mul_norm_t₀ false hu
  have hf_true_sum := T.ht₀.summable_renewalStep_mul_exp hl T.le_mul_norm_t₀ true hu
  let φ : Site (m + 1) → ℝ := fun y => Real.exp (∑ i, u i * (y i : ℝ))
  have hφ_mul : ∀ a b : Site (m + 1), φ (a + b) = φ a * φ b := fun a b => by
    simp only [φ]
    rw [← Real.exp_add, ← sum_add_distrib]
    exact congrArg Real.exp (sum_congr rfl fun i _ => by simp [mul_add])
  have hf_false_norm : Summable fun y : Site (m + 1) =>
      ‖(φ * renewalStep p T.t₀ false) y‖ :=
    hf_false_sum.congr fun y => by
      simp only [Pi.mul_apply, φ]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (renewalStep_nonneg p T.t₀ false y)),
        mul_comm]
  have hreach_norm : Summable fun y : Site (m + 1) =>
      ‖(φ * tilted T.t₀ ((tiltHeight T.t₀).reach p true)) y‖ :=
    hreach_sum.congr fun y => by
      simp only [Pi.mul_apply, φ]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (tilted_nonneg T.t₀ _ y))]
  have hH_sum_norm : Summable fun y : Site (m + 1) =>
      ‖((Real.exp (∑ i, u i * (y i : ℝ)) * H y : ℝ) : ℂ)‖ := by
    have h1 := Percolation.summable_norm_addRingConvolution hf_false_norm hreach_norm
    have h2 := Percolation.mul_addRingConvolution hφ_mul (renewalStep p T.t₀ false)
      (tilted T.t₀ ((tiltHeight T.t₀).reach p true))
    refine h1.congr fun y => ?_
    have heq := congr_fun h2 y
    simp only [Pi.mul_apply, φ, Complex.norm_real] at heq ⊢
    rw [← heq]
  refine ⟨hH_sum_norm, fun θ => ?_⟩
  intro ζ
  have hζ_norm : ∀ y : Site (m + 1),
      ‖Complex.exp (∑ i, ζ i * (y i : ℂ))‖ = Real.exp (∑ i, u i * (y i : ℝ)) := fun y => by
    rw [Complex.norm_exp]
    congr 1
    rw [Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    simp [ζ, Complex.mul_re]
  have hF_abs : Summable fun y : Site (m + 1) =>
      ‖(renewalStep p T.t₀ true y : ℂ) * Complex.exp (∑ i, ζ i * (y i : ℂ))‖ :=
    hf_true_sum.congr fun y => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (renewalStep_nonneg p T.t₀ true y),
        hζ_norm y]
  have hFf_abs : Summable fun y : Site (m + 1) =>
      ‖(renewalStep p T.t₀ false y : ℂ) * Complex.exp (∑ i, ζ i * (y i : ℂ))‖ :=
    hf_false_sum.congr fun y => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (renewalStep_nonneg p T.t₀ false y),
        hζ_norm y]
  have hR_abs : Summable fun y : Site (m + 1) =>
      ‖(tilted T.t₀ ((tiltHeight T.t₀).reach p true) y : ℂ) *
        Complex.exp (∑ i, ζ i * (y i : ℂ))‖ :=
    hreach_sum.congr fun y => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (tilted_nonneg T.t₀ _ y),
        hζ_norm y, mul_comm]
  have hD_abs : Summable fun y : Site (m + 1) =>
      ‖(tilted T.t₀ ((tiltHeight T.t₀).direct p true) y : ℂ) *
        Complex.exp (∑ i, ζ i * (y i : ℂ))‖ := by
    have hr : 2 * ((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) * cutLength (m + 1) p)⁻¹ ≤
        (cutLength (m + 1) p)⁻¹ := by
      have hd0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos m)
      have eq1 : 2 * ((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) * cutLength (m + 1) p)⁻¹ =
          (cutLength (m + 1) p)⁻¹ := by field_simp
      exact eq1.le
    have hζ_mem : ζ ∈ closedLaplaceTube (m + 1) (2 * ((m + 1 : ℕ) : ℝ) * cutLength (m + 1) p)⁻¹ :=
      fun i => by simpa [ζ] using hu i
    exact summable_norm_laplaceShift hE0 hr T.isSlopeTilt.summable_direct hζ_mem
  have hF_lt : ‖T.F ζ‖ < 1 := by
    rw [T.hF_def]
    refine (norm_tsum_le_tsum_norm hF_abs).trans_lt ?_
    refine (le_of_eq (tsum_congr fun y => ?_)).trans_lt hF
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (renewalStep_nonneg p T.t₀ true y),
      hζ_norm y]
  have h1F : 1 - T.F ζ ≠ 0 :=
    sub_ne_zero.2 fun h => by rw [← h, norm_one] at hF_lt; exact lt_irrefl 1 hF_lt
  refine ⟨h1F, ?_⟩
  have hconv_abs : Summable fun y : Site (m + 1) =>
      ‖((renewalStep p T.t₀ true ⋆ᵣ₊ tilted T.t₀ ((tiltHeight T.t₀).reach p true)) y : ℂ) *
        Complex.exp (∑ i, ζ i * (y i : ℂ))‖ := by
    have hft_norm : Summable fun y : Site (m + 1) =>
        ‖(φ * renewalStep p T.t₀ true) y‖ :=
      hf_true_sum.congr fun y => by
        simp only [Pi.mul_apply, φ]
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (renewalStep_nonneg p T.t₀ true y)),
          mul_comm]
    have h1 := Percolation.summable_norm_addRingConvolution hft_norm hreach_norm
    have h2 := Percolation.mul_addRingConvolution hφ_mul (renewalStep p T.t₀ true)
      (tilted T.t₀ ((tiltHeight T.t₀).reach p true))
    refine h1.congr fun y => ?_
    have heq := congr_fun h2 y
    simp only [Pi.mul_apply, φ] at heq
    rw [norm_mul, Complex.norm_real, hζ_norm y, mul_comm (‖_‖),
      ← Real.norm_of_nonneg (Real.exp_nonneg _), ← norm_mul, ← heq]
  have hR_eq : laplaceShift (tilted T.t₀ ((tiltHeight T.t₀).reach p true)) ζ =
      laplaceShift (tilted T.t₀ ((tiltHeight T.t₀).direct p true)) ζ +
        T.F ζ * laplaceShift (tilted T.t₀ ((tiltHeight T.t₀).reach p true)) ζ := by
    rw [T.hF_def, ← laplaceShift_addRingConvolution hF_abs hR_abs, laplaceShift, laplaceShift,
      laplaceShift, ← hD_abs.of_norm.tsum_add hconv_abs.of_norm]
    refine tsum_congr fun y => ?_
    rw [tilted_reach_eq hp1 T.t₀ true y, Complex.ofReal_add, add_mul]
  have hR_div : laplaceShift (tilted T.t₀ ((tiltHeight T.t₀).reach p true)) ζ =
      laplaceShift (tilted T.t₀ ((tiltHeight T.t₀).direct p true)) ζ / (1 - T.F ζ) := by
    refine eq_div_of_mul_eq h1F ?_
    linear_combination hR_eq
  rw [laplaceShift_addRingConvolution hFf_abs hR_abs, hR_div, T.hG_def, mul_div_assoc]

/-- Separate the axial coordinate in an integral over a cube. -/
theorem setIntegral_cube_succ {f : (Fin (m + 1) → ℝ) → ℂ}
    (hf : IntegrableOn f (Set.Icc (fun _ : Fin (m + 1) => -Real.pi) (fun _ => Real.pi))) :
    ∫ θ in Set.Icc (fun _ : Fin (m + 1) => -Real.pi) (fun _ => Real.pi), f θ =
      ∫ θ' in Set.Icc (fun _ : Fin m => -Real.pi) (fun _ => Real.pi),
        ∫ θ₀ in Set.Icc (-Real.pi) Real.pi, f (Fin.cons θ₀ θ') := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (-Real.pi) Real.pi)
  have : IsFiniteMeasure μ₀ :=
    ⟨by simp [μ₀, Real.volume_Icc, ENNReal.ofReal_lt_top]⟩
  have hIcc1 : Set.Icc (fun _ : Fin (m + 1) => -Real.pi) (fun _ => Real.pi) =
      Set.univ.pi (fun _ => Set.Icc (-Real.pi) Real.pi) := (Set.pi_univ_Icc _ _).symm
  have hIcc2 : Set.Icc (fun _ : Fin m => -Real.pi) (fun _ => Real.pi) =
      Set.univ.pi (fun _ => Set.Icc (-Real.pi) Real.pi) := (Set.pi_univ_Icc _ _).symm
  have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (m + 1) => μ₀) 0).symm
  have hf_pi : Integrable f (Measure.pi fun _ : Fin (m + 1) => μ₀) := by
    simpa only [IntegrableOn, hIcc1, volume_pi, Measure.restrict_pi_pi] using hf
  have hf_prod : Integrable (fun p : ℝ × (Fin m → ℝ) => f (Fin.cons p.1 p.2))
      (μ₀.prod (Measure.pi fun _ : Fin m => μ₀)) := by
    have h := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hf_pi
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  rw [hIcc1, hIcc2, volume_pi, volume_pi, Measure.restrict_pi_pi, Measure.restrict_pi_pi,
    ← hmp.integral_comp']
  have hsimp : (fun p : ℝ × (Fin m → ℝ) =>
      f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm p)) =
      fun p : ℝ × (Fin m → ℝ) => f (Fin.cons p.1 p.2) := by
    ext p
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  rw [hsimp, MeasureTheory.integral_prod_symm _ hf_prod]

end Percolation.Expansion
