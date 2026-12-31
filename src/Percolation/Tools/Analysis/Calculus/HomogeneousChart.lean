/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic.IntervalCases
public import Percolation.Tools.Analysis.Calculus.SymmetricMultilinear

/-!
# Derivatives in a homogeneous chart

Outline: `GUIDE.md` §12.14a. The derivatives of a degree-one extension are controlled by
the derivatives of its restriction to the hyperplane with first coordinate one. The transverse
Hessian bound is preserved up to the reciprocal of the axial coordinate.
-/

@[expose] public section

open Finset Filter Metric Set Topology

namespace Percolation.Expansion

variable {m : ℕ}

/-- Projective chart quotient `q w j = w j.succ / w 0`. -/
noncomputable def chartQuot {m : ℕ} (w : Fin (m + 1) → ℝ) : Fin m → ℝ :=
  fun j => w j.succ / w 0

/-- Degree-1 homogeneous extension `g w = w 0 * Ξ (chartQuot w)`. -/
noncomputable def chartFun {m : ℕ} (Ξ : (Fin m → ℝ) → ℝ) (w : Fin (m + 1) → ℝ) : ℝ :=
  w 0 * Ξ (chartQuot w)

/-- The transverse slopes of a vector with a distinguished first coordinate. -/
theorem chartQuot_apply (w : Fin (m + 1) → ℝ) (j : Fin m) :
    chartQuot w j = w j.succ / w 0 := rfl

/-- Evaluation of the degree-one extension. -/
theorem chartFun_apply (Ξ : (Fin m → ℝ) → ℝ) (w : Fin (m + 1) → ℝ) :
    chartFun Ξ w = w 0 * Ξ (chartQuot w) := rfl

/-- Derivative of `t ↦ (a + t * b)⁻¹` at `t = 0` when `a ≠ 0`. -/
private theorem hasDerivAt_inv_affine {a b : ℝ} (ha : a ≠ 0) :
    HasDerivAt (fun t : ℝ => (a + t * b)⁻¹) (-(b / a ^ 2)) 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a).fun_inv (by simpa using ha)
  simpa [neg_div] using h

/-- Openness and `C^3` smoothness of `chartFun Ξ` on the open cone. -/
private theorem homogeneous_chart_smooth {m : ℕ} {Ξ : (Fin m → ℝ) → ℝ}
    (hΞ_smooth : ContDiffOn ℝ 3 Ξ {u : Fin m → ℝ | ‖u‖ < 5 / 2}) :
    IsOpen {w : Fin (m + 1) → ℝ | 0 < w 0 ∧ ‖chartQuot w‖ < 5 / 2} ∧
    ContDiffOn ℝ 3 (chartFun Ξ) {w : Fin (m + 1) → ℝ | 0 < w 0 ∧ ‖chartQuot w‖ < 5 / 2} := by
  let cone : Set (Fin (m + 1) → ℝ) := {w | 0 < w 0 ∧ ‖chartQuot w‖ < 5 / 2}
  have hpos_open : IsOpen {w : Fin (m + 1) → ℝ | 0 < w 0} :=
    isOpen_lt continuous_const (continuous_apply 0)
  have hq_cont : ContinuousOn (chartQuot (m := m)) {w : Fin (m + 1) → ℝ | 0 < w 0} :=
    continuousOn_pi.2 fun j =>
      (continuous_apply j.succ).continuousOn.div (continuous_apply 0).continuousOn fun _ hw =>
        ne_of_gt hw
  have hcone_open : IsOpen cone :=
    hq_cont.isOpen_inter_preimage hpos_open (isOpen_lt continuous_norm continuous_const)
  have hq_smooth : ContDiffOn ℝ 3 (chartQuot (m := m)) cone :=
    contDiffOn_pi.2 fun j =>
      (contDiff_apply ℝ (fun _ : Fin (m + 1) => ℝ) j.succ).contDiffOn.div
        (contDiff_apply ℝ (fun _ : Fin (m + 1) => ℝ) 0).contDiffOn fun _ hw => hw.1.ne'
  have hg_smooth : ContDiffOn ℝ 3 (chartFun Ξ) cone :=
    (contDiff_apply ℝ (fun _ : Fin (m + 1) => ℝ) 0).contDiffOn.mul
      (hΞ_smooth.comp hq_smooth fun _ hw => hw.2)
  exact ⟨hcone_open, hg_smooth⟩

/-- Derivative of `t ↦ chartQuot (w + t • h)` at `t = 0`. -/
private theorem hasDerivAt_quot_line {m : ℕ} {w : Fin (m + 1) → ℝ} (hw0 : w 0 ≠ 0)
    (h : Fin (m + 1) → ℝ) :
    HasDerivAt (fun t : ℝ => chartQuot (w + t • h))
      ((w 0)⁻¹ • (fun j : Fin m => h j.succ - h 0 * chartQuot w j)) 0 := by
  rw [hasDerivAt_pi]
  intro j
  have hnum : HasDerivAt (fun t : ℝ => w j.succ + t * h j.succ) (h j.succ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h j.succ)).const_add (w j.succ)
  have hinv : HasDerivAt (fun t : ℝ => (w 0 + t * h 0)⁻¹) (-(h 0 / (w 0) ^ 2)) 0 :=
    hasDerivAt_inv_affine hw0
  have hdiv : HasDerivAt (fun t : ℝ => (w j.succ + t * h j.succ) * (w 0 + t * h 0)⁻¹)
      (h j.succ * (w 0 + 0 * h 0)⁻¹ + (w j.succ + 0 * h j.succ) * -(h 0 / (w 0) ^ 2)) 0 :=
    hnum.fun_mul hinv
  have hfun : (fun t : ℝ => chartQuot (w + t • h) j) =
      fun t => (w j.succ + t * h j.succ) * (w 0 + t * h 0)⁻¹ := by
    ext t; simp [chartQuot, div_eq_mul_inv]
  rw [hfun]
  convert hdiv using 1
  simp only [chartQuot, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero]
  field_simp [hw0]
  ring

/-- First directional derivative of `chartFun Ξ` on the open cone. -/
private theorem homogeneous_chart_fderiv {m : ℕ} {Ξ : (Fin m → ℝ) → ℝ}
    (hΞ_smooth : ContDiffOn ℝ 3 Ξ {u : Fin m → ℝ | ‖u‖ < 5 / 2})
    {w : Fin (m + 1) → ℝ} (hw0 : 0 < w 0) (hwq : ‖chartQuot w‖ < 5 / 2)
    (h : Fin (m + 1) → ℝ) :
    fderiv ℝ (chartFun Ξ) w h =
      h 0 * Ξ (chartQuot w) +
        fderiv ℝ Ξ (chartQuot w) (fun j => h j.succ - h 0 * chartQuot w j) := by
  let δ : Fin m → ℝ := fun j => h j.succ - h 0 * chartQuot w j
  obtain ⟨hcone_open, hg_smooth⟩ := homogeneous_chart_smooth hΞ_smooth
  have hγ : HasDerivAt (fun t : ℝ => w + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add w
  have hg_diff : DifferentiableAt ℝ (chartFun Ξ) w :=
    (hg_smooth.contDiffAt (hcone_open.mem_nhds ⟨hw0, hwq⟩)).differentiableAt (by norm_num)
  have h1 : HasDerivAt (fun t : ℝ => chartFun Ξ (w + t • h)) (fderiv ℝ (chartFun Ξ) w h) 0 := by
    have h0 : HasFDerivAt (chartFun Ξ) (fderiv ℝ (chartFun Ξ) w) (w + (0 : ℝ) • h) := by
      simpa using hg_diff.hasFDerivAt
    exact h0.comp_hasDerivAt 0 hγ
  have hΞ_open : IsOpen {u : Fin m → ℝ | ‖u‖ < 5 / 2} :=
    isOpen_lt continuous_norm continuous_const
  have hΞ_diff : DifferentiableAt ℝ Ξ (chartQuot w) :=
    (hΞ_smooth.contDiffAt (hΞ_open.mem_nhds hwq)).differentiableAt (by norm_num)
  have hq0 : HasDerivAt (fun t : ℝ => chartQuot (w + t • h)) ((w 0)⁻¹ • δ) 0 :=
    hasDerivAt_quot_line hw0.ne' h
  have hΞq : HasDerivAt (fun t : ℝ => Ξ (chartQuot (w + t • h)))
      (fderiv ℝ Ξ (chartQuot w) ((w 0)⁻¹ • δ)) 0 := by
    have h0 : HasFDerivAt Ξ (fderiv ℝ Ξ (chartQuot w)) (chartQuot (w + (0 : ℝ) • h)) := by
      simpa using hΞ_diff.hasFDerivAt
    exact h0.comp_hasDerivAt 0 hq0
  have ha : HasDerivAt (fun t : ℝ => (w + t • h) 0) (h 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h 0)).const_add (w 0)
  have h2 : HasDerivAt (fun t : ℝ => chartFun Ξ (w + t • h))
      (h 0 * Ξ (chartQuot w) + w 0 * fderiv ℝ Ξ (chartQuot w) ((w 0)⁻¹ • δ)) 0 := by
    simpa [chartFun] using ha.fun_mul hΞq
  have heq := h1.unique h2
  rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hw0.ne', one_mul] at heq
  exact heq

/-- Second directional derivative of `chartFun Ξ` along `h` on the open cone. -/
private theorem homogeneous_chart_hess_diag {m : ℕ} {Ξ : (Fin m → ℝ) → ℝ}
    (hΞ_smooth : ContDiffOn ℝ 3 Ξ {u : Fin m → ℝ | ‖u‖ < 5 / 2})
    {w : Fin (m + 1) → ℝ} (hw0 : 0 < w 0) (hwq : ‖chartQuot w‖ < 5 / 2)
    (h : Fin (m + 1) → ℝ) :
    iteratedFDeriv ℝ 2 (chartFun Ξ) w ![h, h] =
      (w 0)⁻¹ * iteratedFDeriv ℝ 2 Ξ (chartQuot w)
        ![fun j => h j.succ - h 0 * chartQuot w j, fun j => h j.succ - h 0 * chartQuot w j] := by
  let δ : Fin m → ℝ := fun j => h j.succ - h 0 * chartQuot w j
  obtain ⟨hcone_open, hg_smooth⟩ := homogeneous_chart_smooth hΞ_smooth
  have hγ : HasDerivAt (fun t : ℝ => w + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add w
  have hgc : ContDiffAt ℝ 3 (chartFun Ξ) w :=
    hg_smooth.contDiffAt (hcone_open.mem_nhds ⟨hw0, hwq⟩)
  have hfg_diff : DifferentiableAt ℝ (fderiv ℝ (chartFun Ξ)) w :=
    (hgc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ (chartFun Ξ) (w + t • h) h)
      (iteratedFDeriv ℝ 2 (chartFun Ξ) w ![h, h]) 0 := by
    have h0 : HasFDerivAt (fderiv ℝ (chartFun Ξ)) (fderiv ℝ (fderiv ℝ (chartFun Ξ)) w)
        (w + (0 : ℝ) • h) := by
      simpa using hfg_diff.hasFDerivAt
    have hcomp := h0.comp_hasDerivAt 0 hγ
    have happ := hcomp.clm_apply (hasDerivAt_const (0 : ℝ) h)
    simpa [iteratedFDeriv_two_apply] using happ
  have hΞ_open : IsOpen {u : Fin m → ℝ | ‖u‖ < 5 / 2} :=
    isOpen_lt continuous_norm continuous_const
  have hΞc : ContDiffAt ℝ 3 Ξ (chartQuot w) := hΞ_smooth.contDiffAt (hΞ_open.mem_nhds hwq)
  have hΞ_diff : DifferentiableAt ℝ Ξ (chartQuot w) := hΞc.differentiableAt (by norm_num)
  have hfΞ_diff : DifferentiableAt ℝ (fderiv ℝ Ξ) (chartQuot w) :=
    (hΞc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hq0 : HasDerivAt (fun t : ℝ => chartQuot (w + t • h)) ((w 0)⁻¹ • δ) 0 :=
    hasDerivAt_quot_line hw0.ne' h
  have hterm1 : HasDerivAt (fun t : ℝ => h 0 * Ξ (chartQuot (w + t • h)))
      (h 0 * fderiv ℝ Ξ (chartQuot w) ((w 0)⁻¹ • δ)) 0 := by
    have h0 : HasFDerivAt Ξ (fderiv ℝ Ξ (chartQuot w)) (chartQuot (w + (0 : ℝ) • h)) := by
      simpa using hΞ_diff.hasFDerivAt
    exact (h0.comp_hasDerivAt 0 hq0).const_mul (h 0)
  have hδ : HasDerivAt (fun t : ℝ => (fun j : Fin m => h j.succ - h 0 * chartQuot (w + t • h) j))
      (-(h 0 • ((w 0)⁻¹ • δ))) 0 := by
    have hconst : HasDerivAt (fun _ : ℝ => (fun j : Fin m => h j.succ)) 0 0 :=
      hasDerivAt_const (0 : ℝ) _
    simpa [Pi.sub_def, Pi.smul_def, smul_eq_mul] using hconst.sub (hq0.const_smul (h 0))
  have hfΞq : HasDerivAt (fun t : ℝ => fderiv ℝ Ξ (chartQuot (w + t • h)))
      (fderiv ℝ (fderiv ℝ Ξ) (chartQuot w) ((w 0)⁻¹ • δ)) 0 := by
    have h0 : HasFDerivAt (fderiv ℝ Ξ) (fderiv ℝ (fderiv ℝ Ξ) (chartQuot w))
        (chartQuot (w + (0 : ℝ) • h)) := by
      simpa using hfΞ_diff.hasFDerivAt
    exact h0.comp_hasDerivAt 0 hq0
  have h2_sum := hterm1.fun_add (hfΞq.clm_apply hδ)
  have hev : (fun t : ℝ => fderiv ℝ (chartFun Ξ) (w + t • h) h) =ᶠ[𝓝 0]
      fun t => h 0 * Ξ (chartQuot (w + t • h)) +
        fderiv ℝ Ξ (chartQuot (w + t • h))
          (fun j => h j.succ - h 0 * chartQuot (w + t • h) j) := by
    have hmem : {t : ℝ | w + t • h ∈ {v | 0 < v 0 ∧ ‖chartQuot v‖ < 5 / 2}} ∈ 𝓝 (0 : ℝ) :=
      hγ.continuousAt.preimage_mem_nhds (by simpa using hcone_open.mem_nhds ⟨hw0, hwq⟩)
    filter_upwards [hmem] with t ht
    exact homogeneous_chart_fderiv hΞ_smooth ht.1 ht.2 h
  have heq := h1.unique (h2_sum.congr_of_eventuallyEq hev)
  rw [heq]
  have hsm : ((w 0)⁻¹ • fderiv ℝ (fderiv ℝ Ξ) (chartQuot w) δ) δ =
      (w 0)⁻¹ * fderiv ℝ (fderiv ℝ Ξ) (chartQuot w) δ δ := rfl
  simp only [zero_smul, add_zero, map_neg, map_smul]
  change h 0 * ((w 0)⁻¹ * fderiv ℝ Ξ (chartQuot w) δ) +
      (((w 0)⁻¹ • fderiv ℝ (fderiv ℝ Ξ) (chartQuot w) δ) δ +
        -(h 0 * ((w 0)⁻¹ * fderiv ℝ Ξ (chartQuot w) δ))) = _
  rw [hsm, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Third directional derivative of `chartFun Ξ` along `h` on the open cone. -/
private theorem homogeneous_chart_third_diag {m : ℕ} {Ξ : (Fin m → ℝ) → ℝ}
    (hΞ_smooth : ContDiffOn ℝ 3 Ξ {u : Fin m → ℝ | ‖u‖ < 5 / 2})
    {w : Fin (m + 1) → ℝ} (hw0 : 0 < w 0) (hwq : ‖chartQuot w‖ < 5 / 2)
    (h : Fin (m + 1) → ℝ) :
    iteratedFDeriv ℝ 3 (chartFun Ξ) w ![h, h, h] =
      (w 0)⁻¹ ^ 2 *
        (iteratedFDeriv ℝ 3 Ξ (chartQuot w)
          ![fun j => h j.succ - h 0 * chartQuot w j,
            fun j => h j.succ - h 0 * chartQuot w j,
            fun j => h j.succ - h 0 * chartQuot w j] -
          3 * h 0 * iteratedFDeriv ℝ 2 Ξ (chartQuot w)
            ![fun j => h j.succ - h 0 * chartQuot w j,
              fun j => h j.succ - h 0 * chartQuot w j]) := by
  let δ : Fin m → ℝ := fun j => h j.succ - h 0 * chartQuot w j
  obtain ⟨hcone_open, hg_smooth⟩ := homogeneous_chart_smooth hΞ_smooth
  have hγ : HasDerivAt (fun t : ℝ => w + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add w
  have hgc : ContDiffAt ℝ 3 (chartFun Ξ) w :=
    hg_smooth.contDiffAt (hcone_open.mem_nhds ⟨hw0, hwq⟩)
  have hg2_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 (chartFun Ξ)) w :=
    (hgc.iteratedFDeriv_right (i := 2) (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 : HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ 2 (chartFun Ξ) (w + t • h) ![h, h])
      (iteratedFDeriv ℝ 3 (chartFun Ξ) w ![h, h, h]) 0 := by
    have h0 : HasFDerivAt (iteratedFDeriv ℝ 2 (chartFun Ξ))
        (fderiv ℝ (iteratedFDeriv ℝ 2 (chartFun Ξ)) w) (w + (0 : ℝ) • h) := by
      simpa using hg2_diff.hasFDerivAt
    have hcomp := h0.comp_hasDerivAt 0 hγ
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Fin (m + 1) → ℝ) ℝ ![h, h]
    have h1' : HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ 2 (chartFun Ξ) (w + t • h) ![h, h])
        (ev (fderiv ℝ (iteratedFDeriv ℝ 2 (chartFun Ξ)) w h)) 0 :=
      ev.hasFDerivAt.comp_hasDerivAt 0 hcomp
    have htail : Fin.tail ![h, h, h] = ![h, h] := by ext k; fin_cases k <;> rfl
    have hev_eq : ev (fderiv ℝ (iteratedFDeriv ℝ 2 (chartFun Ξ)) w h) =
        iteratedFDeriv ℝ 3 (chartFun Ξ) w ![h, h, h] := by
      rw [iteratedFDeriv_succ_apply_left, htail, Matrix.cons_val_zero]; rfl
    rwa [hev_eq] at h1'
  have hΞ_open : IsOpen {u : Fin m → ℝ | ‖u‖ < 5 / 2} :=
    isOpen_lt continuous_norm continuous_const
  have hΞc : ContDiffAt ℝ 3 Ξ (chartQuot w) := hΞ_smooth.contDiffAt (hΞ_open.mem_nhds hwq)
  have hΞ2_diff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ Ξ)) (chartQuot w) :=
    ((hΞc.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hΞ2m_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 Ξ) (chartQuot w) :=
    (hΞc.iteratedFDeriv_right (i := 2) (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h3eq : fderiv ℝ (fderiv ℝ (fderiv ℝ Ξ)) (chartQuot w) δ δ δ =
      iteratedFDeriv ℝ 3 Ξ (chartQuot w) ![δ, δ, δ] := by
    have hfun : (fun y => fderiv ℝ (fderiv ℝ Ξ) y δ δ) =
        fun y => iteratedFDeriv ℝ 2 Ξ y ![δ, δ] :=
      funext fun y => by simp [iteratedFDeriv_two_apply]
    have htail : Fin.tail ![δ, δ, δ] = ![δ, δ] := by ext k; fin_cases k <;> rfl
    let e1 := ContinuousLinearMap.apply ℝ ((Fin m → ℝ) →L[ℝ] ℝ) δ
    let e2 := ContinuousLinearMap.apply ℝ ℝ δ
    have hL := (e2.comp e1).hasFDerivAt.comp (chartQuot w) hΞ2_diff.hasFDerivAt
    have hR : fderiv ℝ (fun y => iteratedFDeriv ℝ 2 Ξ y ![δ, δ]) (chartQuot w) δ =
        iteratedFDeriv ℝ 3 Ξ (chartQuot w) ![δ, δ, δ] := by
      rw [hΞ2m_diff.iteratedFDeriv_succ_apply_left', htail, Matrix.cons_val_zero]
    rw [← hR, ← hfun]
    have hcomp_eq : (fun y => fderiv ℝ (fderiv ℝ Ξ) y δ δ) =
        ⇑(e2.comp e1) ∘ fderiv ℝ (fderiv ℝ Ξ) := rfl
    rw [hcomp_eq, hL.fderiv]
    rfl
  have hq0 : HasDerivAt (fun t : ℝ => chartQuot (w + t • h)) ((w 0)⁻¹ • δ) 0 :=
    hasDerivAt_quot_line hw0.ne' h
  have hδ : HasDerivAt (fun t : ℝ => (fun j : Fin m => h j.succ - h 0 * chartQuot (w + t • h) j))
      (-(h 0 • ((w 0)⁻¹ • δ))) 0 := by
    have hconst : HasDerivAt (fun _ : ℝ => (fun j : Fin m => h j.succ)) 0 0 :=
      hasDerivAt_const (0 : ℝ) _
    simpa [Pi.sub_def, Pi.smul_def, smul_eq_mul] using hconst.sub (hq0.const_smul (h 0))
  have hB : HasDerivAt (fun t : ℝ => fderiv ℝ (fderiv ℝ Ξ) (chartQuot (w + t • h)))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ Ξ)) (chartQuot w) ((w 0)⁻¹ • δ)) 0 := by
    have h0 : HasFDerivAt (fderiv ℝ (fderiv ℝ Ξ))
        (fderiv ℝ (fderiv ℝ (fderiv ℝ Ξ)) (chartQuot w)) (chartQuot (w + (0 : ℝ) • h)) := by
      simpa using hΞ2_diff.hasFDerivAt
    simpa [Function.comp_def] using (h0.comp (0 : ℝ) hq0).hasDerivAt
  have hBδ := (hB.clm_apply hδ).clm_apply hδ
  have hinv : HasDerivAt (fun t : ℝ => ((w + t • h) 0)⁻¹) (-(h 0 / (w 0) ^ 2)) 0 := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hasDerivAt_inv_affine (b := h 0) hw0.ne'
  have h2 := hinv.fun_mul hBδ
  have hev : (fun t : ℝ => iteratedFDeriv ℝ 2 (chartFun Ξ) (w + t • h) ![h, h]) =ᶠ[𝓝 0]
      fun t => ((w + t • h) 0)⁻¹ *
        fderiv ℝ (fderiv ℝ Ξ) (chartQuot (w + t • h))
          (fun j => h j.succ - h 0 * chartQuot (w + t • h) j)
          (fun j => h j.succ - h 0 * chartQuot (w + t • h) j) := by
    have hmem : {t : ℝ | w + t • h ∈ {v | 0 < v 0 ∧ ‖chartQuot v‖ < 5 / 2}} ∈ 𝓝 (0 : ℝ) :=
      hγ.continuousAt.preimage_mem_nhds (by simpa using hcone_open.mem_nhds ⟨hw0, hwq⟩)
    filter_upwards [hmem] with t ht
    simpa [iteratedFDeriv_two_apply] using homogeneous_chart_hess_diag hΞ_smooth ht.1 ht.2 h
  have heq := h1.unique (h2.congr_of_eventuallyEq hev)
  rw [heq]
  have hval0 : (w + (0 : ℝ) • h) 0 = w 0 := by simp
  have hq0_val : chartQuot (w + (0 : ℝ) • h) = chartQuot w := by simp
  rw [hval0, hq0_val]
  have hδ_def : (fun j : Fin m => h j.succ - h 0 * chartQuot w j) = δ := rfl
  rw [hδ_def]
  have hstep1 :
      (((fderiv ℝ (fderiv ℝ (fderiv ℝ Ξ)) (chartQuot w) ((w 0)⁻¹ • δ)) δ +
          fderiv ℝ (fderiv ℝ Ξ) (chartQuot w) (-(h 0 • ((w 0)⁻¹ • δ)))) δ) =
        (w 0)⁻¹ * fderiv ℝ (fderiv ℝ (fderiv ℝ Ξ)) (chartQuot w) δ δ δ -
          h 0 * (w 0)⁻¹ * fderiv ℝ (fderiv ℝ Ξ) (chartQuot w) δ δ := by
    rw [map_smul, map_neg, map_smul, map_smul]
    change (w 0)⁻¹ * fderiv ℝ (fderiv ℝ (fderiv ℝ Ξ)) (chartQuot w) δ δ δ +
        -(h 0 * ((w 0)⁻¹ * fderiv ℝ (fderiv ℝ Ξ) (chartQuot w) δ δ)) = _
    ring
  have hstep2 :
      fderiv ℝ (fderiv ℝ Ξ) (chartQuot w) δ (-(h 0 • ((w 0)⁻¹ • δ))) =
        -(h 0 * (w 0)⁻¹ * fderiv ℝ (fderiv ℝ Ξ) (chartQuot w) δ δ) := by
    rw [map_neg, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hstep1, hstep2, h3eq]
  have h2eq : fderiv ℝ (fderiv ℝ Ξ) (chartQuot w) δ δ =
      iteratedFDeriv ℝ 2 Ξ (chartQuot w) ![δ, δ] := by
    simp [iteratedFDeriv_two_apply]
  rw [h2eq]
  ring

/-- Transverse Hessian lower bound for `chartFun Ξ` on `w^⊥`. -/
private theorem homogeneous_chart_transverse {m : ℕ} {Ξ : (Fin m → ℝ) → ℝ} {E : ℝ} (hE0 : 0 < E)
    (hΞ_smooth : ContDiffOn ℝ 3 Ξ {u : Fin m → ℝ | ‖u‖ < 5 / 2})
    (hΞ_hess : ∀ u : Fin m → ℝ, ‖u‖ ≤ 2 → ∀ h : Fin m → ℝ,
      E⁻¹ * ∑ j : Fin m, h j ^ 2 ≤ iteratedFDeriv ℝ 2 Ξ u ![h, h])
    {w : Fin (m + 1) → ℝ} (hw0 : 0 < w 0) (hw2 : w 0 ≤ 4) (hwq : ‖chartQuot w‖ ≤ 2)
    (h : Fin (m + 1) → ℝ) (hwh : ∑ i, w i * h i = 0) :
    (4 * E)⁻¹ * ∑ i, h i ^ 2 ≤ iteratedFDeriv ℝ 2 (chartFun Ξ) w ![h, h] := by
  rw [homogeneous_chart_hess_diag hΞ_smooth hw0 (hwq.trans_lt (by norm_num)) h]
  set δ : Fin m → ℝ := fun j => h j.succ - h 0 * chartQuot w j
  have hinv_ge : (4 : ℝ)⁻¹ ≤ (w 0)⁻¹ := inv_anti₀ hw0 hw2
  have hdot : ∑ j : Fin m, w j.succ * h j.succ = -(w 0 * h 0) := by
    rw [Fin.sum_univ_succ] at hwh
    linarith
  have hsum_ge : ∑ i : Fin (m + 1), h i ^ 2 ≤ ∑ j : Fin m, δ j ^ 2 := by
    have hexp : ∑ j : Fin m, δ j ^ 2 =
        (∑ j : Fin m, h j.succ ^ 2) - 2 * (h 0 / w 0) * (∑ j : Fin m, w j.succ * h j.succ) +
          (h 0 / w 0) ^ 2 * ∑ j : Fin m, w j.succ ^ 2 := by
      have hterm : ∀ j : Fin m, δ j ^ 2 =
          h j.succ ^ 2 - 2 * (h 0 / w 0) * (w j.succ * h j.succ) +
            (h 0 / w 0) ^ 2 * w j.succ ^ 2 := fun j => by
        simp only [δ, chartQuot]
        ring
      simp only [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [hexp, hdot, Fin.sum_univ_succ]
    have hterm2 : 2 * (h 0 / w 0) * -(w 0 * h 0) = -(2 * h 0 ^ 2) := by
      field_simp [hw0.ne']
    rw [hterm2]
    have hnonneg : 0 ≤ (h 0 / w 0) ^ 2 * ∑ j : Fin m, w j.succ ^ 2 :=
      mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    have hh0 : 0 ≤ h 0 ^ 2 := sq_nonneg _
    linarith
  have h1 := hΞ_hess (chartQuot w) hwq δ
  calc (4 * E)⁻¹ * ∑ i : Fin (m + 1), h i ^ 2
      = (4 : ℝ)⁻¹ * (E⁻¹ * ∑ i : Fin (m + 1), h i ^ 2) := by rw [mul_inv, mul_assoc]
    _ ≤ (w 0)⁻¹ * (E⁻¹ * ∑ j : Fin m, δ j ^ 2) :=
        mul_le_mul hinv_ge (mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.2 hE0.le))
          (by positivity) (inv_nonneg.2 hw0.le)
    _ ≤ (w 0)⁻¹ * iteratedFDeriv ℝ 2 Ξ (chartQuot w) ![δ, δ] :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hw0.le)

/-- For a `C^3` function `Ξ : (Fin m → ℝ) → ℝ` on `{u | ‖u‖ < 5 / 2}` with derivatives through
order `3` bounded by `E` and Hessian `≥ E⁻¹ |h|₂²` on `{u | ‖u‖ ≤ 2}`, the degree-1 homogeneous
function `g w = w 0 * Ξ (fun j => w j.succ / w 0)` is `C^3` on the open cone
`{w | 0 < w 0 ∧ ‖fun j => w j.succ / w 0‖ < 5 / 2}`,
and on `{w | 1 / 4 ≤ w 0 ∧ w 0 ≤ 4 ∧ ‖fun j => w j.succ / w 0‖ ≤ 2}` satisfies:
- `‖iteratedFDeriv ℝ k g w‖ ≤ 10 ^ 5 * (m + 2) ^ 5 * E` for `k ≤ 3`;
- `(4 * E)⁻¹ * ∑ i, h i ^ 2 ≤ iteratedFDeriv ℝ 2 g w ![h, h]` whenever `∑ i, w i * h i = 0`. -/
theorem homogeneous_chart_derivative_bounds {Ξ : (Fin m → ℝ) → ℝ} {E : ℝ} (hE : 1 ≤ E)
    (hΞ_smooth : ContDiffOn ℝ 3 Ξ {u : Fin m → ℝ | ‖u‖ < 5 / 2})
    (hΞ_deriv : ∀ u : Fin m → ℝ, ‖u‖ ≤ 2 → ∀ k ≤ 3, ‖iteratedFDeriv ℝ k Ξ u‖ ≤ E)
    (hΞ_hess : ∀ u : Fin m → ℝ, ‖u‖ ≤ 2 → ∀ h : Fin m → ℝ,
      E⁻¹ * ∑ j : Fin m, h j ^ 2 ≤ iteratedFDeriv ℝ 2 Ξ u ![h, h]) :
    let g : (Fin (m + 1) → ℝ) → ℝ := fun w => w 0 * Ξ (fun j => w j.succ / w 0)
    let cone : Set (Fin (m + 1) → ℝ) := {w | 0 < w 0 ∧ ‖fun j : Fin m => w j.succ / w 0‖ < 5 / 2}
    IsOpen cone ∧
    ContDiffOn ℝ 3 g cone ∧
    (∀ w : Fin (m + 1) → ℝ, 1 / 4 ≤ w 0 → w 0 ≤ 4 →
      ‖fun j : Fin m => w j.succ / w 0‖ ≤ 2 →
      (∀ k ≤ 3, ‖iteratedFDeriv ℝ k g w‖ ≤ 10 ^ 5 * ((m + 2 : ℕ) : ℝ) ^ 5 * E) ∧
      (∀ h : Fin (m + 1) → ℝ, ∑ i, w i * h i = 0 →
        (4 * E)⁻¹ * ∑ i, h i ^ 2 ≤ iteratedFDeriv ℝ 2 g w ![h, h])) := by
  change IsOpen {w : Fin (m + 1) → ℝ | 0 < w 0 ∧ ‖chartQuot w‖ < 5 / 2} ∧
    ContDiffOn ℝ 3 (chartFun Ξ) {w | 0 < w 0 ∧ ‖chartQuot w‖ < 5 / 2} ∧
    (∀ w : Fin (m + 1) → ℝ, 1 / 4 ≤ w 0 → w 0 ≤ 4 → ‖chartQuot w‖ ≤ 2 →
      (∀ k ≤ 3, ‖iteratedFDeriv ℝ k (chartFun Ξ) w‖ ≤ 10 ^ 5 * ((m + 2 : ℕ) : ℝ) ^ 5 * E) ∧
      (∀ h : Fin (m + 1) → ℝ, ∑ i, w i * h i = 0 →
        (4 * E)⁻¹ * ∑ i, h i ^ 2 ≤ iteratedFDeriv ℝ 2 (chartFun Ξ) w ![h, h]))
  obtain ⟨hcone_open, hg_smooth⟩ := homogeneous_chart_smooth hΞ_smooth
  refine ⟨hcone_open, hg_smooth, fun w hw1 hw2 hwq => ?_⟩
  have hw0 : 0 < w 0 := by linarith
  have hwq' : ‖chartQuot w‖ < 5 / 2 := hwq.trans_lt (by norm_num)
  have hE0 : 0 < E := by linarith
  have hinv_w0 : (w 0)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ hw0 (by norm_num)]; linarith
  have hδ_le : ∀ v : Fin (m + 1) → ℝ,
      ‖fun j : Fin m => v j.succ - v 0 * chartQuot w j‖ ≤ 3 * ‖v‖ := fun v => by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have hv1 : |v j.succ| ≤ ‖v‖ := norm_le_pi_norm v j.succ
    have hv0 : |v 0| ≤ ‖v‖ := norm_le_pi_norm v 0
    have hqj : |chartQuot w j| ≤ 2 := (norm_le_pi_norm (chartQuot w) j).trans hwq
    rw [Real.norm_eq_abs]
    calc |v j.succ - v 0 * chartQuot w j| ≤ |v j.succ| + |v 0 * chartQuot w j| := abs_sub _ _
      _ = |v j.succ| + |v 0| * |chartQuot w j| := by rw [abs_mul]
      _ ≤ ‖v‖ + ‖v‖ * 2 := add_le_add hv1 (mul_le_mul hv0 hqj (abs_nonneg _) (norm_nonneg _))
      _ = 3 * ‖v‖ := by ring
  have hC_big : (3888 : ℝ) * E ≤ 10 ^ 5 * ((m + 2 : ℕ) : ℝ) ^ 5 * E := by
    have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m + 2 by omega)
    have hpow : (32 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 5 := by
      calc (32 : ℝ) = 2 ^ 5 := by norm_num
        _ ≤ ((m + 2 : ℕ) : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hm2 5
    nlinarith
  have hΞ0 : |Ξ (chartQuot w)| ≤ E := by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      hΞ_deriv (chartQuot w) hwq 0 (by omega)
  have hΞ1 : ‖fderiv ℝ Ξ (chartQuot w)‖ ≤ E := by
    simpa [norm_iteratedFDeriv_one] using hΞ_deriv (chartQuot w) hwq 1 (by omega)
  have hΞ2 : ‖iteratedFDeriv ℝ 2 Ξ (chartQuot w)‖ ≤ E := hΞ_deriv (chartQuot w) hwq 2 (by omega)
  have hΞ3 : ‖iteratedFDeriv ℝ 3 Ξ (chartQuot w)‖ ≤ E := hΞ_deriv (chartQuot w) hwq 3 (by omega)
  refine ⟨fun k hk => ?_, fun h hwh =>
    homogeneous_chart_transverse hE0 hΞ_smooth hΞ_hess hw0 hw2 hwq h hwh⟩
  have h3888 : ‖iteratedFDeriv ℝ k (chartFun Ξ) w‖ ≤ 3888 * E := by
    interval_cases k
    · rw [norm_iteratedFDeriv_zero, chartFun, Real.norm_eq_abs, abs_mul, abs_of_pos hw0]
      calc w 0 * |Ξ (chartQuot w)| ≤ 4 * E := mul_le_mul hw2 hΞ0 (abs_nonneg _) (by norm_num)
        _ ≤ 3888 * E := by linarith
    · rw [norm_iteratedFDeriv_one]
      refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_).trans
        (by linarith : 4 * E ≤ 3888 * E)
      rw [homogeneous_chart_fderiv hΞ_smooth hw0 hwq' v, Real.norm_eq_abs]
      have hv0 : |v 0| ≤ ‖v‖ := norm_le_pi_norm v 0
      have h2 := (fderiv ℝ Ξ (chartQuot w)).le_opNorm (fun j => v j.succ - v 0 * chartQuot w j)
      rw [Real.norm_eq_abs] at h2
      calc |v 0 * Ξ (chartQuot w) +
            fderiv ℝ Ξ (chartQuot w) (fun j => v j.succ - v 0 * chartQuot w j)|
          ≤ |v 0| * |Ξ (chartQuot w)| +
            ‖fderiv ℝ Ξ (chartQuot w)‖ * ‖fun j => v j.succ - v 0 * chartQuot w j‖ := by
            rw [← abs_mul]; exact (abs_add_le _ _).trans (add_le_add le_rfl h2)
        _ ≤ ‖v‖ * E + E * (3 * ‖v‖) := add_le_add
            (mul_le_mul hv0 hΞ0 (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul hΞ1 (hδ_le v) (norm_nonneg _) hE0.le)
        _ = 4 * E * ‖v‖ := by ring
    · have hsym := (hg_smooth.contDiffAt (hcone_open.mem_nhds ⟨hw0, hwq'⟩)).isSymmSndFDerivAt
        (by norm_num)
      refine (opNorm_le_two_mul_of_symm_bilin (fun _ _ => hsym.iteratedFDeriv_cons)
        (C := 36 * E) (by positivity) fun v => ?_).trans (by linarith)
      rw [Real.norm_eq_abs, homogeneous_chart_hess_diag hΞ_smooth hw0 hwq' v, abs_mul,
        abs_of_pos (inv_pos.2 hw0)]
      set δ : Fin m → ℝ := fun j => v j.succ - v 0 * chartQuot w j
      have hB := (iteratedFDeriv ℝ 2 Ξ (chartQuot w)).le_opNorm ![δ, δ]
      rw [Real.norm_eq_abs, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ← sq] at hB
      calc (w 0)⁻¹ * |iteratedFDeriv ℝ 2 Ξ (chartQuot w) ![δ, δ]|
          ≤ 4 * (E * (3 * ‖v‖) ^ 2) := mul_le_mul hinv_w0
            (hB.trans (mul_le_mul hΞ2 (pow_le_pow_left₀ (norm_nonneg _) (hδ_le v) 2)
              (sq_nonneg _) hE0.le)) (abs_nonneg _) (by norm_num)
        _ = 36 * E * ‖v‖ ^ 2 := by ring
    · obtain ⟨h01, h12⟩ := iteratedFDeriv_three_symm
        (hg_smooth.contDiffAt (hcone_open.mem_nhds ⟨hw0, hwq'⟩))
      refine (opNorm_le_of_symm_trilin h01 h12 (C := 864 * E) (by positivity) fun v => ?_).trans
        (by linarith)
      rw [Real.norm_eq_abs, homogeneous_chart_third_diag hΞ_smooth hw0 hwq' v, abs_mul,
        abs_of_nonneg (sq_nonneg _)]
      set δ : Fin m → ℝ := fun j => v j.succ - v 0 * chartQuot w j
      have hv0 : |v 0| ≤ ‖v‖ := norm_le_pi_norm v 0
      have hT := (iteratedFDeriv ℝ 3 Ξ (chartQuot w)).le_opNorm ![δ, δ, δ]
      have hTprod : ∏ i : Fin 3, ‖(![δ, δ, δ] : Fin 3 → Fin m → ℝ) i‖ = ‖δ‖ ^ 3 := by
        rw [Fin.prod_univ_three]; simp [pow_succ, mul_assoc]
      rw [Real.norm_eq_abs, hTprod] at hT
      have hB := (iteratedFDeriv ℝ 2 Ξ (chartQuot w)).le_opNorm ![δ, δ]
      rw [Real.norm_eq_abs, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ← sq] at hB
      have hT_le : |iteratedFDeriv ℝ 3 Ξ (chartQuot w) ![δ, δ, δ]| ≤ 27 * E * ‖v‖ ^ 3 := by
        calc |iteratedFDeriv ℝ 3 Ξ (chartQuot w) ![δ, δ, δ]|
            ≤ E * (3 * ‖v‖) ^ 3 := hT.trans (mul_le_mul hΞ3
              (pow_le_pow_left₀ (norm_nonneg δ) (hδ_le v) 3) (by positivity) hE0.le)
          _ = 27 * E * ‖v‖ ^ 3 := by ring
      have hB_le : |3 * v 0 * iteratedFDeriv ℝ 2 Ξ (chartQuot w) ![δ, δ]| ≤
          27 * E * ‖v‖ ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have h2 : |iteratedFDeriv ℝ 2 Ξ (chartQuot w) ![δ, δ]| ≤ 9 * E * ‖v‖ ^ 2 := by
          calc |iteratedFDeriv ℝ 2 Ξ (chartQuot w) ![δ, δ]|
              ≤ E * (3 * ‖v‖) ^ 2 := hB.trans (mul_le_mul hΞ2
                (pow_le_pow_left₀ (norm_nonneg δ) (hδ_le v) 2) (by positivity) hE0.le)
            _ = 9 * E * ‖v‖ ^ 2 := by ring
        calc 3 * |v 0| * |iteratedFDeriv ℝ 2 Ξ (chartQuot w) ![δ, δ]|
            ≤ 3 * ‖v‖ * (9 * E * ‖v‖ ^ 2) := mul_le_mul (by linarith) h2 (abs_nonneg _)
              (by positivity)
          _ = 27 * E * ‖v‖ ^ 3 := by ring
      have hinv2 : (w 0)⁻¹ ^ 2 ≤ 16 := by
        calc (w 0)⁻¹ ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 hw0.le) hinv_w0 2
          _ = 16 := by norm_num
      calc (w 0)⁻¹ ^ 2 *
            |iteratedFDeriv ℝ 3 Ξ (chartQuot w) ![δ, δ, δ] -
              3 * v 0 * iteratedFDeriv ℝ 2 Ξ (chartQuot w) ![δ, δ]|
          ≤ 16 * (27 * E * ‖v‖ ^ 3 + 27 * E * ‖v‖ ^ 3) := mul_le_mul hinv2
            ((abs_sub _ _).trans (add_le_add hT_le hB_le)) (abs_nonneg _) (by norm_num)
        _ = 864 * E * ‖v‖ ^ 3 := by ring
  exact h3888.trans hC_big

end Percolation.Expansion
