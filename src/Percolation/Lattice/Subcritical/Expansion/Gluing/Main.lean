/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.Gluing.Analytic
public import Percolation.Lattice.Subcritical.Expansion.Gluing.Axis
public import Percolation.Lattice.UnitGap
public import Percolation.Tools.Analysis.Calculus.HomogeneousChart

/-!
# Global kernel expansion from local patches

Outline: `GUIDE.md` §12.14a. The signed coordinate charts cover the punctured space.
The derivative bounds and transverse curvature transport by real isometries.
-/

@[expose] public section

open Finset Filter Metric Set Topology

namespace Percolation.Expansion

open Percolation.Lattice

private theorem chart_scale_le {m : ℕ} {p : unitInterval} (hl : 0 < invCorrLength (m + 1) p) :
    10 ^ 5 * ((m + 2 : ℕ) : ℝ) ^ 5 * patchScale m p ≤ expansionScale (m + 1) p ∧
    4 * patchScale m p ≤ expansionScale (m + 1) p := by
  have hscale_big : 10 ^ 5 * ((m + 2 : ℕ) : ℝ) ^ 5 * patchScale m p ≤ expansionScale (m + 1) p := by
    have hm2 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 2 by omega)
    have hle : (10 ^ 5 : ℝ) * ((m + 2 : ℕ) : ℝ) ^ 5 * patchScale m p ≤
        10 ^ 6 * ((m + 2 : ℕ) : ℝ) ^ 6 * patchScale m p := by
      have h1 : (10 ^ 5 : ℝ) * ((m + 2 : ℕ) : ℝ) ^ 5 ≤ 10 ^ 6 * ((m + 2 : ℕ) : ℝ) ^ 6 := by
        have hpos : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 5 := by positivity
        have hpow : ((m + 2 : ℕ) : ℝ) ^ 5 ≤ ((m + 2 : ℕ) : ℝ) ^ 6 := by
          rw [pow_succ]; exact le_mul_of_one_le_right hpos hm2
        nlinarith
      exact mul_le_mul_of_nonneg_right h1 (patchScale_pos m p).le
    exact hle.trans (mul_patchScale_le_expansionScale hl)
  have h4_le : 4 * patchScale m p ≤ expansionScale (m + 1) p := by
    have h1 : (4 : ℝ) ≤ 10 ^ 5 * ((m + 2 : ℕ) : ℝ) ^ 5 := by
      have hm2 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 5 :=
        one_le_pow₀ (by exact_mod_cast (show 1 ≤ m + 2 by omega))
      nlinarith
    exact (mul_le_mul_of_nonneg_right h1 (patchScale_pos m p).le).trans hscale_big
  exact ⟨hscale_big, h4_le⟩

private theorem exists_rate_chart {m : ℕ} (p : unitInterval)
    (hcone_open : IsOpen {w : Fin (m + 1) → ℝ | 0 < w 0 ∧ ‖chartQuot w‖ < 5 / 2}) :
    let Ξ := fun u : Fin m → ℝ => decayNorm p (Fin.cons 1 u)
    let cone : Set (Fin (m + 1) → ℝ) := {w | 0 < w 0 ∧ ‖chartQuot w‖ < 5 / 2}
    ∀ v : Fin (m + 1) → ℝ, v ≠ 0 →
      ∃ (σ : Equiv.Perm (Fin (m + 1))) (ε : Fin (m + 1) → ℤˣ),
        let L := signedPermLIE σ ε
        L v 0 = ‖v‖ ∧ ‖chartQuot (L v)‖ ≤ 1 ∧ L v ∈ cone ∧
          (fun x => decayNorm p x) =ᶠ[𝓝 v] (fun x => chartFun Ξ (L x)) := by
  intro Ξ cone
  have hg_eq : ∀ w ∈ cone, chartFun Ξ w = decayNorm p w := fun w hw => by
    have hw_vec : w = w 0 • (Fin.cons (1 : ℝ) (chartQuot w) : Fin (m + 1) → ℝ) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp [chartQuot, mul_div_cancel₀ _ hw.1.ne']
    conv_rhs => rw [hw_vec]
    rw [map_smul_eq_mul, Real.norm_of_nonneg hw.1.le]
    rfl
  intro v hv
  obtain ⟨σ, ε, hLv0⟩ := exists_signedPermLIE_first v
  let L := signedPermLIE σ ε
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hLq : ‖chartQuot (L v)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    rw [Real.norm_eq_abs, chartQuot, abs_div, hLv0, abs_of_pos hvpos, div_le_one hvpos]
    have hj : |L v j.succ| ≤ ‖L v‖ := norm_le_pi_norm (L v) j.succ
    rwa [L.norm_map] at hj
  have hLmem : L v ∈ cone := ⟨hLv0.symm ▸ hvpos, hLq.trans_lt (by norm_num)⟩
  have hev : (fun x => decayNorm p x) =ᶠ[𝓝 v] (fun x => chartFun Ξ (L x)) := by
    have hopen : IsOpen (L ⁻¹' cone) := hcone_open.preimage L.continuous
    filter_upwards [hopen.mem_nhds hLmem] with x hx
    rw [hg_eq (L x) hx]
    exact (decayNorm_signedPerm p σ ε x).symm
  exact ⟨σ, ε, hLv0, hLq, hLmem, hev⟩

/-- Transfer of `C^3`, derivative bounds, and transverse Hessian from the
axis-0 profile `Ξ u = decayNorm p (Fin.cons 1 u)` to `decayNorm p` on all of `ℝ^(m+1) \ {0}`. -/
private theorem decayNorm_bounds_of_axis0 {m : ℕ} {p : unitInterval}
    (hl : 0 < invCorrLength (m + 1) p)
    (hΞ_smooth : ContDiffOn ℝ 3 (fun u : Fin m → ℝ => decayNorm p (Fin.cons 1 u))
      {u : Fin m → ℝ | ‖u‖ < 5 / 2})
    (hΞ_deriv : ∀ u : Fin m → ℝ, ‖u‖ ≤ 2 → ∀ k ≤ 3,
      ‖iteratedFDeriv ℝ k (fun u : Fin m → ℝ => decayNorm p (Fin.cons 1 u)) u‖ ≤ patchScale m p)
    (hΞ_hess : ∀ u : Fin m → ℝ, ‖u‖ ≤ 2 → ∀ h : Fin m → ℝ,
      (patchScale m p)⁻¹ * ∑ j : Fin m, h j ^ 2 ≤
        iteratedFDeriv ℝ 2 (fun u : Fin m → ℝ => decayNorm p (Fin.cons 1 u)) u ![h, h]) :
    ContDiffOn ℝ 3 (decayNorm p) {v : Fin (m + 1) → ℝ | v ≠ 0} ∧
    (∀ v : Fin (m + 1) → ℝ, 1 / 4 ≤ ‖v‖ → ‖v‖ ≤ 4 → ∀ k ≤ 3,
      ‖iteratedFDeriv ℝ k (decayNorm p) v‖ ≤ expansionScale (m + 1) p) ∧
    (∀ v : Fin (m + 1) → ℝ, 1 / 4 ≤ ‖v‖ → ‖v‖ ≤ 4 → ∀ h : Fin (m + 1) → ℝ,
      ∑ j, v j * h j = 0 →
        (expansionScale (m + 1) p)⁻¹ * ∑ j, h j ^ 2 ≤
          iteratedFDeriv ℝ 2 (decayNorm p) v ![h, h]) := by
  let Ξ : (Fin m → ℝ) → ℝ := fun u => decayNorm p (Fin.cons 1 u)
  let cone : Set (Fin (m + 1) → ℝ) := {w | 0 < w 0 ∧ ‖chartQuot w‖ < 5 / 2}
  obtain ⟨hcone_open, hg_smooth, hbounds⟩ :=
    homogeneous_chart_derivative_bounds (one_le_patchScale m p) hΞ_smooth hΞ_deriv hΞ_hess
  have hchart := exists_rate_chart p hcone_open
  obtain ⟨hscale_big, h4_le⟩ := chart_scale_le hl
  refine ⟨fun v hv => ?_, fun v hv1 hv2 k hk => ?_, fun v hv1 hv2 h hvh => ?_⟩
  · obtain ⟨σ, ε, -, -, hLmem, hev⟩ := hchart v hv
    let L := signedPermLIE σ ε
    have hcomp : ContDiffAt ℝ 3 (chartFun Ξ ∘ L) v :=
      (hg_smooth.contDiffAt (hcone_open.mem_nhds hLmem)).comp v L.contDiff.contDiffAt
    exact (hcomp.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hv0 : v ≠ 0 := fun h0 => by rw [h0, norm_zero] at hv1; linarith
    obtain ⟨σ, ε, hLv0, hLq, -, hev⟩ := hchart v hv0
    let L := signedPermLIE σ ε
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
    change ‖iteratedFDeriv ℝ k (chartFun Ξ ∘ L) v‖ ≤ expansionScale (m + 1) p
    rw [L.norm_iteratedFDeriv_comp_right (chartFun Ξ) v k]
    have hbd := (hbounds (L v) (hLv0.symm ▸ hv1) (hLv0.symm ▸ hv2) (hLq.trans (by norm_num))).1 k hk
    exact hbd.trans hscale_big
  · have hv0 : v ≠ 0 := fun h0 => by rw [h0, norm_zero] at hv1; linarith
    obtain ⟨σ, ε, hLv0, hLq, -, hev⟩ := hchart v hv0
    let L := signedPermLIE σ ε
    rw [(hev.iteratedFDeriv ℝ 2).eq_of_nhds]
    change (expansionScale (m + 1) p)⁻¹ * ∑ j, h j ^ 2 ≤
      iteratedFDeriv ℝ 2 (chartFun Ξ ∘ ⇑L.toContinuousLinearEquiv) v ![h, h]
    have hcomp : iteratedFDeriv ℝ 2 (chartFun Ξ ∘ ⇑L.toContinuousLinearEquiv) v =
        (iteratedFDeriv ℝ 2 (chartFun Ξ) (L.toContinuousLinearEquiv v)).compContinuousLinearMap
          fun _ => L := by
      simpa only [← iteratedFDerivWithin_univ, Set.preimage_univ] using
        L.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right (chartFun Ξ)
          uniqueDiffOn_univ (mem_univ (L.toContinuousLinearEquiv v)) 2
    rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have harg : (fun k : Fin 2 => (L : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)) (![h, h] k)) =
        ![L h, L h] := by ext k; fin_cases k <;> rfl
    rw [harg]
    have hdot : ∑ j, L v j * L h j = 0 := (signedPermLIE_dot σ ε v h).trans hvh
    have hsq : ∑ j, (L h j) ^ 2 = ∑ j, h j ^ 2 := signedPermLIE_sum_sq σ ε h
    have hhess := (hbounds (L v) (hLv0.symm ▸ hv1) (hLv0.symm ▸ hv2)
      (hLq.trans (by norm_num))).2 (L h) hdot
    rw [hsq] at hhess
    have hinv : (expansionScale (m + 1) p)⁻¹ ≤ (4 * patchScale m p)⁻¹ :=
      inv_anti₀ (mul_pos (by norm_num) (patchScale_pos m p)) h4_le
    exact (mul_le_mul_of_nonneg_right hinv (sum_nonneg fun _ _ => sq_nonneg _)).trans hhess

private theorem norm_bounds_of_localPatches {m : ℕ} {p : unitInterval}
    (hl : 0 < invCorrLength (m + 1) p)
    (patch : ∀ s₀ : Fin m → ℝ, ‖s₀‖ ≤ 3 → LocalPatch m p s₀) :
    ContDiffOn ℝ 3 (decayNorm p) {v : Fin (m + 1) → ℝ | v ≠ 0} ∧
    (∀ v : Fin (m + 1) → ℝ, 1 / 4 ≤ ‖v‖ → ‖v‖ ≤ 4 → ∀ k ≤ 3,
      ‖iteratedFDeriv ℝ k (decayNorm p) v‖ ≤ expansionScale (m + 1) p) ∧
    (∀ v : Fin (m + 1) → ℝ, 1 / 4 ≤ ‖v‖ → ‖v‖ ≤ 4 → ∀ h : Fin (m + 1) → ℝ,
      ∑ j, v j * h j = 0 →
        (expansionScale (m + 1) p)⁻¹ * ∑ j, h j ^ 2 ≤
          iteratedFDeriv ℝ 2 (decayNorm p) v ![h, h]) := by
  have hΞ_smooth : ContDiffOn ℝ 3 (fun u : Fin m → ℝ => decayNorm p (Fin.cons 1 u))
      {u : Fin m → ℝ | ‖u‖ < 5 / 2} := fun s₀ hs₀ => by
    have hs₀' : ‖s₀‖ < 5 / 2 := hs₀
    obtain ⟨hΞev, -, -⟩ := glued_axis0_eventuallyEq patch hs₀'
    have hc : ContDiffAt ℝ 3 _ s₀ :=
      ((patch s₀ (by linarith)).rate_contDiffOn.contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_self (patch s₀ (by linarith)).hr))).of_le le_top
    exact (hc.congr_of_eventuallyEq hΞev).contDiffWithinAt
  have hΞ_deriv : ∀ u : Fin m → ℝ, ‖u‖ ≤ 2 → ∀ k ≤ 3,
      ‖iteratedFDeriv ℝ k (fun u : Fin m → ℝ => decayNorm p (Fin.cons 1 u)) u‖ ≤
        patchScale m p := fun u hu k hk => by
    obtain ⟨hΞev, -, -⟩ := glued_axis0_eventuallyEq patch (hu.trans_lt (by norm_num))
    rw [(hΞev.iteratedFDeriv ℝ k).eq_of_nhds]
    exact (patch u (by linarith)).rate_iteratedFDeriv_le u
      (mem_ball_self (patch u (by linarith)).hr) k hk
  have hΞ_hess : ∀ u : Fin m → ℝ, ‖u‖ ≤ 2 → ∀ h : Fin m → ℝ,
      (patchScale m p)⁻¹ * ∑ j : Fin m, h j ^ 2 ≤
        iteratedFDeriv ℝ 2 (fun u : Fin m → ℝ => decayNorm p (Fin.cons 1 u)) u ![h, h] :=
    fun u hu h => by
      obtain ⟨hΞev, -, -⟩ := glued_axis0_eventuallyEq patch (hu.trans_lt (by norm_num))
      rw [(hΞev.iteratedFDeriv ℝ 2).eq_of_nhds]
      exact (patch u (by linarith)).rate_hessian_ge u
        (mem_ball_self (patch u (by linarith)).hr) h
  exact decayNorm_bounds_of_axis0 hl hΞ_smooth hΞ_deriv hΞ_hess

private theorem glued_amplitude_bounds {m : ℕ} {p : unitInterval}
    (patch : ∀ s₀ : Fin m → ℝ, ‖s₀‖ ≤ 3 → LocalPatch m p s₀)
    (b : (Fin m → ℝ) → ℝ)
    (loc : ∀ s₀ : Fin m → ℝ, ‖s₀‖ ≤ 3 → (Fin m → ℝ) → ℝ)
    (hglue : ∀ s₀ : Fin m → ℝ, ∀ hs : ‖s₀‖ < 5 / 2, b =ᶠ[𝓝 s₀] loc s₀ (by linarith))
    (hc : ∀ u hu, ContDiffOn ℝ 2 (loc u hu) (ball u (patch u hu).r))
    (hd : ∀ u hu, ∀ v ∈ ball u (patch u hu).r, ∀ k ≤ 2,
      ‖iteratedFDeriv ℝ k (loc u hu) v‖ ≤ patchScale m p) :
    ContDiffOn ℝ 2 b {u : Fin m → ℝ | ‖u‖ < 5 / 2} ∧
    ∀ u : Fin m → ℝ, ‖u‖ ≤ 2 → ∀ k ≤ 2, ‖iteratedFDeriv ℝ k b u‖ ≤ patchScale m p := by
  constructor
  · intro u hu
    have hu' : ‖u‖ < 5 / 2 := hu
    have hu₃ : ‖u‖ ≤ 3 := hu'.le.trans (by norm_num)
    have h := (hc u hu₃).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (patch u hu₃).hr))
    exact (h.congr_of_eventuallyEq (hglue u hu')).contDiffWithinAt
  · intro u hu k hk
    have hu₃ : ‖u‖ ≤ 3 := hu.trans (by norm_num)
    rw [((hglue u (hu.trans_lt (by norm_num))).iteratedFDeriv ℝ k).eq_of_nhds]
    exact hd u hu₃ u (mem_ball_self (patch u hu₃).hr) k hk

/-- **Assembly of `KernelExpansion` for subcritical bond percolation** from local patches on
`‖s₀‖ ≤ 3`. -/
theorem kernelExpansion_of_localPatches {d : ℕ} (hd : 2 ≤ d) {p : unitInterval} (hp : 0 < p)
    (hpc : p < criticalBias d)
    (hpatch : ∀ (m : ℕ), d = m + 1 → ∀ (s₀ : Fin m → ℝ), ‖s₀‖ ≤ 3 →
      Nonempty (LocalPatch m p s₀)) :
    ∃ E : KernelExpansion d (twoPoint p 0),
      E.norm = decayNorm p ∧ E.scale = expansionScale d p ∧ E.decayConst = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  let patch : ∀ s₀ : Fin m → ℝ, ‖s₀‖ ≤ 3 → LocalPatch m p s₀ :=
    fun s₀ hs₀ => Classical.choice (hpatch m rfl s₀ hs₀)
  have hl : 0 < invCorrLength (m + 1) p :=
    invCorrLength_pos (by omega) hp hpc
  have hp1 : p < 1 := lt_one_of_invCorrLength_pos hl
  have hpatch_le_scale : patchScale m p ≤ expansionScale (m + 1) p :=
    (le_mul_of_one_le_left (patchScale_pos m p).le (by norm_num : (1 : ℝ) ≤ 4)).trans
      (chart_scale_le hl).2
  let b₀A : (Fin m → ℝ) → ℝ := gluedB₀ patch
  let b₁A : (Fin m → ℝ) → ℝ := gluedB₁ patch
  let b₀ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ := fun i u => b₀A (tailSwapCLM i u)
  let b₁ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ := fun i u => b₁A (tailSwapCLM i u)
  obtain ⟨hnorm_smooth, hnorm_deriv, hnorm_trans⟩ := norm_bounds_of_localPatches hl patch
  obtain ⟨hb₀A_smooth, hd₀⟩ := glued_amplitude_bounds patch b₀A (fun u hu => (patch u hu).b₀Loc)
    (fun _ hu => (glued_axis0_eventuallyEq patch hu).2.1) (fun u hu => (patch u hu).b₀Loc_smooth)
    (fun u hu => (patch u hu).b₀Loc_iteratedFDeriv_le)
  obtain ⟨hb₁A_smooth, hd₁⟩ := glued_amplitude_bounds patch b₁A (fun u hu => (patch u hu).b₁Loc)
    (fun _ hu => (glued_axis0_eventuallyEq patch hu).2.2) (fun u hu => (patch u hu).b₁Loc_smooth)
    (fun u hu => (patch u hu).b₁Loc_iteratedFDeriv_le)
  obtain ⟨hb_even, hb_perm⟩ := tailSwap_even_and_perm patch
  obtain ⟨hgap_pos, hgap_origin, hgap_max⟩ := unitGap_bond hp hp1 (m + 1)
  let E : KernelExpansion (m + 1) (twoPoint p 0) :=
    { norm := decayNorm p
      b₀ := b₀
      b₁ := b₁
      scale := expansionScale (m + 1) p
      unitGap := (p : ℝ) * (1 - p) ^ (4 * (m + 1) - 1)
      decayConst := 1
      one_le_scale := one_le_expansionScale (m + 1) p
      unitGap_pos := hgap_pos
      decayConst_pos := one_pos
      pos := fun x => twoPoint_pos hp 0 x
      le_one := fun x => twoPoint_le_one p 0 x
      signedPerm := fun σ ε x => by simpa using twoPoint_signedPerm p σ ε 0 x
      unit_lt_origin := hgap_origin
      unit_max := hgap_max
      norm_signedPerm := decayNorm_signedPerm p
      norm_single_pos := fun i => by simpa [decayNorm_single] using hl
      le_exp_neg_norm := fun x => by
        simpa [decayNorm_intCast] using twoPoint_le_exp_neg_decayRate p x
      norm_contDiffOn := hnorm_smooth
      norm_iteratedFDeriv_le := hnorm_deriv
      norm_hessian_transverse := hnorm_trans
      b₀_update := fun i u c => by simp only [b₀, tailSwapCLM_update]
      b₁_update := fun i u c => by simp only [b₁, tailSwapCLM_update]
      b₀_even := fun i j u => (hb_even i j u).1
      b₁_even := fun i j u => (hb_even i j u).2
      b₀_perm := fun σ i u => (hb_perm σ i u).1
      b₁_perm := fun σ i u => (hb_perm σ i u).2
      b₀_contDiffOn := fun i => hb₀A_smooth.comp (tailSwapCLM i).contDiff.contDiffOn fun u hu =>
        (norm_tailSwapCLM_apply_le i u).trans_lt hu
      b₁_contDiffOn := fun i => hb₁A_smooth.comp (tailSwapCLM i).contDiff.contDiffOn fun u hu =>
        (norm_tailSwapCLM_apply_le i u).trans_lt hu
      b₀_iteratedFDeriv_le := iteratedFDeriv_tailSwap_le hb₀A_smooth hd₀ hpatch_le_scale
      b₁_iteratedFDeriv_le := iteratedFDeriv_tailSwap_le hb₁A_smooth hd₁ hpatch_le_scale
      log_expansion := fun i n hn y hy hyn =>
        glued_all_axes_log_expansion patch hpatch_le_scale i n hn y hy hyn }
  exact ⟨E, rfl, rfl, rfl⟩

end Percolation.Expansion
