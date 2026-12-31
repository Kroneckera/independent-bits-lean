/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Percolation.Lattice.Subcritical.Expansion.Norm.AxisDerivatives
public import Percolation.Lattice.Subcritical.Expansion.TransverseStep

/-!
# Directional limits of station readings

A fixed displacement reads the first derivative of the rate. For a transverse unit step,
rescaling the relative change by the distance recovers the curvature and the offset.

Outline: `GUIDE.md` §10.17.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Percolation.Lattice.Packed

variable {d : ℕ} {K : Site d → ℝ}

/-- The two coordinates used to calibrate lengths and derivatives. -/
abbrev axis₀ {m : ℕ} (h : 2 ≤ m) : Fin m := ⟨0, Nat.lt_trans zero_lt_one h⟩

/-- Second coordinate in the calibration plane. -/
abbrev axis₁ {m : ℕ} (h : 2 ≤ m) : Fin m := ⟨1, h⟩

/-- Index of the first calibration coordinate. -/
@[simp] theorem axis₀_val {m : ℕ} (h : 2 ≤ m) : (axis₀ h).val = 0 := rfl

/-- Index of the second calibration coordinate. -/
@[simp] theorem axis₁_val {m : ℕ} (h : 2 ≤ m) : (axis₁ h).val = 1 := rfl

/-- The calibration coordinates are distinct. -/
theorem axis₀_ne_axis₁ {m : ℕ} (h : 2 ≤ m) : axis₀ h ≠ axis₁ h := by
  simp [Fin.ext_iff]

/-- The axial rate, diagonal rate ratio and two curvatures have the signs needed for
normalization. In particular, both sides of the exponent bracket are nonempty. -/
theorem calibration_bounds (hd : 2 ≤ d) (E : KernelExpansion d K) :
    let e0 : Fin d → ℝ := Pi.single (axis₀ hd) 1
    let e1 : Fin d → ℝ := Pi.single (axis₁ hd) 1
    let lam : ℝ := E.norm e0
    let rho : ℝ := E.norm (e0 - e1) / lam
    let kap : ℝ := iteratedFDeriv ℝ 2 E.norm e1 ![e0, e0]
    let c0 : ℝ := iteratedFDeriv ℝ 2 E.norm (e0 - e1) ![e0, e1]
    0 < lam ∧ 1 < rho ∧ rho < 2 ∧ 0 < kap ∧ 0 < c0 := by
  have hij := axis₀_ne_axis₁ hd
  have hlam := E.norm_single_pos (axis₀ hd)
  exact ⟨hlam, (one_lt_div hlam).2 (E.norm_single_lt_norm_sub_single hij),
    (div_lt_iff₀ hlam).2 (E.norm_sub_single_lt_two_mul hij),
    E.norm_hessian_single_pos hij.symm, E.norm_hessian_sub_single_pos hij⟩

/-- Real embedding of a lattice ray. -/
theorem siteVec_nsmul_step (n : ℕ) (i : Fin d) :
    siteVec (n • step i) = (n : ℝ) • Pi.single i 1 := by
  ext j
  by_cases h : j = i
  · subst j; simp
  · simp [step_of_ne h, h]

/-- A unit vector and its coordinate difference have the same sup norm. -/
theorem norm_sub_axes {i j : Fin d} (hij : i ≠ j) :
    ‖(Pi.single i (1 : ℝ) - Pi.single j 1 : Fin d → ℝ)‖ = 1 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_) ?_
  · by_cases hki : k = i
    · subst k; simp [hij]
    · by_cases hkj : k = j <;> simp [hki, hkj, hij.symm]
  · have h := norm_le_pi_norm (Pi.single i (1 : ℝ) - Pi.single j 1 : Fin d → ℝ) i
    rw [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, sub_zero, norm_one] at h
    exact h

/-- The Hessian in a zero coordinate has no radial correction. -/
theorem inv_mul_norm_le_hessian (E : KernelExpansion d K) {v : Fin d → ℝ} {k : Fin d}
    (hv : v ≠ 0) (hk : v k = 0) :
    (E.scale * ‖v‖)⁻¹ ≤ iteratedFDeriv ℝ 2 E.norm v ![Pi.single k 1, Pi.single k 1] := by
  have h := E.norm_hessian_ge hv (Pi.single k 1)
  have hs : ∑ i : Fin d, (Pi.single k (1 : ℝ) : Fin d → ℝ) i ^ 2 = 1 := by
    simp [Pi.single_apply]
  have hz : ∑ i : Fin d, v i * (Pi.single k (1 : ℝ) : Fin d → ℝ) i = 0 := by
    simp [Pi.single_apply, hk]
  rwa [hs, hz, zero_pow two_ne_zero, zero_div, sub_zero, mul_one] at h

/-- The sup norm of a sequence in a nonzero limiting direction grows like its scale. -/
theorem tendsto_supNorm_of_direction {t : ℕ → ℝ} {v : ℕ → Site d} {w : Fin d → ℝ}
    (ht : Tendsto t atTop atTop) (hw : w ≠ 0)
    (hv : Tendsto (fun n => (t n)⁻¹ • siteVec (v n)) atTop (𝓝 w)) :
    Tendsto (fun n => (supNorm (v n) : ℝ) / t n) atTop (𝓝 ‖w‖) ∧
    Tendsto (fun n => (supNorm (v n) : ℝ)) atTop atTop := by
  have h : Tendsto (fun n => (supNorm (v n) : ℝ) / t n) atTop (𝓝 ‖w‖) := by
    refine hv.norm.congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0] with n hn
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hn).le, norm_siteVec, inv_mul_eq_div]
  refine ⟨h, (h.pos_mul_atTop (norm_pos_iff.mpr hw) ht).congr' ?_⟩
  filter_upwards [ht.eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ hn.ne'

/-- Continuity of the rate also at the origin. -/
theorem continuous_rate (hd : 2 ≤ d) (E : KernelExpansion d K) :
    Continuous (fun v : Fin d → ℝ => E.norm v) := by
  refine Seminorm.continuous_of_continuousAt_zero ?_
  rw [ContinuousAt, map_zero]
  have h : Tendsto (fun v : Fin d → ℝ => d * E.norm (Pi.single (axis₀ hd) 1) * ‖v‖)
      (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : Fin d → ℝ)).const_mul
      (d * E.norm (Pi.single (axis₀ hd) 1))
  exact squeeze_zero (fun v => apply_nonneg _ v) (E.norm_le_mul_norm (axis₀ hd)) h

/-- The polynomial prefactor is negligible compared with the exponential decay. -/
theorem tendsto_neg_log_kernel_div_norm (hd : 2 ≤ d) (E : KernelExpansion d K) {x : ℕ → Site d}
    (hx : Tendsto (fun n => supNorm (x n)) atTop atTop) :
    Tendsto (fun n => -Real.log (K (x n)) / E.norm (fun j => (x n j : ℝ))) atTop (𝓝 1) := by
  let i0 : Fin d := axis₀ hd
  let lam : ℝ := E.norm (Pi.single i0 1)
  have hlam : 0 < lam := E.norm_single_pos i0
  have hlog_div : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (r := (1 : ℝ)) zero_lt_one).tendsto_div_nhds_zero
    simpa [Real.rpow_one] using h
  have hreal : Tendsto (fun n => (supNorm (x n) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hx
  have hbound : Tendsto (fun n =>
      (((d - 1 : ℝ) / 2) * Real.log (supNorm (x n)) + 3 * E.scale) /
        (lam * (supNorm (x n) : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ((d - 1 : ℝ) / 2 / lam) * (Real.log (supNorm (x n)) /
        (supNorm (x n) : ℝ))) atTop (𝓝 (((d - 1 : ℝ) / 2 / lam) * 0)) :=
      (hlog_div.comp hreal).const_mul _
    have h2 : Tendsto (fun n => (3 * E.scale / lam) * ((supNorm (x n) : ℝ))⁻¹) atTop
        (𝓝 ((3 * E.scale / lam) * 0)) :=
      (tendsto_inv_atTop_zero.comp hreal).const_mul _
    simpa using (h1.add h2).congr fun n => by ring
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [hreal.eventually_ge_atTop (max E.scale 1)] with n hn
  have hsc : E.scale ≤ supNorm (x n) := (le_max_left _ _).trans hn
  have hn1 : (1 : ℝ) ≤ supNorm (x n) := (le_max_right _ _).trans hn
  have hnp : (0 : ℝ) < supNorm (x n) := by linarith
  have hξ_ge : lam * supNorm (x n) ≤ E.norm (fun j => (x n j : ℝ)) := by
    simpa [lam, norm_intCast] using E.mul_norm_le_norm i0 (fun j => (x n j : ℝ))
  have hξ_pos : 0 < E.norm (fun j => (x n j : ℝ)) := (mul_pos hlam hnp).trans_le hξ_ge
  have hrew : -Real.log (K (x n)) / E.norm (fun j => (x n j : ℝ)) - 1 =
      -(Real.log (K (x n)) + E.norm (fun j => (x n j : ℝ))) / E.norm (fun j => (x n j : ℝ)) := by
    field_simp [hξ_pos.ne']; ring
  rw [Real.norm_eq_abs, hrew, abs_div, abs_neg, abs_of_pos hξ_pos]
  have hlog : 0 ≤ ((d : ℝ) - 1) / 2 * Real.log (supNorm (x n)) := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact mul_nonneg (by linarith) (Real.log_nonneg hn1)
  have h := E.abs_log_add_norm_add_log_le hsc
  have h' := abs_sub_abs_le_abs_sub
    (Real.log (K (x n)) + E.norm (siteVec (x n)))
    (Real.log (K (x n)) + E.norm (siteVec (x n)) + (d - 1 : ℝ) / 2 * Real.log (supNorm (x n)))
  rw [show ∀ a b : ℝ, a - (a + b) = -b by intros; abel, abs_neg, abs_of_nonneg hlog] at h'
  have hs := E.scale_pos
  refine div_le_div₀ (add_nonneg hlog (by positivity)) ?_ (mul_pos hlam hnp) hξ_ge
  change |Real.log (K (x n)) + E.norm (siteVec (x n))| ≤ _
  linarith only [h, h']

/-- Along any sequence `v n / t n → w ≠ 0` with `t n → ∞`, `-log (K (v n)) / t n → E.norm w`. -/
theorem tendsto_neg_log_kernel_of_direction (hd : 2 ≤ d) (E : KernelExpansion d K)
    {t : ℕ → ℝ} {v : ℕ → Site d} {w : Fin d → ℝ}
    (ht : Tendsto t atTop atTop) (hw : w ≠ 0)
    (hv : Tendsto (fun n => (t n)⁻¹ • (fun j => (v n j : ℝ))) atTop (𝓝 w)) :
    Tendsto (fun n => -Real.log (K (v n)) / t n) atTop (𝓝 (E.norm w)) := by
  have hsup_top : Tendsto (fun n => supNorm (v n)) atTop atTop :=
    (tendsto_natCast_atTop_iff (R := ℝ)).1 (tendsto_supNorm_of_direction ht hw hv).2
  have h1 := tendsto_neg_log_kernel_div_norm hd E hsup_top
  have h2 : Tendsto (fun n => E.norm (fun j => (v n j : ℝ)) / t n) atTop (𝓝 (E.norm w)) := by
    refine ((continuous_rate hd E).tendsto w |>.comp hv).congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0] with n htp
    dsimp only [Function.comp_apply]
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 htp), inv_mul_eq_div]
  have hprod := h1.mul h2
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0,
    hsup_top.eventually_ge_atTop 1] with n htp hsup1
  have hne : (fun j => (v n j : ℝ)) ≠ 0 := fun h0 => by
    have := norm_intCast (v n); rw [h0, norm_zero] at this
    have : (1 : ℝ) ≤ supNorm (v n) := by exact_mod_cast hsup1
    linarith
  have hξ : E.norm (fun j => (v n j : ℝ)) ≠ 0 := (E.norm_pos_of_ne_zero hne).ne'
  field_simp [hξ, htp.ne']

/-- In a limiting direction, a bounded displacement reads the corresponding derivative. -/
theorem tendsto_log_ratio_of_direction (E : KernelExpansion d K)
    {t : ℕ → ℝ} {v : ℕ → Site d} {w : Fin d → ℝ} {f : Site d}
    (ht : Tendsto t atTop atTop) (hw : w ≠ 0)
    (hv : Tendsto (fun n => (t n)⁻¹ • (fun j => (v n j : ℝ))) atTop (𝓝 w)) :
    Tendsto (fun n => Real.log (K (v n + f) / K (v n))) atTop
      (𝓝 (-fderiv ℝ E.norm w (fun j => (f j : ℝ)))) := by
  have hsup := (tendsto_supNorm_of_direction ht hw hv).2
  have hfd : Tendsto (fun n => fderiv ℝ E.norm (siteVec (v n)) (siteVec f)) atTop
      (𝓝 (fderiv ℝ E.norm w (siteVec f))) := by
    have hc := ((E.norm_contDiffAt hw).continuousAt_fderiv (by norm_num)).clm_apply
      (continuousAt_const (y := siteVec f))
    refine (hc.tendsto.comp hv).congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0] with n hn
    exact congrArg (fun F => F (siteVec f)) (E.fderiv_norm_smul (inv_pos.2 hn) (siteVec (v n)))
  have herr : Tendsto (fun n => Real.log (K (v n + f) / K (v n)) +
      fderiv ℝ E.norm (siteVec (v n)) (siteVec f)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hsup
      (a := 4 * E.scale + (d + 10 * E.scale) * supNorm f + E.scale * supNorm f ^ 2))
    filter_upwards [hsup.eventually_ge_atTop (2 * E.scale),
      hsup.eventually_ge_atTop (4 * (supNorm f : ℝ))] with n hn hm
    rw [Real.norm_eq_abs, Real.log_div (E.pos _).ne' (E.pos _).ne']
    exact E.abs_log_sub_log_add_fderiv_le hn (by linarith)
  have h := herr.sub hfd
  simp only [zero_sub, add_sub_cancel_right] at h
  exact h

/-- A fixed displacement at an axial station reads its longitudinal component. -/
theorem tendsto_kernel_div_shift (E : KernelExpansion d K)
    (j : Fin d) (v : Site d) :
    Tendsto (fun n : ℕ => K (n • step j) / K (n • step j - v)) atTop
      (𝓝 (Real.exp (-E.norm (Pi.single j 1) * (v j : ℝ)))) := by
  have h := tendsto_log_ratio_of_direction E (f := -v) (v := fun n : ℕ => n • step j)
    tendsto_natCast_atTop_atTop (w := Pi.single j 1) (by simp) (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      change _ = (n : ℝ)⁻¹ • siteVec (n • step j)
      rw [siteVec_nsmul_step, inv_smul_smul₀ (by positivity : (n : ℝ) ≠ 0)])
  change Tendsto _ _ (𝓝 (-fderiv ℝ E.norm (Pi.single j 1) (siteVec (-v)))) at h
  rw [siteVec_neg, map_neg, neg_neg, E.fderiv_norm_single_apply] at h
  rw [neg_mul]
  refine (Real.continuous_exp.continuousAt.tendsto.comp h.neg).congr fun n => ?_
  dsimp only [Function.comp_apply]
  rw [← Real.log_inv, inv_div, ← sub_eq_add_neg, Real.exp_log (div_pos (E.pos _) (E.pos _))]

/-- At a diverging scale a finite logarithmic limit also controls the relative change. -/
theorem tendsto_scaled_sub_one {t u : ℕ → ℝ} {a : ℝ} (ht : Tendsto t atTop atTop)
    (hu : ∀ n, 0 < u n) (h : Tendsto (fun n => t n * Real.log (u n)) atTop (𝓝 a)) :
    Tendsto (fun n => t n * (u n - 1)) atTop (𝓝 a) := by
  have hz : Tendsto (fun n => Real.log (u n)) atTop (𝓝 0) := by
    refine (h.div_atTop ht).congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0] with n hn
    exact mul_div_cancel_left₀ _ hn.ne'
  have he : Tendsto (fun n => t n * (u n - 1) - t n * Real.log (u n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero, abs_zero] using (h.mul hz).abs)
    filter_upwards [hz.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with n hn
    rw [dist_zero_right, Real.norm_eq_abs] at hn
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, mul_assoc, abs_mul, ← sq,
      abs_of_nonneg (sq_nonneg (Real.log (u n)))]
    have ha := Real.abs_exp_sub_one_sub_id_le hn.le
    rw [Real.exp_log (hu n)] at ha
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  simpa only [zero_add, sub_add_cancel] using he.add h

/-- A transverse reading along a converging family of directions. The error is small
relative to one plus the transverse offset, even before the offset is known to be bounded. -/
theorem transverse_step_seq_approx (E : KernelExpansion d K)
    {k : Fin d} {w : Fin d → ℝ} {v : ℕ → Site d} {t : ℕ → ℝ}
    (hw_norm : ‖w‖ = 1) (hwk : w k = 0)
    (ht : Tendsto t atTop atTop)
    (hv : Tendsto (fun n => (t n)⁻¹ • (fun a => (v n a : ℝ))) atTop (𝓝 w)) :
    let ek : Fin d → ℝ := Pi.single k 1
    Tendsto (fun n =>
        iteratedFDeriv ℝ 2 E.norm (Function.update ((t n)⁻¹ • (fun a => (v n a : ℝ))) k 0)
          ![ek, ek]) atTop (𝓝 (iteratedFDeriv ℝ 2 E.norm w ![ek, ek])) ∧
    Tendsto (fun n => (1 + |(v n k : ℝ)|) / (supNorm (v n) : ℝ)) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop,
      |t n * (-Real.log (K (v n + step k) / K (v n))) -
        iteratedFDeriv ℝ 2 E.norm (Function.update ((t n)⁻¹ • (fun a => (v n a : ℝ))) k 0)
          ![ek, ek] * ((v n k : ℝ) + 1 / 2)| ≤
        10 * E.scale * ((1 + |(v n k : ℝ)|) / (supNorm (v n) : ℝ)) * (1 + |(v n k : ℝ)|)) := by
  let ek : Fin d → ℝ := Pi.single k 1
  have hw_ne : w ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw_norm; norm_num at hw_norm
  have hek_norm : ‖ek‖ = 1 := by simp [ek, Pi.norm_single]
  obtain ⟨hsup_div, hsup_top⟩ := tendsto_supNorm_of_direction ht hw_ne hv
  rw [hw_norm] at hsup_div
  have hvk_div : Tendsto (fun n => |(v n k : ℝ)| / (supNorm (v n) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => |(v n k : ℝ)| / t n) atTop (𝓝 0) := by
      have h := ((continuous_apply k).tendsto w |>.comp hv).abs
      rw [hwk, abs_zero] at h
      refine h.congr' ?_
      filter_upwards [ht.eventually_gt_atTop 0] with n htp
      dsimp only [Function.comp_apply]
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 htp), inv_mul_eq_div]
    have h2 := h1.div hsup_div one_ne_zero
    rw [zero_div] at h2
    refine h2.congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0] with n htp
    dsimp only [Pi.div_apply]
    exact div_div_div_cancel_right₀ htp.ne' _ _
  have herr_small : Tendsto (fun n => (1 + |(v n k : ℝ)|) / (supNorm (v n) : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hsup_top).add hvk_div
    rw [add_zero] at h
    exact h.congr fun n => by dsimp only [Function.comp_apply]; ring
  have hH_lim : Tendsto (fun n =>
      iteratedFDeriv ℝ 2 E.norm (Function.update ((t n)⁻¹ • (fun a => (v n a : ℝ))) k 0)
        ![ek, ek]) atTop (𝓝 (iteratedFDeriv ℝ 2 E.norm w ![ek, ek])) := by
    have hupd_lim : Tendsto (fun n =>
        Function.update ((t n)⁻¹ • (fun a => (v n a : ℝ))) k 0) atTop (𝓝 w) := by
      rw [tendsto_pi_nhds]; intro a
      by_cases hak : a = k
      · subst hak; simp [hwk]
      · exact ((continuous_apply a).tendsto w |>.comp hv).congr fun n => by
          simp [Function.update_of_ne hak]
    exact (((E.norm_contDiffAt hw_ne).continuousAt_iteratedFDeriv
      (k := 2) (by norm_num)).tendsto.comp hupd_lim).eval_const ![ek, ek]
  refine ⟨hH_lim, herr_small, ?_⟩
  filter_upwards [ht.eventually_gt_atTop 0, hsup_top.eventually_ge_atTop E.scale,
    hsup_div.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hvk_div.eventually (gt_mem_nhds zero_lt_one)] with n htp hsup hrat hvk
  have hsup_p := E.scale_pos.trans_le hsup
  have htb := E.abs_log_transverse_step_add_le (k := k) 1 hsup ((div_lt_one hsup_p).1 hvk)
  simp only [one_smul, Units.val_one, Int.cast_one, one_mul] at htb
  have hupd_eq : Function.update (siteVec (v n)) k 0 =
      t n • Function.update ((t n)⁻¹ • (fun a => (v n a : ℝ))) k 0 := by
    ext a; by_cases hak : a = k
    · subst hak; simp
    · simp [hak, mul_inv_cancel_left₀ htp.ne']
  rw [hupd_eq, E.norm_hessian_smul htp, smul_apply, smul_eq_mul] at htb
  have hmul := mul_le_mul_of_nonneg_left htb htp.le
  rw [← abs_of_pos htp, ← abs_mul, abs_of_pos htp] at hmul
  rw [show ∀ a b c : ℝ, t n * (a + (t n)⁻¹ * b * c) = -(t n * -a - b * c) by
    intros; field_simp; ring, abs_neg] at hmul
  have ht_le : t n ≤ 2 * (supNorm (v n) : ℝ) := by
    have := (lt_div_iff₀ htp).1 hrat; linarith
  refine hmul.trans ?_
  have hsc := E.scale_pos
  calc t n * (5 * E.scale * (1 + |(v n k : ℝ)|) ^ 2 / (supNorm (v n) : ℝ) ^ 2)
      ≤ (2 * (supNorm (v n) : ℝ)) *
          (5 * E.scale * (1 + |(v n k : ℝ)|) ^ 2 / (supNorm (v n) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right ht_le (by positivity)
    _ = 10 * E.scale * ((1 + |(v n k : ℝ)|) / (supNorm (v n) : ℝ)) * (1 + |(v n k : ℝ)|) := by
        field_simp [hsup_p.ne']; ring

/-- When the transverse coordinate stays fixed, the scaled relative change has a limit. -/
theorem tendsto_transverse_fixed (E : KernelExpansion d K) {k : Fin d} {w : Fin d → ℝ}
    {v : ℕ → Site d} {a : ℝ} (hw : ‖w‖ = 1) (hwk : w k = 0)
    (hv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • siteVec (v n)) atTop (𝓝 w))
    (ha : ∀ n, (v n k : ℝ) = a) :
    Tendsto (fun n : ℕ => (n : ℝ) * (K (v n + step k) / K (v n) - 1)) atTop
      (𝓝 (-(iteratedFDeriv ℝ 2 E.norm w ![Pi.single k 1, Pi.single k 1] * (a + 1 / 2)))) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨hH, herr, hi⟩ := transverse_step_seq_approx E hw hwk ht hv
  simp only [ha] at hi herr
  refine tendsto_scaled_sub_one ht (fun n => div_pos (E.pos _) (E.pos _)) ?_
  have hb := (herr.const_mul (10 * E.scale)).mul_const (1 + |a|)
  rw [mul_zero, zero_mul] at hb
  have h := squeeze_zero_norm' (hi.mono fun n hn => by rw [Real.norm_eq_abs]; exact hn) hb
  simpa only [zero_add, sub_add_cancel, mul_neg, neg_neg] using
    (h.add (hH.mul_const (a + 1 / 2))).neg

/-- Coordinate response to a fixed mark viewed from an axial station. -/
theorem tendsto_scaled_step_response (E : KernelExpansion d K)
    {i k : Fin d} (hik : i ≠ k) (X : Site d) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - K (n • step i + step k - X) / K (n • step i - X))) atTop
      (𝓝 (iteratedFDeriv ℝ 2 E.norm (Pi.single i 1) ![Pi.single k 1, Pi.single k 1] *
        (1 / 2 - (X k : ℝ)))) := by
  have hv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • siteVec (n • step i - X)) atTop
      (𝓝 (Pi.single i 1)) := by
    have h := ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).smul
      (tendsto_const_nhds (x := siteVec X)))
    rw [zero_smul] at h
    have hu := (tendsto_const_nhds (x := (Pi.single i (1 : ℝ) : Fin d → ℝ))).sub h
    rw [sub_zero] at hu
    refine hu.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [siteVec_sub, siteVec_nsmul_step, smul_sub, inv_smul_smul₀ (by positivity : (n : ℝ) ≠ 0)]
    rfl
  have h := tendsto_transverse_fixed E (w := Pi.single i 1) (v := fun n => n • step i - X)
    (k := k) (a := -(X k : ℝ))
    (by simp [Pi.norm_single]) (Pi.single_eq_of_ne hik.symm _) hv
    (fun n => by simp [step_of_ne hik.symm])
  rw [show (1 : ℝ) / 2 - X k = -(X k : ℝ) + 1 / 2 by ring]
  have hn := h.neg
  rw [neg_neg] at hn
  refine hn.congr fun n => ?_
  rw [← mul_neg, neg_sub, show n • step i - X + step k = n • step i + step k - X by abel]

end Percolation.Lattice.Packed
