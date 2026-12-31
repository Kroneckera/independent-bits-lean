/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Percolation.Lattice.Subcritical.Expansion.FirstDifference
public import Percolation.Lattice.Subcritical.Expansion.Norm.AxisDerivatives

/-!
# Positivity of occupied coordinates

Evaluate the first difference at an almost axial station. For marks of logarithmic size
the error tends to zero, so the sign test forces a positive integer in each occupied slot.

Outline: `GUIDE.md` §10.17.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Percolation.Lattice.Packed

variable {d : ℕ} {K : Site d → ℝ}

/-- For a logarithmically small mark the change of the rate can be evaluated on the axis.
The first difference of the logarithm controls the radial error; Lipschitz continuity of
the gradient controls the angular error. -/
private lemma abs_log_ratio_add_axial_le (E : KernelExpansion d K)
    {j : Fin d} {M CX t : ℝ} (hM : 0 ≤ M) (hCX : 0 ≤ CX) {Y X : Site d}
    (htn : max (20 * E.scale) 4 ≤ t) (hYp : 0 < Y j)
    (hYb : ‖t⁻¹ • (fun a => (Y a : ℝ)) - Pi.single j 1‖ < 1 / 4)
    (hualign : ‖((Y j : ℝ))⁻¹ • (fun a => (Y a : ℝ)) - Pi.single j 1‖ ≤ M * t ^ (-(1 / 4 : ℝ)))
    (hXbn : (supNorm X : ℝ) ≤ CX * (1 + Real.log t))
    (hXsm : (1 + Real.log t) / t < 1 / (8 * (CX + 1)))
    (hMsm : t ^ (-(1 / 4 : ℝ)) < 1 / (2 * (M + 1))) :
    |Real.log (K Y / K (Y - X)) + E.norm (Pi.single j 1) * (X j : ℝ)| ≤
      (2 * (d + 20 * E.scale) * (CX + 1) ^ 2) * ((1 + Real.log t) ^ 2 / t) +
      (2 * E.scale * M * CX) * ((1 + Real.log t) * t ^ (-(1 / 4 : ℝ))) := by
  have ht4 : 4 ≤ t := (le_max_right _ _).trans htn
  have hsc := E.scale_pos
  have ht : 0 < t := by linarith only [ht4]
  have hlog : 0 ≤ Real.log t := Real.log_nonneg (by linarith only [ht4])
  have hy : t / 2 ≤ supNorm Y := by
    have h := norm_sub_norm_le (Pi.single j (1 : ℝ) : Fin d → ℝ) (t⁻¹ • siteVec Y)
    rw [Pi.norm_single, norm_one, norm_smul, Real.norm_of_nonneg (inv_pos.2 ht).le,
      norm_siteVec, norm_sub_rev, inv_mul_eq_div] at h
    have h' : 1 - (supNorm Y : ℝ) / t < 1 / 4 := h.trans_lt hYb
    have : 1 / 2 ≤ (supNorm Y : ℝ) / t := by linarith
    linarith only [(le_div_iff₀ ht).1 this]
  have hX_le_t8 : (supNorm X : ℝ) ≤ t / 8 := by
    have h1 : (1 + Real.log t) * (CX + 1) < t / 8 := by
      have ha := (div_lt_iff₀ ht).1 hXsm
      have hb := mul_lt_mul_of_pos_right ha (by positivity : 0 < CX + 1)
      exact hb.trans_eq (by field_simp [(by positivity : CX + 1 ≠ 0)])
    have hCX_le : CX * (1 + Real.log t) ≤ (1 + Real.log t) * (CX + 1) := by
      nlinarith only [hlog]
    linarith only [hXbn, hCX_le, h1]
  let ej : Fin d → ℝ := Pi.single j 1
  let u : Fin d → ℝ := (Y j : ℝ)⁻¹ • siteVec Y
  have hu : ‖u - ej‖ ≤ ‖ej‖ / 2 := by
    have he : ‖ej‖ = 1 := by simp [ej, Pi.norm_single]
    rw [he]
    refine hualign.trans ((mul_le_mul_of_nonneg_left hMsm.le hM).trans ?_)
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hdiff := (fderiv ℝ E.norm u - fderiv ℝ E.norm ej).le_of_opNorm_le
    (E.norm_fderiv_norm_sub_le (by simp [ej]) hu) (siteVec X)
  have hYp' : 0 < (Y j : ℝ) := by exact_mod_cast hYp
  change ‖fderiv ℝ E.norm u (siteVec X) - fderiv ℝ E.norm ej (siteVec X)‖ ≤ _ at hdiff
  simp only [Real.norm_eq_abs, u,
    E.fderiv_norm_smul (inv_pos.2 hYp'), ej, E.fderiv_norm_single_apply, siteVec_apply,
    Pi.norm_single, norm_one, div_one, norm_siteVec] at hdiff
  have hrad := E.abs_log_div_sub_fderiv_le (Y := Y) (X := X)
    (by linarith only [hy, (le_max_left _ _).trans htn]) (by linarith only [hy, hX_le_t8])
  rw [← inv_div (K (Y - X)) (K Y), Real.log_inv,
    show ∀ a b : ℝ, -a + b = -(a - b) by intros; ring, abs_neg]
  refine (abs_sub_le _ (fderiv ℝ E.norm (siteVec Y) (siteVec X)) _).trans (add_le_add ?_ ?_)
  · refine hrad.trans ?_
    have hx : 1 + (supNorm X : ℝ) ≤ (CX + 1) * (1 + Real.log t) := by
      linarith only [hXbn, hlog]
    calc _ ≤ (d + 20 * E.scale) * ((CX + 1) * (1 + Real.log t)) ^ 2 / (t / 2) := by gcongr
      _ = _ := by ring
  · refine hdiff.trans ?_
    calc _ ≤ 2 * E.scale * (M * t ^ (-(1 / 4 : ℝ))) * (CX * (1 + Real.log t)) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hualign (by positivity)) hXbn
              (by positivity) (by positivity)
      _ = _ := by ring

/-- Sign forcing along `O(t ^ (-1 / 4))`-aligned stations:
`2 * (K (Y n) / K (Y n - X n)) ^ l < 1` with `supNorm (X n) = O(1 + log t n)` forces `1 ≤ X n j`. -/
theorem eventually_pos_of_sign_test (E : KernelExpansion d K)
    {j : Fin d} {l : ℕ} (hl : 1 ≤ l) {M CX : ℝ} (hM : 0 ≤ M) (hCX : 0 ≤ CX)
    {Y X : ℕ → Site d} {t : ℕ → ℝ}
    (ht : Tendsto t atTop atTop)
    (hY : Tendsto (fun n => (t n)⁻¹ • (fun a => (Y n a : ℝ))) atTop (𝓝 (Pi.single j 1)))
    (halign : ∀ᶠ n in atTop, 0 < Y n j ∧
      ‖((Y n j : ℝ))⁻¹ • (fun a => (Y n a : ℝ)) - Pi.single j 1‖ ≤ M * (t n) ^ (-(1 / 4 : ℝ)))
    (hX_bd : ∀ᶠ n in atTop, (supNorm (X n) : ℝ) ≤ CX * (1 + Real.log (t n)))
    (hsign : ∀ᶠ n in atTop, 2 * (K (Y n) / K (Y n - X n)) ^ l < 1) :
    ∀ᶠ n in atTop, 1 ≤ X n j := by
  let ej : Fin d → ℝ := Pi.single j 1
  set lam : ℝ := E.norm ej
  have hlam : 0 < lam := E.norm_single_pos j
  have hlog_div : Tendsto (fun n => (1 + Real.log (t n)) * (t n) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ => (1 : ℝ) / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4))
    have h3 := (h2.add h1).comp ht
    rw [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0] with n htp
    dsimp only [Function.comp_apply]
    rw [Real.rpow_neg htp.le, ← div_eq_mul_inv, add_div]
  have hlog_div_t : Tendsto (fun n => (1 + Real.log (t n)) / t n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    have h2 := (tendsto_inv_atTop_zero.add h1).comp ht
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0] with n htp
    dsimp only [Function.comp_apply]
    rw [Real.rpow_one, ← one_div, ← add_div]
  have hlog2_div_t : Tendsto (fun n => (1 + Real.log (t n)) ^ 2 / t n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (1 + Real.log x) / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have ha := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      have hb : Tendsto (fun x : ℝ => (1 : ℝ) / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      simpa only [add_zero, add_div] using hb.add ha
    have h2 := (h1.pow 2).comp ht
    rw [zero_pow two_ne_zero] at h2
    refine h2.congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0] with n htp
    dsimp only [Function.comp_apply]
    rw [div_pow, ← Real.rpow_natCast ((t n) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul htp.le]
    norm_num
  have hlog_err : Tendsto (fun n => Real.log (K (Y n) / K (Y n - X n)) + lam * (X n j : ℝ))
      atTop (𝓝 0) := by
    have h1 := hlog2_div_t.const_mul (2 * (d + 20 * E.scale) * (CX + 1) ^ 2)
    have h2 := hlog_div.const_mul (2 * E.scale * M * CX)
    have hf_lim := h1.add h2
    rw [mul_zero, mul_zero, add_zero] at hf_lim
    refine squeeze_zero_norm' ?_ hf_lim
    filter_upwards [halign, hX_bd,
      ht.eventually_ge_atTop (max (20 * E.scale) 4),
      hY.eventually (Metric.ball_mem_nhds ej (by norm_num : (0 : ℝ) < 1 / 4)),
      hlog_div_t.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (8 * (CX + 1)))),
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4) |>.comp ht).eventually
        (gt_mem_nhds (by positivity : 0 < 1 / (2 * (M + 1))))]
      with n ⟨hYp, hualign⟩ hXbn htn hYb hXsm hMsm
    rw [dist_eq_norm] at hYb
    rw [Real.norm_eq_abs]
    exact abs_log_ratio_add_axial_le E hM hCX htn hYp hYb hualign hXbn hXsm hMsm
  have hlog2_pos : 0 < Real.log 2 / (2 * (l : ℝ)) := by
    have : (0 : ℝ) < l := Nat.cast_pos.2 (by omega)
    exact div_pos (Real.log_pos one_lt_two) (by positivity)
  filter_upwards [hlog_err.eventually (Metric.ball_mem_nhds 0 hlog2_pos), hsign] with n herr hsn
  rw [dist_zero_right, Real.norm_eq_abs] at herr
  by_contra hle
  have hle0 : (X n j : ℝ) ≤ 0 := by exact_mod_cast (show X n j ≤ 0 by omega)
  have hlog_ge : -(Real.log 2 / (2 * (l : ℝ))) ≤ Real.log (K (Y n) / K (Y n - X n)) := by
    have : lam * (X n j : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam.le hle0
    linarith [(abs_lt.1 herr).1]
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.2 (by omega)
  have hpow_gt : (1 / 2 : ℝ) < (K (Y n) / K (Y n - X n)) ^ l := by
    rw [← Real.log_lt_log_iff (by norm_num) (pow_pos (div_pos (E.pos _) (E.pos _)) l),
      Real.log_pow, Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
    have hmul := mul_le_mul_of_nonneg_left hlog_ge hl_pos.le
    have hsimp : (l : ℝ) * -(Real.log 2 / (2 * (l : ℝ))) = -(Real.log 2 / 2) := by
      field_simp [hl_pos.ne']
    rw [hsimp] at hmul
    linarith [Real.log_pos one_lt_two]
  linarith

end Percolation.Lattice.Packed
