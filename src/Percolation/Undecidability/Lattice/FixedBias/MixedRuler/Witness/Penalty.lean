/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.FixedBias.MixedRuler.Witness.Readings

/-!
# Bounding the witness penalties

Outline: `GUIDE.md` §10.17. On a distant probe the common mixed difference is positive.
The geometric penalties and the squared arithmetic residuals can all be made smaller than
the prescribed fractions of the reward margin.
-/

@[expose] public section

open PosetLaws

namespace Percolation.Lattice.MixedRuler

variable {d : ℕ} {K : Site d → ℝ}

/-- Bounds for both single steps, their mixed difference, and every mark at the
chosen axial placement. -/
theorem witness_step_and_ratio_bounds (hd : 2 ≤ d) (E : KernelExpansion d K)
    {b x0 X_max t : ℕ} {x_val : ℕ → ℕ} {C₁ cW CW B_w C₂_w C_du C_step1 C_q C_rw : ℝ}
    (hC₁2 : 2 ≤ C₁) (hcW_pos : 0 < cW) (hcW_le : cW ≤ CW) (hB_w : 1 ≤ B_w) (hC₂_w : 2 ≤ C₂_w)
    (h2step : MixedBound E C₁ cW CW)
    (h3step : TransverseBound E B_w C₂_w)
    (hx0_le : x0 ≤ X_max) (hxi_le : ∀ i < b, x_val i ≤ X_max) (hX_B : (X_max : ℝ) ≤ B_w)
    (hCdu : C_du = max CW E.scale * ((X_max : ℝ) + 1) + C₂_w)
    (hCstep1 : C_step1 = E.scale * ((x0 : ℝ) + (X_max : ℝ) + 1) + C₂_w * (1 + (X_max : ℝ)) ^ 2)
    (hCq : C_q = ((2 : ℝ) ^ X_max) * C_step1)
    (hCrw : C_rw = (2 / cW) * (C₂_w * (1 + (X_max : ℝ)) ^ 2 + C₂_w +
      C₁ * C_du ^ 2 * ((X_max : ℝ) + 1) +
      C_q * (CW * (2 * (X_max : ℝ) + 1) + C₂_w * (1 + (X_max : ℝ)) ^ 2)))
    (ht1 : 1 ≤ t) (ht_Xmax : X_max ≤ t) (ht_C₁ : C₁ ≤ (t : ℝ)) (ht_C₂ : C₂_w ≤ (t : ℝ))
    (ht_Cdu : C₁ * C_du ≤ (t : ℝ)) (ht_step1 : C_step1 ≤ (t : ℝ))
    (ht_hlo : 2 * C₁ * C_du ^ 2 / cW ≤ (t : ℝ)) :
    let i₀ : Fin d := ⟨0, Nat.lt_of_succ_lt hd⟩
    let i₁ : Fin d := ⟨1, hd⟩
    let Y : Site d := (t : ℤ) • step i₀ - (x0 : ℤ) • step i₁
    let h : ℝ := (K Y + K (Y + step i₁ - step i₁) - K (Y + step i₁) - K (Y - step i₁)) / K Y
    supNorm Y = t ∧
    |K (Y + step i₁) / K Y - 1| ≤ C_du / (t : ℝ) ∧
    |K (Y - step i₁) / K Y - 1| ≤ C_du / (t : ℝ) ∧
    cW / (2 * (t : ℝ)) ≤ h ∧ h ≤ 2 * CW / (t : ℝ) ∧
    (∀ i < b, |K (Y - (x_val i : ℤ) • step i₁) / K Y - 1| ≤ C_q / (t : ℝ)) ∧
    |1 / 2 + (K (Y + step i₁) - K Y) / (K Y * h) - (x0 : ℝ)| ≤ C_rw / (t : ℝ) ^ (1 / 2 : ℝ) ∧
    (∀ i < b, |(K (Y - (x_val i : ℤ) • step i₁ + step i₁) - K (Y - (x_val i : ℤ) • step i₁) -
      K (Y + step i₁) + K Y) / (K Y * h) - (x_val i : ℝ)| ≤ C_rw / (t : ℝ) ^ (1 / 2 : ℝ)) := by
  intro i₀ i₁ Y h
  have hi01 : i₀ ≠ i₁ := by intro h; exact absurd (congrArg Fin.val h) (by norm_num)
  have hCW : 0 < CW := hcW_pos.trans_le hcW_le
  have ht_ge1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have ht_pos : (0 : ℝ) < t := by linarith
  have hCdu_pos : 0 < C_du := by
    rw [hCdu]; have : 0 < max CW E.scale := lt_of_lt_of_le hCW (le_max_left _ _); positivity
  have hY_sup : supNorm Y = t := supNorm_probe hi01 (hx0_le.trans ht_Xmax)
  have hY_i1 : Y i₁ = -(x0 : ℤ) := by simp [Y, step_of_ne hi01.symm]
  have hYi1_le : |(Y i₁ : ℝ)| ≤ B_w * (supNorm Y : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hY_i1, hY_sup, Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact ((by exact_mod_cast hx0_le : (x0 : ℝ) ≤ X_max).trans hX_B).trans
      (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow ht_ge1 (by norm_num)))
  set W : ℝ := (t : ℝ) * iteratedFDeriv ℝ 2 E.norm (siteVec Y)
    ![Pi.single i₁ 1, Pi.single i₁ 1]
  have hW_le_scale : |W| ≤ E.scale := abs_probe_curvature_le E ht_pos hY_sup i₁
  have h3_zero : |(K (Y + step i₁) / K Y - 1) + (W / (t : ℝ)) * (-(x0 : ℝ) + 1 / 2)| ≤
      C₂_w / (t : ℝ) ^ (3 / 2 : ℝ) := by
    have h0 := h3step i₁ 1 Y 0 (by rwa [hY_sup]) hYi1_le
      (by simp only [supNorm_zero, CharP.cast_eq_zero]; positivity)
    simpa [hY_sup, hY_i1, W, mul_div_cancel_left₀ _ ht_pos.ne'] using h0
  have h3_neg : |(K (Y - step i₁) / K Y - 1) + (W / (t : ℝ)) * ((x0 : ℝ) + 1 / 2)| ≤
      C₂_w / (t : ℝ) ^ (3 / 2 : ℝ) := by
    have h0 := h3step i₁ (-1) Y 0 (by rwa [hY_sup]) hYi1_le
      (by simp only [supNorm_zero, CharP.cast_eq_zero]; positivity)
    simpa [hY_sup, hY_i1, W, Units.smul_def, sub_eq_add_neg,
      mul_div_cancel_left₀ _ ht_pos.ne'] using h0
  set du : ℝ := K (Y + step i₁) / K Y - 1
  set dv : ℝ := K (Y - step i₁) / K Y - 1
  have ht_le32 : (t : ℝ) ≤ (t : ℝ) ^ (3 / 2 : ℝ) :=
    Real.self_le_rpow_of_one_le ht_ge1 (by norm_num)
  have hx0_r : (x0 : ℝ) ≤ (X_max : ℝ) := by exact_mod_cast hx0_le
  have hx0_nn : (0 : ℝ) ≤ (x0 : ℝ) := Nat.cast_nonneg _
  have hX_nn : (0 : ℝ) ≤ (X_max : ℝ) := Nat.cast_nonneg _
  have step_bound {r a : ℝ} (ha : |a| ≤ (X_max : ℝ) + 1)
      (herr : |r + W / (t : ℝ) * a| ≤ C₂_w / (t : ℝ) ^ (3 / 2 : ℝ)) : |r| ≤ C_du / t := by
    have h1 := herr.trans (div_le_div_of_nonneg_left (by linarith only [hC₂_w]) ht_pos ht_le32)
    have h2 : |W / (t : ℝ) * a| ≤ max CW E.scale * ((X_max : ℝ) + 1) / (t : ℝ) := by
      rw [abs_mul, abs_div, abs_of_pos ht_pos, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul (hW_le_scale.trans (le_max_right _ _)) ha
        (abs_nonneg _) (le_trans E.scale_pos.le (le_max_right _ _))) ht_pos.le
    rw [hCdu, add_div, add_comm]
    have htri := abs_sub_abs_le_abs_sub r (-(W / (t : ℝ) * a))
    rw [sub_neg_eq_add, abs_neg] at htri
    exact (sub_le_iff_le_add.mp (htri.trans h1)).trans (add_le_add le_rfl h2)
  have hdu_abs : |du| ≤ C_du / (t : ℝ) := step_bound
    (abs_le.2 ⟨by linarith only [hx0_r], by linarith only [hx0_nn, hX_nn]⟩) h3_zero
  have hdv_abs : |dv| ≤ C_du / (t : ℝ) := step_bound
    (abs_le.2 ⟨by linarith only [hx0_nn, hX_nn], by linarith only [hx0_r]⟩) h3_neg
  have hη_le : max |du| |dv| ≤ C_du / (t : ℝ) := max_le hdu_abs hdv_abs
  have hη_C₁ : max |du| |dv| ≤ 1 / C₁ :=
    hη_le.trans ((div_le_div_iff₀ ht_pos (by linarith only [hC₁2])).2 (by linarith only [ht_Cdu]))
  obtain ⟨h2_diff, -, h2_par⟩ := h2step i₁ i₁ 1 1 Y
    (by rwa [hY_sup]) (by simpa [du, dv] using hη_C₁)
  obtain ⟨hW_lo, hW_hi⟩ := h2_par rfl
  simp only [hY_sup] at hW_lo hW_hi
  rw [siteVec_unit_smul_step, Units.val_one, Int.cast_one, one_smul, one_smul] at h2_diff
  have hh_diff : |h - W / (t : ℝ)| ≤ C₁ * C_du ^ 2 / (t : ℝ) ^ 2 := by
    have hW_div : iteratedFDeriv ℝ 2 E.norm (siteVec Y)
        ![Pi.single i₁ 1, Pi.single i₁ 1] = W / (t : ℝ) :=
      (mul_div_cancel_left₀ _ ht_pos.ne').symm
    rw [← hW_div]
    calc |h - iteratedFDeriv ℝ 2 E.norm (siteVec Y) ![Pi.single i₁ 1, Pi.single i₁ 1]|
        ≤ C₁ * (max |du| |dv|) ^ 2 := by simpa [h, du, dv] using h2_diff
      _ ≤ C₁ * (C_du / (t : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hη_le 2)
            (by linarith only [hC₁2])
      _ = C₁ * C_du ^ 2 / (t : ℝ) ^ 2 := by ring
  have herr_half : C₁ * C_du ^ 2 / (t : ℝ) ^ 2 ≤ cW / (2 * (t : ℝ)) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos ht_pos) (by positivity)]
    have h1 : 2 * C₁ * C_du ^ 2 ≤ cW * (t : ℝ) := by linarith only [(div_le_iff₀ hcW_pos).1 ht_hlo]
    have h2 : 2 * C₁ * C_du ^ 2 * (t : ℝ) ≤ cW * (t : ℝ) * (t : ℝ) :=
      mul_le_mul_of_nonneg_right h1 ht_pos.le
    linarith only [h2]
  have hh_lo : cW / (2 * (t : ℝ)) ≤ h := by
    have hlo := (abs_le.1 hh_diff).1
    have hWt : cW / (t : ℝ) ≤ W / (t : ℝ) := div_le_div_of_nonneg_right hW_lo ht_pos.le
    have hhalf : cW / (t : ℝ) - cW / (2 * (t : ℝ)) = cW / (2 * (t : ℝ)) := by
      field_simp [ht_pos.ne']; ring
    linarith only [hlo, hWt, hhalf, herr_half]
  have hh_hi : h ≤ 2 * CW / (t : ℝ) := by
    have hhi := (abs_le.1 hh_diff).2
    have hWt : W / (t : ℝ) ≤ CW / (t : ℝ) := div_le_div_of_nonneg_right hW_hi ht_pos.le
    have hhalf : cW / (2 * (t : ℝ)) ≤ CW / (t : ℝ) := by
      rw [show cW / (2 * (t : ℝ)) = (cW / 2) / (t : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith only [hcW_pos, hcW_le]) ht_pos.le
    have h2 : 2 * CW / (t : ℝ) = CW / (t : ℝ) + CW / (t : ℝ) := by ring
    linarith only [hhi, hWt, hhalf, h2, herr_half]
  obtain ⟨hq_i, hr0_err, hri_err⟩ := witness_q_and_reading_bounds E hi01 hC₁2 hcW_pos hcW_le hB_w
    hC₂_w h3step hx0_le hxi_le hX_B hCstep1 hCq hCrw ht1 ht_Xmax ht_C₂ ht_step1 hY_sup hY_i1
    hYi1_le hW_hi hh_lo hh_diff h3_zero
  exact ⟨hY_sup, hdu_abs, hdv_abs, hh_lo, hh_hi, hq_i, hr0_err, hri_err⟩

private theorem arith_penalty_lt {x C t β : ℝ} (ht : 0 < t) (hβ : 0 < β)
    (hCt : 64 * C ^ 2 / β < t) (hx : |x| ≤ C / t ^ (1 / 2 : ℝ)) :
    4 * x ^ 2 < β / 16 := by
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs, div_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt ht.le] at hsq
  refine (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 4)).trans_lt ?_
  rw [← mul_div_assoc, div_lt_div_iff₀ ht (by norm_num)]
  linarith only [(div_lt_iff₀ hβ).mp hCt]
/-- Both squared residuals are small at the perturbed readings of an encoded root. -/
theorem witness_arith_sq_bounds {b g : ℕ} (param : MixedRulerParam)
    (hm_odd : ∀ i < b, 2 * halfMod param i + 1 = modulus param i)
    {D : PolyList ℕ} (hD : D.UsesOnly {i | i < b}) (hDg : D.degree ≤ g)
    {k x_val : ℕ → ℕ} {x0 X_max t : ℕ} (hk_pos : ∀ i, 0 < k i)
    (hk_eval : D.eval (fun i => (k i : ℝ)) = 0)
    (hx_val : ∀ i, x_val i = halfMod param i + modulus param i * (k i - 1))
    (hx0_def : x0 = ∑ i ∈ Finset.range b, (k i - 1))
    (hxi_le : ∀ i < b, x_val i ≤ X_max) (ht1 : 1 ≤ t)
    {C_rw C_Gw C_Jw β : ℝ} (hCrw_nn : 0 ≤ C_rw) (hβ_pos : 0 < β)
    (hCGw : C_Gw = (heightBound param b g D : ℝ) * (g : ℝ) * ((X_max : ℝ) + 3) ^ (g - 1) * C_rw)
    (hCJw : C_Jw = (heightBound param b g D : ℝ) * C_rw)
    (ht_rw : C_rw ^ 2 ≤ (t : ℝ)) (ht_Gw : 64 * C_Gw ^ 2 / β < (t : ℝ))
    (ht_Jw : 64 * C_Jw ^ 2 / β < (t : ℝ))
    {r : ℕ → ℝ} {r0 : ℝ}
    (hr0_err : |r0 - (x0 : ℝ)| ≤ C_rw / (t : ℝ) ^ (1 / 2 : ℝ))
    (hri_err : ∀ i < b, |r i - (x_val i : ℝ)| ≤ C_rw / (t : ℝ) ^ (1 / 2 : ℝ)) :
    4 * ((prodMod param b : ℝ) ^ g * D.eval fun i =>
      1 + (r i - (halfMod param i : ℝ)) / (modulus param i : ℝ)) ^ 2 < β / 16 ∧
    4 * ((prodMod param b : ℝ) * ((∑ i ∈ Finset.range b,
      (r i - (halfMod param i : ℝ)) / (modulus param i : ℝ)) - r0)) ^ 2 < β / 16 := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
  have hm_pos : ∀ i < b, 0 < modulus param i := fun i hi =>
    (Nat.succ_pos _).trans_eq (hm_odd i hi)
  have hε_le1 : C_rw / (t : ℝ) ^ (1 / 2 : ℝ) ≤ 1 := by
    rw [div_le_one (Real.rpow_pos_of_pos ht_pos _)]
    have h2 := Real.rpow_le_rpow (sq_nonneg C_rw) ht_rw (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast C_rw 2, ← Real.rpow_mul hCrw_nn,
      show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    exact h2
  have hG_zero : (prodMod param b : ℝ) ^ g * D.eval (fun i =>
      1 + (((x_val i : ℤ) : ℝ) - (halfMod param i : ℝ)) / (modulus param i : ℝ)) = 0 := by
    have hcongr : D.eval (fun i =>
        1 + (((x_val i : ℤ) : ℝ) - (halfMod param i : ℝ)) / (modulus param i : ℝ)) =
        D.eval (fun i => (k i : ℝ)) :=
      hD.eval_congr fun i hi => by
        have hmi : (modulus param i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hm_pos i hi).ne'
        rw [Int.cast_natCast, hx_val i, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (hk_pos i),
          Nat.cast_one, add_sub_cancel_left, mul_div_cancel_left₀ _ hmi, add_sub_cancel]
    rw [hcongr, hk_eval, mul_zero]
  have hJ_zero : (prodMod param b : ℝ) *
      ((∑ i ∈ Finset.range b,
        (((x_val i : ℤ) : ℝ) - (halfMod param i : ℝ)) / (modulus param i : ℝ)) -
        ((x0 : ℤ) : ℝ)) = 0 := by
    have hsum : ∑ i ∈ Finset.range b,
        (((x_val i : ℤ) : ℝ) - (halfMod param i : ℝ)) / (modulus param i : ℝ) = (x0 : ℝ) := by
      rw [hx0_def, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hib : i < b := Finset.mem_range.1 hi
      have hmi : (modulus param i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hm_pos i hib).ne'
      rw [Int.cast_natCast, hx_val i, Nat.cast_add, Nat.cast_mul, add_sub_cancel_left,
        mul_div_cancel_left₀ _ hmi]
    rw [Int.cast_natCast, hsum, sub_self, mul_zero]
  have hG_sq : 4 * ((prodMod param b : ℝ) ^ g * D.eval fun i =>
      1 + (r i - (halfMod param i : ℝ)) / (modulus param i : ℝ)) ^ 2 < β / 16 := by
    have habs := abs_equation_sub_le param hD hDg hm_pos
      (r := r) (z := fun i => (x_val i : ℤ))
      (T := (X_max : ℝ) + 2) (ε := C_rw / (t : ℝ) ^ (1 / 2 : ℝ))
      (by linarith only [Nat.cast_nonneg (α := ℝ) X_max]) (by positivity) hε_le1
      (fun i hi => by
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
        have hxi : (x_val i : ℝ) ≤ (X_max : ℝ) := by exact_mod_cast hxi_le i hi
        linarith only [hxi])
      (fun i hi => by rw [Int.cast_natCast]; exact hri_err i hi)
    rw [hG_zero, sub_zero] at habs
    have hle : |((prodMod param b : ℝ) ^ g * D.eval fun i =>
        1 + (r i - (halfMod param i : ℝ)) / (modulus param i : ℝ))| ≤
        C_Gw / (t : ℝ) ^ (1 / 2 : ℝ) := by
      refine habs.trans_eq ?_
      rw [hCGw, mul_div_assoc, show ((X_max : ℝ) + 2) + 1 = (X_max : ℝ) + 3 by ring]
    exact arith_penalty_lt ht_pos hβ_pos ht_Gw hle
  have hJ_sq : 4 * ((prodMod param b : ℝ) * ((∑ i ∈ Finset.range b,
      (r i - (halfMod param i : ℝ)) / (modulus param i : ℝ)) - r0)) ^ 2 < β / 16 := by
    have habs := abs_checksum_sub_le param (g := g) D (fun i hi => hm_pos i hi)
      (r := r) (r0 := r0) (z := fun i => (x_val i : ℤ)) (z0 := (x0 : ℤ))
      (ε := C_rw / (t : ℝ) ^ (1 / 2 : ℝ)) (by positivity)
      (fun i hi => by rw [Int.cast_natCast]; exact hri_err i hi)
      (by rw [Int.cast_natCast]; exact hr0_err)
    rw [hJ_zero, sub_zero] at habs
    have hle : |((prodMod param b : ℝ) * ((∑ i ∈ Finset.range b,
        (r i - (halfMod param i : ℝ)) / (modulus param i : ℝ)) - r0))| ≤
        C_Jw / (t : ℝ) ^ (1 / 2 : ℝ) := by
      refine habs.trans_eq ?_; rw [hCJw, mul_div_assoc]
    exact arith_penalty_lt ht_pos hβ_pos ht_Jw hle
  exact ⟨hG_sq, hJ_sq⟩

/-- The unit-step, decay, and height penalties fit within the witness margin. -/
theorem witness_anchor_penalties_lt (hd : 2 ≤ d) (E : KernelExpansion d K) {b g t : ℕ}
    {cW CW β h : ℝ} (hcW_pos : 0 < cW) (hcW_le : cW ≤ CW) (hβ_pos : 0 < β) (hβ_lt1 : β < 1)
    (param : MixedRulerParam) (hM1 : 1 ≤ param.penalty) {D : PolyList ℕ} {x_val : ℕ → ℕ}
    {Y : Site d} (hq_err : |(param.unitApprox : ℝ) - K (step ⟨0, Nat.lt_of_succ_lt hd⟩)| <
      β / (4 * (param.penalty : ℝ)))
    (ht1 : 1 ≤ t)
    (ht_a : 16 * (param.penalty : ℝ) ^ 2 *
      (E.decayConst / E.norm (Pi.single ⟨0, Nat.lt_of_succ_lt hd⟩ 1)) ^ 2 / β < (t : ℝ))
    (ht_H : let i₁ : Fin d := ⟨1, hd⟩
      let Q : ℝ := (∏ i ∈ Finset.range b, K ((x_val i : ℤ) • step i₁)) +
        (∏ i ∈ Finset.range b, K ((x_val i : ℤ) • step i₁ - step i₁))
      16 * (param.penalty : ℝ) ^ 2 * (heightBound param b g D : ℝ) ^ 16 * (2 * CW) ^ 2 / (Q * β) <
        (t : ℝ))
    (hY_sup : supNorm Y = t) (hh_lo : cW / (2 * (t : ℝ)) ≤ h) (hh_hi : h ≤ 2 * CW / (t : ℝ))
    {pos : ℕ → Site d} (hpos0 : pos 0 = 0) (hpos1 : pos 1 = step ⟨1, hd⟩)
    (hpos2 : pos 2 = Y) (hpos3 : pos 3 = Y + step ⟨1, hd⟩)
    (hP_eq : (pPoly b).eval (pairReadingK K pos) =
      ∏ i ∈ Finset.range b, K ((x_val i : ℤ) • step ⟨1, hd⟩))
    (hP'_eq : (p'Poly b).eval (pairReadingK K pos) =
      ∏ i ∈ Finset.range b, K ((x_val i : ℤ) • step ⟨1, hd⟩ - step ⟨1, hd⟩))
    (hh_eq : sPoly.eval (pairReadingK K pos) / pairReadingK K pos (0, 2) = h) :
    let μ := pairReadingK K pos
    let M : ℝ := (param.penalty : ℝ)
    let H : ℝ := (heightBound param b g D : ℝ)
    M ^ 2 * ((μ (0, 1) - (param.unitApprox : ℝ)) ^ 2 +
      (μ (2, 3) - (param.unitApprox : ℝ)) ^ 2) < β / 8 ∧
    M ^ 2 * μ (0, 2) ^ 2 < β / 16 ∧
    M ^ 2 * (H ^ 16 * (sPoly.eval μ / μ (0, 2)) ^ 2 /
      ((pPoly b).eval μ + (p'Poly b).eval μ)) < β / 16 := by
  intro μ M H
  have hd0 : 0 < d := Nat.lt_of_succ_lt hd
  let i₀ : Fin d := ⟨0, hd0⟩
  let i₁ : Fin d := ⟨1, hd⟩
  set lam : ℝ := E.norm (Pi.single i₀ 1)
  have hlam : 0 < lam := E.norm_single_pos i₀
  have hCW : 0 < CW := hcW_pos.trans_le hcW_le
  have hM_pos : 0 < M := by change (0 : ℝ) < (param.penalty : ℝ); exact_mod_cast hM1
  have ht_ge1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have ht_pos : (0 : ℝ) < t := by linarith
  have ht_le_sq : (t : ℝ) ≤ (t : ℝ) ^ 2 := le_self_pow₀ ht_ge1 (by norm_num)
  have hh_pos : 0 < h := lt_of_lt_of_le (by positivity) hh_lo
  have h12 : M ^ 2 * ((μ (0, 1) - (param.unitApprox : ℝ)) ^ 2 +
      (μ (2, 3) - (param.unitApprox : ℝ)) ^ 2) < β / 8 := by
    have h01 : μ (0, 1) = K (step i₀) := by
      simp only [μ, pairReadingK, hpos0, hpos1, sub_zero]; exact E.kernel_step_eq i₁ i₀
    have h23 : μ (2, 3) = K (step i₀) := by
      have hsub : Y + step i₁ - Y = step i₁ := by abel
      simp only [μ, pairReadingK, hpos2, hpos3]
      rw [hsub]; exact E.kernel_step_eq i₁ i₀
    rw [h01, h23]
    have hsq : (K (step i₀) - (param.unitApprox : ℝ)) ^ 2 < (β / (4 * M)) ^ 2 := by
      rw [← sq_abs, abs_sub_comm]
      exact pow_lt_pow_left₀ hq_err (abs_nonneg _) (by norm_num)
    have hmul : M ^ 2 * ((K (step i₀) - (param.unitApprox : ℝ)) ^ 2 +
        (K (step i₀) - (param.unitApprox : ℝ)) ^ 2) < β ^ 2 / 8 := by
      have h1 : M ^ 2 * (2 * (K (step i₀) - (param.unitApprox : ℝ)) ^ 2) <
          M ^ 2 * (2 * (β / (4 * M)) ^ 2) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsq two_pos) (sq_pos_of_pos hM_pos)
      have h2 : M ^ 2 * (2 * (β / (4 * M)) ^ 2) = β ^ 2 / 8 := by
        field_simp; norm_num
      linarith only [h1, h2]
    have hβ2 : β ^ 2 < β := by
      rw [sq]; exact (mul_lt_mul_of_pos_left hβ_lt1 hβ_pos).trans_eq (mul_one _)
    linarith only [hmul, hβ2]
  have h3_a : M ^ 2 * μ (0, 2) ^ 2 < β / 16 := by
    have ha_le : μ (0, 2) ≤ E.decayConst / (lam * (t : ℝ)) := by
      have h02 : μ (0, 2) = K Y := by simp only [μ, pairReadingK, hpos0, hpos2, sub_zero]
      have h1 : μ (0, 2) ≤ E.decayConst * Real.exp (-lam * (t : ℝ)) := by
        rw [h02, ← hY_sup]; exact kernel_le_decay_exp hd0 E Y
      have h2 : lam * (t : ℝ) ≤ Real.exp (lam * (t : ℝ)) := by
        linarith only [Real.add_one_le_exp (lam * (t : ℝ))]
      rw [neg_mul, Real.exp_neg] at h1
      calc μ (0, 2) ≤ E.decayConst * (Real.exp (lam * (t : ℝ)))⁻¹ := h1
        _ ≤ E.decayConst * (lam * (t : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h2) E.decayConst_pos.le
        _ = E.decayConst / (lam * (t : ℝ)) := by rw [div_eq_mul_inv]
    have hsq : M ^ 2 * μ (0, 2) ^ 2 ≤ M ^ 2 * (E.decayConst / lam) ^ 2 / (t : ℝ) := by
      calc M ^ 2 * μ (0, 2) ^ 2 ≤ M ^ 2 * (E.decayConst / (lam * (t : ℝ))) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (E.pos _).le ha_le 2) (sq_nonneg _)
        _ = M ^ 2 * (E.decayConst / lam) ^ 2 / (t : ℝ) ^ 2 := by ring
        _ ≤ M ^ 2 * (E.decayConst / lam) ^ 2 / (t : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) ht_pos ht_le_sq
    rw [div_lt_iff₀ hβ_pos] at ht_a
    have hlt : M ^ 2 * (E.decayConst / lam) ^ 2 / (t : ℝ) < β / 16 := by
      rw [div_lt_div_iff₀ ht_pos (by norm_num : (0 : ℝ) < 16)]; linarith only [ht_a]
    exact hsq.trans_lt hlt
  have h4_H : M ^ 2 * (H ^ 16 * (sPoly.eval μ / μ (0, 2)) ^ 2 /
      ((pPoly b).eval μ + (p'Poly b).eval μ)) < β / 16 := by
    rw [hh_eq, hP_eq, hP'_eq]
    set Qv : ℝ := (∏ i ∈ Finset.range b, K ((x_val i : ℤ) • step i₁)) +
      (∏ i ∈ Finset.range b, K ((x_val i : ℤ) • step i₁ - step i₁))
    have hQv : 0 < Qv :=
      add_pos (Finset.prod_pos fun _ _ => E.pos _) (Finset.prod_pos fun _ _ => E.pos _)
    have hle : M ^ 2 * (H ^ 16 * h ^ 2 / Qv) ≤ M ^ 2 * H ^ 16 * (2 * CW) ^ 2 / (Qv * (t : ℝ)) := by
      calc M ^ 2 * (H ^ 16 * h ^ 2 / Qv) ≤ M ^ 2 * (H ^ 16 * (2 * CW / (t : ℝ)) ^ 2 / Qv) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh_pos.le hh_hi 2) (by positivity))
              hQv.le) (sq_nonneg _)
        _ = M ^ 2 * H ^ 16 * (2 * CW) ^ 2 / (Qv * (t : ℝ) ^ 2) := by
            rw [div_pow, ← mul_div_assoc (M ^ 2), ← mul_div_assoc (H ^ 16), ← mul_div_assoc (M ^ 2),
              div_div, ← mul_assoc, mul_comm ((t : ℝ) ^ 2) Qv]
        _ ≤ M ^ 2 * H ^ 16 * (2 * CW) ^ 2 / (Qv * (t : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left ht_le_sq hQv.le)
    rw [div_lt_iff₀ (mul_pos hQv hβ_pos)] at ht_H
    have hlt : M ^ 2 * H ^ 16 * (2 * CW) ^ 2 / (Qv * (t : ℝ)) < β / 16 := by
      rw [div_lt_div_iff₀ (mul_pos hQv ht_pos) (by norm_num : (0 : ℝ) < 16)]
      have hcomm : Qv * β * (t : ℝ) = β * (Qv * (t : ℝ)) := by ring
      linarith only [ht_H, hcomm]
    exact hle.trans_lt hlt
  exact ⟨h12, h3_a, h4_H⟩

/-- The normalized eighth and fourth powers fit within the witness margin. -/
theorem witness_ratio_penalties_lt (hd : 2 ≤ d) (E : KernelExpansion d K) {b t : ℕ}
    {cW C_du C_q β h : ℝ} (hcW_pos : 0 < cW)
    (hβ_pos : 0 < β) (param : MixedRulerParam) {x_val : ℕ → ℕ} {Y : Site d} (ht1 : 1 ≤ t)
    (ht_duv : 16 * (param.penalty : ℝ) ^ 2 * (2 * C_du ^ 8) / ((cW / 2) ^ 6 * β) < (t : ℝ))
    (ht_x : 16 * (param.penalty : ℝ) ^ 2 * (b : ℝ) * C_q ^ 4 / ((cW / 2) ^ 2 * β) < (t : ℝ))
    (hdu_abs : |K (Y + step ⟨1, hd⟩) / K Y - 1| ≤ C_du / (t : ℝ))
    (hdv_abs : |K (Y - step ⟨1, hd⟩) / K Y - 1| ≤ C_du / (t : ℝ))
    (hh_lo : cW / (2 * (t : ℝ)) ≤ h)
    (hq_i : ∀ i < b, |K (Y - (x_val i : ℤ) • step ⟨1, hd⟩) / K Y - 1| ≤ C_q / (t : ℝ))
    {pos : ℕ → Site d} (hpos0 : pos 0 = 0) (hpos1 : pos 1 = step ⟨1, hd⟩)
    (hpos2 : pos 2 = Y) (hpos3 : pos 3 = Y + step ⟨1, hd⟩)
    (hposX : ∀ i, pos (4 + i) = (x_val i : ℤ) • step ⟨1, hd⟩)
    (hh_eq : sPoly.eval (pairReadingK K pos) / pairReadingK K pos (0, 2) = h) :
    let μ := pairReadingK K pos
    let M : ℝ := (param.penalty : ℝ)
    M ^ 2 * (((μ (0, 3) / μ (0, 2) - 1) ^ 8 + (μ (1, 2) / μ (0, 2) - 1) ^ 8) /
      (sPoly.eval μ / μ (0, 2)) ^ 6) < β / 16 ∧
    M ^ 2 * ((∑ i ∈ Finset.range b, (μ (2, 4 + i) / μ (0, 2) - 1) ^ 4) /
      (sPoly.eval μ / μ (0, 2)) ^ 2) < β / 16 := by
  intro μ M
  let i₁ : Fin d := ⟨1, hd⟩
  have ht_ge1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have ht_pos : (0 : ℝ) < t := by linarith
  have ht_le_sq : (t : ℝ) ≤ (t : ℝ) ^ 2 := le_self_pow₀ ht_ge1 (by norm_num)
  have h5_duv : M ^ 2 * (((μ (0, 3) / μ (0, 2) - 1) ^ 8 + (μ (1, 2) / μ (0, 2) - 1) ^ 8) /
      (sPoly.eval μ / μ (0, 2)) ^ 6) < β / 16 := by
    rw [hh_eq]
    have hdu_eq : μ (0, 3) / μ (0, 2) - 1 = K (Y + step i₁) / K Y - 1 := by
      simp only [μ, pairReadingK, hpos0, hpos2, hpos3, sub_zero]; rfl
    have hdv_eq : μ (1, 2) / μ (0, 2) - 1 = K (Y - step i₁) / K Y - 1 := by
      simp only [μ, pairReadingK, hpos0, hpos1, hpos2, sub_zero]; rfl
    rw [hdu_eq, hdv_eq]
    have hnum : (K (Y + step i₁) / K Y - 1) ^ 8 + (K (Y - step i₁) / K Y - 1) ^ 8 ≤
        2 * C_du ^ 8 / (t : ℝ) ^ 8 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hdu_abs 8
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hdv_abs 8
      rw [Even.pow_abs (by decide : Even 8)] at h1 h2
      exact (add_le_add h1 h2).trans_eq (by rw [← two_mul, div_pow, mul_div_assoc])
    have hden : (cW / 2) ^ 6 / (t : ℝ) ^ 6 ≤ h ^ 6 := by
      have hden_eq : (cW / 2) ^ 6 / (t : ℝ) ^ 6 = (cW / (2 * (t : ℝ))) ^ 6 := by ring
      rw [hden_eq]; exact pow_le_pow_left₀ (by positivity) hh_lo 6
    have hle : M ^ 2 * (((K (Y + step i₁) / K Y - 1) ^ 8 + (K (Y - step i₁) / K Y - 1) ^ 8) /
        h ^ 6) ≤ M ^ 2 * (2 * C_du ^ 8) / ((cW / 2) ^ 6 * (t : ℝ)) := by
      calc _ ≤ M ^ 2 * ((2 * C_du ^ 8 / (t : ℝ) ^ 8) / ((cW / 2) ^ 6 / (t : ℝ) ^ 6)) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum (by positivity) hden)
              (sq_nonneg _)
        _ = M ^ 2 * (2 * C_du ^ 8) / ((cW / 2) ^ 6 * (t : ℝ) ^ 2) := by
            field_simp [ht_pos.ne', hcW_pos.ne']
        _ ≤ M ^ 2 * (2 * C_du ^ 8) / ((cW / 2) ^ 6 * (t : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left ht_le_sq (by positivity))
    rw [div_lt_iff₀ (by positivity)] at ht_duv
    have hlt : M ^ 2 * (2 * C_du ^ 8) / ((cW / 2) ^ 6 * (t : ℝ)) < β / 16 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 16)]
      have hcomm : (cW / 2) ^ 6 * β * (t : ℝ) = β * ((cW / 2) ^ 6 * (t : ℝ)) := by ring
      linarith only [ht_duv, hcomm]
    exact hle.trans_lt hlt
  have h6_x : M ^ 2 * ((∑ i ∈ Finset.range b, (μ (2, 4 + i) / μ (0, 2) - 1) ^ 4) /
      (sPoly.eval μ / μ (0, 2)) ^ 2) < β / 16 := by
    rw [hh_eq]
    have hsum : ∑ i ∈ Finset.range b, (μ (2, 4 + i) / μ (0, 2) - 1) ^ 4 ≤
        (b : ℝ) * (C_q / (t : ℝ)) ^ 4 := by
      calc ∑ i ∈ Finset.range b, (μ (2, 4 + i) / μ (0, 2) - 1) ^ 4
          ≤ ∑ _i ∈ Finset.range b, (C_q / (t : ℝ)) ^ 4 := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hib : i < b := Finset.mem_range.1 hi
            have hqi_eq : μ (2, 4 + i) / μ (0, 2) - 1 =
                K (Y - (x_val i : ℤ) • step i₁) / K Y - 1 := by
              have hneg : (x_val i : ℤ) • step i₁ - Y = -(Y - (x_val i : ℤ) • step i₁) := by abel
              simp only [μ, pairReadingK, hpos0, hpos2, hposX, sub_zero]
              rw [hneg, E.kernel_neg]
            rw [hqi_eq, ← Even.pow_abs (by decide : Even 4)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hq_i i hib) 4
        _ = (b : ℝ) * (C_q / (t : ℝ)) ^ 4 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hden : (cW / 2) ^ 2 / (t : ℝ) ^ 2 ≤ h ^ 2 := by
      have hden_eq : (cW / 2) ^ 2 / (t : ℝ) ^ 2 = (cW / (2 * (t : ℝ))) ^ 2 := by ring
      rw [hden_eq]; exact pow_le_pow_left₀ (by positivity) hh_lo 2
    have hle : M ^ 2 * ((∑ i ∈ Finset.range b, (μ (2, 4 + i) / μ (0, 2) - 1) ^ 4) / h ^ 2) ≤
        M ^ 2 * (b : ℝ) * C_q ^ 4 / ((cW / 2) ^ 2 * (t : ℝ)) := by
      calc _ ≤ M ^ 2 * (((b : ℝ) * (C_q / (t : ℝ)) ^ 4) / ((cW / 2) ^ 2 / (t : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hsum (by positivity) hden)
              (sq_nonneg _)
        _ = M ^ 2 * (b : ℝ) * C_q ^ 4 / ((cW / 2) ^ 2 * (t : ℝ) ^ 2) := by
            field_simp [ht_pos.ne', hcW_pos.ne']
        _ ≤ M ^ 2 * (b : ℝ) * C_q ^ 4 / ((cW / 2) ^ 2 * (t : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left ht_le_sq (by positivity))
    rw [div_lt_iff₀ (by positivity)] at ht_x
    have hlt : M ^ 2 * (b : ℝ) * C_q ^ 4 / ((cW / 2) ^ 2 * (t : ℝ)) < β / 16 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 16)]
      have hcomm : (cW / 2) ^ 2 * β * (t : ℝ) = β * ((cW / 2) ^ 2 * (t : ℝ)) := by ring
      linarith only [ht_x, hcomm]
    exact hle.trans_lt hlt
  exact ⟨h5_duv, h6_x⟩

end Percolation.Lattice.MixedRuler
