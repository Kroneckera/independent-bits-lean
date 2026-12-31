/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.Norm.AxisDerivatives
public import Percolation.Undecidability.Lattice.FixedBias.MixedRuler.Arithmetic

/-!
# Readings at an axial witness

Outline: `GUIDE.md` §10.17. Place the unknowns along one axis and move the probe far out
on a second axis. Telescoping the transverse ratios bounds the changes due to moving a mark.
The normalized differences recover the prescribed marks and the offset of the probe.
-/

@[expose] public section

namespace Percolation.Lattice.MixedRuler

variable {d : ℕ} {K : Site d → ℝ}

/-- A product of factors within `δ` of one, with `δ ≤ 1`, is within `(2^m - 1)δ` of one. -/
private theorem abs_prod_sub_one_le {m : ℕ} {u : ℕ → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hu : ∀ j < m, |u j - 1| ≤ δ) :
    |∏ j ∈ Finset.range m, u j - 1| ≤ ((2 : ℝ) ^ m - 1) * δ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ]
    set P := ∏ j ∈ Finset.range m, u j
    have hP : |P - 1| ≤ ((2 : ℝ) ^ m - 1) * δ := ih fun j hj => hu j (Nat.lt_succ_of_lt hj)
    have hum : |u m - 1| ≤ δ := hu m (Nat.lt_succ_self m)
    have hum_abs : |u m| ≤ 2 := by
      have h1 := abs_sub_abs_le_abs_sub (u m) 1
      rw [abs_one] at h1; linarith
    have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hsplit : P * u m - 1 = (P - 1) * u m + (u m - 1) := by ring
    rw [hsplit]
    calc |(P - 1) * u m + (u m - 1)|
        ≤ |(P - 1) * u m| + |u m - 1| := abs_add_le _ _
      _ = |P - 1| * |u m| + |u m - 1| := by rw [abs_mul]
      _ ≤ (((2 : ℝ) ^ m - 1) * δ) * 2 + δ :=
          add_le_add (mul_le_mul hP hum_abs (abs_nonneg _) (mul_nonneg (by linarith) hδ0)) hum
      _ = ((2 : ℝ) ^ (m + 1) - 1) * δ := by rw [pow_succ]; ring

/-- Convert a lower bound on the ratio of the two products to a reward margin. -/
private theorem reward_gt_of_ratio_ge {P P' ρ E₀ : ℝ} (hP : 0 < P) (hP' : 0 < P')
    (hρ : 0 < ρ) (hρE : ρ < E₀) (hratio : E₀ * P ≤ P') :
    (E₀ - ρ) / (2 * (E₀ + 1)) < (P' - ρ * P) / (P + P') := by
  have hE0 : 0 < E₀ := hρ.trans hρE
  have h2β : (E₀ - ρ) / (E₀ + 1) ≤ (P' - ρ * P) / (P + P') := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hdiff : (P' - ρ * P) * (E₀ + 1) - (E₀ - ρ) * (P + P') = (P' - E₀ * P) * (1 + ρ) := by
      ring
    have hnn : 0 ≤ (P' - E₀ * P) * (1 + ρ) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hβ_pos : 0 < (E₀ - ρ) / (2 * (E₀ + 1)) := by positivity
  have htwice : (E₀ - ρ) / (E₀ + 1) = 2 * ((E₀ - ρ) / (2 * (E₀ + 1))) := by
    field_simp [(by linarith : E₀ + 1 ≠ 0)]
  linarith

/-- The longitudinal coordinate determines the sup-norm of the witness probe. -/
theorem supNorm_probe {i₀ i₁ : Fin d} (hi : i₀ ≠ i₁) {x t : ℕ} (hx : x ≤ t) :
    supNorm ((t : ℤ) • step i₀ - (x : ℤ) • step i₁) = t := by
  refine le_antisymm (supNorm_le_iff.2 fun j => ?_) ?_
  · by_cases hj : j = i₀
    · subst j; simp [step_of_ne hi]
    · by_cases hj' : j = i₁
      · subst j; simp [step_of_ne hi.symm, hx]
      · simp [step_of_ne hj, step_of_ne hj']
  · simpa [step_of_ne hi] using
      natAbs_le_supNorm ((t : ℤ) • step i₀ - (x : ℤ) • step i₁) i₀

/-- The rescaled diagonal curvature of the probe is bounded by the kernel scale. -/
theorem abs_probe_curvature_le (E : KernelExpansion d K) {Y : Site d} {t : ℕ}
    (ht : (0 : ℝ) < t) (hY : supNorm Y = t) (i : Fin d) :
    |(t : ℝ) * iteratedFDeriv ℝ 2 E.norm (siteVec Y) ![Pi.single i 1, Pi.single i 1]| ≤
      E.scale := by
  have hn : ‖siteVec Y‖ = (t : ℝ) := by rw [norm_siteVec, hY]
  have h := norm_iteratedFDeriv_two_apply_le
    (E.norm_hessian_le (norm_pos_iff.mp (ht.trans_eq hn.symm))) (Pi.single i 1) (Pi.single i 1)
  rw [hn, Pi.norm_single, norm_one, mul_one, mul_one] at h
  rw [abs_mul, abs_of_pos ht]
  exact (le_div_iff₀' ht).mp h

private theorem telescoping_ratio_bound (E : KernelExpansion d K) {i₀ i₁ : Fin d} (hi01 : i₀ ≠ i₁)
    {x0 m t : ℕ} {B_w C₂_w : ℝ} (hB_w : 1 ≤ B_w) (hC₂_w : 2 ≤ C₂_w)
    (h3step : TransverseBound E B_w C₂_w)
    (ht1 : 1 ≤ t) (ht_x0 : x0 ≤ t) (ht_C₂ : C₂_w ≤ (t : ℝ))
    (hx0_B : (x0 : ℝ) ≤ B_w) (hm_B : (m : ℝ) ≤ B_w)
    (hδ1 : (E.scale * ((x0 : ℝ) + (m : ℝ) + 1) + C₂_w * (1 + (m : ℝ)) ^ 2) / (t : ℝ) ≤ 1) :
    let Y : Site d := (t : ℤ) • step i₀ - (x0 : ℤ) • step i₁
    let C_step1 : ℝ := E.scale * ((x0 : ℝ) + (m : ℝ) + 1) + C₂_w * (1 + (m : ℝ)) ^ 2
    |K (Y - (m : ℤ) • step i₁) / K Y - 1| ≤ ((2 : ℝ) ^ m - 1) * (C_step1 / (t : ℝ)) := by
  intro Y C_step1
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
  have ht_ge1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hY_sup : supNorm Y = t := supNorm_probe hi01 ht_x0
  have hY_i1 : Y i₁ = -(x0 : ℤ) := by simp [Y, step_of_ne hi01.symm]
  have htele : K (Y - (m : ℤ) • step i₁) / K Y =
      ∏ j ∈ Finset.range m,
        (K (Y - ((j + 1 : ℕ) : ℤ) • step i₁) / K (Y - (j : ℤ) • step i₁)) := by
    clear hm_B hδ1
    induction m with
    | zero => simp [(E.pos Y).ne']
    | succ k ih =>
      rw [Finset.prod_range_succ, ← ih]
      field_simp [(E.pos _).ne']
  rw [htele]
  have hδ0 : 0 ≤ C_step1 / (t : ℝ) :=
    div_nonneg (add_nonneg (mul_nonneg E.scale_pos.le (by positivity)) (by positivity)) ht_pos.le
  refine abs_prod_sub_one_le hδ0 hδ1 fun j hj => ?_
  set V : Site d := (j : ℤ) • step i₁
  have hV_sup : supNorm V = j := by
    simp only [V]; rw [supNorm_zsmul, supNorm_step, mul_one, Int.natAbs_natCast]
  have hlog_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg ht_ge1
  have hV_le : (supNorm V : ℝ) ≤ B_w * (1 + Real.log (supNorm Y : ℝ)) := by
    rw [hV_sup, hY_sup]
    have hj_le : (j : ℝ) ≤ B_w := le_trans (by exact_mod_cast hj.le) hm_B
    have : B_w ≤ B_w * (1 + Real.log (t : ℝ)) := le_mul_of_one_le_right (by linarith) (by linarith)
    linarith
  have hYi1_le : |(Y i₁ : ℝ)| ≤ B_w * (supNorm Y : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hY_i1, hY_sup, Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact hx0_B.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow ht_ge1 (by norm_num)))
  have h3 := h3step i₁ (-1) Y V (by rwa [hY_sup]) hYi1_le hV_le
  set W := (t : ℝ) * iteratedFDeriv ℝ 2 E.norm (siteVec Y) ![Pi.single i₁ 1, Pi.single i₁ 1]
  have hW_abs : |W| ≤ E.scale := abs_probe_curvature_le E ht_pos hY_sup i₁
  have hshift : Y - ((j + 1 : ℕ) : ℤ) • step i₁ = Y - V + (-1 : ℤ) • step i₁ := by
    ext k; simp only [V, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  have hcoord : ((-1 : ℤ) : ℝ) * (((Y - V) i₁ : ℤ) : ℝ) + 1 / 2 = (x0 : ℝ) + (j : ℝ) + 1 / 2 := by
    simp only [V, Pi.sub_apply, hY_i1, Pi.smul_apply, step_self, smul_eq_mul, mul_one]
    push_cast; ring
  rw [hshift]
  have hW : W / (t : ℝ) = iteratedFDeriv ℝ 2 E.norm (siteVec Y)
      ![Pi.single i₁ 1, Pi.single i₁ 1] := mul_div_cancel_left₀ _ ht_pos.ne'
  rw [hY_sup, hV_sup, Units.smul_def, Units.val_neg, Units.val_one, hcoord, ← hW] at h3
  have ht_le32 : (t : ℝ) ≤ (t : ℝ) ^ (3 / 2 : ℝ) :=
    Real.self_le_rpow_of_one_le ht_ge1 (by norm_num)
  have hj_le_m : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj.le
  have hterm1 : |W / (t : ℝ) * ((x0 : ℝ) + (j : ℝ) + 1 / 2)| ≤
      E.scale * ((x0 : ℝ) + (m : ℝ) + 1) / (t : ℝ) := by
    rw [abs_mul, abs_div, abs_of_pos ht_pos,
      abs_of_pos (by positivity : 0 < (x0 : ℝ) + (j : ℝ) + 1 / 2)]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hW_abs (by linarith) (by positivity) E.scale_pos.le) ht_pos.le
  have hterm2 : C₂_w * (1 + (j : ℝ)) ^ 2 / (t : ℝ) ^ (3 / 2 : ℝ) ≤
      C₂_w * (1 + (m : ℝ)) ^ 2 / (t : ℝ) := by
    refine (div_le_div_of_nonneg_left (by positivity) ht_pos ht_le32).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by linarith))
      ht_pos.le
  have htri := abs_sub_abs_le_abs_sub
    (K (Y - V + (-1 : ℤ) • step i₁) / K (Y - V) - 1)
    (-(W / (t : ℝ) * ((x0 : ℝ) + (j : ℝ) + 1 / 2)))
  rw [sub_neg_eq_add, abs_neg] at htri
  have hsplit_C : C_step1 / (t : ℝ) =
      E.scale * ((x0 : ℝ) + (m : ℝ) + 1) / (t : ℝ) + C₂_w * (1 + (m : ℝ)) ^ 2 / (t : ℝ) := by
    simp only [C_step1]; ring
  linarith only [htri, h3, hterm1, hterm2, hsplit_C]

/-- A sufficiently distant family of positive axial marks earns a positive margin. -/
theorem witness_reward_gt (hd : 2 ≤ d) (E : KernelExpansion d K) {b N₀ : ℕ}
    (hb : 1 ≤ b) {C₀ ρ : ℝ} (hC₀_pos : 0 < C₀) (hN₀_C₀ : C₀ ≤ (N₀ : ℝ))
    (hN₀_lam : C₀ / (N₀ : ℝ) ≤ E.norm (Pi.single ⟨0, Nat.lt_of_succ_lt hd⟩ 1) / (8 * (b : ℝ)))
    (hscale : StepScale E C₀)
    (hρ_pos : 0 < ρ)
    (hρ_hi : ρ < Real.exp (((b : ℝ) - 1 / 8) * E.norm (Pi.single ⟨0, Nat.lt_of_succ_lt hd⟩ 1)))
    {x_val : ℕ → ℕ} (hx_ge : ∀ i < b, N₀ ≤ x_val i) :
    let i₀ : Fin d := ⟨0, Nat.lt_of_succ_lt hd⟩
    let i₁ : Fin d := ⟨1, hd⟩
    let lam : ℝ := E.norm (Pi.single i₀ 1)
    let E₀ : ℝ := Real.exp (((b : ℝ) - 1 / 8) * lam)
    let P : ℝ := ∏ i ∈ Finset.range b, K ((x_val i : ℤ) • step i₁)
    let P' : ℝ := ∏ i ∈ Finset.range b, K ((x_val i : ℤ) • step i₁ - step i₁)
    (E₀ - ρ) / (2 * (E₀ + 1)) < (P' - ρ * P) / (P + P') := by
  intro i₀ i₁ lam E₀ P P'
  have hlam : 0 < lam := E.norm_single_pos i₀
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hN₀_pos : (0 : ℝ) < N₀ := hC₀_pos.trans_le hN₀_C₀
  have hP_pos : 0 < P := Finset.prod_pos fun _ _ => E.pos _
  have hP'_pos : 0 < P' := Finset.prod_pos fun _ _ => E.pos _
  have hfactor : ∀ i < b, lam - lam / (8 * (b : ℝ)) ≤
      Real.log (K ((x_val i : ℤ) • step i₁ - step i₁) /
        K ((x_val i : ℤ) • step i₁)) := fun i hi => by
    set Xi : Site d := (x_val i : ℤ) • step i₁
    have hXi_sup : supNorm Xi = x_val i := by
      simp only [Xi]; rw [supNorm_zsmul, supNorm_step, mul_one, Int.natAbs_natCast]
    have hxi_ge : (N₀ : ℝ) ≤ (x_val i : ℝ) := by exact_mod_cast hx_ge i hi
    have hxi_pos : (0 : ℝ) < x_val i := hN₀_pos.trans_le hxi_ge
    have h1 := hscale.abs_log_reward_le hN₀_C₀ hN₀_lam i₁ 1 (x := Xi) (by rwa [hXi_sup])
    have hcast_Xi : siteVec Xi = (x_val i : ℝ) • Pi.single i₁ 1 := by
      ext j; by_cases hj : j = i₁ <;> simp [Xi, hj, step_apply]
    rw [hcast_Xi, E.fderiv_norm_smul hxi_pos, Units.val_one, Int.cast_one, one_smul,
      one_smul, E.fderiv_norm_single_apply, Pi.single_eq_same, mul_one,
      E.norm_single_eq i₁ i₀] at h1
    linarith only [(abs_le.mp h1).1]
  have hlog_ge : ((b : ℝ) - 1 / 8) * lam ≤ Real.log (P' / P) := by
    rw [show P' / P = ∏ i ∈ Finset.range b,
        (K ((x_val i : ℤ) • step i₁ - step i₁) / K ((x_val i : ℤ) • step i₁)) from by
      rw [Finset.prod_div_distrib],
      Real.log_prod fun _ _ => (div_pos (E.pos _) (E.pos _)).ne']
    calc ((b : ℝ) - 1 / 8) * lam = (b : ℝ) * (lam - lam / (8 * (b : ℝ))) := by
          field_simp [hb_pos.ne']
      _ = ∑ _i ∈ Finset.range b, (lam - lam / (8 * (b : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range b,
          Real.log (K ((x_val i : ℤ) • step i₁ - step i₁) / K ((x_val i : ℤ) • step i₁)) :=
          Finset.sum_le_sum fun i hi => hfactor i (Finset.mem_range.1 hi)
  have hratio : E₀ * P ≤ P' := by
    rw [← le_div_iff₀ hP_pos, ← Real.exp_log (div_pos hP'_pos hP_pos)]
    exact Real.exp_le_exp.2 hlog_ge
  exact reward_gt_of_ratio_ge hP_pos hP'_pos hρ_pos hρ_hi hratio

/-- The common curvature cancels from both normalized readings at the witness. -/
private theorem witness_reading_bounds (E : KernelExpansion d K) {i₀ i₁ : Fin d} (hi01 : i₀ ≠ i₁)
    {b x0 t : ℕ} {x_val : ℕ → ℕ} {cW CW C₁ C₂_w C_du C_q h : ℝ}
    (hcW_pos : 0 < cW) (hcW_le : cW ≤ CW) (hC₁2 : 2 ≤ C₁) (hC₂_w : 2 ≤ C₂_w)
    (hCq_nn : 0 ≤ C_q) (ht1 : 1 ≤ t)
    (hh_lo : cW / (2 * (t : ℝ)) ≤ h)
    (hW_hi : (t : ℝ) * iteratedFDeriv ℝ 2 E.norm
      (fun j => ((((t : ℤ) • step i₀ - (x0 : ℤ) • step i₁ : Site d) j : ℤ) : ℝ))
      ![Pi.single i₁ 1, Pi.single i₁ 1] ≤ CW)
    (hh_diff : |h - (t : ℝ) * iteratedFDeriv ℝ 2 E.norm
      (fun j => ((((t : ℤ) • step i₀ - (x0 : ℤ) • step i₁ : Site d) j : ℤ) : ℝ))
      ![Pi.single i₁ 1, Pi.single i₁ 1] / (t : ℝ)| ≤ C₁ * C_du ^ 2 / (t : ℝ) ^ 2)
    (h3_zero : let Y : Site d := (t : ℤ) • step i₀ - (x0 : ℤ) • step i₁
      let W : ℝ := (t : ℝ) * iteratedFDeriv ℝ 2 E.norm (siteVec Y)
        ![Pi.single i₁ 1, Pi.single i₁ 1]
      |(K (Y + step i₁) / K Y - 1) + (W / (t : ℝ)) * (-(x0 : ℝ) + 1 / 2)| ≤
        C₂_w / (t : ℝ) ^ (3 / 2 : ℝ))
    (h3_i : ∀ i < b, let Y : Site d := (t : ℤ) • step i₀ - (x0 : ℤ) • step i₁
      let W : ℝ := (t : ℝ) * iteratedFDeriv ℝ 2 E.norm (siteVec Y)
        ![Pi.single i₁ 1, Pi.single i₁ 1]
      |(K (Y - (x_val i : ℤ) • step i₁ + step i₁) / K (Y - (x_val i : ℤ) • step i₁) - 1) +
          (W / (t : ℝ)) * (-(x0 : ℝ) - (x_val i : ℝ) + 1 / 2)| ≤
        C₂_w * (1 + (x_val i : ℝ)) ^ 2 / (t : ℝ) ^ (3 / 2 : ℝ))
    (hq_i : ∀ i < b, let Y : Site d := (t : ℤ) • step i₀ - (x0 : ℤ) • step i₁
      |K (Y - (x_val i : ℤ) • step i₁) / K Y - 1| ≤ C_q / (t : ℝ))
    {X_max : ℕ} (hx0_le : x0 ≤ X_max) (hxi_le : ∀ i < b, x_val i ≤ X_max) :
    let Y : Site d := (t : ℤ) • step i₀ - (x0 : ℤ) • step i₁
    let r0 : ℝ := 1 / 2 + (K (Y + step i₁) - K Y) / (K Y * h)
    let r : ℕ → ℝ := fun i =>
      (K (Y - (x_val i : ℤ) • step i₁ + step i₁) - K (Y - (x_val i : ℤ) • step i₁) -
        K (Y + step i₁) + K Y) / (K Y * h)
    let C_rw : ℝ := (2 / cW) * (C₂_w * (1 + (X_max : ℝ)) ^ 2 + C₂_w +
      C₁ * C_du ^ 2 * ((X_max : ℝ) + 1) +
      C_q * (CW * (2 * (X_max : ℝ) + 1) + C₂_w * (1 + (X_max : ℝ)) ^ 2))
    |r0 - (x0 : ℝ)| ≤ C_rw / (t : ℝ) ^ (1 / 2 : ℝ) ∧
    (∀ i < b, |r i - (x_val i : ℝ)| ≤ C_rw / (t : ℝ) ^ (1 / 2 : ℝ)) := by
  intro Y r0 r C_rw
  set tr : ℝ := (t : ℝ)
  set W : ℝ := tr * iteratedFDeriv ℝ 2 E.norm (siteVec Y) ![Pi.single i₁ 1, Pi.single i₁ 1]
  set du : ℝ := K (Y + step i₁) / K Y - 1
  have ht_ge1 : 1 ≤ tr := by change (1 : ℝ) ≤ (t : ℝ); exact_mod_cast ht1
  have ht_pos : 0 < tr := by linarith
  have hCW : 0 < CW := hcW_pos.trans_le hcW_le
  have hh_pos : 0 < h := lt_of_lt_of_le (by positivity) hh_lo
  have hX_nn : 0 ≤ (X_max : ℝ) := Nat.cast_nonneg _
  have hx0_r : (x0 : ℝ) ≤ (X_max : ℝ) := by exact_mod_cast hx0_le
  have ht32_le2 : tr ^ (3 / 2 : ℝ) ≤ tr ^ 2 := by
    rw [← Real.rpow_natCast tr 2]
    exact Real.rpow_le_rpow_of_exponent_le ht_ge1 (by norm_num)
  have ht1_le32 : tr ≤ tr ^ (3 / 2 : ℝ) := Real.self_le_rpow_of_one_le ht_ge1 (by norm_num)
  have ht32_eq : tr ^ (3 / 2 : ℝ) = tr * tr ^ (1 / 2 : ℝ) := by
    rw [show tr * tr ^ (1 / 2 : ℝ) = tr ^ (1 : ℝ) * tr ^ (1 / 2 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add ht_pos]; norm_num
  have hW_nn : 0 ≤ W := by
    have hne : siteVec Y ≠ 0 := by
      intro h0
      have h : (Y i₀ : ℝ) = 0 := congrFun h0 i₀
      simp [Y, step_of_ne hi01, (show 0 < t from ht1).ne'] at h
    exact mul_nonneg ht_pos.le (E.norm_hessian_nonneg hne _)
  set C_num : ℝ := C₂_w * (1 + (X_max : ℝ)) ^ 2 + C₂_w + C₁ * C_du ^ 2 * ((X_max : ℝ) + 1) +
    C_q * (CW * (2 * (X_max : ℝ) + 1) + C₂_w * (1 + (X_max : ℝ)) ^ 2)
  have hr0 : |r0 - (x0 : ℝ)| ≤ C_rw / tr ^ (1 / 2 : ℝ) := by
    have hdiff : r0 - (x0 : ℝ) = ((du + (W / tr) * (-(x0 : ℝ) + 1 / 2)) +
        (h - W / tr) * (-(x0 : ℝ) + 1 / 2)) / h := by
      simp only [r0, du]; field_simp [(E.pos Y).ne', hh_pos.ne']; ring
    have hcoeff : |-(x0 : ℝ) + 1 / 2| ≤ (X_max : ℝ) + 1 := by
      have hx0_nn : (0 : ℝ) ≤ (x0 : ℝ) := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith only [hx0_r, hx0_nn, hX_nn]
    have ht2 : |(h - W / tr) * (-(x0 : ℝ) + 1 / 2)| ≤
        C₁ * C_du ^ 2 * ((X_max : ℝ) + 1) / tr ^ (3 / 2 : ℝ) := by
      rw [abs_mul]
      calc |h - W / tr| * |-(x0 : ℝ) + 1 / 2|
          ≤ (C₁ * C_du ^ 2 / tr ^ 2) * ((X_max : ℝ) + 1) :=
            mul_le_mul hh_diff hcoeff (abs_nonneg _) (by positivity)
        _ = C₁ * C_du ^ 2 * ((X_max : ℝ) + 1) / tr ^ 2 := by ring
        _ ≤ C₁ * C_du ^ 2 * ((X_max : ℝ) + 1) / tr ^ (3 / 2 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos ht_pos _) ht32_le2
    have hnum : |(du + (W / tr) * (-(x0 : ℝ) + 1 / 2)) + (h - W / tr) * (-(x0 : ℝ) + 1 / 2)| ≤
        C_num / tr ^ (3 / 2 : ℝ) := by
      have hsub : C₂_w + C₁ * C_du ^ 2 * ((X_max : ℝ) + 1) ≤ C_num := by
        have hp1 : 0 ≤ C₂_w * (1 + (X_max : ℝ)) ^ 2 := by positivity
        have hp2 : 0 ≤ C_q * (CW * (2 * (X_max : ℝ) + 1) + C₂_w * (1 + (X_max : ℝ)) ^ 2) := by
          positivity
        simp only [C_num]; linarith only [hp1, hp2]
      calc _ ≤ |du + (W / tr) * (-(x0 : ℝ) + 1 / 2)| + |(h - W / tr) * (-(x0 : ℝ) + 1 / 2)| :=
            abs_add_le _ _
        _ ≤ (C₂_w + C₁ * C_du ^ 2 * ((X_max : ℝ) + 1)) / tr ^ (3 / 2 : ℝ) := by
            rw [add_div]; exact add_le_add h3_zero ht2
        _ ≤ C_num / tr ^ (3 / 2 : ℝ) :=
            div_le_div_of_nonneg_right hsub (Real.rpow_nonneg ht_pos.le _)
    rw [hdiff, abs_div, abs_of_pos hh_pos]
    calc _ / h ≤ (C_num / tr ^ (3 / 2 : ℝ)) / (cW / (2 * tr)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hh_lo
      _ = C_rw / tr ^ (1 / 2 : ℝ) := by
          simp only [C_rw, C_num]; rw [ht32_eq]
          field_simp [hcW_pos.ne', ht_pos.ne', (Real.rpow_pos_of_pos ht_pos _).ne']
  refine ⟨hr0, fun i hi => ?_⟩
  set Di : ℝ := K (Y - (x_val i : ℤ) • step i₁ + step i₁) / K (Y - (x_val i : ℤ) • step i₁) - 1
  set qi : ℝ := K (Y - (x_val i : ℤ) • step i₁) / K Y
  have hxi_r : (x_val i : ℝ) ≤ (X_max : ℝ) := by exact_mod_cast hxi_le i hi
  have hdiff_i : r i - (x_val i : ℝ) =
      ((Di + (W / tr) * (-(x0 : ℝ) - (x_val i : ℝ) + 1 / 2)) -
        (du + (W / tr) * (-(x0 : ℝ) + 1 / 2)) - (h - W / tr) * (x_val i : ℝ) + (qi - 1) * Di) /
        h := by
    have hri_eq : r i = (qi * Di - du) / h := by
      simp only [r, qi, Di, du]; field_simp [(E.pos Y).ne', (E.pos _).ne', hh_pos.ne']; ring
    rw [hri_eq]; field_simp [hh_pos.ne']; ring
  have ht1 : |Di + (W / tr) * (-(x0 : ℝ) - (x_val i : ℝ) + 1 / 2)| ≤
      C₂_w * (1 + (X_max : ℝ)) ^ 2 / tr ^ (3 / 2 : ℝ) :=
    (h3_i i hi).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [hxi_r]) 2)
        (by linarith only [hC₂_w]))
      (Real.rpow_nonneg ht_pos.le _))
  have ht3 : |(h - W / tr) * (x_val i : ℝ)| ≤
      C₁ * C_du ^ 2 * ((X_max : ℝ) + 1) / tr ^ (3 / 2 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (x_val i : ℝ) from Nat.cast_nonneg _)]
    calc |h - W / tr| * (x_val i : ℝ) ≤ (C₁ * C_du ^ 2 / tr ^ 2) * ((X_max : ℝ) + 1) :=
          mul_le_mul hh_diff (by linarith only [hxi_r]) (Nat.cast_nonneg _) (by positivity)
      _ = C₁ * C_du ^ 2 * ((X_max : ℝ) + 1) / tr ^ 2 := by ring
      _ ≤ C₁ * C_du ^ 2 * ((X_max : ℝ) + 1) / tr ^ (3 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos ht_pos _) ht32_le2
  have hDi_abs : |Di| ≤ (CW * (2 * (X_max : ℝ) + 1) + C₂_w * (1 + (X_max : ℝ)) ^ 2) / tr := by
    have hcoeff : |-(x0 : ℝ) - (x_val i : ℝ) + 1 / 2| ≤ 2 * (X_max : ℝ) + 1 := by
      have hx0_nn : (0 : ℝ) ≤ (x0 : ℝ) := Nat.cast_nonneg _
      have hxi_nn : (0 : ℝ) ≤ (x_val i : ℝ) := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith only [hx0_r, hxi_r, hx0_nn, hxi_nn, hX_nn]
    have ha : |Di + (W / tr) * (-(x0 : ℝ) - (x_val i : ℝ) + 1 / 2)| ≤
        C₂_w * (1 + (X_max : ℝ)) ^ 2 / tr :=
      ht1.trans (div_le_div_of_nonneg_left (by positivity) ht_pos ht1_le32)
    have hb : |(W / tr) * (-(x0 : ℝ) - (x_val i : ℝ) + 1 / 2)| ≤
        CW * (2 * (X_max : ℝ) + 1) / tr := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hW_nn ht_pos.le)]
      calc W / tr * |-(x0 : ℝ) - (x_val i : ℝ) + 1 / 2|
          ≤ (CW / tr) * (2 * (X_max : ℝ) + 1) :=
            mul_le_mul (div_le_div_of_nonneg_right hW_hi ht_pos.le) hcoeff (abs_nonneg _)
              (div_nonneg hCW.le ht_pos.le)
        _ = CW * (2 * (X_max : ℝ) + 1) / tr := by ring
    have hsum : (CW * (2 * (X_max : ℝ) + 1) + C₂_w * (1 + (X_max : ℝ)) ^ 2) / tr =
        C₂_w * (1 + (X_max : ℝ)) ^ 2 / tr + CW * (2 * (X_max : ℝ) + 1) / tr := by ring
    rw [show Di = (Di + (W / tr) * (-(x0 : ℝ) - (x_val i : ℝ) + 1 / 2)) -
      (W / tr) * (-(x0 : ℝ) - (x_val i : ℝ) + 1 / 2) by ring]
    linarith only [abs_sub (Di + (W / tr) * (-(x0 : ℝ) - (x_val i : ℝ) + 1 / 2))
      ((W / tr) * (-(x0 : ℝ) - (x_val i : ℝ) + 1 / 2)), ha, hb, hsum]
  have ht4 : |(qi - 1) * Di| ≤
      C_q * (CW * (2 * (X_max : ℝ) + 1) + C₂_w * (1 + (X_max : ℝ)) ^ 2) / tr ^ (3 / 2 : ℝ) := by
    rw [abs_mul]
    calc |qi - 1| * |Di|
        ≤ (C_q / tr) * ((CW * (2 * (X_max : ℝ) + 1) + C₂_w * (1 + (X_max : ℝ)) ^ 2) / tr) :=
          mul_le_mul (hq_i i hi) hDi_abs (abs_nonneg _) (by positivity)
      _ = C_q * (CW * (2 * (X_max : ℝ) + 1) + C₂_w * (1 + (X_max : ℝ)) ^ 2) / tr ^ 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos ht_pos _) ht32_le2
  have hnum_i : |(Di + (W / tr) * (-(x0 : ℝ) - (x_val i : ℝ) + 1 / 2)) -
      (du + (W / tr) * (-(x0 : ℝ) + 1 / 2)) - (h - W / tr) * (x_val i : ℝ) + (qi - 1) * Di| ≤
      C_num / tr ^ (3 / 2 : ℝ) := by
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add ht1 h3_zero)) ht3)) ht4).trans_eq ?_
    simp only [C_num, add_div]
  rw [hdiff_i, abs_div, abs_of_pos hh_pos]
  calc _ / h ≤ (C_num / tr ^ (3 / 2 : ℝ)) / (cW / (2 * tr)) :=
        div_le_div₀ (by positivity) hnum_i (by positivity) hh_lo
    _ = C_rw / tr ^ (1 / 2 : ℝ) := by
        simp only [C_rw, C_num]; rw [ht32_eq]
        field_simp [hcW_pos.ne', ht_pos.ne', (Real.rpow_pos_of_pos ht_pos _).ne']

/-- Control the ratios and normalized readings simultaneously for all witness marks. -/
theorem witness_q_and_reading_bounds (E : KernelExpansion d K) {i₀ i₁ : Fin d}
    (hi01 : i₀ ≠ i₁) {b x0 X_max t : ℕ} {x_val : ℕ → ℕ}
    {C₁ cW CW B_w C₂_w C_du C_step1 C_q C_rw h : ℝ}
    (hC₁2 : 2 ≤ C₁) (hcW_pos : 0 < cW) (hcW_le : cW ≤ CW) (hB_w : 1 ≤ B_w) (hC₂_w : 2 ≤ C₂_w)
    (h3step : TransverseBound E B_w C₂_w)
    (hx0_le : x0 ≤ X_max) (hxi_le : ∀ i < b, x_val i ≤ X_max) (hX_B : (X_max : ℝ) ≤ B_w)
    (hCstep1 : C_step1 = E.scale * ((x0 : ℝ) + (X_max : ℝ) + 1) + C₂_w * (1 + (X_max : ℝ)) ^ 2)
    (hCq : C_q = ((2 : ℝ) ^ X_max) * C_step1)
    (hCrw : C_rw = (2 / cW) * (C₂_w * (1 + (X_max : ℝ)) ^ 2 + C₂_w +
      C₁ * C_du ^ 2 * ((X_max : ℝ) + 1) +
      C_q * (CW * (2 * (X_max : ℝ) + 1) + C₂_w * (1 + (X_max : ℝ)) ^ 2)))
    (ht1 : 1 ≤ t) (ht_Xmax : X_max ≤ t) (ht_C₂ : C₂_w ≤ (t : ℝ)) (ht_step1 : C_step1 ≤ (t : ℝ))
    (hY_sup : supNorm ((t : ℤ) • step i₀ - (x0 : ℤ) • step i₁) = t)
    (hY_i1 : ((t : ℤ) • step i₀ - (x0 : ℤ) • step i₁) i₁ = -(x0 : ℤ))
    (hYi1_le : |((((t : ℤ) • step i₀ - (x0 : ℤ) • step i₁) i₁ : ℤ) : ℝ)| ≤
      B_w * (supNorm ((t : ℤ) • step i₀ - (x0 : ℤ) • step i₁) : ℝ) ^ (1 / 4 : ℝ))
    (hW_hi : (t : ℝ) * iteratedFDeriv ℝ 2 E.norm
      (fun j => ((((t : ℤ) • step i₀ - (x0 : ℤ) • step i₁ : Site d) j : ℤ) : ℝ))
      ![Pi.single i₁ 1, Pi.single i₁ 1] ≤ CW)
    (hh_lo : cW / (2 * (t : ℝ)) ≤ h)
    (hh_diff : |h - (t : ℝ) * iteratedFDeriv ℝ 2 E.norm
      (fun j => ((((t : ℤ) • step i₀ - (x0 : ℤ) • step i₁ : Site d) j : ℤ) : ℝ))
      ![Pi.single i₁ 1, Pi.single i₁ 1] / (t : ℝ)| ≤ C₁ * C_du ^ 2 / (t : ℝ) ^ 2)
    (h3_zero : let Y : Site d := (t : ℤ) • step i₀ - (x0 : ℤ) • step i₁
      let W : ℝ := (t : ℝ) * iteratedFDeriv ℝ 2 E.norm (siteVec Y)
        ![Pi.single i₁ 1, Pi.single i₁ 1]
      |(K (Y + step i₁) / K Y - 1) + (W / (t : ℝ)) * (-(x0 : ℝ) + 1 / 2)| ≤
        C₂_w / (t : ℝ) ^ (3 / 2 : ℝ)) :
    let Y : Site d := (t : ℤ) • step i₀ - (x0 : ℤ) • step i₁
    (∀ i < b, |K (Y - (x_val i : ℤ) • step i₁) / K Y - 1| ≤ C_q / (t : ℝ)) ∧
    |1 / 2 + (K (Y + step i₁) - K Y) / (K Y * h) - (x0 : ℝ)| ≤ C_rw / (t : ℝ) ^ (1 / 2 : ℝ) ∧
    (∀ i < b, |(K (Y - (x_val i : ℤ) • step i₁ + step i₁) - K (Y - (x_val i : ℤ) • step i₁) -
      K (Y + step i₁) + K Y) / (K Y * h) - (x_val i : ℝ)| ≤ C_rw / (t : ℝ) ^ (1 / 2 : ℝ)) := by
  intro Y
  have ht_ge1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have ht_pos : (0 : ℝ) < t := by linarith
  have hCstep1_pos : 0 < C_step1 := by rw [hCstep1]; have := E.scale_pos; positivity
  have hCq_pos : 0 < C_q := by rw [hCq]; positivity
  set W : ℝ := (t : ℝ) * iteratedFDeriv ℝ 2 E.norm (siteVec Y)
    ![Pi.single i₁ 1, Pi.single i₁ 1]
  have hq_i : ∀ i < b, |K (Y - (x_val i : ℤ) • step i₁) / K Y - 1| ≤ C_q / (t : ℝ) := fun i hi => by
    have hxi_r : (x_val i : ℝ) ≤ (X_max : ℝ) := by exact_mod_cast hxi_le i hi
    have hC_sub : E.scale * ((x0 : ℝ) + (x_val i : ℝ) + 1) + C₂_w * (1 + (x_val i : ℝ)) ^ 2 ≤
        C_step1 := by
      have h1 : E.scale * ((x0 : ℝ) + (x_val i : ℝ) + 1) ≤
          E.scale * ((x0 : ℝ) + (X_max : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) E.scale_pos.le
      have h2 : C₂_w * (1 + (x_val i : ℝ)) ^ 2 ≤ C₂_w * (1 + (X_max : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by linarith)
      rw [hCstep1]; linarith
    have hδ1 : (E.scale * ((x0 : ℝ) + (x_val i : ℝ) + 1) + C₂_w * (1 + (x_val i : ℝ)) ^ 2) /
        (t : ℝ) ≤ 1 := (div_le_one ht_pos).2 (hC_sub.trans ht_step1)
    have htele := telescoping_ratio_bound E hi01 hB_w hC₂_w h3step ht1 (hx0_le.trans ht_Xmax) ht_C₂
      ((by exact_mod_cast hx0_le : (x0 : ℝ) ≤ X_max).trans hX_B) (hxi_r.trans hX_B) hδ1
    refine htele.trans ?_
    have h2pow : (2 : ℝ) ^ (x_val i) - 1 ≤ (2 : ℝ) ^ X_max := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hxi_le i hi); linarith
    have hnum_nn : 0 ≤ (E.scale * ((x0 : ℝ) + (x_val i : ℝ) + 1) +
        C₂_w * (1 + (x_val i : ℝ)) ^ 2) / (t : ℝ) :=
      div_nonneg (add_nonneg (mul_nonneg E.scale_pos.le (by positivity)) (by positivity)) ht_pos.le
    calc ((2 : ℝ) ^ (x_val i) - 1) *
          ((E.scale * ((x0 : ℝ) + (x_val i : ℝ) + 1) + C₂_w * (1 + (x_val i : ℝ)) ^ 2) / (t : ℝ))
        ≤ (2 : ℝ) ^ X_max * (C_step1 / (t : ℝ)) :=
          mul_le_mul h2pow (div_le_div_of_nonneg_right hC_sub ht_pos.le) hnum_nn (by positivity)
      _ = C_q / (t : ℝ) := by rw [hCq]; ring
  have h3_i : ∀ i < b,
      |(K (Y - (x_val i : ℤ) • step i₁ + step i₁) / K (Y - (x_val i : ℤ) • step i₁) - 1) +
        (W / (t : ℝ)) * (-(x0 : ℝ) - (x_val i : ℝ) + 1 / 2)| ≤
        C₂_w * (1 + (x_val i : ℝ)) ^ 2 / (t : ℝ) ^ (3 / 2 : ℝ) := fun i hi => by
    set V : Site d := (x_val i : ℤ) • step i₁
    have hV_sup : supNorm V = x_val i := by
      simp only [V]; rw [supNorm_zsmul, supNorm_step, mul_one, Int.natAbs_natCast]
    have hV_le : (supNorm V : ℝ) ≤ B_w * (1 + Real.log (supNorm Y : ℝ)) := by
      rw [hV_sup, hY_sup]
      exact ((by exact_mod_cast hxi_le i hi : (x_val i : ℝ) ≤ X_max).trans hX_B).trans
        (le_mul_of_one_le_right (by linarith) (by linarith [Real.log_nonneg ht_ge1]))
    have h0 := h3step i₁ 1 Y V (by rwa [hY_sup]) hYi1_le hV_le
    have hcoord : ((1 : ℤ) : ℝ) * (((Y - V) i₁ : ℤ) : ℝ) + 1 / 2 =
        -(x0 : ℝ) - (x_val i : ℝ) + 1 / 2 := by
      simp only [V, Y, Pi.sub_apply, hY_i1, Pi.smul_apply, step_self, smul_eq_mul, mul_one]
      push_cast; ring
    rw [hY_sup, hV_sup, Units.val_one, hcoord] at h0
    simpa only [V, W, mul_div_cancel_left₀ _ ht_pos.ne', one_smul] using h0
  obtain ⟨hr0_err, hri_err⟩ := witness_reading_bounds E hi01 hcW_pos hcW_le hC₁2 hC₂_w
    hCq_pos.le ht1 hh_lo hW_hi hh_diff h3_zero h3_i hq_i hx0_le hxi_le
  rw [← hCrw] at hr0_err hri_err
  exact ⟨hq_i, hr0_err, hri_err⟩

end Percolation.Lattice.MixedRuler
