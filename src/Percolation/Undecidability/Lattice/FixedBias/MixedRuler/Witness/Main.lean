/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.Equation
public import Percolation.Undecidability.Lattice.FixedBias.MixedRuler.Witness.Penalty

/-!
# A negative placement from a positive root

Outline: `GUIDE.md` §10.17. The marks encode the root with the congruence offsets. Taking
the transverse distance sufficiently large makes the reward dominate all penalties.
-/

@[expose] public section

open PosetLaws

namespace Percolation.Lattice.MixedRuler

variable {d : ℕ} {K : Site d → ℝ}

/-- Evaluate on the explicit family once the probe distance meets all cutoffs. -/
private theorem witness_eval_neg_of_large_t (hd : 2 ≤ d) (E : KernelExpansion d K) {b g : ℕ}
    {cW CW C_du C_q C_rw C_Gw C_Jw β h : ℝ}
    (hcW_pos : 0 < cW) (hcW_le : cW ≤ CW)
    (hCrw_nn : 0 ≤ C_rw) (hβ_pos : 0 < β) (hβ_lt1 : β < 1)
    (param : MixedRulerParam) (hM1 : 1 ≤ param.penalty)
    (hm_odd : ∀ i < b, 2 * halfMod param i + 1 = modulus param i)
    {D : PolyList ℕ} (hD : D.UsesOnly {i | i < b}) (hDg : D.degree ≤ g)
    {k x_val : ℕ → ℕ} {x0 X_max t : ℕ} {Y : Site d} (hk_pos : ∀ i, 0 < k i)
    (hk_eval : D.eval (fun i => (k i : ℝ)) = 0)
    (hx_val : ∀ i, x_val i = halfMod param i + modulus param i * (k i - 1))
    (hx0_def : x0 = ∑ i ∈ Finset.range b, (k i - 1))
    (hxi_le : ∀ i < b, x_val i ≤ X_max)
    (hCGw : C_Gw = (heightBound param b g D : ℝ) * (g : ℝ) * ((X_max : ℝ) + 3) ^ (g - 1) * C_rw)
    (hCJw : C_Jw = (heightBound param b g D : ℝ) * C_rw)
    (hh_def : h = (K Y + K (Y + step ⟨1, hd⟩ - step ⟨1, hd⟩) -
      K (Y + step ⟨1, hd⟩) - K (Y - step ⟨1, hd⟩)) / K Y)
    (hrew : let i₁ : Fin d := ⟨1, hd⟩
      let P : ℝ := ∏ i ∈ Finset.range b, K ((x_val i : ℤ) • step i₁)
      let P' : ℝ := ∏ i ∈ Finset.range b, K ((x_val i : ℤ) • step i₁ - step i₁)
      β < (P' - (param.signThresh : ℝ) * P) / (P + P'))
    (hq_err : |(param.unitApprox : ℝ) - K (step ⟨0, Nat.lt_of_succ_lt hd⟩)| <
      β / (4 * (param.penalty : ℝ)))
    (ht1 : 1 ≤ t)
    (ht_rw : C_rw ^ 2 ≤ (t : ℝ)) (ht_Gw : 64 * C_Gw ^ 2 / β < (t : ℝ))
    (ht_Jw : 64 * C_Jw ^ 2 / β < (t : ℝ))
    (ht_a : 16 * (param.penalty : ℝ) ^ 2 *
      (E.decayConst / E.norm (Pi.single ⟨0, Nat.lt_of_succ_lt hd⟩ 1)) ^ 2 / β < (t : ℝ))
    (ht_H : let i₁ : Fin d := ⟨1, hd⟩
      let Q : ℝ := (∏ i ∈ Finset.range b, K ((x_val i : ℤ) • step i₁)) +
        (∏ i ∈ Finset.range b, K ((x_val i : ℤ) • step i₁ - step i₁))
      16 * (param.penalty : ℝ) ^ 2 * (heightBound param b g D : ℝ) ^ 16 * (2 * CW) ^ 2 / (Q * β) <
        (t : ℝ))
    (ht_duv : 16 * (param.penalty : ℝ) ^ 2 * (2 * C_du ^ 8) / ((cW / 2) ^ 6 * β) < (t : ℝ))
    (ht_x : 16 * (param.penalty : ℝ) ^ 2 * (b : ℝ) * C_q ^ 4 / ((cW / 2) ^ 2 * β) < (t : ℝ))
    (hY_sup : supNorm Y = t)
    (hdu_abs : |K (Y + step ⟨1, hd⟩) / K Y - 1| ≤ C_du / (t : ℝ))
    (hdv_abs : |K (Y - step ⟨1, hd⟩) / K Y - 1| ≤ C_du / (t : ℝ))
    (hh_lo : cW / (2 * (t : ℝ)) ≤ h) (hh_hi : h ≤ 2 * CW / (t : ℝ))
    (hq_i : ∀ i < b, |K (Y - (x_val i : ℤ) • step ⟨1, hd⟩) / K Y - 1| ≤ C_q / (t : ℝ))
    (hr0_err : |1 / 2 + (K (Y + step ⟨1, hd⟩) - K Y) / (K Y * h) - (x0 : ℝ)| ≤
      C_rw / (t : ℝ) ^ (1 / 2 : ℝ))
    (hri_err : ∀ i < b, |(K (Y - (x_val i : ℤ) • step ⟨1, hd⟩ + step ⟨1, hd⟩) -
      K (Y - (x_val i : ℤ) • step ⟨1, hd⟩) - K (Y + step ⟨1, hd⟩) + K Y) /
        (K Y * h) - (x_val i : ℝ)| ≤ C_rw / (t : ℝ) ^ (1 / 2 : ℝ)) :
    ∃ x : ℕ → Site d, (mixedRulerPoly param b g D).eval (pairReadingK K x) < 0 := by
  let i₁ : Fin d := ⟨1, hd⟩
  have hm_pos : ∀ i < b, 0 < modulus param i := fun i hi =>
    (Nat.succ_pos _).trans_eq (hm_odd i hi)
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
  have hh_pos : 0 < h := lt_of_lt_of_le (by positivity) hh_lo
  let pos : ℕ → Site d := fun n =>
    if n = 0 then 0 else if n = 1 then step i₁ else if n = 2 then Y
    else if n = 3 then Y + step i₁ else (x_val (n - 4) : ℤ) • step i₁
  refine ⟨pos, ?_⟩
  set μ := pairReadingK K pos
  have hpos0 : pos 0 = 0 := rfl
  have hpos1 : pos 1 = step i₁ := rfl
  have hpos2 : pos 2 = Y := rfl
  have hpos3 : pos 3 = Y + step i₁ := rfl
  have hposX : ∀ i, pos (4 + i) = (x_val i : ℤ) • step i₁ := fun i => by
    simp [pos, show 4 + i ≠ 1 by omega, show 4 + i ≠ 2 by omega, show 4 + i ≠ 3 by omega]
  have hs_eq : sPoly.eval μ = K Y * h := by
    have : sPoly.eval μ = K Y + K (Y + step i₁ - step i₁) - K (Y + step i₁) - K (Y - step i₁) := by
      simp only [eval_sPoly, μ, pairReadingK, hpos0, hpos1, hpos2, hpos3, sub_zero]
    rw [this, hh_def]; dsimp only [i₁]; field_simp [(E.pos Y).ne']
  have hs_ne : sPoly.eval μ ≠ 0 := by rw [hs_eq]; exact (mul_pos (E.pos Y) hh_pos).ne'
  have ha_pos : 0 < μ (0, 2) := E.pos _
  have hP_eq : (pPoly b).eval μ = ∏ i ∈ Finset.range b, K ((x_val i : ℤ) • step i₁) := by
    rw [eval_pPoly]; refine Finset.prod_congr rfl fun i _ => ?_
    simp only [μ, pairReadingK, hpos0, hposX, sub_zero]
  have hP'_eq : (p'Poly b).eval μ =
      ∏ i ∈ Finset.range b, K ((x_val i : ℤ) • step i₁ - step i₁) := by
    rw [eval_p'Poly]; refine Finset.prod_congr rfl fun i _ => ?_
    simp only [μ, pairReadingK, hpos1, hposX]
  have hQ_pos : 0 < (qPoly b).eval μ := by
    rw [qPoly, PolyList.eval_append, hP_eq, hP'_eq]
    exact add_pos (Finset.prod_pos fun _ _ => E.pos _) (Finset.prod_pos fun _ _ => E.pos _)
  have heval := eval_mixedRulerPoly_eq param hD hDg hm_pos ha_pos hQ_pos hs_ne
  dsimp only at heval
  rw [heval]
  refine mul_neg_of_pos_of_neg (prefactor_pos param g ha_pos hQ_pos hs_ne) ?_
  have hr0_match : 1 / 2 + (μ (0, 3) - μ (0, 2)) / sPoly.eval μ =
      1 / 2 + (K (Y + step i₁) - K Y) / (K Y * h) := by
    rw [hs_eq]; simp only [μ, pairReadingK, hpos0, hpos2, hpos3, sub_zero]
  have hri_match : ∀ i, (wPoly i).eval μ / sPoly.eval μ =
      (K (Y - (x_val i : ℤ) • step i₁ + step i₁) - K (Y - (x_val i : ℤ) • step i₁) -
        K (Y + step i₁) + K Y) / (K Y * h) := fun i => by
    exact eval_mark_ratio E hpos0 hpos2 hpos3 (hposX i) hs_eq
  obtain ⟨hG_sq, hJ_sq⟩ := witness_arith_sq_bounds param hm_odd hD hDg hk_pos hk_eval hx_val
    hx0_def hxi_le ht1 hCrw_nn hβ_pos hCGw hCJw ht_rw ht_Gw ht_Jw
    (r := fun i => (wPoly i).eval μ / sPoly.eval μ)
    (r0 := 1 / 2 + (μ (0, 3) - μ (0, 2)) / sPoly.eval μ)
    (by rw [hr0_match]; exact hr0_err) (fun i hi => by rw [hri_match i]; exact hri_err i hi)
  have hh_eq : sPoly.eval μ / μ (0, 2) = h := by
    rw [hs_eq]; simp only [μ, pairReadingK, hpos0, hpos2, sub_zero]; field_simp [(E.pos Y).ne']
  obtain ⟨h12, h3_a, h4_H⟩ :=
    witness_anchor_penalties_lt hd E hcW_pos hcW_le hβ_pos hβ_lt1 param hM1
      (D := D) (g := g) hq_err ht1 ht_a ht_H hY_sup hh_lo hh_hi hpos0 hpos1 hpos2 hpos3
      hP_eq hP'_eq hh_eq
  obtain ⟨h5_duv, h6_x⟩ := witness_ratio_penalties_lt hd E hcW_pos hβ_pos param ht1
    ht_duv ht_x hdu_abs hdv_abs hh_lo hq_i hpos0 hpos1 hpos2 hpos3 hposX hh_eq
  have hrew' : β < ((p'Poly b).eval μ - (param.signThresh : ℝ) * (pPoly b).eval μ) /
      ((pPoly b).eval μ + (p'Poly b).eval μ) := by rw [hP_eq, hP'_eq]; exact hrew
  rw [mul_add, mul_add, mul_add, mul_add]
  linarith only [h12, h3_a, h4_H, h5_duv, h6_x, hG_sq, hJ_sq, hrew', hβ_pos]

/-- Every positive integral root supplies a negative placement for these parameters. -/
theorem mixedRuler_complete (hd : 2 ≤ d) (E : KernelExpansion d K) {b g N₀ : ℕ}
    (hb : 1 ≤ b) {C₀ C₁ cW CW : ℝ} (hC₀2 : 2 ≤ C₀) (hC₁2 : 2 ≤ C₁)
    (hcW_pos : 0 < cW) (hcW_le : cW ≤ CW) (hN₀_C₀ : C₀ ≤ (N₀ : ℝ))
    (hN₀_lam : C₀ / (N₀ : ℝ) ≤ E.norm (Pi.single ⟨0, Nat.lt_of_succ_lt hd⟩ 1) / (8 * (b : ℝ)))
    (hscale : StepScale E C₀)
    (h2step : MixedBound E C₁ cW CW)
    (param : MixedRulerParam) (hM1 : 1 ≤ param.penalty)
    (hm_odd : ∀ i < b, 2 * halfMod param i + 1 = modulus param i)
    (hh_ge : ∀ i < b, N₀ ≤ halfMod param i)
    (hρ_pos : 0 < (param.signThresh : ℝ))
    (hρ_hi : (param.signThresh : ℝ) <
      Real.exp (((b : ℝ) - 1 / 8) * E.norm (Pi.single ⟨0, Nat.lt_of_succ_lt hd⟩ 1)))
    (hq_err : |(param.unitApprox : ℝ) - K (step ⟨0, Nat.lt_of_succ_lt hd⟩)| <
      ((Real.exp (((b : ℝ) - 1 / 8) * E.norm (Pi.single ⟨0, Nat.lt_of_succ_lt hd⟩ 1)) -
        (param.signThresh : ℝ)) /
        (2 * (Real.exp (((b : ℝ) - 1 / 8) * E.norm (Pi.single ⟨0, Nat.lt_of_succ_lt hd⟩ 1)) + 1))) /
      (4 * (param.penalty : ℝ)))
    {D : PolyList ℕ} (hD : D.UsesOnly {i | i < b}) (hDg : D.degree ≤ g) (hroot : D.HasPosRoot) :
    ∃ x : ℕ → Site d, (mixedRulerPoly param b g D).eval (pairReadingK K x) < 0 := by
  let i₀ : Fin d := ⟨0, Nat.lt_of_succ_lt hd⟩
  let i₁ : Fin d := ⟨1, hd⟩
  let lam : ℝ := E.norm (Pi.single i₀ 1)
  let E₀ : ℝ := Real.exp (((b : ℝ) - 1 / 8) * lam)
  let β : ℝ := (E₀ - (param.signThresh : ℝ)) / (2 * (E₀ + 1))
  have hE0_pos : 0 < E₀ := Real.exp_pos _
  have hβ_pos : 0 < β := div_pos (sub_pos.mpr hρ_hi) (by positivity)
  have hβ_lt1 : β < 1 := (div_lt_one (by positivity)).mpr (by linarith only [hρ_pos, hE0_pos])
  have hCW : 0 < CW := hcW_pos.trans_le hcW_le
  obtain ⟨k, hk_pos, hk_eval⟩ := (PolyList.hasPosRoot_iff ℝ).1 hroot
  let x_val : ℕ → ℕ := fun i => halfMod param i + modulus param i * (k i - 1)
  let x0 : ℕ := ∑ i ∈ Finset.range b, (k i - 1)
  have hx_ge : ∀ i < b, N₀ ≤ x_val i := fun i hi => (hh_ge i hi).trans (Nat.le_add_right _ _)
  let X_max : ℕ := max x0 (Finset.sup (Finset.range b) x_val) + 1
  have hx0_le : x0 ≤ X_max := (le_max_left _ _).trans (Nat.le_succ _)
  have hxi_le : ∀ i < b, x_val i ≤ X_max := fun i hi =>
    ((Finset.le_sup (f := x_val) (Finset.mem_range.2 hi)).trans (le_max_right _ _)).trans
      (Nat.le_succ _)
  obtain ⟨C₂_w, hC₂_w, h3step⟩ := E.exists_transverse_step_bound (le_max_left 1 (X_max : ℝ))
  have hrew : β < ((∏ i ∈ Finset.range b, K ((x_val i : ℤ) • step i₁ - step i₁)) -
      (param.signThresh : ℝ) * (∏ i ∈ Finset.range b, K ((x_val i : ℤ) • step i₁))) /
      ((∏ i ∈ Finset.range b, K ((x_val i : ℤ) • step i₁)) +
        (∏ i ∈ Finset.range b, K ((x_val i : ℤ) • step i₁ - step i₁))) :=
    witness_reward_gt hd E hb (two_pos.trans_le hC₀2) hN₀_C₀ hN₀_lam hscale hρ_pos hρ_hi hx_ge
  let Q : ℝ := (∏ i ∈ Finset.range b, K ((x_val i : ℤ) • step i₁)) +
    (∏ i ∈ Finset.range b, K ((x_val i : ℤ) • step i₁ - step i₁))
  let M : ℝ := (param.penalty : ℝ)
  let H : ℝ := (heightBound param b g D : ℝ)
  let C_du : ℝ := max CW E.scale * ((X_max : ℝ) + 1) + C₂_w
  let C_step1 : ℝ := E.scale * ((x0 : ℝ) + (X_max : ℝ) + 1) + C₂_w * (1 + (X_max : ℝ)) ^ 2
  let C_q : ℝ := ((2 : ℝ) ^ X_max) * C_step1
  let C_rw : ℝ := (2 / cW) * (C₂_w * (1 + (X_max : ℝ)) ^ 2 + C₂_w +
    C₁ * C_du ^ 2 * ((X_max : ℝ) + 1) +
    C_q * (CW * (2 * (X_max : ℝ) + 1) + C₂_w * (1 + (X_max : ℝ)) ^ 2))
  let C_Gw : ℝ := H * (g : ℝ) * ((X_max : ℝ) + 3) ^ (g - 1) * C_rw
  let C_Jw : ℝ := H * C_rw
  have hCstep1_nn : 0 ≤ C_step1 := by have := E.scale_pos; positivity
  have hCq_nn : 0 ≤ C_q := by positivity
  have hCrw_nn : 0 ≤ C_rw := by positivity
  let T1 : ℝ := max (max (X_max : ℝ) C₁) (max C₂_w (C₁ * C_du))
  let T2 : ℝ := max (max C_step1 (2 * C₁ * C_du ^ 2 / cW)) (max (C_rw ^ 2) (64 * C_Gw ^ 2 / β))
  let T3 : ℝ := max (64 * C_Jw ^ 2 / β) (16 * M ^ 2 * (E.decayConst / lam) ^ 2 / β)
  let T4 : ℝ := max (16 * M ^ 2 * H ^ 16 * (2 * CW) ^ 2 / (Q * β))
    (max (16 * M ^ 2 * (2 * C_du ^ 8) / ((cW / 2) ^ 6 * β))
      (16 * M ^ 2 * (b : ℝ) * C_q ^ 4 / ((cW / 2) ^ 2 * β)))
  obtain ⟨t, ht⟩ := exists_nat_gt (max (max T1 T2) (max T3 T4))
  obtain ⟨ht₁₂, ht₃₄⟩ := max_lt_iff.mp ht
  obtain ⟨ht₁, ht₂⟩ := max_lt_iff.mp ht₁₂
  obtain ⟨ht₃, ht₄⟩ := max_lt_iff.mp ht₃₄
  obtain ⟨ha, hb'⟩ := max_lt_iff.mp ht₁
  obtain ⟨hc, he⟩ := max_lt_iff.mp ht₂
  obtain ⟨htX, htC₁⟩ := max_lt_iff.mp ha
  obtain ⟨htC₂, htDu⟩ := max_lt_iff.mp hb'
  obtain ⟨htStep, htCurv⟩ := max_lt_iff.mp hc
  obtain ⟨htRead, htG⟩ := max_lt_iff.mp he
  obtain ⟨htJ, htDecay⟩ := max_lt_iff.mp ht₃
  obtain ⟨htHeight, htRatios⟩ := max_lt_iff.mp ht₄
  obtain ⟨htDiff, htMarks⟩ := max_lt_iff.mp htRatios
  have htX' : X_max < t := by exact_mod_cast htX
  have ht1 : 1 ≤ t := Nat.zero_lt_of_lt htX'
  obtain ⟨hY_sup, hdu_abs, hdv_abs, hh_lo, hh_hi, hq_i, hr0_err, hri_err⟩ :=
    witness_step_and_ratio_bounds hd E hC₁2 hcW_pos hcW_le (le_max_left 1 _) hC₂_w h2step h3step
      hx0_le hxi_le (le_max_right 1 _) rfl rfl rfl rfl ht1 htX'.le htC₁.le htC₂.le htDu.le
      htStep.le htCurv.le
  exact witness_eval_neg_of_large_t hd E hcW_pos hcW_le hCrw_nn hβ_pos
    hβ_lt1 param hM1 hm_odd hD hDg hk_pos hk_eval (fun _ => rfl) rfl hxi_le rfl rfl rfl hrew hq_err
    ht1 htRead.le htG htJ htDecay htHeight htDiff htMarks hY_sup hdu_abs hdv_abs hh_lo hh_hi hq_i
    hr0_err hri_err

end Percolation.Lattice.MixedRuler
