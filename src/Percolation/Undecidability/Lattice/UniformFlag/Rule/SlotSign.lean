/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.UniformFlag.Rule.MixedRatio
public import Percolation.Undecidability.Lattice.UniformFlag.Rule.Scales

/-!
# Signs of the recovered coordinates

Outline: `GUIDE.md` §10.18. A first difference along the probe direction approximates the
corresponding coordinate times the logarithm of the reference ratio. The sign tests force all
input coordinates and the multiplier to have one strict sign.
-/

@[expose] public section

open Filter Finset PosetLaws

namespace Percolation.Lattice.UniformFlag

/-- The precision bound absorbs eight times the total weight of the slot coordinates. -/
theorem eight_mul_slot_weight_le_exp {d : ℕ} {p : unitInterval} {S c1 : ℝ}
    (hd : 1 ≤ d) (hS : 0 ≤ S)
    (hbase : 10 ^ 6 * (d + 1 : ℝ) ^ 8 * ruleExpansionScale d p ^ 4 *
      (1 + subcriticalScale d p * S) ^ 10 * (frameDenom d : ℝ) ^ 4 ≤ Real.exp (c1 * S / 4)) :
    8 * (d : ℝ) * ((frameDenom d : ℝ) * subcriticalScale d p * S) ≤ Real.exp (c1 * S / 4) := by
  set B := subcriticalScale d p
  set D := (frameDenom d : ℝ)
  have hBS : 0 ≤ B * S := mul_nonneg (subcriticalScale_pos d p).le hS
  have hD : 1 ≤ D := Nat.one_le_cast.2 (one_le_frameDenom hd)
  have hEight : (8 : ℝ) ≤ 10 ^ 6 :=
    (show (8 : ℝ) ≤ 10 by norm_num).trans (le_self_pow₀ (by norm_num) (by decide))
  have hdim : (d : ℝ) ≤ (d + 1 : ℝ) ^ 8 :=
    (le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg d)) (by decide))
  have hscale : 1 ≤ ruleExpansionScale d p ^ 4 := one_le_pow₀ (one_le_ruleExpansionScale d p)
  have hradius : B * S ≤ (1 + B * S) ^ 10 :=
    (le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_right hBS) (by decide))
  have hdenom : D ≤ D ^ 4 := le_self_pow₀ hD (by decide)
  refine le_trans ?_ hbase
  calc
    _ = 8 * (d : ℝ) * 1 * (B * S) * D := by rw [mul_one, mul_assoc D, mul_comm D, ← mul_assoc]
    _ ≤ _ := by gcongr

/-- Directional derivative approximation `|D E.norm (Y_j) [X_k - A] - y_j * log G| ≤ 1 / 8`. -/
private theorem slot_fderiv_sub_mul_le {d nP nC : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} {E : KernelExpansion d (twoPoint p 0)} {x : ℕ → Site d}
    {S c1 : ℝ} (hS_pos : 0 < S) (hc1_pos : 0 < c1)
    (hbase : 10 ^ 6 * (d + 1 : ℝ) ^ 8 * ruleExpansionScale d p ^ 4 *
      (1 + subcriticalScale d p * S) ^ 10 * (frameDenom d : ℝ) ^ 4 ≤ Real.exp (c1 * S / 4))
    {G : ℝ} {j : Fin d} {k : ℕ}
    (hTU_approx : ∀ i l : Fin d,
      |fderiv ℝ E.norm (siteVec (x (yLabel nP nC d i.val) - x 0))
          (siteVec (x (uLabel nP nC l.val) - x 0)) -
        (if i = l then Real.log G else 0)| ≤ Real.exp (-(c1 * S / 2)))
    {yVec : Fin d → ℚ}
    (hyVec_le : ∀ l : Fin d, |(yVec l : ℝ)| ≤ (frameDenom d : ℝ) * subcriticalScale d p * S)
    (hX_decomp : siteVec (x (markLabel nP nC d k) - x 0) =
      ∑ l : Fin d, (yVec l : ℝ) • siteVec (x (uLabel nP nC l.val) - x 0)) :
    |fderiv ℝ E.norm (siteVec (x (yLabel nP nC d j.val) - x 0))
        (siteVec (x (markLabel nP nC d k) - x 0)) - (yVec j : ℝ) * Real.log G| ≤ 1 / 8 := by
  set B := subcriticalScale d p; set D0 := frameDenom d
  set Yj := x (yLabel nP nC d j.val) - x 0; set Xz := x (markLabel nP nC d k) - x 0
  have hc1S_pos : 0 < c1 * S := mul_pos hc1_pos hS_pos
  have hB0 : 0 ≤ B := (subcriticalScale_pos d p).le
  have hfd_sum : fderiv ℝ E.norm (siteVec Yj) (siteVec Xz) - (yVec j : ℝ) * Real.log G =
      ∑ l : Fin d, (yVec l : ℝ) *
        (fderiv ℝ E.norm (siteVec Yj) (siteVec (x (uLabel nP nC l.val) - x 0)) -
          (if j = l then Real.log G else 0)) := by
    rw [hX_decomp, map_sum]
    have h1 : (yVec j : ℝ) * Real.log G =
        ∑ l : Fin d, (yVec l : ℝ) * (if j = l then Real.log G else 0) := by simp [mul_ite]
    rw [h1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul, mul_sub]
  have hsum_le : |fderiv ℝ E.norm (siteVec Yj) (siteVec Xz) - (yVec j : ℝ) * Real.log G| ≤
      (d : ℝ) * ((D0 : ℝ) * B * S) * Real.exp (-(c1 * S / 2)) := by
    rw [hfd_sum]
    calc |∑ l : Fin d, (yVec l : ℝ) * _|
        ≤ ∑ l : Fin d, |(yVec l : ℝ) * _| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l : Fin d, |(yVec l : ℝ)| * |_| := Finset.sum_congr rfl fun l _ => abs_mul _ _
      _ ≤ ∑ _l : Fin d, ((D0 : ℝ) * B * S) * Real.exp (-(c1 * S / 2)) :=
          Finset.sum_le_sum fun l _ => mul_le_mul (hyVec_le l) (hTU_approx j l)
            (abs_nonneg _) (by positivity)
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, ← mul_assoc]
  have hcoef : (d : ℝ) * ((D0 : ℝ) * B * S) ≤ Real.exp (c1 * S / 4) / 8 := by
    rw [le_div_iff₀' (by norm_num), ← mul_assoc]
    exact eight_mul_slot_weight_le_exp (Nat.le_of_succ_le hd) hS_pos.le hbase
  calc |fderiv ℝ E.norm (siteVec Yj) (siteVec Xz) - (yVec j : ℝ) * Real.log G|
      ≤ (Real.exp (c1 * S / 4) / 8) * Real.exp (-(c1 * S / 2)) :=
        hsum_le.trans (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le)
    _ ≤ 1 / 8 := by
      rw [div_mul_eq_mul_div, ← Real.exp_add, ← sub_eq_add_neg]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      rw [Real.exp_le_one_iff, sub_nonpos]
      exact div_le_div_of_nonneg_left hc1S_pos.le two_pos (by norm_num)

/-- Strict sign of rational slot coordinate `y_s` (`s ≤ b`) relative to `sign (log G)`:
follows from `2 < R_{s % d}(X_{s / d})`, the first-difference bound, and `T_mat * U ≈ log G * I`. -/
theorem slot_sign_of_accepts {d b g C_cl : ℕ} (hd : 2 ≤ d)
    {ph : ScaleBlock} {cl : ClockBlock} (hcl : cl.Sound d C_cl)
    {p : unitInterval} (hp : 0 < p) (hpc : p < criticalBias d)
    {E : KernelExpansion d (twoPoint p 0)} (hEscale : E.scale = ruleExpansionScale d p)
    {P : PolyList ℕ} {x : ℕ → Site d}
    (hacc : Accepts (ruleTests ph cl (ruleMargin d b g C_cl) d b g P) (pairReading p x))
    (hw0 : 0 < ph.scale.eval (pairReading p x))
    (hS_pos : 0 < (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x))
    (hYi : ∀ i : Fin d, Real.exp (1 / (3 * (max C_cl 1 : ℕ)) *
        (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x)) ≤
      (supNorm (x (yLabel ph.labels cl.extraLabels d i.val) - x 0) : ℝ))
    (hbase : 10 ^ 6 * (d + 1 : ℝ) ^ 8 * ruleExpansionScale d p ^ 4 *
      (1 + subcriticalScale d p *
        (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x)) ^ 10 *
      (frameDenom d : ℝ) ^ 4 ≤
      Real.exp (1 / (3 * (max C_cl 1 : ℕ)) *
        (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x) / 4))
    (hG_log : ph.scale.eval (pairReading p x) / 2 <
      |Real.log ((rForm ph.labels cl.extraLabels d 0
        (uLabel ph.labels cl.extraLabels 0)).eval (pairReading p x))|)
    (hTU_approx : ∀ i j : Fin d,
      |fderiv ℝ E.norm (siteVec (x (yLabel ph.labels cl.extraLabels d i.val) - x 0))
          (siteVec (x (uLabel ph.labels cl.extraLabels j.val) - x 0)) -
        (if i = j then Real.log ((rForm ph.labels cl.extraLabels d 0
          (uLabel ph.labels cl.extraLabels 0)).eval (pairReading p x)) else 0)| ≤
        Real.exp (-(1 / (3 * (max C_cl 1 : ℕ)) *
          (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x) / 2)))
    (hSign : ∀ s ≤ b, 2 < (rForm ph.labels cl.extraLabels d (s % d)
      (markLabel ph.labels cl.extraLabels d (s / d))).eval (pairReading p x))
    {s : ℕ} (hs : s ≤ b) (hmk : s / d < numMarks d b)
    {yVec : Fin d → ℚ}
    (hyVec_le : ∀ l : Fin d, |(yVec l : ℝ)| ≤
      (frameDenom d : ℝ) * subcriticalScale d p *
        (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x))
    (hX_decomp : siteVec (x (markLabel ph.labels cl.extraLabels d (s / d)) - x 0) =
      ∑ l : Fin d, (yVec l : ℝ) •
        siteVec (x (uLabel ph.labels cl.extraLabels l.val) - x 0)) :
    let G := (rForm ph.labels cl.extraLabels d 0 (uLabel ph.labels cl.extraLabels 0)).eval
      (pairReading p x)
    let s_sign : ℤ := if 0 < Real.log G then 1 else -1
    0 < (s_sign : ℝ) * (yVec ⟨s % d, Nat.mod_lt s (by omega)⟩ : ℝ) := by
  intro G s_sign
  set S := (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x)
  set c1 : ℝ := 1 / (3 * (max C_cl 1 : ℕ))
  set B := subcriticalScale d p; set D0 := frameDenom d
  set k := s / d; set j : Fin d := ⟨s % d, Nat.mod_lt s (by omega)⟩
  set Yj := x (yLabel ph.labels cl.extraLabels d j.val) - x 0
  set Xz := x (markLabel ph.labels cl.extraLabels d k) - x 0
  set n : ℝ := (supNorm Yj : ℝ)
  have hc1_pos : 0 < c1 := by positivity
  have hc1S_pos : 0 < c1 * S := mul_pos hc1_pos hS_pos
  have hB0 : 0 ≤ B := (subcriticalScale_pos d p).le
  have h1BS : 1 ≤ 1 + B * S := le_add_of_nonneg_right (mul_nonneg hB0 hS_pos.le)
  have hE1 : 1 ≤ ruleExpansionScale d p := one_le_ruleExpansionScale d p
  have hD0_one : (1 : ℝ) ≤ D0 := by exact_mod_cast one_le_frameDenom (by omega)
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hd1 : (1 : ℝ) ≤ d + 1 := le_add_of_nonneg_left hd_nn
  have hnj : Real.exp (c1 * S) ≤ n := hYi j
  have hXz_le : (supNorm Xz : ℝ) ≤ B * S :=
    mark_supNorm_le_of_accepts hd hcl hp hpc hacc ⟨k, hmk⟩
  obtain ⟨hnj_10E, hXz_q⟩ := firstDifference_range hd_nn E.one_le_scale hD0_one
    (mul_nonneg hB0 hS_pos.le) hc1S_pos (Nat.cast_nonneg (supNorm Xz))
    (hXz_le.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))) (by rw [hEscale]; exact hbase) hnj
  have hlr := E.abs_log_div_sub_fderiv_le hnj_10E hXz_q
  have hrat_eq : twoPoint p 0 (Yj - Xz) / twoPoint p 0 Yj =
      (rForm ph.labels cl.extraLabels d j.val
        (markLabel ph.labels cl.extraLabels d k)).eval (pairReading p x) := by
    simp only [rForm, RatForm.eval_div, eval_pairVar]
    have h1 : Yj - Xz = x (yLabel ph.labels cl.extraLabels d j.val) -
        x (markLabel ph.labels cl.extraLabels d k) := by dsimp only [Yj, Xz]; abel
    rw [h1, ← twoPoint_eq_zero_sub p (x (markLabel ph.labels cl.extraLabels d k)),
      twoPoint_comm p (x (markLabel ph.labels cl.extraLabels d k)),
      ← twoPoint_eq_zero_sub p (x 0), twoPoint_comm p (x 0)]
  rw [hrat_eq] at hlr
  have hlr_small : ((d : ℝ) + 20 * E.scale) * (1 + (supNorm Xz : ℝ)) ^ 2 / n ≤ 1 / 8 := by
    rw [hEscale]
    have hnum : 8 * (((d : ℝ) + 20 * ruleExpansionScale d p) * (1 + (supNorm Xz : ℝ)) ^ 2) ≤
        Real.exp (c1 * S / 4) := by
      have hdE : (d : ℝ) + 20 * ruleExpansionScale d p ≤
        21 * (d + 1 : ℝ) * ruleExpansionScale d p := by
        nlinarith only [hE1, hd_nn]
      have hX2 : (1 + (supNorm Xz : ℝ)) ^ 2 ≤ (1 + B * S) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hXz_le]) 2
      have ha : (d + 1 : ℝ) ≤ (d + 1 : ℝ) ^ 8 := by
        calc (d + 1 : ℝ) = (d + 1 : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (d + 1 : ℝ) ^ 8 := pow_le_pow_right₀ hd1 (by omega)
      have hb : ruleExpansionScale d p ≤ ruleExpansionScale d p ^ 4 := by
        calc ruleExpansionScale d p = ruleExpansionScale d p ^ 1 := (pow_one _).symm
          _ ≤ ruleExpansionScale d p ^ 4 := pow_le_pow_right₀ hE1 (by omega)
      have hc : (1 + B * S) ^ 2 ≤ (1 + B * S) ^ 10 := pow_le_pow_right₀ h1BS (by omega)
      have hd' : (1 : ℝ) ≤ (D0 : ℝ) ^ 4 := one_le_pow₀ hD0_one
      have h1 : 8 * (((d : ℝ) + 20 * ruleExpansionScale d p) * (1 + (supNorm Xz : ℝ)) ^ 2) ≤
          168 * (d + 1 : ℝ) * ruleExpansionScale d p * (1 + B * S) ^ 2 := by
        have := mul_le_mul hdE hX2 (by positivity) (by positivity); linarith only [this]
      have h2 : 168 * (d + 1 : ℝ) * ruleExpansionScale d p * (1 + B * S) ^ 2 ≤
          10 ^ 6 * (d + 1 : ℝ) ^ 8 * ruleExpansionScale d p ^ 4 * (1 + B * S) ^ 10 *
            (D0 : ℝ) ^ 4 := by
        calc 168 * (d + 1 : ℝ) * ruleExpansionScale d p * (1 + B * S) ^ 2
            = 168 * (d + 1 : ℝ) * ruleExpansionScale d p * (1 + B * S) ^ 2 * 1 := by ring
          _ ≤ _ := by gcongr; norm_num
      exact (h1.trans h2).trans hbase
    rw [div_le_iff₀ ((Real.exp_pos _).trans_le hnj)]
    have hle : 8 * (((d : ℝ) + 20 * ruleExpansionScale d p) * (1 + (supNorm Xz : ℝ)) ^ 2) ≤
        Real.exp (c1 * S) := hnum.trans (Real.exp_le_exp.2 (by linarith only [hc1S_pos]))
    linarith only [hle, hnj]
  have hfd_err := slot_fderiv_sub_mul_le (j := j) hd hS_pos hc1_pos hbase hTU_approx hyVec_le
    hX_decomp
  have hlogR_gt : 1 / 2 < Real.log ((rForm ph.labels cl.extraLabels d j.val
      (markLabel ph.labels cl.extraLabels d k)).eval (pairReading p x)) := by
    have hlog2 : 1 / 2 ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact lt_of_le_of_lt hlog2 (Real.log_lt_log two_pos (hSign s hs))
  have hprod_pos : 0 < (yVec j : ℝ) * Real.log G := by
    linarith only [hlogR_gt, (abs_le.1 (hlr.trans hlr_small)).2, (abs_le.1 hfd_err).2]
  dsimp only [s_sign]
  split_ifs with hlogG_pos
  · rw [Int.cast_one, one_mul]; exact pos_of_mul_pos_left hprod_pos hlogG_pos.le
  · rw [Int.cast_neg, Int.cast_one, neg_one_mul]
    have hlogG_neg : Real.log G < 0 := by
      have hne : Real.log G ≠ 0 := fun h0 => by
        rw [h0, abs_zero] at hG_log; linarith only [hw0, hG_log]
      exact lt_of_le_of_ne (not_lt.1 hlogG_pos) hne
    have hy_neg : (yVec j : ℝ) < 0 := by nlinarith only [hprod_pos, hlogG_neg]
    linarith only [hy_neg]

end Percolation.Lattice.UniformFlag
