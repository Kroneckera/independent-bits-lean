/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.UniformFlag.Rule.MixedRatio
public import Percolation.Undecidability.Lattice.UniformFlag.Rule.ReadoutBounds
public import Percolation.Undecidability.Lattice.UniformFlag.Rule.Scales

/-!
# Nonsingularity of the frame

Outline: `GUIDE.md` §10.18. The rows of directional derivatives applied to the frame columns form
an approximate scalar matrix. The gap test separates its diagonal from zero by more than the
accumulated error.
-/

@[expose] public section

open Filter Finset PosetLaws
open scoped Topology

namespace Percolation.Lattice.UniformFlag

/-- A logarithmic ratio changes by at most twice the relative error below one half. -/
theorem abs_log_one_add_le_two_mul {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  have h1 : 1 / 2 ≤ 1 + u := by linarith [(abs_le.1 hu).1]
  have hpos : 0 < 1 + u := by linarith
  have hub : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos hpos]
  have hlb : u / (1 + u) ≤ Real.log (1 + u) := by
    have h := Real.one_sub_inv_le_log_of_pos hpos
    have heq : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [hpos.ne']; ring
    linarith
  have hlb2 : -2 * |u| ≤ u / (1 + u) := by
    rw [le_div_iff₀ hpos]
    have : -|u| ≤ u := neg_abs_le u
    nlinarith [abs_nonneg u]
  exact abs_le.2 ⟨by linarith, by linarith [le_abs_self u]⟩

/-- The part of the precision bound used by the frame and probe estimates. -/
private theorem frame_bounds_of_absorbs {d b g C_cl : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} {P : PolyList ℕ} {w S : ℝ}
    (hw0 : 0 < w) (hw_half : w < 1 / 2)
    (hS_low : TimeLower d b g C_cl w S) (habsorb : Absorbs d b g C_cl p P w S) :
    let c1 : ℝ := 1 / (3 * (max C_cl 1 : ℕ))
    let E := ruleExpansionScale d p
    let B := subcriticalScale d p
    let D0 := frameDenom d
    0 < S ∧ 1 ≤ Real.exp (c1 * S / 4) ∧
      Real.exp (-S) ≤ Real.exp (-(c1 * S)) ∧
      10 ^ 6 * (d + 1 : ℝ) ^ 8 * E ^ 4 * (1 + B * S) ^ 10 * (D0 : ℝ) ^ 4 * w⁻¹ ^ 4 ≤
        Real.exp (c1 * S / 4) := by
  intro c1 E B D0
  set C := max C_cl 1
  have hC1 : 1 ≤ C := le_max_right C_cl 1
  have hC_one : (1 : ℝ) ≤ C := by exact_mod_cast hC1
  have hS_pos : 0 < S :=
    (Real.rpow_pos_of_pos (div_pos two_pos hw0) _).trans_le hS_low
  have hc1_pos : 0 < c1 := by positivity
  have hc1_le1 : c1 ≤ 1 := by
    dsimp only [c1]; rw [div_le_one (by positivity)]; linarith
  have hexp1 : 1 ≤ Real.exp (c1 * S / 4) := Real.one_le_exp (by positivity)
  have hexpS : Real.exp (-S) ≤ Real.exp (-(c1 * S)) :=
    Real.exp_le_exp.2 (by nlinarith [hS_pos, hc1_le1])
  have hk2 : 2 ≤ arithDeg d b g := by unfold arithDeg intExp; omega
  have hD0_ge1 : (1 : ℝ) ≤ D0 := by exact_mod_cast one_le_frameDenom (by omega)
  have hH1 : (1 : ℝ) ≤ arithHeight d b g P := by
    have : 1 ≤ arithHeight d b g P := by unfold arithHeight; omega
    exact_mod_cast this
  have h1BS : 1 ≤ 1 + B * S := by
    have := (subcriticalScale_pos d p).le; nlinarith [mul_nonneg this hS_pos.le]
  have hbase_le : 10 ^ 6 * (d + 1 : ℝ) ^ 8 * E ^ 4 * (1 + B * S) ^ 10 * (D0 : ℝ) ^ 4 * w⁻¹ ^ 4 ≤
      10 ^ 6 * (d + 1 : ℝ) ^ 8 * (arithDeg d b g + 1 : ℝ) * E ^ 4 *
        (1 + B * S) ^ (arithDeg d b g + 10) * (arithHeight d b g P : ℝ) *
        (D0 : ℝ) ^ (2 * arithDeg d b g) * w⁻¹ ^ 4 := by
    have hE1 : 1 ≤ E := one_le_ruleExpansionScale d p
    have hw1 : 1 ≤ w⁻¹ := (one_le_inv₀ hw0).2 (hw_half.le.trans (by norm_num))
    have hk_le : (1 : ℝ) ≤ arithDeg d b g + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (arithDeg d b g)]
    have hpow1 : (1 + B * S) ^ 10 ≤ (1 + B * S) ^ (arithDeg d b g + 10) :=
      pow_le_pow_right₀ h1BS (by omega)
    have hpow2 : (D0 : ℝ) ^ 4 ≤ (D0 : ℝ) ^ (2 * arithDeg d b g) :=
      pow_le_pow_right₀ hD0_ge1 (by omega)
    have hmul : (1 : ℝ) * (1 + B * S) ^ 10 * 1 * (D0 : ℝ) ^ 4 ≤
        (arithDeg d b g + 1 : ℝ) * (1 + B * S) ^ (arithDeg d b g + 10) *
          (arithHeight d b g P : ℝ) * (D0 : ℝ) ^ (2 * arithDeg d b g) := by
      have ha : (1 : ℝ) * (1 + B * S) ^ 10 ≤
          (arithDeg d b g + 1 : ℝ) * (1 + B * S) ^ (arithDeg d b g + 10) :=
        mul_le_mul hk_le hpow1 (by positivity) (by positivity)
      have hb : (1 : ℝ) * (D0 : ℝ) ^ 4 ≤
          (arithHeight d b g P : ℝ) * (D0 : ℝ) ^ (2 * arithDeg d b g) :=
        mul_le_mul hH1 hpow2 (by positivity) (by positivity)
      have hc := mul_le_mul ha hb (by positivity) (by positivity)
      linarith
    have hfac : 0 ≤ 10 ^ 6 * (d + 1 : ℝ) ^ 8 * E ^ 4 * w⁻¹ ^ 4 := by positivity
    have := mul_le_mul_of_nonneg_left hmul hfac
    linarith
  exact ⟨hS_pos, hexp1, hexpS, hbase_le.trans habsorb⟩

/-- The precision bound dominates the first-difference error prefactor. -/
private theorem frame_fderiv_scale_bounds {d : ℕ} {Escale B D0 w_inv R : ℝ}
    (hE1 : 1 ≤ Escale) (hD0_one : 1 ≤ D0) (h1BS : 1 ≤ 1 + B) (hw1 : 1 ≤ w_inv)
    (hbase : 10 ^ 6 * (d + 1 : ℝ) ^ 8 * Escale ^ 4 * (1 + B) ^ 10 * D0 ^ 4 * w_inv ^ 4 ≤ R) :
    100 * (d + 1 : ℝ) * Escale * (1 + D0) ^ 2 ≤ R ∧ 10 ^ 6 ≤ R := by
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h24 : D0 ^ 2 ≤ D0 ^ 4 := pow_le_pow_right₀ hD0_one (by omega)
  have h1 : (1 + D0) ^ 2 ≤ 4 * D0 ^ 4 := by nlinarith only [hD0_one, h24]
  have ha : (d + 1 : ℝ) ≤ (d + 1 : ℝ) ^ 8 :=
    (pow_one _).symm.le.trans (pow_le_pow_right₀ (by linarith only [hd_nn]) (by omega))
  have hb : Escale ≤ Escale ^ 4 :=
    (pow_one _).symm.le.trans (pow_le_pow_right₀ hE1 (by omega))
  have hc : (1 : ℝ) ≤ (1 + B) ^ 10 := one_le_pow₀ h1BS
  have hd' : (1 : ℝ) ≤ w_inv ^ 4 := one_le_pow₀ hw1
  have hpart : (d + 1 : ℝ) * Escale * D0 ^ 4 ≤
      (d + 1 : ℝ) ^ 8 * Escale ^ 4 * (1 + B) ^ 10 * D0 ^ 4 * w_inv ^ 4 := by
    calc (d + 1 : ℝ) * Escale * D0 ^ 4 = (d + 1 : ℝ) * Escale * 1 * D0 ^ 4 * 1 := by ring
      _ ≤ _ := by gcongr
  have hpos : 0 ≤ (d + 1 : ℝ) ^ 8 * Escale ^ 4 * (1 + B) ^ 10 * D0 ^ 4 * w_inv ^ 4 := by positivity
  have hbig : 100 * (d + 1 : ℝ) * Escale * (1 + D0) ^ 2 ≤ R := by
    calc 100 * (d + 1 : ℝ) * Escale * (1 + D0) ^ 2
        ≤ 100 * (d + 1 : ℝ) * Escale * (4 * D0 ^ 4) := by gcongr
      _ = 400 * ((d + 1 : ℝ) * Escale * D0 ^ 4) := by ring
      _ ≤ 400 * ((d + 1 : ℝ) ^ 8 * Escale ^ 4 * (1 + B) ^ 10 * D0 ^ 4 * w_inv ^ 4) := by gcongr
      _ ≤ 10 ^ 6 * (d + 1 : ℝ) ^ 8 * Escale ^ 4 * (1 + B) ^ 10 * D0 ^ 4 * w_inv ^ 4 := by
          linarith only [hpos]
      _ ≤ R := hbase
  have hexp_big : 10 ^ 6 ≤ R := by
    have ha' : (1 : ℝ) ≤ (d + 1 : ℝ) ^ 8 := one_le_pow₀ (by linarith only [hd_nn])
    have hb' : (1 : ℝ) ≤ Escale ^ 4 := one_le_pow₀ hE1
    have hd0' : (1 : ℝ) ≤ D0 ^ 4 := one_le_pow₀ hD0_one
    calc (10 ^ 6 : ℝ) = 10 ^ 6 * 1 * 1 * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
      _ ≤ R := hbase
  exact ⟨hbig, hexp_big⟩

/-- First-order gradient approximation `|t_i · (U_j - A) - δ_{ij} log G| ≤ exp (-c1 * S / 2)`. -/
private theorem frame_fderiv_approx_of_accepts {d b g C_cl : ℕ} (hd : 2 ≤ d)
    {ph : ScaleBlock} {cl : ClockBlock} (hcl : cl.Sound d C_cl)
    {p : unitInterval} (hp : 0 < p) (hpc : p < criticalBias d)
    {E : KernelExpansion d (twoPoint p 0)} (hEscale : E.scale = ruleExpansionScale d p)
    {P : PolyList ℕ} {x : ℕ → Site d}
    (hacc : Accepts (ruleTests ph cl (ruleMargin d b g C_cl) d b g P) (pairReading p x))
    (hr : RuleReadings d b g C_cl ph cl p P x) :
    let S := (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x)
    let c1 : ℝ := 1 / (3 * (max C_cl 1 : ℕ))
    let G := (rForm ph.labels cl.extraLabels d 0 (uLabel ph.labels cl.extraLabels 0)).eval
      (pairReading p x)
    ∀ i j : Fin d,
      |fderiv ℝ E.norm (siteVec (x (yLabel ph.labels cl.extraLabels d i.val) - x 0))
          (siteVec (x (uLabel ph.labels cl.extraLabels j.val) - x 0)) -
        (if i = j then Real.log G else 0)| ≤ Real.exp (-(c1 * S / 2)) := by
  intro S c1 G i j
  set w := ph.scale.eval (pairReading p x)
  set B := subcriticalScale d p
  set D0 := frameDenom d
  obtain ⟨hw0, hw_half, hS_low, hYi, habsorb⟩ := hr
  obtain ⟨hS_pos, -, hexpS, hbase⟩ := frame_bounds_of_absorbs hd hw0 hw_half hS_low habsorb
  obtain ⟨hU_sh, -⟩ := frame_short_steps_of_accepts hd hp hpc hacc
  obtain ⟨hG0, -, hR_err, -, -, -, -⟩ := readout_bounds_of_accepts hcl hp hpc hacc hw0 hw_half
  have hc1S_pos : 0 < c1 * S := mul_pos (by positivity) hS_pos
  have hD0_ge : (stepBound d : ℝ) ≤ D0 :=
    Nat.cast_le.mpr (stepBound_le_frameDenom (by omega))
  have hD0_one : (1 : ℝ) ≤ D0 := by exact_mod_cast one_le_frameDenom (by omega)
  have hBS : 0 ≤ B * S := mul_nonneg (subcriticalScale_pos d p).le hS_pos.le
  have h1BS : 1 ≤ 1 + B * S := le_add_of_nonneg_right hBS
  have hE1 : 1 ≤ ruleExpansionScale d p := one_le_ruleExpansionScale d p
  have hw1 : 1 ≤ w⁻¹ := (one_le_inv₀ hw0).2 (hw_half.le.trans (by norm_num))
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨hbig_le, hexp_big⟩ := frame_fderiv_scale_bounds hE1 hD0_one h1BS hw1 hbase
  set Yi := x (yLabel ph.labels cl.extraLabels d i.val) - x 0
  set Uj := x (uLabel ph.labels cl.extraLabels j.val) - x 0
  have hni : Real.exp (c1 * S) ≤ (supNorm Yi : ℝ) := hYi i
  have hUj : (supNorm Uj : ℝ) ≤ D0 := (Nat.cast_le.2 (hU_sh j).2).trans hD0_ge
  obtain ⟨hni_10E, hUj_q⟩ := firstDifference_range hd_nn hE1 hD0_one hBS hc1S_pos
    (Nat.cast_nonneg (supNorm Uj)) (hUj.trans (le_add_of_nonneg_right hBS))
    ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ hw1)).trans hbase) hni
  rw [← hEscale] at hni_10E
  have hlr := E.abs_log_div_sub_fderiv_le hni_10E hUj_q
  have hratio_eq : twoPoint p 0 (Yi - Uj) / twoPoint p 0 Yi =
      (rForm ph.labels cl.extraLabels d i.val (uLabel ph.labels cl.extraLabels j.val)).eval
        (pairReading p x) := by
    simp only [rForm, RatForm.eval_div, eval_pairVar]
    have h1 : Yi - Uj = x (yLabel ph.labels cl.extraLabels d i.val) -
        x (uLabel ph.labels cl.extraLabels j.val) := by dsimp only [Yi, Uj]; abel
    rw [h1, ← twoPoint_eq_zero_sub p (x (uLabel ph.labels cl.extraLabels j.val))
        (x (yLabel ph.labels cl.extraLabels d i.val)),
      twoPoint_comm p (x (uLabel ph.labels cl.extraLabels j.val)),
      ← twoPoint_eq_zero_sub p (x 0) (x (yLabel ph.labels cl.extraLabels d i.val)),
      twoPoint_comm p (x 0)]
  rw [hratio_eq] at hlr
  have hR_lt_half : |(rForm ph.labels cl.extraLabels d i.val
      (uLabel ph.labels cl.extraLabels j.val)).eval (pairReading p x) /
      (if i = j then G else 1) - 1| ≤ 1 / 2 := by
    have heS : Real.exp (-S) ≤ 1 / 2 := by
      have h1 : Real.exp (-S) ≤ Real.exp (-(c1 * S / 4)) :=
        Real.exp_le_exp.2 (by linarith only [hc1S_pos, Real.exp_le_exp.1 hexpS])
      have h2 : Real.exp (-(c1 * S / 4)) ≤ 1 / 2 := by
        rw [Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
          inv_le_inv₀ (Real.exp_pos _) two_pos]
        linarith only [hexp_big]
      exact h1.trans h2
    exact (hR_err i j).le.trans heS
  have hlog_R : |Real.log ((rForm ph.labels cl.extraLabels d i.val
      (uLabel ph.labels cl.extraLabels j.val)).eval (pairReading p x)) -
      (if i = j then Real.log G else 0)| ≤ 2 * Real.exp (-S) := by
    have h1 := abs_log_one_add_le_two_mul hR_lt_half
    rw [add_sub_cancel] at h1
    have hposR : 0 < (rForm ph.labels cl.extraLabels d i.val
        (uLabel ph.labels cl.extraLabels j.val)).eval (pairReading p x) := by
      simp only [rForm, RatForm.eval_div, eval_pairVar]
      exact div_pos (twoPoint_pos hp _ _) (twoPoint_pos hp _ _)
    have hlog_eq : Real.log ((rForm ph.labels cl.extraLabels d i.val
        (uLabel ph.labels cl.extraLabels j.val)).eval (pairReading p x) /
        (if i = j then G else 1)) =
        Real.log ((rForm ph.labels cl.extraLabels d i.val
          (uLabel ph.labels cl.extraLabels j.val)).eval (pairReading p x)) -
        (if i = j then Real.log G else 0) := by
      split_ifs with hij
      · exact Real.log_div hposR.ne' hG0.ne'
      · simp
    rw [hlog_eq] at h1
    exact h1.trans (by linarith only [hR_err i j])
  have hoz_le : ((d : ℝ) + 20 * E.scale) * (1 + (supNorm Uj : ℝ)) ^ 2 / (supNorm Yi : ℝ) ≤
      Real.exp (-(c1 * S / 2)) / 2 := by
    rw [hEscale]
    have hnum : ((d : ℝ) + 20 * ruleExpansionScale d p) * (1 + (supNorm Uj : ℝ)) ^ 2 ≤
        Real.exp (c1 * S / 4) / 2 := by
      have ha : (d : ℝ) + 20 * ruleExpansionScale d p ≤
        50 * (d + 1 : ℝ) * ruleExpansionScale d p := by
        nlinarith only [hE1, hd_nn]
      have hb : (1 + (supNorm Uj : ℝ)) ^ 2 ≤ (1 + (D0 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hUj]) 2
      linarith only [mul_le_mul ha hb (by positivity) (by positivity), hbig_le]
    calc ((d : ℝ) + 20 * ruleExpansionScale d p) * (1 + (supNorm Uj : ℝ)) ^ 2 / (supNorm Yi : ℝ)
        ≤ (Real.exp (c1 * S / 4) / 2) / Real.exp (c1 * S) :=
          div_le_div₀ (by positivity) hnum (Real.exp_pos _) hni
      _ = Real.exp (-(3 * c1 * S / 4)) / 2 := by
          rw [div_right_comm, ← Real.exp_sub]; congr 2; ring
      _ ≤ Real.exp (-(c1 * S / 2)) / 2 :=
          div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith only [hc1S_pos])) two_pos.le
  have h2eS : 2 * Real.exp (-S) ≤ Real.exp (-(c1 * S / 2)) / 2 := by
    have h1 : 4 * Real.exp (-S) ≤ Real.exp (-(c1 * S / 2)) := by
      calc 4 * Real.exp (-S) ≤ 4 * Real.exp (-(c1 * S)) :=
            mul_le_mul_of_nonneg_left hexpS (by norm_num)
        _ = 4 * Real.exp (-(c1 * S / 2)) * Real.exp (-(c1 * S / 2)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ Real.exp (c1 * S / 4) * Real.exp (-(c1 * S / 2)) * Real.exp (-(c1 * S / 2)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith only [hexp_big]) (Real.exp_pos _).le)
              (Real.exp_pos _).le
        _ = Real.exp (-(c1 * S / 4)) * Real.exp (-(c1 * S / 2)) := by
            rw [← Real.exp_add]; congr 2; ring
        _ ≤ 1 * Real.exp (-(c1 * S / 2)) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2 (by linarith only [hc1S_pos]))
              (Real.exp_pos _).le
        _ = Real.exp (-(c1 * S / 2)) := one_mul _
    linarith only [h1]
  have htri := abs_sub_le (fderiv ℝ E.norm (siteVec Yi) (siteVec Uj))
    (Real.log ((rForm ph.labels cl.extraLabels d i.val
      (uLabel ph.labels cl.extraLabels j.val)).eval (pairReading p x)))
    (if i = j then Real.log G else 0)
  rw [abs_sub_comm (Real.log _)] at hlr
  linarith only [htri, hlr, hlog_R, hoz_le, h2eS]

/-- The gradient matrix times the frame approximates a nonzero scalar matrix, so the
integer frame is nonsingular. -/
theorem frame_det_ne_zero_of_accepts {d b g C_cl : ℕ} (hd : 2 ≤ d)
    {ph : ScaleBlock} {cl : ClockBlock} (hcl : cl.Sound d C_cl)
    {p : unitInterval} (hp : 0 < p) (hpc : p < criticalBias d)
    {E : KernelExpansion d (twoPoint p 0)} (hEscale : E.scale = ruleExpansionScale d p)
    {P : PolyList ℕ} {x : ℕ → Site d}
    (hacc : Accepts (ruleTests ph cl (ruleMargin d b g C_cl) d b g P) (pairReading p x))
    (hr : RuleReadings d b g C_cl ph cl p P x) :
    let U_mat : Matrix (Fin d) (Fin d) ℤ := fun a j =>
      (x (uLabel ph.labels cl.extraLabels j.val) - x 0) a
    let S := (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x)
    let c1 : ℝ := 1 / (3 * (max C_cl 1 : ℕ))
    let G := (rForm ph.labels cl.extraLabels d 0 (uLabel ph.labels cl.extraLabels 0)).eval
      (pairReading p x)
    U_mat.det ≠ 0 ∧
      ∀ i j : Fin d,
        |fderiv ℝ E.norm (siteVec (x (yLabel ph.labels cl.extraLabels d i.val) - x 0))
            (siteVec (x (uLabel ph.labels cl.extraLabels j.val) - x 0)) -
          (if i = j then Real.log G else 0)| ≤ Real.exp (-(c1 * S / 2)) := by
  intro U_mat S c1 G
  set w := ph.scale.eval (pairReading p x)
  set B := subcriticalScale d p
  set D0 := frameDenom d
  have ⟨hw0, hw_half, hS_low, _, habsorb⟩ := hr
  change 0 < w at hw0
  obtain ⟨hS_pos, -, -, hbase⟩ := frame_bounds_of_absorbs hd hw0 hw_half hS_low habsorb
  obtain ⟨-, hG_log, -, -, -, -, -⟩ := readout_bounds_of_accepts hcl hp hpc hacc hw0 hw_half
  have hc1S_pos : 0 < c1 * S := mul_pos (by positivity) hS_pos
  have hD0_one : (1 : ℝ) ≤ D0 := by exact_mod_cast one_le_frameDenom (by omega)
  have h1BS : 1 ≤ 1 + B * S := by
    have := (subcriticalScale_pos d p).le; nlinarith only [mul_nonneg this hS_pos.le]
  have hE1 : 1 ≤ ruleExpansionScale d p := one_le_ruleExpansionScale d p
  have hw1 : 1 ≤ w⁻¹ := (one_le_inv₀ hw0).2 (hw_half.le.trans (by norm_num))
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hTU_approx := frame_fderiv_approx_of_accepts hd hcl hp hpc hEscale hacc hr
  refine ⟨?_, hTU_approx⟩
  let T_mat : Matrix (Fin d) (Fin d) ℝ := fun i a =>
    fderiv ℝ E.norm (siteVec (x (yLabel ph.labels cl.extraLabels d i.val) - x 0)) (Pi.single a 1)
  have hTU_eq : ∀ i j : Fin d,
      (T_mat * U_mat.map (Int.cast : ℤ → ℝ)) i j =
        fderiv ℝ E.norm (siteVec (x (yLabel ph.labels cl.extraLabels d i.val) - x 0))
          (siteVec (x (uLabel ph.labels cl.extraLabels j.val) - x 0)) := fun i j => by
    rw [Matrix.mul_apply]
    simp only [T_mat, U_mat]
    have hdecomp : siteVec (x (uLabel ph.labels cl.extraLabels j.val) - x 0) =
        ∑ a : Fin d, ((x (uLabel ph.labels cl.extraLabels j.val) - x 0) a : ℝ) •
          Pi.single a (1 : ℝ) := by
      ext k; simp [siteVec, Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hdecomp, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    change _ * (((x (uLabel ph.labels cl.extraLabels j.val) - x 0) a : ℤ) : ℝ) = _
    rw [map_smul, smul_eq_mul, mul_comm]
  have hgap : (d : ℝ) * Real.exp (-(c1 * S / 2)) < |Real.log G| := by
    have hdw : 2 * (d : ℝ) * w⁻¹ ≤ Real.exp (c1 * S / 4) := by
      have ha : (d : ℝ) ≤ (d + 1 : ℝ) ^ 8 := by
        calc (d : ℝ) ≤ d + 1 := by linarith only []
          _ = (d + 1 : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (d + 1 : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith only [hd_nn]) (by omega)
      have hb : w⁻¹ ≤ w⁻¹ ^ 4 := by
        calc w⁻¹ = w⁻¹ ^ 1 := (pow_one _).symm
          _ ≤ w⁻¹ ^ 4 := pow_le_pow_right₀ hw1 (by omega)
      have hc : (1 : ℝ) ≤ ruleExpansionScale d p ^ 4 := one_le_pow₀ hE1
      have hd' : (1 : ℝ) ≤ (1 + B * S) ^ 10 := one_le_pow₀ h1BS
      have he : (1 : ℝ) ≤ (D0 : ℝ) ^ 4 := one_le_pow₀ hD0_one
      have h1 : 2 * (d : ℝ) * w⁻¹ ≤ 10 ^ 6 * (d + 1 : ℝ) ^ 8 * ruleExpansionScale d p ^ 4 *
          (1 + B * S) ^ 10 * (D0 : ℝ) ^ 4 * w⁻¹ ^ 4 := by
        calc 2 * (d : ℝ) * w⁻¹ = 2 * (d : ℝ) * 1 * 1 * 1 * w⁻¹ := by ring
          _ ≤ _ := by gcongr; norm_num
      exact h1.trans hbase
    have hle : (d : ℝ) * Real.exp (-(c1 * S / 2)) ≤ w / 2 := by
      rw [le_div_iff₀ two_pos]
      have h1 : 2 * (d : ℝ) ≤ w * Real.exp (c1 * S / 4) := by
        have := mul_le_mul_of_nonneg_left hdw hw0.le
        have hcancel : w * (2 * (d : ℝ) * w⁻¹) = 2 * (d : ℝ) := by field_simp [hw0.ne']
        linarith only [this, hcancel]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(c1 * S / 2))).le
      have h3 : (w * Real.exp (c1 * S / 4)) * Real.exp (-(c1 * S / 2)) =
          w * Real.exp (-(c1 * S / 4)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have h4 : w * Real.exp (-(c1 * S / 4)) ≤ w :=
        mul_le_of_le_one_right hw0.le (Real.exp_le_one_iff.2 (by linarith only [hc1S_pos]))
      linarith only [h2, h3, h4]
    linarith only [hle, hG_log]
  have hdetR : (U_mat.map (Int.cast : ℤ → ℝ)).det ≠ 0 :=
    det_ne_zero_of_mul_approx_scalar (Real.exp_pos _).le hgap fun i j => by
      rw [hTU_eq]; exact hTU_approx i j
  intro hdetZ
  apply hdetR
  rw [← Int.cast_det, hdetZ, Int.cast_zero]

/-- The precision bound without the scale factor, for estimates of mixed ratios. -/
theorem RuleReadings.ratio_bounds {d b g C : ℕ} {ph : ScaleBlock} {cl : ClockBlock}
    {p : unitInterval} {P : PolyList ℕ} {x : ℕ → Site d}
    (hr : RuleReadings d b g C ph cl p P x) (hd : 2 ≤ d) :
    let S := (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x)
    let c : ℝ := 1 / (3 * (max C 1 : ℕ))
    0 < S ∧ Real.exp (-S) ≤ Real.exp (-(c * S)) ∧
      10 ^ 6 * (d + 1 : ℝ) ^ 8 * ruleExpansionScale d p ^ 4 *
        (1 + subcriticalScale d p * S) ^ 10 * (frameDenom d : ℝ) ^ 4 ≤ Real.exp (c * S / 4) := by
  intro S c
  obtain ⟨hS, -, he, h⟩ := frame_bounds_of_absorbs hd hr.scale_pos hr.scale_lt hr.time_ge hr.absorb
  have hw := (one_le_inv₀ hr.scale_pos).mpr (hr.scale_lt.le.trans (by norm_num))
  exact ⟨hS, he, (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hw)).trans h⟩

end Percolation.Lattice.UniformFlag
