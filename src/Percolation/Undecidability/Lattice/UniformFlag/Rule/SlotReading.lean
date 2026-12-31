/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.Main
public import Percolation.Undecidability.Lattice.UniformFlag.Rule.Probe
public import Percolation.Undecidability.Lattice.UniformFlag.Rule.SlotSign

/-!
# Accuracy of the rational coordinates

Outline: `GUIDE.md` §10.18. Expand a mark in the integer frame and apply the Hessian to this
expansion. After division by the pivot, the two approximation errors and the sum of the other
entries are exponentially small. This gives simultaneous rational readings with a bounded common
denominator.
-/

@[expose] public section

open Filter Finset PosetLaws
open scoped Topology

namespace Percolation.Lattice.UniformFlag

private theorem slot_coefficient_le {d D E B S R : ℝ} (hd : 0 ≤ d) (hD : 1 ≤ D)
    (hE : 1 ≤ E) (hB : 0 ≤ B) (hS : 0 < S)
    (hbase : 10 ^ 6 * (d + 1) ^ 8 * E ^ 4 * (1 + B * S) ^ 10 * D ^ 4 ≤ R) :
    (1 + d * (D * B * S)) * (32 * d ^ 5 * (d + 1) * D ^ 2 * E) ≤ R / 2 := by
  have hd1 : 1 ≤ d + 1 := le_add_of_nonneg_left hd
  have hl : 1 ≤ 1 + B * S := le_add_of_nonneg_right (mul_nonneg hB hS.le)
  have h₁ : 1 + d * (D * B * S) ≤ (d + 1) * D * (1 + B * S) := by
    nlinarith only [hd, hD, mul_nonneg hB hS.le]
  have h₂ : d ^ 5 ≤ (d + 1) ^ 5 := pow_le_pow_left₀ hd (by simp) _
  rw [le_div_iff₀ two_pos]
  calc _ ≤ (d + 1) * D * (1 + B * S) * (32 * (d + 1) ^ 5 * (d + 1) * D ^ 2 * E) * 2 := by
             gcongr
    _ = 64 * (d + 1) ^ 7 * E * (1 + B * S) * D ^ 3 := by ring
    _ ≤ 10 ^ 6 * (d + 1) ^ 8 * E ^ 4 * (1 + B * S) ^ 10 * D ^ 4 := by
      have h₃ := le_self_pow₀ hE (by decide : (4 : ℕ) ≠ 0)
      have h₄ := le_self_pow₀ hl (by decide : (10 : ℕ) ≠ 0)
      have h₅ : D ^ 3 ≤ D ^ 4 := pow_le_pow_right₀ hD (by decide)
      have h₆ : (d + 1) ^ 7 ≤ (d + 1) ^ 8 := pow_le_pow_right₀ hd1 (by decide)
      gcongr; norm_num
    _ ≤ R := hbase

private theorem weighted_ratio_error {d : ℕ} {M n t Y V a : ℝ} {y err : Fin d → ℝ}
    (hY : 0 ≤ Y) (hn : Real.exp t ≤ n) (hV : |V|⁻¹ ≤ M * n)
    (hcost : (1 + (d : ℝ) * Y) * M ≤ Real.exp (t / 4) / 2)
    (hy : ∀ i, |y i| ≤ Y) (ha : |a| ≤ Real.exp (t / 4) / n ^ 2)
    (he : ∀ i, |err i| ≤ Real.exp (t / 4) / n ^ 2) :
    |a / V| + |(∑ i, y i * err i) / V| ≤ Real.exp (-(t / 2)) / 2 := by
  have hn0 := (Real.exp_pos _).trans_le hn
  have hsum : |∑ i, y i * err i| ≤ (d : ℝ) * Y * (Real.exp (t / 4) / n ^ 2) := by
    calc _ ≤ ∑ i, |y i * err i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, Y * (Real.exp (t / 4) / n ^ 2) :=
        sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul (hy i) (he i) (abs_nonneg _) hY
      _ = _ := by simp [mul_assoc]
  rw [abs_div, abs_div, div_eq_mul_inv, div_eq_mul_inv, ← add_mul]
  refine (mul_le_mul (add_le_add ha hsum) hV (by positivity) (by positivity)).trans ?_
  calc _ = ((1 + (d : ℝ) * Y) * M) * Real.exp (t / 4) / n := by field_simp
    _ ≤ (Real.exp (t / 4) / 2) * Real.exp (t / 4) / Real.exp t := by gcongr
    _ = Real.exp (-(t / 2)) / 2 := by
        rw [div_mul_eq_mul_div, div_right_comm, ← Real.exp_add, ← Real.exp_sub]; congr 2; ring

/-- Exact algebraic decomposition of the coordinate readout error `V_i(X_k) / V_i(U_j) - y_{k,j}`
using linearity of `D² E.norm (Y_i) [v_i, ·]`. -/
private theorem vForm_ratio_err_decomp {d nP nC : ℕ} {p : unitInterval}
    {E : KernelExpansion d (twoPoint p 0)} {x : ℕ → Site d} {i j : Fin d} {k : ℕ}
    {yVec : Fin d → ℚ}
    (hX_decomp : siteVec (x (markLabel nP nC d k) - x 0) =
      ∑ l : Fin d, (yVec l : ℝ) • siteVec (x (uLabel nP nC l.val) - x 0))
    (hVj_ne : (vForm nP nC d i.val (uLabel nP nC j.val)).eval (pairReading p x) ≠ 0) :
    let Yi := x (yLabel nP nC d i.val) - x 0
    let vi := x (y'Label nP nC d i.val) - x (yLabel nP nC d i.val)
    let H := fun z : Fin d → ℝ => iteratedFDeriv ℝ 2 E.norm (siteVec Yi) ![siteVec vi, z]
    let Vj := (vForm nP nC d i.val (uLabel nP nC j.val)).eval (pairReading p x)
    let VX := (vForm nP nC d i.val (markLabel nP nC d k)).eval (pairReading p x)
    VX / Vj - (yVec j : ℝ) =
      (VX - H (siteVec (x (markLabel nP nC d k) - x 0))) / Vj -
      (∑ l : Fin d, (yVec l : ℝ) *
        ((vForm nP nC d i.val (uLabel nP nC l.val)).eval (pairReading p x) -
          H (siteVec (x (uLabel nP nC l.val) - x 0)))) / Vj +
      ∑ l ∈ Finset.univ.erase j, (yVec l : ℝ) *
        ((vForm nP nC d i.val (uLabel nP nC l.val)).eval (pairReading p x) / Vj) := by
  intro Yi vi H Vj VX
  have hH_X : H (siteVec (x (markLabel nP nC d k) - x 0)) =
      ∑ l : Fin d, (yVec l : ℝ) * H (siteVec (x (uLabel nP nC l.val) - x 0)) := by
    dsimp only [H]
    rw [hX_decomp, bilinear_sum_smul_right]
  have hsplit_sum : ∑ l : Fin d, (yVec l : ℝ) *
      (vForm nP nC d i.val (uLabel nP nC l.val)).eval (pairReading p x) =
      (yVec j : ℝ) * Vj + ∑ l ∈ Finset.univ.erase j, (yVec l : ℝ) *
        (vForm nP nC d i.val (uLabel nP nC l.val)).eval (pairReading p x) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)).symm
  have hsub_sum : ∑ l : Fin d, (yVec l : ℝ) *
      ((vForm nP nC d i.val (uLabel nP nC l.val)).eval (pairReading p x) -
        H (siteVec (x (uLabel nP nC l.val) - x 0))) =
      (∑ l : Fin d, (yVec l : ℝ) *
        (vForm nP nC d i.val (uLabel nP nC l.val)).eval (pairReading p x)) -
      H (siteVec (x (markLabel nP nC d k) - x 0)) := by
    rw [hH_X, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hmul_sum : (∑ l ∈ Finset.univ.erase j, (yVec l : ℝ) *
      ((vForm nP nC d i.val (uLabel nP nC l.val)).eval (pairReading p x) / Vj)) =
      (∑ l ∈ Finset.univ.erase j, (yVec l : ℝ) *
        (vForm nP nC d i.val (uLabel nP nC l.val)).eval (pairReading p x)) / Vj := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [hsub_sum, hsplit_sum, hmul_sum]
  have hVj_ne' : Vj ≠ 0 := hVj_ne
  field_simp [hVj_ne']; ring

/-- Off-diagonal `vForm` ratio sum bound (`T3 ≤ exp (-c_1 * S / 2) / 2`) in
`slot_accuracy_of_accepts`. -/
private theorem off_diagonal_sum_le {d nP nC : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} {x : ℕ → Site d} {i j : Fin d} {S c1 : ℝ}
    (hS_pos : 0 < S) (hc1_pos : 0 < c1) (hip : (i.val + 1) % d = j.val)
    (hexpS : Real.exp (-S) ≤ Real.exp (-(c1 * S)))
    (hbase : 10 ^ 6 * (d + 1 : ℝ) ^ 8 * ruleExpansionScale d p ^ 4 *
      (1 + subcriticalScale d p * S) ^ 10 * (frameDenom d : ℝ) ^ 4 ≤ Real.exp (c1 * S / 4))
    (hV_rat : ∀ l : Fin d, l.val ≠ (i.val + 1) % d →
      |(vForm nP nC d i.val (uLabel nP nC l.val)).eval (pairReading p x) /
        (vForm nP nC d i.val (uLabel nP nC ((i.val + 1) % d))).eval (pairReading p x)| <
        Real.exp (-S))
    {yVec : Fin d → ℚ}
    (hyVec_le : ∀ l : Fin d, |(yVec l : ℝ)| ≤ (frameDenom d : ℝ) * subcriticalScale d p * S) :
    |∑ l ∈ Finset.univ.erase j, (yVec l : ℝ) *
      ((vForm nP nC d i.val (uLabel nP nC l.val)).eval (pairReading p x) /
        (vForm nP nC d i.val (uLabel nP nC j.val)).eval (pairReading p x))| ≤
      Real.exp (-(c1 * S / 2)) / 2 := by
  set B := subcriticalScale d p; set D0 := frameDenom d
  set Vj := (vForm nP nC d i.val (uLabel nP nC j.val)).eval (pairReading p x)
  have hc1S_pos : 0 < c1 * S := mul_pos hc1_pos hS_pos
  have hB0 : 0 ≤ B := (subcriticalScale_pos d p).le
  have hterm : ∀ l ∈ Finset.univ.erase j,
      |(yVec l : ℝ) * ((vForm nP nC d i.val (uLabel nP nC l.val)).eval (pairReading p x) / Vj)| ≤
      ((D0 : ℝ) * B * S) * Real.exp (-S) := fun l hl => by
    have hne : l.val ≠ (i.val + 1) % d := by
      rw [hip]; exact fun h => (Finset.mem_erase.1 hl).1 (Fin.ext h)
    have hr := hV_rat l hne; rw [hip] at hr; rw [abs_mul]
    exact mul_le_mul (hyVec_le l) hr.le (abs_nonneg _) (by positivity)
  have hsum_le : |∑ l ∈ Finset.univ.erase j, (yVec l : ℝ) *
      ((vForm nP nC d i.val (uLabel nP nC l.val)).eval (pairReading p x) / Vj)| ≤
      (d : ℝ) * ((D0 : ℝ) * B * S) * Real.exp (-S) := by
    calc |∑ l ∈ Finset.univ.erase j, _|
        ≤ ∑ l ∈ Finset.univ.erase j, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l ∈ Finset.univ.erase j, ((D0 : ℝ) * B * S) * Real.exp (-S) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.univ.erase j).card : ℝ) * (((D0 : ℝ) * B * S) * Real.exp (-S)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * (((D0 : ℝ) * B * S) * Real.exp (-S)) := by
          have hcard : (Finset.univ.erase j).card ≤ d := by
            simpa only [Fintype.card_fin] using (Finset.univ.erase j).card_le_univ
          gcongr
      _ = _ := (mul_assoc _ _ _).symm
  have hcoef : (d : ℝ) * ((D0 : ℝ) * B * S) ≤ Real.exp (c1 * S / 4) / 2 := by
    rw [le_div_iff₀' two_pos, ← mul_assoc]
    refine le_trans ?_ (eight_mul_slot_weight_le_exp (Nat.le_of_succ_le hd) hS_pos.le hbase)
    gcongr
    norm_num
  calc |∑ l ∈ Finset.univ.erase j, _|
      ≤ (d : ℝ) * ((D0 : ℝ) * B * S) * Real.exp (-(c1 * S)) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left hexpS (by positivity))
    _ ≤ (Real.exp (c1 * S / 4) / 2) * Real.exp (-(c1 * S)) :=
        mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
    _ ≤ Real.exp (-(c1 * S / 2)) / 2 := by
      rw [div_mul_eq_mul_div, ← Real.exp_add, ← sub_eq_add_neg]
      apply div_le_div_of_nonneg_right _ two_pos.le
      rw [Real.exp_le_exp, sub_le_iff_le_add, add_comm, ← sub_eq_add_neg, sub_half]
      exact div_le_div_of_nonneg_left hc1S_pos.le two_pos (by norm_num)

/-- Single-slot coordinate accuracy `|slotForm s - y_s| ≤ exp (-c_1 * S / 2)`. -/
private theorem slot_accuracy_of_accepts {d b g C_cl : ℕ} (hd : 2 ≤ d)
    {ph : ScaleBlock} {cl : ClockBlock} (hcl : cl.Sound d C_cl)
    {p : unitInterval} (hp : 0 < p) (hpc : p < criticalBias d)
    {E : KernelExpansion d (twoPoint p 0)} (hEnorm : E.norm = decayNorm p)
    (hEscale : E.scale = ruleExpansionScale d p)
    {P : PolyList ℕ} {x : ℕ → Site d}
    (hacc : Accepts (ruleTests ph cl (ruleMargin d b g C_cl) d b g P) (pairReading p x))
    (hr : RuleReadings d b g C_cl ph cl p P x)
    (hdet : (Matrix.of fun a j : Fin d =>
      (x (uLabel ph.labels cl.extraLabels j.val) - x 0) a).det ≠ 0)
    {s : ℕ} (hmk : s / d < numMarks d b) {yVec : Fin d → ℚ}
    (hyVec_le : ∀ l : Fin d, |(yVec l : ℝ)| ≤
      (frameDenom d : ℝ) * subcriticalScale d p *
        (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x))
    (hX_decomp : siteVec (x (markLabel ph.labels cl.extraLabels d (s / d)) - x 0) =
      ∑ l : Fin d, (yVec l : ℝ) •
        siteVec (x (uLabel ph.labels cl.extraLabels l.val) - x 0)) :
    |(slotForm ph.labels cl.extraLabels d s).eval (pairReading p x) -
      (yVec ⟨s % d, Nat.mod_lt s (by omega)⟩ : ℝ)| ≤
      Real.exp (-(1 / (3 * (max C_cl 1 : ℕ)) *
        (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x) / 2)) := by
  set S := (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x)
  set c1 : ℝ := 1 / (3 * (max C_cl 1 : ℕ))
  set B := subcriticalScale d p; set D0 := frameDenom d
  set k := s / d; set j : Fin d := ⟨s % d, Nat.mod_lt s (by omega)⟩
  set i : Fin d := ⟨(j.val + d - 1) % d, Nat.mod_lt _ (by omega)⟩
  have ⟨hw0, hw_half, _, hYi, _⟩ := hr
  obtain ⟨hS_pos, hexpS, hbase⟩ := hr.ratio_bounds hd
  obtain ⟨hU_sh, hY_sh⟩ := frame_short_steps_of_accepts hd hp hpc hacc
  obtain ⟨-, -, -, -, hV_rat, -, -⟩ := readout_bounds_of_accepts hcl hp hpc hacc hw0 hw_half
  have hc1_pos : 0 < c1 := by positivity
  have hc1S_pos : 0 < c1 * S := mul_pos hc1_pos hS_pos
  have hB0 : 0 ≤ B := (subcriticalScale_pos d p).le
  have h1BS : 1 ≤ 1 + B * S := le_add_of_nonneg_right (mul_nonneg hB0 hS_pos.le)
  have hE1 : 1 ≤ ruleExpansionScale d p := one_le_ruleExpansionScale d p
  have hD0_one : (1 : ℝ) ≤ D0 := by exact_mod_cast one_le_frameDenom (by omega)
  have hD0_ge : (stepBound d : ℝ) ≤ D0 :=
    Nat.cast_le.mpr (stepBound_le_frameDenom (by omega))
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hip : (i.val + 1) % d = j.val := pivot_predecessor j
  set Yi := x (yLabel ph.labels cl.extraLabels d i.val) - x 0
  set vi := x (y'Label ph.labels cl.extraLabels d i.val) -
    x (yLabel ph.labels cl.extraLabels d i.val)
  set n : ℝ := (supNorm Yi : ℝ)
  have hni : Real.exp (c1 * S) ≤ n := hYi i
  have hn_pos : 0 < n := (Real.exp_pos _).trans_le hni
  have hvi_le : (supNorm vi : ℝ) ≤ D0 := (Nat.cast_le.2 (hY_sh i).2).trans hD0_ge
  have hpiv := vForm_pivot_lower_of_accepts hd hcl hp hpc hEnorm hEscale hacc hr hdet i
  rw [hip] at hpiv
  set Vj := (vForm ph.labels cl.extraLabels d i.val
    (uLabel ph.labels cl.extraLabels j.val)).eval (pairReading p x)
  set VX := (vForm ph.labels cl.extraLabels d i.val
    (markLabel ph.labels cl.extraLabels d k)).eval (pairReading p x)
  have hVj_pos : 0 < |Vj| := lt_of_lt_of_le (by have := E.scale_pos; positivity) hpiv
  have hVj_ne : Vj ≠ 0 := abs_pos.1 hVj_pos
  let H := fun z : Fin d → ℝ => iteratedFDeriv ℝ 2 E.norm (siteVec Yi) ![siteVec vi, z]
  have hdecomp_err := vForm_ratio_err_decomp (nP := ph.labels) (nC := cl.extraLabels)
    (E := E) (i := i) (j := j) (k := k) hX_decomp hVj_ne
  have hXk_le : (supNorm (x (markLabel ph.labels cl.extraLabels d k) - x 0) : ℝ) ≤
      (D0 : ℝ) + B * S := by
    have := mark_supNorm_le_of_accepts hd hcl hp hpc hacc ⟨k, hmk⟩; linarith only [this, hD0_one]
  have hUl_le : ∀ l : Fin d,
      (supNorm (x (uLabel ph.labels cl.extraLabels l.val) - x 0) : ℝ) ≤ (D0 : ℝ) + B * S :=
    fun l => by
      have := (Nat.cast_le.2 (hU_sh l).2).trans hD0_ge
      linarith only [this, mul_nonneg hB0 hS_pos.le]
  have herr_X := vForm_sub_hessian_le hp hEscale hD0_one hB0 hS_pos hc1_pos hbase hni hvi_le
    hXk_le
  have herr_U : ∀ l : Fin d,
      |(vForm ph.labels cl.extraLabels d i.val
        (uLabel ph.labels cl.extraLabels l.val)).eval (pairReading p x) -
        H (siteVec (x (uLabel ph.labels cl.extraLabels l.val) - x 0))| ≤
        Real.exp (c1 * S / 4) / n ^ 2 := fun l =>
    vForm_sub_hessian_le hp hEscale hD0_one hB0 hS_pos hc1_pos hbase hni hvi_le (hUl_le l)
  set M_inv : ℝ := 32 * (d : ℝ) ^ 5 * ((d : ℝ) + 1) * (D0 : ℝ) ^ 2 * E.scale
  have hinv_Vj : |Vj|⁻¹ ≤ M_inv * n := by
    have hpos : 0 < M_inv * n := by have := E.scale_pos; positivity
    rw [inv_le_comm₀ hVj_pos hpos, ← one_div]; exact hpiv
  have hcost : (1 + (d : ℝ) * ((D0 : ℝ) * B * S)) * M_inv ≤ Real.exp (c1 * S / 4) / 2 :=
    slot_coefficient_le hd_nn hD0_one E.one_le_scale hB0 hS_pos (by rw [hEscale]; exact hbase)
  have hT12 := weighted_ratio_error (d := d) (y := fun l => (yVec l : ℝ))
    (err := fun l => (vForm ph.labels cl.extraLabels d i.val
      (uLabel ph.labels cl.extraLabels l.val)).eval (pairReading p x) -
        H (siteVec (x (uLabel ph.labels cl.extraLabels l.val) - x 0)))
    (by positivity) hni hinv_Vj hcost
    hyVec_le herr_X herr_U
  have hT3 := off_diagonal_sum_le hd hS_pos hc1_pos hip hexpS hbase
    (fun l hne => (hV_rat i l hne).2) hyVec_le
  have hslot_eq : (slotForm ph.labels cl.extraLabels d s).eval (pairReading p x) = VX / Vj := by
    simp only [slotForm, slotCoordForm, RatForm.eval_div, VX, Vj, i, j, k]
  rw [hslot_eq]
  change |VX / Vj - (yVec j : ℝ)| ≤ Real.exp (-(c1 * S / 2))
  rw [hdecomp_err]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans hT12) hT3).trans_eq
    (add_halves _))

/-- The precision bound implies
`exp (-(c1 * S / 2)) ≤ 1 / 4`. -/
private theorem readout_exp_quarter_of_base {d : ℕ} {B S D0 Escale c1 : ℝ}
    (hc1S_pos : 0 < c1 * S) (h1BS : 1 ≤ 1 + B * S) (hE1 : 1 ≤ Escale) (hD0_one : 1 ≤ D0)
    (hbase : 10 ^ 6 * (d + 1 : ℝ) ^ 8 * Escale ^ 4 * (1 + B * S) ^ 10 * D0 ^ 4 ≤
      Real.exp (c1 * S / 4)) :
    Real.exp (-(c1 * S / 2)) ≤ 1 / 4 := by
  have hd1 : (1 : ℝ) ≤ (d + 1 : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) d]
  have hbig : 4 ≤ Real.exp (c1 * S / 4) := by
    have ha : (1 : ℝ) ≤ (d + 1 : ℝ) ^ 8 := one_le_pow₀ hd1
    have hb : (1 : ℝ) ≤ Escale ^ 4 := one_le_pow₀ hE1
    have hc : (1 : ℝ) ≤ (1 + B * S) ^ 10 := one_le_pow₀ h1BS
    have hd' : (1 : ℝ) ≤ D0 ^ 4 := one_le_pow₀ hD0_one
    calc (4 : ℝ) = 4 * 1 * 1 * 1 * 1 := by ring
      _ ≤ 10 ^ 6 * (d + 1 : ℝ) ^ 8 * Escale ^ 4 * (1 + B * S) ^ 10 * D0 ^ 4 := by gcongr; norm_num
      _ ≤ Real.exp (c1 * S / 4) := hbase
  have h1 : Real.exp (-(c1 * S / 2)) ≤ Real.exp (-(c1 * S / 4)) :=
    Real.exp_le_exp.2 (by linarith only [hc1S_pos])
  have h2 : Real.exp (-(c1 * S / 4)) ≤ 1 / 4 := by
    rw [Real.exp_neg, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num,
      inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
    exact hbig
  exact h1.trans h2

/-- Every accepted placement has rational coordinates of bounded common denominator.
The slot errors are exponentially small, the input coordinates have a common strict sign,
and the multiplier coordinate has absolute value greater than `3 / 2`. -/
theorem readout_accuracy_of_accepts {d b g C_cl : ℕ}
    (hd : 2 ≤ d) {ph : ScaleBlock} {cl : ClockBlock}
    (hcl : cl.Sound d C_cl)
    {p : unitInterval} (hp : 0 < p) (hpc : p < criticalBias d) {P : PolyList ℕ}
    {x : ℕ → Site d} (hacc : Accepts (ruleTests ph cl (ruleMargin d b g C_cl) d b g P)
      (pairReading p x))
    (hr : RuleReadings d b g C_cl ph cl p P x) :
    let S := (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x)
    let c1 : ℝ := 1 / (3 * (max C_cl 1 : ℕ))
    let B := subcriticalScale d p
    ∃ (D : ℕ) (y : ℕ → ℚ) (s_sign : ℤ),
      1 ≤ D ∧ D ≤ frameDenom d ∧ (s_sign = 1 ∨ s_sign = -1) ∧
      (∀ i ≤ b + 2, ∃ n : ℤ, y i = (n : ℚ) / (D : ℚ)) ∧
      (∀ i ≤ b + 2, |(y i : ℝ)| ≤ (frameDenom d : ℝ) * B * S) ∧
      (∀ i ≤ b + 2,
        |(slotForm ph.labels cl.extraLabels d i).eval (pairReading p x) - (y i : ℝ)| ≤
          Real.exp (-(c1 * S / 2))) ∧
      (∀ i ≤ b, 0 < (s_sign : ℝ) * (y i : ℝ)) ∧
      3 / 2 < |(y b : ℝ)| := by
  intro S c1 B
  obtain ⟨E, hEnorm, hEscale, -⟩ := bondKernelExpansion_fullScale hd hp hpc
  change E.scale = ruleExpansionScale d p at hEscale
  have ⟨hw0, hw_half, _, hYi, _⟩ := hr
  obtain ⟨hS_pos, hexpS, hbase⟩ := hr.ratio_bounds hd
  obtain ⟨hU_sh, -⟩ := frame_short_steps_of_accepts hd hp hpc hacc
  obtain ⟨-, hG_log, -, -, -, hSign, hM_lb⟩ :=
    readout_bounds_of_accepts hcl hp hpc hacc hw0 hw_half
  obtain ⟨hdet, hTU_approx⟩ :=
    frame_det_ne_zero_of_accepts hd hcl hp hpc hEscale hacc hr
  set w := ph.scale.eval (pairReading p x)
  set D0 := frameDenom d
  set G := (rForm ph.labels cl.extraLabels d 0 (uLabel ph.labels cl.extraLabels 0)).eval
    (pairReading p x)
  have hc1S_pos : 0 < c1 * S := mul_pos (by positivity) hS_pos
  have hB0 : 0 ≤ B := (subcriticalScale_pos d p).le
  have h1BS : 1 ≤ 1 + B * S := le_add_of_nonneg_right (mul_nonneg hB0 hS_pos.le)
  have hE1 : 1 ≤ ruleExpansionScale d p := one_le_ruleExpansionScale d p
  have hD0_one : (1 : ℝ) ≤ D0 := by exact_mod_cast one_le_frameDenom (by omega)
  let U_mat : Matrix (Fin d) (Fin d) ℤ := fun a j =>
    (x (uLabel ph.labels cl.extraLabels j.val) - x 0) a
  have hU_entry : ∀ a j : Fin d, |U_mat a j| ≤ stepBound d := fun a j => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast (natAbs_le_supNorm _ a).trans (hU_sh j).2
  obtain ⟨hDpos, hDle, hcoords⟩ := bounds_of_int_frame hU_entry hdet
  let D : ℕ := U_mat.det.natAbs
  let yVec : ℕ → Fin d → ℚ := fun k =>
    Matrix.mulVec (U_mat.map (Int.cast : ℤ → ℚ))⁻¹
      (fun a => ((x (markLabel ph.labels cl.extraLabels d k) - x 0) a : ℚ))
  let y : ℕ → ℚ := fun s => yVec (s / d) ⟨s % d, Nat.mod_lt s (by omega)⟩
  let s_sign : ℤ := if 0 < Real.log G then 1 else -1
  have hmark_lt : ∀ s ≤ b + 2, s / d < numMarks d b := fun _ hs =>
    div_lt_numMarks (by omega) (Nat.lt_succ_of_le hs)
  have hyVec_le : ∀ k < numMarks d b, ∀ l : Fin d, |(yVec k l : ℝ)| ≤ (D0 : ℝ) * B * S :=
    fun k hk l => by
      have h1 := (hcoords (x (markLabel ph.labels cl.extraLabels d k) - x 0)).2.1 l
      have h2 := mark_supNorm_le_of_accepts hd hcl hp hpc hacc ⟨k, hk⟩
      have hpow : (stepBound d : ℝ) ^ (d - 1) ≤ (stepBound d : ℝ) ^ d :=
        pow_le_pow_right₀ (by exact_mod_cast one_le_stepBound (by omega)) (Nat.sub_le d 1)
      have hD0_eq : (D0 : ℝ) = (d.factorial : ℝ) * (stepBound d : ℝ) ^ d := by simp [D0, frameDenom]
      calc |(yVec k l : ℝ)|
          ≤ (d.factorial : ℝ) * (stepBound d : ℝ) ^ (d - 1) *
              (supNorm (x (markLabel ph.labels cl.extraLabels d k) - x 0) : ℝ) := h1
        _ ≤ (d.factorial : ℝ) * (stepBound d : ℝ) ^ d * (B * S) := by gcongr
        _ = (D0 : ℝ) * B * S := by rw [hD0_eq]; ring
  have hX_decomp : ∀ k, siteVec (x (markLabel ph.labels cl.extraLabels d k) - x 0) =
      ∑ l : Fin d, (yVec k l : ℝ) •
        siteVec (x (uLabel ph.labels cl.extraLabels l.val) - x 0) := fun k => by
    ext a
    have ha := (hcoords (x (markLabel ph.labels cl.extraLabels d k) - x 0)).2.2 a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, siteVec, U_mat] at ha ⊢
    exact ha.symm.trans (Finset.sum_congr rfl fun l _ => mul_comm _ _)
  have hslot_acc : ∀ s ≤ b + 2,
      |(slotForm ph.labels cl.extraLabels d s).eval (pairReading p x) - (y s : ℝ)| ≤
        Real.exp (-(c1 * S / 2)) := fun s hs =>
    slot_accuracy_of_accepts hd hcl hp hpc hEnorm hEscale hacc hr
      hdet (hmark_lt s hs) (hyVec_le (s / d) (hmark_lt s hs)) (hX_decomp (s / d))
  have hy_sign : ∀ s ≤ b, 0 < (s_sign : ℝ) * (y s : ℝ) := fun s hs =>
    slot_sign_of_accepts hd hcl hp hpc hEscale hacc hw0 hS_pos hYi hbase hG_log hTU_approx
      hSign hs (hmark_lt s (by omega)) (hyVec_le (s / d) (hmark_lt s (by omega)))
      (hX_decomp (s / d))
  have hyM : 3 / 2 < |(y b : ℝ)| := by
    have h1w : 2 < 1 / w := by rw [lt_div_iff₀ hw0]; linarith only [hw_half]
    have hq_err := hslot_acc b (by omega)
    have hexp_q := readout_exp_quarter_of_base hc1S_pos h1BS hE1 hD0_one hbase
    have htri := abs_sub_abs_le_abs_sub
      ((slotForm ph.labels cl.extraLabels d b).eval (pairReading p x)) (y b : ℝ)
    linarith only [h1w, hM_lb, hq_err, hexp_q, htri]
  refine ⟨D, y, s_sign, hDpos, hDle, ?_, fun s _ =>
    (hcoords (x (markLabel ph.labels cl.extraLabels d (s / d)) - x 0)).1
      ⟨s % d, Nat.mod_lt s (by omega)⟩,
    fun s hs => hyVec_le (s / d) (hmark_lt s hs) ⟨s % d, Nat.mod_lt s (by omega)⟩,
    hslot_acc, hy_sign, hyM⟩
  dsimp only [s_sign]; split_ifs <;> simp

end Percolation.Lattice.UniformFlag
