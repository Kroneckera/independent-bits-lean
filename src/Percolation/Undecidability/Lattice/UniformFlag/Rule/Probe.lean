/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.UniformFlag.Rule.Frame
public import Percolation.Undecidability.Lattice.UniformFlag.Rule.MixedRatio

/-!
# Lower bound for the pivot of a probe

Outline: `GUIDE.md` §10.18. Small change in the kernel along the shift forces a small directional
derivative. Transverse curvature then gives a large Hessian entry on some frame column. Comparison
with the designated pivot transfers the lower bound to that pivot.
-/

@[expose] public section

open Filter Finset PosetLaws
open scoped Topology

namespace Percolation.Lattice.UniformFlag

private theorem probe_derivative_error {d B A E D v t n r : ℝ} (hd_nn : 0 ≤ d) (hB0 : 0 ≤ B)
    (hA : 0 ≤ A) (hE1 : 1 ≤ E) (hD0_one : 1 ≤ D) (hv : 0 ≤ v) (hvi_le : v ≤ D)
    (hB_le : B ≤ 1 + A) (hc1S_pos : 0 < t) (hni : Real.exp t ≤ n) (hexpS : r ≤ Real.exp (-t))
    (hbase : 10 ^ 6 * (d + 1) ^ 8 * E ^ 4 * (1 + A) ^ 10 * D ^ 4 ≤ Real.exp (t / 4)) :
    4 * d * B * (2 * r + (d + 20 * E) * (1 + v) ^ 2 / n) < 1 := by
  have hd1 : 1 ≤ d + 1 := le_add_of_nonneg_left hd_nn
  have h1BS : 1 ≤ 1 + A := le_add_of_nonneg_right hA
  have hterm_comb : 4 * d * B *
      (2 + (d + 20 * E) * (1 + v) ^ 2) ≤
      Real.exp (t / 4) := by
    have hsum_d : 2 + (d + 20 * E) * (1 + v) ^ 2 ≤
        100 * (d + 1 : ℝ) * E * D ^ 2 := by
      have hv2 : (1 + v) ^ 2 ≤ 4 * D ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) (show 1 + v ≤ 2 * D by
          linarith only [hvi_le, hD0_one]) 2
        linarith only [this]
      have hdE : d + 20 * E ≤ 21 * (d + 1 : ℝ) * E := by
        nlinarith only [hE1, hd_nn]
      have hmul := mul_le_mul hdE hv2 (by positivity) (by positivity)
      have hD2 : (1 : ℝ) ≤ (d + 1 : ℝ) * E * D ^ 2 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1 hE1)
          (one_le_pow₀ hD0_one)
      linarith only [hmul, hD2]
    have hprod : 4 * d * B *
        (2 + (d + 20 * E) * (1 + v) ^ 2) ≤
        400 * (d + 1 : ℝ) ^ 2 * E * (1 + A) * D ^ 2 := by
      have h1 : 4 * d * B ≤ 4 * (d + 1 : ℝ) * (1 + A) := by
        have := mul_le_mul (show d ≤ d + 1 by linarith only []) hB_le hB0
          (by linarith only [hd_nn])
        linarith only [this]
      linarith only [mul_le_mul h1 hsum_d (by positivity) (by positivity)]
    have ha : (d + 1 : ℝ) ^ 2 ≤ (d + 1 : ℝ) ^ 8 := pow_le_pow_right₀ hd1 (by omega)
    have hb : E ≤ E ^ 4 := by
      calc E = E ^ 1 := (pow_one _).symm
        _ ≤ E ^ 4 := pow_le_pow_right₀ hE1 (by omega)
    have hc : 1 + A ≤ (1 + A) ^ 10 := by
      calc 1 + A = (1 + A) ^ 1 := (pow_one _).symm
        _ ≤ (1 + A) ^ 10 := pow_le_pow_right₀ h1BS (by omega)
    have hd' : D ^ 2 ≤ D ^ 4 := pow_le_pow_right₀ hD0_one (by omega)
    have hup : 400 * (d + 1 : ℝ) ^ 2 * E * (1 + A) * D ^ 2 ≤
        10 ^ 6 * (d + 1 : ℝ) ^ 8 * E ^ 4 * (1 + A) ^ 10 *
          D ^ 4 := by gcongr; norm_num
    exact (hprod.trans hup).trans hbase
  have hinv_le : 1 / n ≤ Real.exp (-t) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) hni
  have h2_le : 2 * r +
      (d + 20 * E) * (1 + v) ^ 2 / n ≤
      (2 + (d + 20 * E) * (1 + v) ^ 2) *
        Real.exp (-t) := by
    have hB' : (d + 20 * E) * (1 + v) ^ 2 / n ≤
        (d + 20 * E) * (1 + v) ^ 2 *
          Real.exp (-t) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
    linarith only [hexpS, hB']
  calc 4 * d * B *
        (2 * r +
          (d + 20 * E) * (1 + v) ^ 2 / n)
      ≤ 4 * d * B *
          ((2 + (d + 20 * E) * (1 + v) ^ 2) *
            Real.exp (-t)) := mul_le_mul_of_nonneg_left h2_le (by positivity)
    _ = (4 * d * B *
          (2 + (d + 20 * E) * (1 + v) ^ 2)) *
          Real.exp (-t) := by ring
    _ ≤ Real.exp (t / 4) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right hterm_comb (Real.exp_pos _).le
    _ = Real.exp (-(3 * t / 4)) := by rw [← Real.exp_add]; congr 1; ring
    _ < 1 := Real.exp_lt_one_iff.2 (by linarith only [hc1S_pos])

/-- The displacement test controls the derivative in the direction of the probe shift. -/
private theorem probe_grad_small_of_accepts {d b g C_cl : ℕ} (hd : 2 ≤ d)
    {ph : ScaleBlock} {cl : ClockBlock} (hcl : cl.Sound d C_cl)
    {p : unitInterval} (hp : 0 < p) (hpc : p < criticalBias d)
    {E : KernelExpansion d (twoPoint p 0)} (hEnorm : E.norm = decayNorm p)
    (hEscale : E.scale = ruleExpansionScale d p)
    {P : PolyList ℕ} {x : ℕ → Site d}
    (hacc : Accepts (ruleTests ph cl (ruleMargin d b g C_cl) d b g P) (pairReading p x))
    (hr : RuleReadings d b g C_cl ph cl p P x)
    (i : Fin d)
    (hvi_le : (supNorm (x (y'Label ph.labels cl.extraLabels d i.val) -
      x (yLabel ph.labels cl.extraLabels d i.val)) : ℝ) ≤ (frameDenom d : ℝ)) :
    |fderiv ℝ E.norm (siteVec (x (yLabel ph.labels cl.extraLabels d i.val) - x 0))
        (siteVec (x (y'Label ph.labels cl.extraLabels d i.val) -
          x (yLabel ph.labels cl.extraLabels d i.val)))| <
      E.norm (Pi.single (⟨0, by omega⟩ : Fin d) 1) / (4 * (d : ℝ)) := by
  set S := (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x)
  set c1 : ℝ := 1 / (3 * (max C_cl 1 : ℕ))
  set B := subcriticalScale d p
  set D0 := frameDenom d
  set w := ph.scale.eval (pairReading p x)
  set Yi := x (yLabel ph.labels cl.extraLabels d i.val) - x 0
  set vi := x (y'Label ph.labels cl.extraLabels d i.val) -
    x (yLabel ph.labels cl.extraLabels d i.val)
  set n : ℝ := (supNorm Yi : ℝ)
  have ⟨hw0, hw_half, hS_low, hYi, _⟩ := hr
  obtain ⟨hS_pos, hexpS, hbase⟩ := hr.ratio_bounds hd
  change 0 < w at hw0
  obtain ⟨-, -, -, hY_rat, -, -, -⟩ := readout_bounds_of_accepts hcl hp hpc hacc hw0 hw_half
  have hc1S_pos : 0 < c1 * S := mul_pos (by positivity) hS_pos
  have hni : Real.exp (c1 * S) ≤ n := hYi i
  have hD0_one : (1 : ℝ) ≤ D0 := by exact_mod_cast one_le_frameDenom (by omega)
  have hE1 : 1 ≤ ruleExpansionScale d p := one_le_ruleExpansionScale d p
  have hB0 : 0 ≤ B := (subcriticalScale_pos d p).le
  have h1BS : 1 ≤ 1 + B * S := le_add_of_nonneg_right (mul_nonneg hB0 hS_pos.le)
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hd1 : (1 : ℝ) ≤ d + 1 := le_add_of_nonneg_left hd_nn
  have hS_ge1 : 1 ≤ S := by
    have h2w : 1 ≤ 2 / w := by rw [le_div_iff₀ hw0]; linarith only [hw_half]
    exact (Real.one_le_rpow h2w (by positivity)).trans hS_low
  have hB_le : B ≤ 1 + B * S := by nlinarith only [hB0, hS_ge1]
  have hlam_ge : 1 / B ≤ E.norm (Pi.single (⟨0, by omega⟩ : Fin d) 1) := by
    rw [hEnorm, decayNorm_single p (⟨0, by omega⟩ : Fin d)]
    exact one_div_subcriticalScale_le_invCorrLength (invCorrLength_pos (by omega) hp hpc)
  obtain ⟨hni_10E, hvi_q⟩ := firstDifference_range hd_nn E.one_le_scale hD0_one
    (mul_nonneg hB0 hS_pos.le) hc1S_pos (Nat.cast_nonneg (supNorm (-vi)))
    (by rw [supNorm_neg]; exact hvi_le.trans (le_add_of_nonneg_right (mul_nonneg hB0 hS_pos.le)))
    (by rw [hEscale]; exact hbase) hni
  have hlr := E.abs_log_div_sub_fderiv_le hni_10E hvi_q
  rw [sub_neg_eq_add, supNorm_neg, siteVec_neg, map_neg] at hlr
  have hrat_eq : twoPoint p 0 (Yi + vi) / twoPoint p 0 Yi =
      twoPoint p (x (y'Label ph.labels cl.extraLabels d i.val)) (x 0) /
      twoPoint p (x (yLabel ph.labels cl.extraLabels d i.val)) (x 0) := by
    have h1 : Yi + vi = x (y'Label ph.labels cl.extraLabels d i.val) - x 0 := by
      dsimp only [Yi, vi]; abel
    rw [h1, ← twoPoint_eq_zero_sub p (x 0), twoPoint_comm p (x 0),
      ← twoPoint_eq_zero_sub p (x 0), twoPoint_comm p (x 0)]
  rw [hrat_eq] at hlr
  have hlog_rat : |Real.log (twoPoint p (x (y'Label ph.labels cl.extraLabels d i.val)) (x 0) /
      twoPoint p (x (yLabel ph.labels cl.extraLabels d i.val)) (x 0))| ≤ 2 * Real.exp (-S) := by
    have hexp_big : 2 ≤ Real.exp (c1 * S / 4) := by
      have ha : (1 : ℝ) ≤ (d + 1 : ℝ) ^ 8 := one_le_pow₀ hd1
      have hb : (1 : ℝ) ≤ ruleExpansionScale d p ^ 4 := one_le_pow₀ hE1
      have hc : (1 : ℝ) ≤ (1 + B * S) ^ 10 := one_le_pow₀ h1BS
      have hd' : (1 : ℝ) ≤ (D0 : ℝ) ^ 4 := one_le_pow₀ hD0_one
      calc (2 : ℝ) = 2 * 1 * 1 * 1 * 1 := by ring
        _ ≤ _ := by gcongr; norm_num
        _ ≤ Real.exp (c1 * S / 4) := hbase
    have heS_half : Real.exp (-S) ≤ 1 / 2 := by
      have h1 : Real.exp (-S) ≤ Real.exp (-(c1 * S / 4)) :=
        Real.exp_le_exp.2 (by linarith only [hc1S_pos, Real.exp_le_exp.1 hexpS])
      have h2 : Real.exp (-(c1 * S / 4)) ≤ 1 / 2 := by
        rw [Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
          inv_le_inv₀ (Real.exp_pos _) two_pos]
        linarith only [hexp_big]
      exact h1.trans h2
    have h1 := abs_log_one_add_le_two_mul ((hY_rat i).le.trans heS_half)
    rw [add_sub_cancel] at h1
    exact h1.trans (by linarith only [hY_rat i])
  have hfd_le : |fderiv ℝ E.norm (siteVec Yi) (siteVec vi)| ≤
      2 * Real.exp (-S) + ((d : ℝ) + 20 * E.scale) * (1 + (supNorm vi : ℝ)) ^ 2 / n := by
    have htri := abs_sub_le (0 : ℝ)
      (Real.log (twoPoint p (x (y'Label ph.labels cl.extraLabels d i.val)) (x 0) /
        twoPoint p (x (yLabel ph.labels cl.extraLabels d i.val)) (x 0)))
      (-fderiv ℝ E.norm (siteVec Yi) (siteVec vi))
    simp only [zero_sub, abs_neg] at htri
    linarith only [htri, hlog_rat, hlr]
  have h4dB := probe_derivative_error hd_nn hB0 (mul_nonneg hB0 hS_pos.le) E.one_le_scale
    hD0_one (Nat.cast_nonneg _) hvi_le hB_le hc1S_pos hni hexpS (by rw [hEscale]; exact hbase)
  have h4d_bound : 2 * Real.exp (-S) + ((d : ℝ) + 20 * E.scale) * (1 + (supNorm vi : ℝ)) ^ 2 / n <
      (1 / B) / (4 * (d : ℝ)) := by
    have hBpos : 0 < B := subcriticalScale_pos d p
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    rw [div_div, lt_div_iff₀ (by positivity)]
    linarith only [h4dB]
  exact lt_of_le_of_lt hfd_le (h4d_bound.trans_le (div_le_div_of_nonneg_right hlam_ge
    (by positivity)))

/-- A short nonsingular frame has a column with nonnegligible mixed derivative. -/
private theorem probe_hessian_max_lower {d nP nC : ℕ} (hd : 2 ≤ d)
    {K : Site d → ℝ} (E : KernelExpansion d K) {x : ℕ → Site d} {Yi vi : Site d}
    (hn_pos : 0 < (supNorm Yi : ℝ)) (hvi_ge1 : (1 : ℝ) ≤ supNorm vi)
    (hgrad : |fderiv ℝ E.norm (siteVec Yi) (siteVec vi)| <
      E.norm (Pi.single (⟨0, by omega⟩ : Fin d) 1) / (4 * (d : ℝ)))
    (hU_sh : ∀ j : Fin d, supNorm (x (uLabel nP nC j.val) - x 0) ≤ stepBound d)
    (hdet : (Matrix.of fun a j : Fin d => (x (uLabel nP nC j.val) - x 0) a).det ≠ 0) :
    ∃ j0 : Fin d,
      1 / (16 * (d : ℝ) ^ 5 * ((d : ℝ) + 1) * (frameDenom d : ℝ) ^ 2 * E.scale *
          (supNorm Yi : ℝ)) ≤
        |iteratedFDeriv ℝ 2 E.norm (siteVec Yi)
          ![siteVec vi, siteVec (x (uLabel nP nC j0.val) - x 0)]| := by
  set D0 := frameDenom d
  set n : ℝ := (supNorm Yi : ℝ)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hD0_one : (1 : ℝ) ≤ D0 := by exact_mod_cast one_le_frameDenom (by omega)
  have hY_pos : 0 < ‖siteVec Yi‖ := by rw [norm_siteVec]; exact hn_pos
  have hv_ge : 1 ≤ ‖siteVec vi‖ := by rw [norm_siteVec]; exact hvi_ge1
  let u := ‖siteVec vi‖⁻¹ • siteVec vi
  have hv0 := zero_lt_one.trans_le hv_ge
  have hu_norm : ‖u‖ ≤ 1 := by
    unfold u
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0.ne']
  have hu_ge : 1 / (16 * (d : ℝ) ^ 4 * E.scale * n) ≤
      iteratedFDeriv ℝ 2 E.norm (siteVec Yi) ![siteVec vi, u] := by
    have h := E.norm_hessian_ge_of_abs_fderiv_le (norm_pos_iff.mp hY_pos) ⟨0, by omega⟩
      (hgrad.le.trans (le_mul_of_one_le_right (div_nonneg (apply_nonneg _ _) (by positivity))
        hv_ge))
    have hsm := E.norm_hessian_smul_smul (siteVec Yi) (siteVec vi) (siteVec vi) 1 ‖siteVec vi‖⁻¹
    rw [one_smul, one_mul] at hsm
    unfold u
    rw [hsm, inv_mul_eq_div, le_div_iff₀ hv0, div_mul_eq_mul_div, one_mul]
    rw [norm_siteVec Yi] at h
    exact (div_le_div_of_nonneg_right (le_self_pow₀ hv_ge (by decide : (2 : ℕ) ≠ 0))
      (by have := E.scale_pos; positivity)).trans h
  let U_mat : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun a j =>
    (x (uLabel nP nC j.val) - x 0) a
  have hU_entry : ∀ a j : Fin d, |U_mat a j| ≤ stepBound d := fun a j => by
    simp only [U_mat, Matrix.of_apply]; rw [Int.abs_eq_natAbs]
    exact_mod_cast (natAbs_le_supNorm _ a).trans (hU_sh j)
  let c : Fin d → ℝ := Matrix.mulVec (U_mat.map (Int.cast : ℤ → ℝ))⁻¹ u
  have hc_le : ∀ j : Fin d, |c j| ≤ D0 := fun j => by
    have h1 := Matrix.abs_inv_mulVec_le (K := ℝ) hU_entry hdet (y := u) (B := 1)
      (fun a => (norm_le_pi_norm u a).trans hu_norm) j
    rw [Fintype.card_fin, mul_one] at h1
    have hpow : (stepBound d : ℝ) ^ (d - 1) ≤ (stepBound d : ℝ) ^ d :=
      pow_le_pow_right₀ (by exact_mod_cast one_le_stepBound (by omega)) (Nat.sub_le d 1)
    have hD0_eq : (D0 : ℝ) = (d.factorial : ℝ) * (stepBound d : ℝ) ^ d := by simp [D0, frameDenom]
    rw [hD0_eq]
    exact h1.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))
  have hu_decomp : u = ∑ j : Fin d, c j • siteVec (x (uLabel nP nC j.val) - x 0) := by
    have hdetR : (U_mat.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
      rw [← Int.cast_det]; exact Int.cast_ne_zero.2 hdet
    have hmul : Matrix.mulVec (U_mat.map (Int.cast : ℤ → ℝ)) c = u := by
      dsimp only [c]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetR),
        Matrix.one_mulVec]
    ext a
    have ha := (congrFun hmul a).symm
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, U_mat, Matrix.of_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, siteVec] at ha ⊢
    exact ha.trans (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  have hH_sum : iteratedFDeriv ℝ 2 E.norm (siteVec Yi) ![siteVec vi, u] =
      ∑ j : Fin d, c j * iteratedFDeriv ℝ 2 E.norm (siteVec Yi)
        ![siteVec vi, siteVec (x (uLabel nP nC j.val) - x 0)] := by
    rw [hu_decomp, bilinear_sum_smul_right]
  have hne_fin : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨j0, -, hj0_max⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin d => |iteratedFDeriv ℝ 2 E.norm (siteVec Yi)
      ![siteVec vi, siteVec (x (uLabel nP nC j.val) - x 0)]|) hne_fin
  refine ⟨j0, ?_⟩
  have hsum_le : |iteratedFDeriv ℝ 2 E.norm (siteVec Yi) ![siteVec vi, u]| ≤
      (d : ℝ) * (D0 : ℝ) * |iteratedFDeriv ℝ 2 E.norm (siteVec Yi)
        ![siteVec vi, siteVec (x (uLabel nP nC j0.val) - x 0)]| := by
    rw [hH_sum]
    calc |∑ j : Fin d, c j * iteratedFDeriv ℝ 2 E.norm (siteVec Yi)
            ![siteVec vi, siteVec (x (uLabel nP nC j.val) - x 0)]|
        ≤ ∑ j : Fin d, |c j * iteratedFDeriv ℝ 2 E.norm (siteVec Yi)
            ![siteVec vi, siteVec (x (uLabel nP nC j.val) - x 0)]| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin d, |c j| * |iteratedFDeriv ℝ 2 E.norm (siteVec Yi)
            ![siteVec vi, siteVec (x (uLabel nP nC j.val) - x 0)]| :=
          Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ _j : Fin d, (D0 : ℝ) * |iteratedFDeriv ℝ 2 E.norm (siteVec Yi)
            ![siteVec vi, siteVec (x (uLabel nP nC j0.val) - x 0)]| :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul (hc_le j) (hj0_max j (Finset.mem_univ _)) (abs_nonneg _) (by positivity)
      _ = _ := by simp [mul_assoc]
  have hvi_denom : 1 / (16 * (d : ℝ) ^ 4 * ((d : ℝ) + 1) * (D0 : ℝ) * E.scale * n) ≤
      1 / (16 * (d : ℝ) ^ 4 * E.scale * n) := by
    have hfac : 1 ≤ ((d : ℝ) + 1) * (D0 : ℝ) :=
      one_le_mul_of_one_le_of_one_le (by simp) hD0_one
    have := E.scale_pos
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    rw [mul_assoc (16 * (d : ℝ) ^ 4) ((d : ℝ) + 1)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) hfac) E.scale_pos.le) hn_pos.le
  have h_abs : 1 / (16 * (d : ℝ) ^ 4 * ((d : ℝ) + 1) * (D0 : ℝ) * E.scale * n) ≤
      |iteratedFDeriv ℝ 2 E.norm (siteVec Yi) ![siteVec vi, u]| :=
    (hvi_denom.trans hu_ge).trans (le_abs_self _)
  have hstep := h_abs.trans hsum_le
  have hD0_pos : (0 : ℝ) < D0 := by linarith only [hD0_one]
  rw [← div_le_iff₀' (by positivity : 0 < (d : ℝ) * (D0 : ℝ))] at hstep
  have heq : 1 / (16 * (d : ℝ) ^ 4 * ((d : ℝ) + 1) * (D0 : ℝ) * E.scale * n) /
      ((d : ℝ) * (D0 : ℝ)) =
      1 / (16 * (d : ℝ) ^ 5 * ((d : ℝ) + 1) * (D0 : ℝ) ^ 2 * E.scale * n) := by
    have hsc := E.scale_pos
    field_simp [hd_pos.ne', hD0_pos.ne', hsc.ne', hn_pos.ne']
  rwa [heq] at hstep

private theorem pivot_error_le {d D E L t n : ℝ} (hd : 0 < d) (hD : 1 ≤ D) (hE : 1 ≤ E)
    (hL : 1 ≤ L) (ht : 0 < t) (hn : Real.exp t ≤ n)
    (hbase : 10 ^ 6 * (d + 1) ^ 8 * E ^ 4 * L ^ 10 * D ^ 4 ≤ Real.exp (t / 4)) :
    Real.exp (t / 4) / n ^ 2 ≤ 1 / (32 * d ^ 5 * (d + 1) * D ^ 2 * E * n) := by
  have hd1 : 1 ≤ d + 1 := le_add_of_nonneg_left hd.le
  have hcoef : 32 * d ^ 5 * (d + 1) * D ^ 2 * E ≤ Real.exp (t / 4) := by
    have ha : d ^ 5 * (d + 1) ≤ (d + 1) ^ 8 := by
      calc _ ≤ (d + 1) ^ 5 * (d + 1) := by gcongr; linarith only
        _ = (d + 1) ^ 6 := (pow_succ _ _).symm
        _ ≤ _ := pow_le_pow_right₀ hd1 (by decide)
    have he := le_self_pow₀ hE (by decide : (4 : ℕ) ≠ 0)
    have hl := one_le_pow₀ hL (n := 10)
    have hD' : D ^ 2 ≤ D ^ 4 := pow_le_pow_right₀ hD (by decide)
    calc _ = 32 * (d ^ 5 * (d + 1)) * E * 1 * D ^ 2 := by ring
      _ ≤ 10 ^ 6 * (d + 1) ^ 8 * E ^ 4 * L ^ 10 * D ^ 4 := by gcongr; norm_num
      _ ≤ _ := hbase
  have hmul : 32 * d ^ 5 * (d + 1) * D ^ 2 * E * Real.exp (t / 4) ≤ n := by
    calc _ ≤ Real.exp (t / 4) * Real.exp (t / 4) := by gcongr
      _ ≤ Real.exp t := by rw [← Real.exp_add]; gcongr; linarith only [ht]
      _ ≤ n := hn
  have hn0 := (Real.exp_pos _).trans_le hn
  rw [div_le_div_iff₀ (sq_pos_of_pos hn0) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hmul hn0.le]

private theorem half_pivot_le {d D E n V H ε : ℝ}
    (hH : 1 / (16 * d ^ 5 * (d + 1) * D ^ 2 * E * n) ≤ |H|)
    (hV : |V - H| ≤ ε) (hε : ε ≤ 1 / (32 * d ^ 5 * (d + 1) * D ^ 2 * E * n)) :
    1 / (32 * d ^ 5 * (d + 1) * D ^ 2 * E * n) ≤ |V| := by
  have heq : 1 / (16 * d ^ 5 * (d + 1) * D ^ 2 * E * n) =
      2 * (1 / (32 * d ^ 5 * (d + 1) * D ^ 2 * E * n)) := by
    rw [← mul_div_assoc, show 32 * d ^ 5 * (d + 1) * D ^ 2 * E * n =
      2 * (16 * d ^ 5 * (d + 1) * D ^ 2 * E * n) by ring]
    exact (mul_div_mul_left _ _ two_ne_zero).symm
  have h := abs_sub_abs_le_abs_sub H V
  rw [abs_sub_comm] at h
  linarith only [hH, hV, hε, h, heq]

/-- The designated pivot dominates a large entry in its row. -/
theorem vForm_pivot_lower_of_accepts {d b g C_cl : ℕ} (hd : 2 ≤ d)
    {ph : ScaleBlock} {cl : ClockBlock} (hcl : cl.Sound d C_cl)
    {p : unitInterval} (hp : 0 < p) (hpc : p < criticalBias d)
    {E : KernelExpansion d (twoPoint p 0)} (hEnorm : E.norm = decayNorm p)
    (hEscale : E.scale = ruleExpansionScale d p)
    {P : PolyList ℕ} {x : ℕ → Site d}
    (hacc : Accepts (ruleTests ph cl (ruleMargin d b g C_cl) d b g P) (pairReading p x))
    (hr : RuleReadings d b g C_cl ph cl p P x)
    (hdet : (Matrix.of fun a j : Fin d =>
      (x (uLabel ph.labels cl.extraLabels j.val) - x 0) a).det ≠ 0)
    (i : Fin d) :
    1 / (32 * (d : ℝ) ^ 5 * ((d : ℝ) + 1) * (frameDenom d : ℝ) ^ 2 * E.scale *
      (supNorm (x (yLabel ph.labels cl.extraLabels d i.val) - x 0) : ℝ)) ≤
      |(vForm ph.labels cl.extraLabels d i.val
        (uLabel ph.labels cl.extraLabels ((i.val + 1) % d))).eval (pairReading p x)| := by
  set S := (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x)
  set c1 : ℝ := 1 / (3 * (max C_cl 1 : ℕ))
  set B := subcriticalScale d p
  set D0 := frameDenom d
  set w := ph.scale.eval (pairReading p x)
  set Yi := x (yLabel ph.labels cl.extraLabels d i.val) - x 0
  set vi := x (y'Label ph.labels cl.extraLabels d i.val) -
    x (yLabel ph.labels cl.extraLabels d i.val)
  set n : ℝ := (supNorm Yi : ℝ)
  have ⟨hw0, hw_half, _, hYi, _⟩ := hr
  obtain ⟨hS_pos, hexpS, hbase⟩ := hr.ratio_bounds hd
  obtain ⟨hU_sh, hY_sh⟩ := frame_short_steps_of_accepts hd hp hpc hacc
  obtain ⟨-, -, -, -, hV_rat, -, -⟩ := readout_bounds_of_accepts hcl hp hpc hacc hw0 hw_half
  have hc1_pos : 0 < c1 := by positivity
  have hc1S_pos : 0 < c1 * S := mul_pos hc1_pos hS_pos
  have hni : Real.exp (c1 * S) ≤ n := hYi i
  have hn_pos : 0 < n := (Real.exp_pos _).trans_le hni
  have hD0_one : (1 : ℝ) ≤ D0 := by exact_mod_cast one_le_frameDenom (by omega)
  have hD0_ge : (stepBound d : ℝ) ≤ D0 :=
    Nat.cast_le.mpr (stepBound_le_frameDenom (by omega))
  have hE1 : 1 ≤ ruleExpansionScale d p := one_le_ruleExpansionScale d p
  have hB0 : 0 ≤ B := (subcriticalScale_pos d p).le
  have h1BS : 1 ≤ 1 + B * S := le_add_of_nonneg_right (mul_nonneg hB0 hS_pos.le)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hvi_le : (supNorm vi : ℝ) ≤ D0 := (Nat.cast_le.2 (hY_sh i).2).trans hD0_ge
  have hvi_ge1 : (1 : ℝ) ≤ supNorm vi := by
    have hne : vi ≠ 0 := sub_ne_zero.2 (hY_sh i).1.symm
    exact_mod_cast Nat.pos_of_ne_zero fun h0 => hne (supNorm_eq_zero.1 h0)
  have hgrad := probe_grad_small_of_accepts hd hcl hp hpc hEnorm hEscale hacc hr i hvi_le
  obtain ⟨j0, hH_j0⟩ := probe_hessian_max_lower hd E hn_pos hvi_ge1 hgrad
    (fun j => (hU_sh j).2) hdet
  have hUj0 : (supNorm (x (uLabel ph.labels cl.extraLabels j0.val) - x 0) : ℝ) ≤
      (D0 : ℝ) + B * S := by
    have h1 := (Nat.cast_le.2 (hU_sh j0).2).trans hD0_ge
    linarith only [h1, mul_nonneg hB0 hS_pos.le]
  have hv_err := vForm_sub_hessian_le hp hEscale hD0_one hB0 hS_pos hc1_pos hbase hni hvi_le hUj0
  have herr_small := pivot_error_le hd_pos hD0_one E.one_le_scale h1BS hc1S_pos hni
    (by rw [hEscale]; exact hbase)
  have hV_j0 := half_pivot_le hH_j0 hv_err herr_small
  by_cases hj0_eq : j0.val = (i.val + 1) % d
  · rwa [hj0_eq] at hV_j0
  · obtain ⟨hVip_ne, hrat_lt⟩ := hV_rat i j0 hj0_eq
    have hVip_pos : 0 < |(vForm ph.labels cl.extraLabels d i.val
        (uLabel ph.labels cl.extraLabels ((i.val + 1) % d))).eval (pairReading p x)| :=
      abs_pos.2 hVip_ne
    rw [abs_div, div_lt_iff₀ hVip_pos] at hrat_lt
    have heS1 : Real.exp (-S) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [hS_pos])
    have hle := mul_le_of_le_one_left hVip_pos.le heS1
    linarith only [hV_j0, hrat_lt, hle]

end Percolation.Lattice.UniformFlag
