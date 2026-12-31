/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.SecondDifference
public import Percolation.Undecidability.Lattice.UniformFlag.Rule.Margin
public import Percolation.Undecidability.Lattice.UniformFlag.Rule.Tests

/-!
# Mixed ratios and the Hessian

Outline: `GUIDE.md` §10.18. The logarithm of the translated cross-ratio is a mixed difference of
the logarithm of the kernel. Passing back from the logarithm costs a quadratic error, which the
clock margin controls.
-/

@[expose] public section

open Filter Finset PosetLaws
open scoped Topology

namespace Percolation.Lattice.UniformFlag

/-- Expansion of a bilinear form in its second argument along a finite system of vectors. -/
theorem bilinear_sum_smul_right {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (F : V [×2]→L[ℝ] ℝ) (u : V) (c : ι → ℝ) (v : ι → V) :
    F ![u, ∑ j, c j • v j] = ∑ j, c j * F ![u, v j] := by
  let L := continuousMultilinearCurryFin1 ℝ V ℝ (F.curryLeft u)
  have hL (z : V) : F ![u, z] = L z := by
    dsimp only [L, continuousMultilinearCurryFin1_apply, ContinuousMultilinearMap.curryLeft_apply]
    congr 1
    ext j; fin_cases j <;> rfl
  simp only [hL, map_sum, map_smul, smul_eq_mul]

/-- Recover a mixed ratio from its logarithm with quadratic error in the main term. -/
theorem abs_ratio_sub_le_of_log {v H : ℝ} (hv : 0 < v + 1) (hH : |H| ≤ 1 / 4)
    (herr : |Real.log (v + 1) - H| ≤ 1 / 4) :
    |v - H| ≤ 4 * H ^ 2 + 2 * |Real.log (v + 1) - H| := by
  have h := Real.abs_exp_sub_one_sub_le (le_refl |H|)
    (le_refl |Real.log (v + 1) - H|) (by linarith only [hH, herr])
  rw [Real.exp_log hv, add_sub_cancel_right] at h
  refine h.trans ?_
  set r := |Real.log (v + 1) - H|
  have hr : 0 ≤ r := abs_nonneg _
  rw [← sq_abs H]
  nlinarith only [sq_nonneg (|H| - r), mul_nonneg hr (sub_nonneg.mpr herr), hr, sq_nonneg |H|]

/-- Rewrite `vForm + 1` as the translated two-point cross-ratio. -/
private theorem vForm_add_one_eq_crossRatio {d nP nC : ℕ} {p : unitInterval} (hp : 0 < p)
    {x : ℕ → Site d} (i : Fin d) (X : ℕ) :
    let Yi := x (yLabel nP nC d i.val) - x 0
    let vi := x (y'Label nP nC d i.val) - x (yLabel nP nC d i.val)
    let Xz := x X - x 0
    (vForm nP nC d i.val X).eval (pairReading p x) + 1 =
      (twoPoint p 0 (Yi + vi - Xz) / twoPoint p 0 (Yi + vi)) /
      (twoPoint p 0 (Yi - Xz) / twoPoint p 0 Yi) := by
  intro Yi vi Xz
  have h1 : Yi + vi - Xz = x (y'Label nP nC d i.val) - x X := by dsimp only [Yi, vi, Xz]; abel
  have h2 : Yi + vi = x (y'Label nP nC d i.val) - x 0 := by dsimp only [Yi, vi]; abel
  have h3 : Yi - Xz = x (yLabel nP nC d i.val) - x X := by dsimp only [Yi, Xz]; abel
  have htp : ∀ a b, twoPoint p (x a) (x b) = twoPoint p 0 (x a - x b) := fun a b => by
    rw [twoPoint_comm p (x a), twoPoint_eq_zero_sub]
  rw [eval_vForm hp, sub_add_cancel, h1, h2, h3, htp, htp, htp, htp]
  rw [div_mul_eq_div_div]

/-- Upper bound `|D² E.norm (siteVec Yi) [siteVec vi, siteVec Xz]| ≤
E.scale * (1 + supNorm vi) * (1 + supNorm Xz) / supNorm Yi` from degree-`(-1)` homogeneity. -/
private theorem abs_hessian_siteVec_le {d : ℕ} {K : Site d → ℝ} (E : KernelExpansion d K)
    {Yi vi Xz : Site d} (hn_pos : 0 < (supNorm Yi : ℝ)) :
    |iteratedFDeriv ℝ 2 E.norm (siteVec Yi) ![siteVec vi, siteVec Xz]| ≤
      E.scale * (1 + (supNorm vi : ℝ)) * (1 + (supNorm Xz : ℝ)) / (supNorm Yi : ℝ) := by
  have hY : siteVec Yi ≠ 0 := norm_pos_iff.mp (by rwa [norm_siteVec])
  have h := norm_iteratedFDeriv_two_apply_le (E.norm_hessian_le hY) (siteVec vi) (siteVec Xz)
  rw [Real.norm_eq_abs, norm_siteVec, norm_siteVec, norm_siteVec, div_mul_eq_mul_div,
    div_mul_eq_mul_div] at h
  have := E.scale_pos
  exact h.trans (by gcongr <;> exact le_add_of_nonneg_left zero_le_one)

/-- The clock margin puts both displacements in range and bounds the mixed-ratio error. -/
private theorem mixed_ratio_parameters {d E D A v z t n : ℝ}
    (hd : 0 ≤ d) (hE : 1 ≤ E) (hD : 1 ≤ D) (hA : 0 ≤ A) (ht : 0 < t)
    (hv : 0 ≤ v) (hz : 0 ≤ z) (hvD : v ≤ D) (hzD : z ≤ D + A)
    (hbase : 10 ^ 6 * (d + 1) ^ 8 * E ^ 4 * (1 + A) ^ 10 * D ^ 4 ≤ Real.exp (t / 4))
    (hn : Real.exp t ≤ n) :
    10 * E ≤ n ∧ v + z ≤ n / 4 ∧ 4 * Real.exp (t / 4) ≤ n ∧
      4 * (E * (1 + v) * (1 + z)) ^ 2 + 2 * ((d + 120 * E) * (1 + v) ^ 2 * (1 + z) ^ 2) ≤
        Real.exp (t / 4) := by
  have hd1 : 1 ≤ d + 1 := le_add_of_nonneg_left hd
  have hA1 : 1 ≤ 1 + A := le_add_of_nonneg_right hA
  have h1 : 1 + v ≤ 2 * D := by linarith only [hD, hvD]
  have h2 : 1 + z ≤ 2 * D * (1 + A) := by nlinarith only [hD, hzD, hA]
  have hcoeff : 4 * E ^ 2 + 2 * (d + 120 * E) ≤ 250 * (d + 1) * E ^ 2 := by
    nlinarith only [hE, hd, mul_le_mul_of_nonneg_left (one_le_pow₀ hE (n := 2)) hd]
  have hpoly : 4 * (E * (1 + v) * (1 + z)) ^ 2 +
      2 * ((d + 120 * E) * (1 + v) ^ 2 * (1 + z) ^ 2) ≤ Real.exp (t / 4) := by
    calc _ = (4 * E ^ 2 + 2 * (d + 120 * E)) * (1 + v) ^ 2 * (1 + z) ^ 2 := by ring
      _ ≤ 250 * (d + 1) * E ^ 2 * (2 * D) ^ 2 * (2 * D * (1 + A)) ^ 2 := by gcongr
      _ = 4000 * (d + 1) * E ^ 2 * (1 + A) ^ 2 * D ^ 4 := by ring
      _ ≤ 10 ^ 6 * (d + 1) ^ 8 * E ^ 4 * (1 + A) ^ 10 * D ^ 4 := by
        have hl : d + 1 ≤ (d + 1) ^ 8 := le_self_pow₀ hd1 (by decide)
        have he : E ^ 2 ≤ E ^ 4 := pow_le_pow_right₀ hE (by decide)
        have ha : (1 + A) ^ 2 ≤ (1 + A) ^ 10 := pow_le_pow_right₀ hA1 (by decide)
        gcongr; norm_num
      _ ≤ _ := hbase
  have hprod : 1 + (v + z) ≤ E * (1 + v) * (1 + z) := by
    calc _ ≤ 1 * (1 + v) * (1 + z) := by nlinarith only [mul_nonneg hv hz]
      _ ≤ _ := by gcongr
  have hprod1 : 1 ≤ E * (1 + v) * (1 + z) := by linarith only [hprod, hv, hz]
  have hmain := le_self_pow₀ hprod1 (by decide : (2 : ℕ) ≠ 0)
  have hrem : 10 * E ≤ (d + 120 * E) * (1 + v) ^ 2 * (1 + z) ^ 2 := by
    have hv1 := one_le_pow₀ (le_add_of_nonneg_right hv : 1 ≤ 1 + v) (n := 2)
    have hz1 := one_le_pow₀ (le_add_of_nonneg_right hz : 1 ≤ 1 + z) (n := 2)
    have hle : 10 * E ≤ d + 120 * E := by linarith only [hd, hE]
    calc _ = 10 * E * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have hbig : 4 ≤ Real.exp (t / 4) := by linarith only [hpoly, hmain, hprod1, hrem, hE]
  have h4 : 4 * Real.exp (t / 4) ≤ n := by
    calc _ ≤ Real.exp (t / 4) * Real.exp (t / 4) := by gcongr
      _ ≤ Real.exp t := by rw [← Real.exp_add]; gcongr; linarith only [ht]
      _ ≤ n := hn
  exact ⟨by linarith only [h4, hpoly, hmain, hprod1, hrem, hE],
    by linarith only [h4, hpoly, hprod, hmain, hrem, hE, hbig], h4, hpoly⟩

/-- For `n ≥ max 1 (4 * R)` and `4 * A ^ 2 + 2 * M ≤ R`, an approximation of the log ratio
by a term of size at most `A / n` with error `M / n²` approximates the ratio minus one
with error at most `R / n²`. -/
theorem mixed_ratio_error {v H n R A M : ℝ} (hv : 0 < v + 1)
    (hn : 1 ≤ n) (hR : 4 * R ≤ n) (hM : 0 ≤ M) (hpoly : 4 * A ^ 2 + 2 * M ≤ R)
    (hH : |H| ≤ A / n) (hL : |Real.log (v + 1) - H| ≤ M / n ^ 2) :
    |v - H| ≤ R / n ^ 2 := by
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hH' : |H| ≤ 1 / 4 := by
    refine hH.trans ((div_le_iff₀ hn0).mpr ?_)
    nlinarith only [hR, hM, hpoly, hn, sq_nonneg (2 * A - 1)]
  have hL' : |Real.log (v + 1) - H| ≤ 1 / 4 := by
    refine hL.trans ((div_le_iff₀ (sq_pos_of_pos hn0)).mpr ?_)
    nlinarith only [hR, hpoly, hn, sq_nonneg A]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hH 2
  rw [sq_abs, div_pow] at hs
  refine (abs_ratio_sub_le_of_log hv hH' hL').trans ?_
  calc _ ≤ 4 * (A ^ 2 / n ^ 2) + 2 * (M / n ^ 2) := by gcongr
    _ = (4 * A ^ 2 + 2 * M) / n ^ 2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hpoly (sq_nonneg _)

/-- Quantitative approximation of `V_i(X) = vForm ... i X` by the second derivative
`D² E.norm (Y_i) [v_i, X - A]`, with `O(1 / n_i ^ 2)` error bounded by `exp(c1 * S / 4) / n_i^2`. -/
theorem vForm_sub_hessian_le {d : ℕ}
    {nP nC D0 : ℕ} {p : unitInterval} (hp : 0 < p) {E : KernelExpansion d (twoPoint p 0)}
    {x : ℕ → Site d} {i : Fin d} {X : ℕ} {c1 S B : ℝ}
    (hEscale : E.scale = ruleExpansionScale d p) (hD0_one : (1 : ℝ) ≤ D0) (hB0 : 0 ≤ B)
    (hS_pos : 0 < S) (hc1_pos : 0 < c1)
    (hbase : 10 ^ 6 * (d + 1 : ℝ) ^ 8 * ruleExpansionScale d p ^ 4 * (1 + B * S) ^ 10 *
      (D0 : ℝ) ^ 4 ≤ Real.exp (c1 * S / 4))
    (hni : Real.exp (c1 * S) ≤ (supNorm (x (yLabel nP nC d i.val) - x 0) : ℝ))
    (hvi : (supNorm (x (y'Label nP nC d i.val) - x (yLabel nP nC d i.val)) : ℝ) ≤ D0)
    (hXz : (supNorm (x X - x 0) : ℝ) ≤ (D0 : ℝ) + B * S) :
    |(vForm nP nC d i.val X).eval (pairReading p x) -
      iteratedFDeriv ℝ 2 E.norm (siteVec (x (yLabel nP nC d i.val) - x 0))
        ![siteVec (x (y'Label nP nC d i.val) - x (yLabel nP nC d i.val)),
          siteVec (x X - x 0)]| ≤
      Real.exp (c1 * S / 4) / (supNorm (x (yLabel nP nC d i.val) - x 0) : ℝ) ^ 2 := by
  set Yi := x (yLabel nP nC d i.val) - x 0
  set vi := x (y'Label nP nC d i.val) - x (yLabel nP nC d i.val)
  set Xz := x X - x 0
  set n : ℝ := (supNorm Yi : ℝ)
  set Hval : ℝ := iteratedFDeriv ℝ 2 E.norm (siteVec Yi) ![siteVec vi, siteVec Xz]
  have hc1S_pos : 0 < c1 * S := mul_pos hc1_pos hS_pos
  have hn_pos : 0 < n := (Real.exp_pos _).trans_le hni
  rw [← hEscale] at hbase
  obtain ⟨hn_10E, hvX_q, h4, hpoly⟩ := mixed_ratio_parameters (Nat.cast_nonneg d)
    E.one_le_scale hD0_one (mul_nonneg hB0 hS_pos.le) hc1S_pos (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hvi hXz hbase hni
  have hmix := E.abs_log_crossRatio_sub_hessian_le hn_10E hvX_q
  set v_val := (vForm nP nC d i.val X).eval (pairReading p x)
  have hv_add_one := vForm_add_one_eq_crossRatio (nP := nP) (nC := nC) hp (x := x) i X
  have hv_pos : 0 < v_val + 1 := by
    rw [hv_add_one]
    exact div_pos (div_pos (twoPoint_pos hp _ _) (twoPoint_pos hp _ _))
      (div_pos (twoPoint_pos hp _ _) (twoPoint_pos hp _ _))
  set L : ℝ := Real.log (v_val + 1)
  have hL_eq : L = Real.log (twoPoint p 0 (Yi + vi - Xz) / twoPoint p 0 (Yi + vi)) -
      Real.log (twoPoint p 0 (Yi - Xz) / twoPoint p 0 Yi) := by
    dsimp only [L]
    rw [hv_add_one, Real.log_div (div_pos (twoPoint_pos hp _ _) (twoPoint_pos hp _ _)).ne'
      (div_pos (twoPoint_pos hp _ _) (twoPoint_pos hp _ _)).ne']
  rw [← hL_eq] at hmix
  have hH_le : |Hval| ≤ E.scale * (1 + (supNorm vi : ℝ)) * (1 + (supNorm Xz : ℝ)) / n :=
    abs_hessian_siteVec_le E hn_pos
  have hn1 : 1 ≤ n := (Real.one_le_exp hc1S_pos.le).trans hni
  exact mixed_ratio_error hv_pos hn1 h4 (by have := E.scale_pos; positivity) hpoly hH_le hmix

/-- A displacement bounded by the frame size plus the mark radius lies in the range of the
first-difference estimate. -/
theorem firstDifference_range {d E D A t n z : ℝ} (hd : 0 ≤ d) (hE : 1 ≤ E) (hD : 1 ≤ D)
    (hA : 0 ≤ A) (ht : 0 < t) (hz : 0 ≤ z) (hzD : z ≤ D + A)
    (hbase : 10 ^ 6 * (d + 1) ^ 8 * E ^ 4 * (1 + A) ^ 10 * D ^ 4 ≤ Real.exp (t / 4))
    (hn : Real.exp t ≤ n) : 10 * E ≤ n ∧ z ≤ n / 4 := by
  obtain ⟨h₁, h₂, -⟩ := mixed_ratio_parameters hd hE hD hA ht le_rfl hz
    (zero_le_one.trans hD) hzD hbase hn
  exact ⟨h₁, (zero_add z).symm.le.trans h₂⟩

end Percolation.Lattice.UniformFlag
