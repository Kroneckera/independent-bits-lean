/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.Equation
public import Percolation.Undecidability.Lattice.FixedBias.MixedRuler.Computable
public import Percolation.Undecidability.Lattice.FixedBias.MixedRuler.Sound.Geometry
public import Percolation.Undecidability.Lattice.FixedBias.MixedRuler.Sound.Readings

/-!
# Decoding a negative placement

Outline: `GUIDE.md` §10.17. First round the checksum and apply the coprime criterion. The
decoded inputs are now integers, so the second rounding uses ordinary integral evaluation.
The reward excludes every nonpositive mark.
-/

@[expose] public section

open PosetLaws

namespace Percolation.Lattice.MixedRuler

open Finset

variable {d : ℕ} {K : Site d → ℝ}

/-- Translation to the first anchor leaves every pair reading unchanged. -/
private theorem pairReadingK_translate (K : Site d → ℝ) (x : ℕ → Site d) :
    pairReadingK K (fun n => x n - x 0) = pairReadingK K x := by
  ext ⟨i, j⟩
  simp [pairReadingK]

/-- In a negative normalized expression, each nonnegative term is below the reward. -/
private theorem extract_penalty_from_bracket {M L1 L2 L3 L4 L5 L6 Gval Jval Rval : ℝ}
    (hM1 : 1 ≤ M) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2) (hL3 : 0 ≤ L3) (hL4 : 0 ≤ L4) (hL5 : 0 ≤ L5)
    (hL6 : 0 ≤ L6) (hR_lt1 : Rval < 1)
    (hbrack : M ^ 2 * (L1 + L2 + L3 + L4 + L5 + L6) + 4 * Gval ^ 2 + 4 * Jval ^ 2 - Rval < 0) :
    0 < Rval ∧ |Gval| < 1 / 2 ∧ |Jval| < 1 / 2 ∧
    M ^ 2 * L1 < 1 ∧ M ^ 2 * L2 < 1 ∧ M ^ 2 * L3 < 1 ∧
    M ^ 2 * L4 < 1 ∧ L4 < 1 ∧ L5 < 1 ∧ L6 < 1 := by
  have hM2_ge1 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
  have hL_nn : 0 ≤ M ^ 2 * (L1 + L2 + L3 + L4 + L5 + L6) :=
    mul_nonneg (sq_nonneg M) (by linarith only [hL1, hL2, hL3, hL4, hL5, hL6])
  have hG_nn : 0 ≤ 4 * Gval ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have hJ_nn : 0 ≤ 4 * Jval ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have hR_pos : 0 < Rval := by linarith only [hbrack, hL_nn, hG_nn, hJ_nn]
  have hG_lt : |Gval| < 1 / 2 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by
    rw [sq_abs]; linarith only [hbrack, hL_nn, hJ_nn, hR_lt1])
  have hJ_lt : |Jval| < 1 / 2 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by
    rw [sq_abs]; linarith only [hbrack, hL_nn, hG_nn, hR_lt1])
  have hL_lt1 : M ^ 2 * (L1 + L2 + L3 + L4 + L5 + L6) < 1 := by
    linarith only [hbrack, hG_nn, hJ_nn, hR_lt1]
  have hpart : ∀ {t : ℝ}, t ≤ L1 + L2 + L3 + L4 + L5 + L6 → M ^ 2 * t < 1 := fun ht =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht (sq_nonneg M)) hL_lt1
  have h1 : M ^ 2 * L1 < 1 := hpart (by linarith only [hL2, hL3, hL4, hL5, hL6])
  have h2 : M ^ 2 * L2 < 1 := hpart (by linarith only [hL1, hL3, hL4, hL5, hL6])
  have h3 : M ^ 2 * L3 < 1 := hpart (by linarith only [hL1, hL2, hL4, hL5, hL6])
  have h4 : M ^ 2 * L4 < 1 := hpart (by linarith only [hL1, hL2, hL3, hL5, hL6])
  have h5 : M ^ 2 * L5 < 1 := hpart (by linarith only [hL1, hL2, hL3, hL4, hL6])
  have h6 : M ^ 2 * L6 < 1 := hpart (by linarith only [hL1, hL2, hL3, hL4, hL5])
  exact ⟨hR_pos, hG_lt, hJ_lt, h1, h2, h3, h4,
    lt_of_le_of_lt (le_mul_of_one_le_left hL4 hM2_ge1) h4,
    lt_of_le_of_lt (le_mul_of_one_le_left hL5 hM2_ge1) h5,
    lt_of_le_of_lt (le_mul_of_one_le_left hL6 hM2_ge1) h6⟩

private theorem abs_lt_inv_of_mul_sq_lt_one {M t : ℝ} (hM : 0 < M) (h : M ^ 2 * t ^ 2 < 1) :
    |t| < 1 / M :=
  lt_of_pow_lt_pow_left₀ 2 (div_nonneg zero_le_one hM.le) (by
    rw [sq_abs, div_pow, one_pow]; exact (lt_div_iff₀' (sq_pos_of_pos hM)).2 h)

private theorem abs_ruler_lt_of_height_penalty {M H Q h : ℝ} (hM : 0 < M) (hH1 : 1 ≤ H)
    (hQ_pos : 0 < Q) (hQ_le2 : Q ≤ 2) (hL4 : M ^ 2 * (H ^ 16 * h ^ 2 / Q) < 1) :
    |h| < 2 / M := by
  have hmul : M ^ 2 * (h ^ 2 / Q) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (sq_nonneg h) (one_le_pow₀ hH1)) hQ_pos.le) (sq_nonneg M)) hL4
  rw [mul_div_assoc', div_lt_one hQ_pos] at hmul
  have h1 : h ^ 2 < Q / M ^ 2 := (lt_div_iff₀' (sq_pos_of_pos hM)).2 hmul
  refine lt_of_pow_lt_pow_left₀ 2 (div_nonneg (by norm_num) hM.le) ?_
  rw [sq_abs, div_pow (2 : ℝ) M 2]
  exact h1.trans (div_lt_div_of_pos_right (by linarith only [hQ_le2]) (sq_pos_of_pos hM))

/-- A negative placement passes the geometric and arithmetic tests. -/
private theorem sound_extract_penalty_bounds (E : KernelExpansion d K) {b g : ℕ}
    (param : MixedRulerParam) (hM1 : 1 ≤ param.penalty)
    (hm_odd : ∀ i < b, 2 * halfMod param i + 1 = modulus param i)
    (hρ_pos : 0 < (param.signThresh : ℝ))
    {D : PolyList ℕ} (hD : D.UsesOnly {i | i < b}) (hDg : D.degree ≤ g)
    {x : ℕ → Site d} (hx0 : x 0 = 0)
    (heval_neg : (mixedRulerPoly param b g D).eval (pairReadingK K x) < 0) :
    let μ := pairReadingK K x
    let M : ℝ := (param.penalty : ℝ)
    let H : ℝ := (heightBound param b g D : ℝ)
    let h : ℝ := sPoly.eval μ / K (x 2)
    sPoly.eval μ ≠ 0 ∧
    (param.signThresh : ℝ) * (pPoly b).eval μ < (p'Poly b).eval μ ∧
    |((prodMod param b : ℝ) ^ g * D.eval fun i =>
      1 + ((wPoly i).eval μ / sPoly.eval μ - (halfMod param i : ℝ)) / (modulus param i : ℝ))| <
      1 / 2 ∧
    |((prodMod param b : ℝ) * ((∑ i ∈ Finset.range b,
      ((wPoly i).eval μ / sPoly.eval μ - (halfMod param i : ℝ)) / (modulus param i : ℝ)) -
      (1 / 2 + (μ (0, 3) - μ (0, 2)) / sPoly.eval μ)))| < 1 / 2 ∧
    |K (x 1) - (param.unitApprox : ℝ)| < 1 / M ∧
    |K (x 3 - x 2) - (param.unitApprox : ℝ)| < 1 / M ∧
    K (x 2) < 1 / M ∧
    H ^ 16 * h ^ 2 < (pPoly b).eval μ + (p'Poly b).eval μ ∧
    |h| < 2 / M ∧
    (K (x 3) / K (x 2) - 1) ^ 8 + (K (x 2 - x 1) / K (x 2) - 1) ^ 8 < h ^ 6 ∧
    (∀ i < b, (K (x (4 + i) - x 2) / K (x 2) - 1) ^ 4 < h ^ 2) := by
  intro μ M H h
  have hs_ne : sPoly.eval μ ≠ 0 := fun hs0 =>
    not_lt_of_ge (eval_mixedRulerPoly_nonneg_of_s_eq_zero param b g D (fun _ => (E.pos _).le) hs0)
      heval_neg
  have hm_pos : ∀ i < b, 0 < modulus param i := fun i hi =>
    (Nat.succ_pos _).trans_eq (hm_odd i hi)
  have ha_pos : 0 < μ (0, 2) := E.pos _
  have hP_pos : 0 < (pPoly b).eval μ := by rw [eval_pPoly]; exact Finset.prod_pos fun _ _ => E.pos _
  have hP'_pos : 0 < (p'Poly b).eval μ := by
    rw [eval_p'Poly]; exact Finset.prod_pos fun _ _ => E.pos _
  have hQ_pos' : 0 < (pPoly b).eval μ + (p'Poly b).eval μ := add_pos hP_pos hP'_pos
  have hQ_pos : 0 < (qPoly b).eval μ := by rwa [qPoly, PolyList.eval_append]
  have heval := eval_mixedRulerPoly_eq param hD hDg hm_pos ha_pos hQ_pos hs_ne
  dsimp only at heval
  rw [heval] at heval_neg
  have hpref_pos := prefactor_pos param g ha_pos hQ_pos hs_ne
  have hbrack := neg_of_mul_neg_right heval_neg hpref_pos.le
  have hM1' : (1 : ℝ) ≤ M := by change (1 : ℝ) ≤ (param.penalty : ℝ); exact_mod_cast hM1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1'
  have hR_lt1 : ((p'Poly b).eval μ - (param.signThresh : ℝ) * (pPoly b).eval μ) /
      ((pPoly b).eval μ + (p'Poly b).eval μ) < 1 := by
    rw [div_lt_one hQ_pos']
    have hρP : 0 < (param.signThresh : ℝ) * (pPoly b).eval μ := mul_pos hρ_pos hP_pos
    linarith only [hρP, hP_pos]
  obtain ⟨hR_pos, hG_lt, hJ_lt, hL1_M, hL2_M, hL3_M, hL4_M, hL4_lt1, hL5_lt1, hL6_lt1⟩ :=
    extract_penalty_from_bracket hM1' (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
      (div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 16) (sq_nonneg _)) hQ_pos'.le)
      (div_nonneg (add_nonneg (Even.pow_nonneg (by decide) _) (Even.pow_nonneg (by decide) _))
        (Even.pow_nonneg (by decide) _))
      (div_nonneg (Finset.sum_nonneg fun _ _ => Even.pow_nonneg (by decide) _) (sq_nonneg _))
      hR_lt1 hbrack
  have hP'_gt : (param.signThresh : ℝ) * (pPoly b).eval μ < (p'Poly b).eval μ := by
    linarith only [(div_pos_iff_of_pos_right hQ_pos').1 hR_pos]
  have h01 : μ (0, 1) = K (x 1) := by simp only [μ, pairReadingK, hx0, sub_zero]
  have h02 : μ (0, 2) = K (x 2) := by simp only [μ, pairReadingK, hx0, sub_zero]
  have h03 : μ (0, 3) = K (x 3) := by simp only [μ, pairReadingK, hx0, sub_zero]
  have h12 : μ (1, 2) = K (x 2 - x 1) := rfl
  have h23 : μ (2, 3) = K (x 3 - x 2) := rfl
  have hAB : |K (x 1) - (param.unitApprox : ℝ)| < 1 / M := by
    rw [← h01]; exact abs_lt_inv_of_mul_sq_lt_one hM_pos hL1_M
  have hYZ : |K (x 3 - x 2) - (param.unitApprox : ℝ)| < 1 / M :=
    abs_lt_inv_of_mul_sq_lt_one hM_pos hL2_M
  have ha_lt : K (x 2) < 1 / M := by
    have h1 := abs_lt_inv_of_mul_sq_lt_one hM_pos hL3_M
    rwa [h02, abs_of_pos (E.pos _)] at h1
  have hH1 : 1 ≤ H := by
    change (1 : ℝ) ≤ (heightBound param b g D : ℝ)
    exact_mod_cast one_le_heightBound param b g D
  have hQ_le2 : (pPoly b).eval μ + (p'Poly b).eval μ ≤ 2 := by
    have h1 : (pPoly b).eval μ ≤ 1 := by
      rw [eval_pPoly]
      exact prod_le_one₀ (fun _ _ => (E.pos _).le) (fun _ _ => E.le_one _)
    have h2 : (p'Poly b).eval μ ≤ 1 := by
      rw [eval_p'Poly]
      exact prod_le_one₀ (fun _ _ => (E.pos _).le) (fun _ _ => E.le_one _)
    linarith only [h1, h2]
  rw [h02] at hL4_M hL4_lt1 hL5_lt1 hL6_lt1
  have hHQ : H ^ 16 * h ^ 2 < (pPoly b).eval μ + (p'Poly b).eval μ :=
    (div_lt_one hQ_pos').1 hL4_lt1
  have hh_lt : |h| < 2 / M := abs_ruler_lt_of_height_penalty hM_pos hH1 hQ_pos' hQ_le2 hL4_M
  have hduv : (K (x 3) / K (x 2) - 1) ^ 8 + (K (x 2 - x 1) / K (x 2) - 1) ^ 8 < h ^ 6 := by
    rw [h03, h12] at hL5_lt1
    have h6pos : 0 < h ^ 6 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul]
      exact pow_pos (sq_pos_of_ne_zero (div_ne_zero hs_ne (E.pos _).ne')) 3
    exact (div_lt_one h6pos).1 hL5_lt1
  have hxsum : ∀ i < b, (K (x (4 + i) - x 2) / K (x 2) - 1) ^ 4 < h ^ 2 := fun i hi => by
    have h2pos : 0 < h ^ 2 := sq_pos_of_ne_zero (div_ne_zero hs_ne (E.pos _).ne')
    have hlt := (div_lt_one h2pos).1 hL6_lt1
    have hsingle : (μ (2, 4 + i) / K (x 2) - 1) ^ 4 ≤
        ∑ j ∈ Finset.range b, (μ (2, 4 + j) / K (x 2) - 1) ^ 4 :=
      Finset.single_le_sum (f := fun j => (μ (2, 4 + j) / K (x 2) - 1) ^ 4)
        (fun _ _ => Even.pow_nonneg (by decide) _) (Finset.mem_range.2 hi)
    exact lt_of_le_of_lt hsingle hlt
  exact ⟨hs_ne, hP'_gt, hG_lt, hJ_lt, hAB, hYZ, ha_lt, hHQ, hh_lt, hduv, hxsum⟩

private theorem exists_int_of_dvd_offset {m h : ℕ} (hm : 0 < m) {z : ℤ}
    (hz : (m : ℤ) ∣ z - h) : ∃ k : ℤ, 1 + ((z : ℝ) - h) / m = (k : ℝ) := by
  obtain ⟨q, hq⟩ := hz
  refine ⟨1 + q, ?_⟩
  have hz' : (z : ℝ) - h = (m : ℝ) * q := by exact_mod_cast hq
  rw [hz', mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hm.ne'), Int.cast_add, Int.cast_one]

private theorem int_eq_zero_of_near_half {x : ℝ} {z : ℤ} (hx : |x| < 1 / 2)
    (hz : |x - (z : ℝ)| < 1 / 2) : z = 0 := by
  have h : |(z : ℝ)| < 1 := by
    have htri := abs_sub_abs_le_abs_sub (z : ℝ) x
    rw [abs_sub_comm] at htri
    linarith only [htri, hx, hz]
  exact Int.abs_lt_one_iff.mp (by exact_mod_cast h)

/-- First round the checksum. The offset congruences then make the equation integral. -/
private theorem rounded_tests_vanish (param : MixedRulerParam) {b g : ℕ}
    (hcop : ∀ i < b, ∀ j < b, i ≠ j → Nat.Coprime (modulus param i) (modulus param j))
    {D : PolyList ℕ} (hD : D.UsesOnly {i | i < b}) (hDg : D.degree ≤ g)
    (hm_pos : ∀ i < b, 0 < modulus param i)
    {B₀ C_H C_r n : ℝ} (hB₀1 : 1 ≤ B₀) (hCH_nn : 0 ≤ C_H) (hCr_nn : 0 ≤ C_r) (hn1 : 1 ≤ n)
    (hH_le : (heightBound param b g D : ℝ) ≤ C_H * n ^ (1 / 8 : ℝ))
    (hε_lt1 : C_r * (1 + Real.log n) ^ 2 / n ^ (1 / 4 : ℝ) < 1)
    (hG_bd : (C_H * (g : ℝ) * (B₀ + 3) ^ (g - 1) * C_r) * (1 + Real.log n) ^ (g - 1 + 2) /
      n ^ (1 / 8 : ℝ) < 1 / 2)
    (hJ_bd : (C_H * C_r) * (1 + Real.log n) ^ 2 / n ^ (1 / 8 : ℝ) < 1 / 2)
    {r : ℕ → ℝ} {r0 : ℝ} {z : ℕ → ℤ} {z0 : ℤ}
    (hz_le : ∀ i < b, |(z i : ℝ)| ≤ B₀ * (1 + Real.log n))
    (hG_lt : |(prodMod param b : ℝ) ^ g * D.eval fun i =>
      1 + (r i - (halfMod param i : ℝ)) / (modulus param i : ℝ)| < 1 / 2)
    (hJ_lt : |(prodMod param b : ℝ) * ((∑ i ∈ Finset.range b,
      (r i - (halfMod param i : ℝ)) / (modulus param i : ℝ)) - r0)| < 1 / 2)
    (hri_err : ∀ i < b, |r i - (z i : ℝ)| ≤ C_r * (1 + Real.log n) ^ 2 / n ^ (1 / 4 : ℝ))
    (hr0_err : |r0 - (z0 : ℝ)| ≤ C_r * (1 + Real.log n) ^ 2 / n ^ (1 / 4 : ℝ)) :
    (prodMod param b : ℝ) ^ g * D.eval (fun i =>
      1 + ((z i : ℝ) - (halfMod param i : ℝ)) / (modulus param i : ℝ)) = 0 ∧
    ∀ i < b, (modulus param i : ℤ) ∣ z i - (halfMod param i : ℤ) := by
  have hn_pos : 0 < n := by linarith
  set H : ℝ := (heightBound param b g D : ℝ)
  set ε_r : ℝ := C_r * (1 + Real.log n) ^ 2 / n ^ (1 / 4 : ℝ)
  have hε_le1 : ε_r ≤ 1 := hε_lt1.le
  have hε_nn : 0 ≤ ε_r := by
    have : 0 ≤ 1 + Real.log n := by linarith [Real.log_nonneg hn1]
    positivity
  have hn_div : n ^ (1 / 8 : ℝ) / n ^ (1 / 4 : ℝ) = 1 / n ^ (1 / 8 : ℝ) := by
    have hsp : n ^ (1 / 4 : ℝ) = n ^ (1 / 8 : ℝ) * n ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [hsp]; field_simp [(Real.rpow_pos_of_pos hn_pos _).ne']
  have hJz0 : ∑ i ∈ Finset.range b, (coMod param b i : ℤ) * (z i - (halfMod param i : ℤ)) -
      (prodMod param b : ℤ) * z0 = 0 := by
    have hdiff := abs_checksum_sub_le param (g := g) D hm_pos (r := r) (r0 := r0)
      (z := z) (z0 := z0)
      hε_nn hri_err hr0_err
    rw [checksum_at_int_eq param hm_pos z z0] at hdiff
    set jz : ℤ := ∑ i ∈ Finset.range b, (coMod param b i : ℤ) * (z i - (halfMod param i : ℤ)) -
      (prodMod param b : ℤ) * z0
    have hdiff_lt : |((prodMod param b : ℝ) * ((∑ i ∈ Finset.range b,
        (r i - (halfMod param i : ℝ)) / (modulus param i : ℝ)) - r0)) - (jz : ℝ)| < 1 / 2 := by
      refine lt_of_le_of_lt hdiff ?_
      calc H * ε_r ≤ (C_H * n ^ (1 / 8 : ℝ)) * (C_r * (1 + Real.log n) ^ 2 / n ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right hH_le hε_nn
        _ = (C_H * C_r) * (1 + Real.log n) ^ 2 * (n ^ (1 / 8 : ℝ) / n ^ (1 / 4 : ℝ)) := by ring
        _ = (C_H * C_r) * (1 + Real.log n) ^ 2 / n ^ (1 / 8 : ℝ) := by rw [hn_div]; ring
        _ < 1 / 2 := hJ_bd
    exact int_eq_zero_of_near_half hJ_lt hdiff_lt
  have hdvd := dvd_offset_of_checksum_eq_zero param hcop hJz0
  refine ⟨?_, hdvd⟩
  obtain ⟨u, hu⟩ := hD.exists_int_eval_eq (μ := fun i =>
    1 + ((z i : ℝ) - (halfMod param i : ℝ)) / modulus param i) fun i hi =>
      exists_int_of_dvd_offset (hm_pos i hi) (hdvd i hi)
  have hgz : (prodMod param b : ℝ) ^ g * D.eval (fun i =>
      1 + ((z i : ℝ) - (halfMod param i : ℝ)) / (modulus param i : ℝ)) =
      (((prodMod param b : ℤ) ^ g * u : ℤ) : ℝ) := by rw [hu]; push_cast; rfl
  have hT1 : 1 ≤ (B₀ + 2) * (1 + Real.log n) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (le_add_of_nonneg_right (Real.log_nonneg hn1))
  have hz_T : ∀ i < b, |(z i : ℝ)| + 2 ≤ (B₀ + 2) * (1 + Real.log n) := fun i hi => by
    have h2 := hz_le i hi
    linarith [Real.log_nonneg hn1]
  have hdiff := abs_equation_sub_le param hD hDg hm_pos hT1 hε_nn hε_le1 hz_T hri_err
  have hdiff_lt : |((prodMod param b : ℝ) ^ g * D.eval fun i =>
      1 + (r i - (halfMod param i : ℝ)) / (modulus param i : ℝ)) -
      ((prodMod param b : ℝ) ^ g * D.eval fun i =>
        1 + ((z i : ℝ) - (halfMod param i : ℝ)) / (modulus param i : ℝ))| < 1 / 2 := by
    refine lt_of_le_of_lt hdiff ?_
    have hT1_le : (B₀ + 2) * (1 + Real.log n) + 1 ≤ (B₀ + 3) * (1 + Real.log n) := by
      linarith [Real.log_nonneg hn1]
    have hpow_le : ((B₀ + 2) * (1 + Real.log n) + 1) ^ (g - 1) ≤
        (B₀ + 3) ^ (g - 1) * (1 + Real.log n) ^ (g - 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hT1_le (g - 1)
    have hlog_pow : (1 + Real.log n) ^ (g - 1) * (1 + Real.log n) ^ 2 =
        (1 + Real.log n) ^ (g - 1 + 2) := by rw [← pow_add]
    calc H * (g : ℝ) * ((B₀ + 2) * (1 + Real.log n) + 1) ^ (g - 1) * ε_r
        ≤ (C_H * n ^ (1 / 8 : ℝ)) * (g : ℝ) *
          ((B₀ + 3) ^ (g - 1) * (1 + Real.log n) ^ (g - 1)) *
          (C_r * (1 + Real.log n) ^ 2 / n ^ (1 / 4 : ℝ)) := by gcongr
      _ = (C_H * (g : ℝ) * (B₀ + 3) ^ (g - 1) * C_r) *
          ((1 + Real.log n) ^ (g - 1) * (1 + Real.log n) ^ 2) *
          (n ^ (1 / 8 : ℝ) / n ^ (1 / 4 : ℝ)) := by ring
      _ = (C_H * (g : ℝ) * (B₀ + 3) ^ (g - 1) * C_r) * (1 + Real.log n) ^ (g - 1 + 2) /
          n ^ (1 / 8 : ℝ) := by rw [hlog_pow, hn_div]; ring
      _ < 1 / 2 := hG_bd
  rw [hgz] at hdiff_lt ⊢
  rw [int_eq_zero_of_near_half hG_lt hdiff_lt, Int.cast_zero]

/-- Decode the positive representatives of the midpoint classes and cancel the common power. -/
private theorem hasPosRoot_of_rounded (param : MixedRulerParam) {b g : ℕ} {D : PolyList ℕ}
    (hD : D.UsesOnly {i | i < b}) (hm_odd : ∀ i < b, 2 * halfMod param i + 1 = modulus param i)
    {z : ℕ → ℤ} (hdvd : ∀ i < b, (modulus param i : ℤ) ∣ z i - (halfMod param i : ℤ))
    (hz_pos : ∀ i < b, 0 < z i)
    (hGz0 : (prodMod param b : ℝ) ^ g * D.eval (fun i =>
      1 + ((z i : ℝ) - (halfMod param i : ℝ)) / (modulus param i : ℝ)) = 0) :
    D.HasPosRoot := by
  have hk_ex : ∀ i < b, ∃ k : ℕ, 0 < k ∧
      1 + ((z i : ℝ) - (halfMod param i : ℝ)) / (modulus param i : ℝ) = (k : ℝ) := fun i hi =>
    (midpoint_le_and_exists_pos_of_dvd (hm_odd i hi) (hdvd i hi)).2 (hz_pos i hi)
  classical
  let k : ℕ → ℕ := fun i => if hi : i < b then (hk_ex i hi).choose else 1
  rw [PolyList.hasPosRoot_iff ℝ]
  refine ⟨k, fun i => by
    dsimp only [k]
    split_ifs with hi
    · exact (hk_ex i hi).choose_spec.1
    · exact Nat.one_pos, ?_⟩
  have hD_zero : D.eval (fun i =>
      1 + ((z i : ℝ) - (halfMod param i : ℝ)) / (modulus param i : ℝ)) = 0 := by
    have hm_pos : ∀ i < b, 0 < modulus param i := fun i hi =>
      (Nat.succ_pos _).trans_eq (hm_odd i hi)
    have hm_ne : (prodMod param b : ℝ) ^ g ≠ 0 :=
      pow_ne_zero g (Nat.cast_ne_zero.2 (prodMod_pos param b hm_pos).ne')
    exact (mul_eq_zero.1 hGz0).resolve_left hm_ne
  rw [← hD_zero]
  exact hD.eval_congr fun i hi => by
    have hi' : i < b := hi
    dsimp only [k]
    split_ifs
    exact (hk_ex i hi').choose_spec.2.symm

/-- Every negative placement yields a positive integral root for these parameters. -/
theorem mixedRuler_sound (hd : 2 ≤ d) (E : KernelExpansion d K) {b g N₀ N_target : ℕ}
    (hb : 1 ≤ b) {C₀ C₁ cW CW B₀ C₂ C_H C_r m_box : ℝ}
    (hC₀2 : 2 ≤ C₀) (hC₁2 : 2 ≤ C₁) (hcW_pos : 0 < cW) (hcW_le : cW ≤ CW) (hB₀1 : 1 ≤ B₀)
    (hC₂2 : 2 ≤ C₂) (hB₀_y : C₀ * (2 * CW) ^ (3 / 4 : ℝ) ≤ B₀)
    (hB₀_V : (|Real.log (2 * E.decayConst *
      Real.exp (E.norm (Pi.single ⟨0, Nat.lt_of_succ_lt hd⟩ 1)))| +
      |Real.log (4 * cW ^ 2 / 9)| + 2) / E.norm (Pi.single ⟨0, Nat.lt_of_succ_lt hd⟩ 1) ≤ B₀)
    (hCH_def : C_H = max 1 ((9 / (2 * cW ^ 2)) ^ (1 / 16 : ℝ)))
    (hCr_def : C_r = (C₂ * (1 + B₀) ^ 2 + C₂ + 2 * B₀ * C₁ * (2 * CW) ^ (3 / 2 : ℝ) +
      (2 * CW) ^ (1 / 2 : ℝ) * (3 * CW * B₀ + C₂ * (1 + B₀) ^ 2)) / (2 * cW / 3))
    (hN₀_C₀ : C₀ ≤ (N₀ : ℝ))
    (hN₀_lam : C₀ / (N₀ : ℝ) ≤ E.norm (Pi.single ⟨0, Nat.lt_of_succ_lt hd⟩ 1) / (8 * (b : ℝ)))
    (hscale : StepScale E C₀)
    (h2step : MixedBound E C₁ cW CW)
    (h3step : TransverseBound E B₀ C₂)
    (hbox : ∀ z : Site d, supNorm z ≤ N_target → m_box ≤ K z)
    (hN_Cstep : max C₀ C₁ ≤ (N_target : ℝ)) (hN_C₂ : C₂ ≤ (N_target : ℝ))
    (hN_eps : ∀ y : ℝ, (N_target : ℝ) ≤ y → C_r * (1 + Real.log y) ^ 2 / y ^ (1 / 4 : ℝ) < 1)
    (hN_G : ∀ y : ℝ, (N_target : ℝ) ≤ y →
      (C_H * (g : ℝ) * (B₀ + 3) ^ (g - 1) * C_r) * (1 + Real.log y) ^ (g - 1 + 2) /
        y ^ (1 / 8 : ℝ) < 1 / 2)
    (hN_J : ∀ y : ℝ, (N_target : ℝ) ≤ y →
      (C_H * C_r) * (1 + Real.log y) ^ 2 / y ^ (1 / 8 : ℝ) < 1 / 2)
    (param : MixedRulerParam) (hM1 : 1 ≤ param.penalty)
    (hm_odd : ∀ i < b, 2 * halfMod param i + 1 = modulus param i)
    (hh_ge : ∀ i < b, N₀ ≤ halfMod param i)
    (hcop : ∀ i < b, ∀ j < b, i ≠ j → Nat.Coprime (modulus param i) (modulus param j))
    (hρ_lo : Real.exp (((b : ℝ) - 3 / 4) * E.norm (Pi.single ⟨0, Nat.lt_of_succ_lt hd⟩ 1)) <
      (param.signThresh : ℝ))
    (hM_gap : 2 / (param.penalty : ℝ) ≤ E.unitGap)
    (hM_box : 1 / (param.penalty : ℝ) < m_box)
    (hM_Cstep : 8 * (max C₀ C₁) ^ 2 ≤ (param.penalty : ℝ))
    (hq_err : |(param.unitApprox : ℝ) - K (step ⟨0, Nat.lt_of_succ_lt hd⟩)| <
      1 / (param.penalty : ℝ))
    {D : PolyList ℕ} (hD : D.UsesOnly {i | i < b}) (hDg : D.degree ≤ g)
    {x₀ : ℕ → Site d} (heval_neg : (mixedRulerPoly param b g D).eval (pairReadingK K x₀) < 0) :
    D.HasPosRoot := by
  have hd0 : 0 < d := Nat.lt_of_succ_lt hd
  let x : ℕ → Site d := fun n => x₀ n - x₀ 0
  have hx0 : x 0 = 0 := sub_self _
  rw [← pairReadingK_translate K x₀] at heval_neg
  set μ := pairReadingK K x
  have hρ_pos : 0 < (param.signThresh : ℝ) := (Real.exp_pos _).trans hρ_lo
  obtain ⟨hs_ne, hP'_gt, hG_lt, hJ_lt, hAB, hYZ, ha_lt, hHQ, hh_lt, hduv, hxsum⟩ :=
    sound_extract_penalty_bounds E param hM1 hm_odd hρ_pos hD hDg hx0 heval_neg
  have hm_pos : ∀ i < b, 0 < modulus param i := fun i hi =>
    (Nat.succ_pos _).trans_eq (hm_odd i hi)
  have hn_target : (N_target : ℝ) ≤ (supNorm (x 2) : ℝ) := by
    have hlt : N_target < supNorm (x 2) := by
      exact lt_of_not_ge fun hle => (ha_lt.trans hM_box).not_ge (hbox (x 2) hle)
    exact_mod_cast hlt.le
  obtain ⟨ke, ε, δ, hfx, hex, hW_lo, hW_hi, hh_lo, hh_hi, hh_approx, hyke⟩ :=
    exists_parallel_steps_of_penalties hd E hC₀2 hC₁2 hcW_pos
      hscale h2step hx0 hM_gap hq_err hM_Cstep (hN_Cstep.trans hn_target) hs_ne hAB hYZ hh_lt hduv
  set y : Site d := x 2
  set n : ℝ := (supNorm y : ℝ)
  set h : ℝ := sPoly.eval μ / K y
  set H : ℝ := (heightBound param b g D : ℝ)
  set X : ℕ → Site d := fun i => x (4 + i)
  have hH1 : 1 ≤ H := by
    change (1 : ℝ) ≤ (heightBound param b g D : ℝ)
    exact_mod_cast one_le_heightBound param b g D
  have hP_X : (pPoly b).eval μ = ∏ i ∈ Finset.range b, K (X i) := by
    rw [eval_pPoly]; refine Finset.prod_congr rfl fun i _ => ?_; simp [μ, pairReadingK, hx0, X]
  have hP'_X : (p'Poly b).eval μ = ∏ i ∈ Finset.range b, K (X i - δ • step ke) := by
    rw [eval_p'Poly]; refine Finset.prod_congr rfl fun i _ => ?_; simp [μ, pairReadingK, hfx, X]
  have hn_C₂ : C₂ ≤ n := hN_C₂.trans hn_target
  have hn1 : 1 ≤ n := one_le_two.trans (hC₂2.trans hn_C₂)
  have hn_pos : 0 < n := zero_lt_one.trans_le hn1
  obtain ⟨hH_le, hX_le, hqi_le⟩ := height_and_sites_le_of_penalties hd0 E hcW_pos hcW_le hH1 hn1
    hh_lo hh_hi (by rwa [hP_X, hP'_X] at hHQ) hxsum
  rw [← hCH_def] at hH_le
  have hyke_B₀ : |(y ke : ℝ)| ≤ B₀ * n ^ (1 / 4 : ℝ) :=
    hyke.trans (mul_le_mul_of_nonneg_right hB₀_y (Real.rpow_nonneg hn_pos.le _))
  have hX_B₀ : ∀ i < b, (supNorm (X i) : ℝ) ≤ B₀ * (1 + Real.log n) := fun i hi =>
    (hX_le i hi).trans (mul_le_mul_of_nonneg_right hB₀_V
      (add_nonneg zero_le_one (Real.log_nonneg hn1)))
  have hε : (ε : ℤ) = 1 ∨ (ε : ℤ) = -1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have hδ : (δ : ℤ) = 1 ∨ (δ : ℤ) = -1 := by
    rcases Int.units_eq_one_or δ with rfl | rfl <;> simp
  have h3_zero : |(K (y + ε • step ke) / K y - 1) +
      (n * iteratedFDeriv ℝ 2 E.norm (siteVec y) ![Pi.single ke 1, Pi.single ke 1] / n) *
        (((ε : ℤ) : ℝ) * (y ke : ℝ) + 1 / 2)| ≤ C₂ / n ^ (3 / 2 : ℝ) := by
    rw [mul_div_cancel_left₀ _ hn_pos.ne']
    simpa [n] using h3step ke ε y 0 hn_C₂ hyke_B₀
      (by simp only [supNorm_zero, Nat.cast_zero]; positivity)
  have hr0_err : |1 / 2 + (K (y + ε • step ke) - K y) / (K y * h) -
      ((if (ε : ℤ) * (δ : ℤ) = 1 then -((ε : ℤ) * y ke) else (ε : ℤ) * y ke + 1 : ℤ) : ℝ)| ≤
      C_r * (1 + Real.log n) ^ 2 / n ^ (1 / 4 : ℝ) := by
    rw [hCr_def]
    exact abs_reference_error_le E hC₁2 hC₂2 hcW_pos hcW_le hB₀1 hε hδ hn_C₂ hyke_B₀ h3_zero
      hh_lo hh_approx
  have hri_err : ∀ i < b,
      |(K (y - X i + ε • step ke) - K (y - X i) - K (y + ε • step ke) + K y) /
        (K y * h) - (((δ : ℤ) * X i ke : ℤ) : ℝ)| ≤
        C_r * (1 + Real.log n) ^ 2 / n ^ (1 / 4 : ℝ) := fun i hi => by
    rw [hCr_def]
    refine abs_mark_error_le E hC₁2 hC₂2 hcW_pos hcW_le hB₀1 hε hδ hn_C₂ hyke_B₀
      (hX_B₀ i hi) h3_zero ?_ hW_lo hW_hi hh_lo hh_approx (hqi_le i hi)
    rw [mul_div_cancel_left₀ _ hn_pos.ne']
    exact h3step ke ε y (X i) hn_C₂ hyke_B₀ (hX_B₀ i hi)
  set z : ℕ → ℤ := fun i => (δ : ℤ) * X i ke
  set z0 : ℤ := if (ε : ℤ) * (δ : ℤ) = 1 then -((ε : ℤ) * y ke) else (ε : ℤ) * y ke + 1
  have hCW : 0 < CW := hcW_pos.trans_le hcW_le
  have hCH_nn : 0 ≤ C_H := by rw [hCH_def]; exact le_trans zero_le_one (le_max_left _ _)
  have hCr_nn : 0 ≤ C_r := by rw [hCr_def]; positivity
  have hx3 : x 3 = y + ε • step ke := by rw [← hex]; abel
  have hs_eq : sPoly.eval μ = K y * h := by simp only [h]; field_simp [(E.pos y).ne']
  have hr0_match : 1 / 2 + (μ (0, 3) - μ (0, 2)) / sPoly.eval μ =
      1 / 2 + (K (y + ε • step ke) - K y) / (K y * h) := by
    rw [hs_eq]; simp [μ, pairReadingK, hx0, hx3, y]
  have hri_match : ∀ i, (wPoly i).eval μ / sPoly.eval μ =
      (K (y - X i + ε • step ke) - K (y - X i) - K (y + ε • step ke) + K y) /
        (K y * h) := fun i => by
    exact eval_mark_ratio E hx0 rfl hx3 rfl hs_eq
  have hz_le : ∀ i < b, |(z i : ℝ)| ≤ B₀ * (1 + Real.log n) := fun i hi => by
    have h1 : |(z i : ℝ)| ≤ (supNorm (X i) : ℝ) := by
      have hδa : |((δ : ℤ) : ℝ)| = 1 := by rcases hδ with h | h <;> simp [h]
      rw [show z i = (δ : ℤ) * X i ke from rfl, Int.cast_mul, abs_mul, hδa, one_mul]
      exact abs_apply_le_supNorm _ _
    exact h1.trans (hX_B₀ i hi)
  obtain ⟨hGz0, hdvd⟩ := rounded_tests_vanish param hcop hD hDg hm_pos hB₀1 hCH_nn hCr_nn hn1
    hH_le (hN_eps n hn_target) (hN_G n hn_target) (hN_J n hn_target) hz_le hG_lt hJ_lt
    (fun i hi => by rw [hri_match i]; exact hri_err i hi) (by rw [hr0_match]; exact hr0_err)
  have hX_ge : ∀ i < b, N₀ ≤ ((δ : ℤ) * X i ke).natAbs := fun i hi =>
    (hh_ge i hi).trans (midpoint_le_and_exists_pos_of_dvd (hm_odd i hi) (hdvd i hi)).1
  have hz_pos : ∀ i < b, 0 < z i :=
    pos_of_reward hd E hb (two_pos.trans_le hC₀2) hN₀_C₀ hN₀_lam hscale hX_ge hρ_lo
      (by rwa [← hP_X, ← hP'_X])
  exact hasPosRoot_of_rounded param hD hm_odd hdvd hz_pos hGz0

end Percolation.Lattice.MixedRuler
