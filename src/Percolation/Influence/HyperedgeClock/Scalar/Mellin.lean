/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Scalar.ShiftRec

/-!
# The signed Mellin integral for the hyperedge clock

We evaluate the value and first moment at `7 / 2`, the midpoint of the tail interval.
The first moment is negative, so the single-change-of-sign comparison bounds the value
at every real tilt. See `GUIDE.md` §11.6.
-/

@[expose] public section

open Real Finset

namespace Percolation.Influence.HyperedgeClock

private theorem exp_tilt_le : exp (7 / 2) ≤ 34 := by
  have h := exp_bound' (x := 7 / 8) (by norm_num) (by norm_num) (n := 6) (by norm_num)
  simp only [sum_range_succ, sum_range_zero, zero_add] at h
  rw [show (7 / 2 : ℝ) = (4 : ℕ) * (7 / 8 : ℝ) by norm_num, exp_natCast_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le h 4).trans (by norm_num)

private theorem gaussian_factor_bounds : exp ((7 / 2) ^ 2 / 2) ∈ Set.Icc (457 : ℝ) 458 := by
  have hl := sum_le_exp_of_nonneg (x := 49 / 64) (by norm_num) 8
  have hu := exp_bound' (x := 49 / 64) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  simp only [sum_range_succ, sum_range_zero, zero_add] at hl hu
  rw [show (7 / 2 : ℝ) ^ 2 / 2 = (8 : ℕ) * (49 / 64 : ℝ) by norm_num, exp_natCast_mul]
  exact ⟨le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) hl 8),
    (pow_le_pow_left₀ (exp_pos _).le hu 8).trans (by norm_num)⟩

private theorem weight_nonneg (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ pieceWeight (9 / 200) (1 / 20) (41 / 20) (303 / 1000) x := by
  unfold pieceWeight
  split
  · norm_num
  rw [sub_nonneg, le_div_iff₀ (sq_pos_of_pos hx.1)]
  exact (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ hx.1.le hx.2.le)).trans (by norm_num)

private theorem unit_value_le :
    (∫ x in (0 : ℝ)..1, pieceWeight (9 / 200) (1 / 20) (41 / 20) (303 / 1000) x *
      ((mellinF (7 / 2) x - 1) / x)) ≤ 20414 / 100 := by
  have h := integral_pieceWeight_J1_le (h := 9 / 200) (A₀ := 1 / 20) (A₁ := 41 / 20)
    (B := 303 / 1000) (z := 7 / 2) (E := 34) (n := 12) (by norm_num) (by norm_num)
    (by norm_num) (by push_cast; exact weight_nonneg) (by push_cast; exact exp_tilt_le)
    (by norm_num)
  push_cast at h
  rw [show (1 : ℝ) / (9 / 200) = 200 / 9 by norm_num] at h
  exact h.trans unit_value_quadrature_le

private theorem unit_moment_bounds :
    (∫ x in (0 : ℝ)..1, pieceWeight (9 / 200) (1 / 20) (41 / 20) (303 / 1000) x *
      mellinF (7 / 2) x) ∈ Set.Icc (8432 / 100) (8437 / 100) := by
  have h := integral_pieceWeight_Jp1_bounds (h := 9 / 200) (A₀ := 1 / 20) (A₁ := 41 / 20)
    (B := 303 / 1000) (z := 7 / 2) (E := 34) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; exact weight_nonneg) (by push_cast; exact exp_tilt_le) 12
  push_cast at h
  rw [show (1 : ℝ) / (9 / 200) = 200 / 9 by norm_num] at h
  exact ⟨le_unit_moment_quadrature.trans h.1, h.2.trans unit_moment_quadrature_le⟩

private theorem shifted_square_le (x : ℝ) (hx : x ∈ Set.Icc (1 : ℝ) 6) :
    (x - ((7 / 2 : ℚ) : ℝ)) ^ 2 / 2 ≤ 25 / 8 := by
  push_cast
  have h : (x - 7 / 2) ^ 2 ≤ (5 / 2 : ℝ) ^ 2 :=
    sq_le_sq' (by linarith only [hx.1]) (by linarith only [hx.2])
  linarith only [h]

private theorem tail_value_le :
    (∫ x in (1 : ℝ)..6, tailWeight (1027 / 500) (-303 / 1000) (303 / 2000000) x *
      (mellinF (7 / 2) x / x)) ≤ -311 / 100 := by
  have h := integral_tailWeight_div_x_approx (A := 1027 / 500) (B := -303 / 1000)
    (C := 303 / 2000000) (by norm_num) (by norm_num) (by norm_num) 9 shifted_square_le
  push_cast at h
  have hu := (abs_le.mp h).2
  have hi : (∫ x in (1 : ℝ)..6, tailWeight (1027 / 500) (-303 / 1000) (303 / 2000000) x / x *
      exp (-((x - 7 / 2) ^ 2 / 2))) ≤ -6819 / 1000000 := by
    linarith only [hu, tail_value_quadrature_le]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hi (exp_pos ((7 / 2) ^ 2 / 2)).le).trans
    ((mul_le_mul_of_nonpos_right gaussian_factor_bounds.1 (by norm_num)).trans (by norm_num)))
  rw [← intervalIntegral.integral_const_mul]
  exact le_of_eq (intervalIntegral.integral_congr fun x _ => by rw [mellinF_eq_exp_mul]; ring)

private theorem tail_moment_bounds :
    (∫ x in (1 : ℝ)..6, tailWeight (1027 / 500) (-303 / 1000) (303 / 2000000) x *
      mellinF (7 / 2) x) ∈ Set.Icc (-854 / 10) (-85) := by
  have h := integral_tailWeight_plain_approx (A := 1027 / 500) (B := -303 / 1000)
    (C := 303 / 2000000) (by norm_num) (by norm_num) (by norm_num) 9 shifted_square_le
  push_cast at h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have hi : (∫ x in (1 : ℝ)..6, tailWeight (1027 / 500) (-303 / 1000) (303 / 2000000) x *
      exp (-((x - 7 / 2) ^ 2 / 2))) ∈ Set.Icc (-186191 / 1000000) (-186179 / 1000000) := by
    exact ⟨by linarith only [hl, tail_moment_quadrature_bounds.1],
      by linarith only [hu, tail_moment_quadrature_bounds.2]⟩
  simp_rw [mellinF_eq_exp_mul, mul_left_comm (tailWeight _ _ _ _) (exp _)]
  rw [intervalIntegral.integral_const_mul]
  refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_left hi.1 (exp_pos _).le),
    (mul_le_mul_of_nonneg_left hi.2 (exp_pos _).le).trans ?_⟩
  · exact le_trans (by norm_num) (mul_le_mul_of_nonpos_right gaussian_factor_bounds.2 (by norm_num))
  exact (mul_le_mul_of_nonpos_right gaussian_factor_bounds.1 (by norm_num)).trans (by norm_num)

/-- Uniform signed Mellin bound for the hyperedge comparison kernel. -/
theorem hc_mellinJ_le_202 (z : ℝ) :
    mellinJ (9 / 200) (1 / 20) (41 / 20) (303 / 1000)
      (1027 / 500) (-303 / 1000) (303 / 2000000) z ≤ 202 := by
  obtain ⟨r, hr, hp, hn⟩ := exists_root_tailWeight (A := 1027 / 500) (B := -303 / 1000)
    (C := 303 / 2000000) (by norm_num) (by norm_num) (by norm_num [tailWeight])
    (by norm_num [tailWeight])
  have hd := add_le_add unit_moment_bounds.2 tail_moment_bounds.2
  refine (mellin_single_tilt_le (z₀ := 7 / 2) (by norm_num) (by norm_num) hr.1 weight_nonneg
    hp hn (hd.trans (by norm_num)) z).trans ?_
  exact (sub_le_sub (add_le_add unit_value_le tail_value_le) (mul_le_mul_of_nonneg_left
    (add_le_add unit_moment_bounds.1 tail_moment_bounds.1) (by norm_num : (0 : ℝ) ≤ 1 / 2))).trans
    (by norm_num)

end Percolation.Influence.HyperedgeClock
