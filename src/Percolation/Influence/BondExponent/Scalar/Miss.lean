/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.Scalar.Constants
public import Percolation.Tools.Analysis.AlternatingExp
public import Mathlib.Tactic.LinearCombination

/-!
# Quadratic upper bound for the bond miss probability

Center the exponential at `0.27 ξ`, approximate the value there by a cubic, and keep a
quadratic term in the displacement by taking the fourth power of a tangent. The resulting
majorant has degree five in `ξ` and degree two in the score. See `GUIDE.md` §11.6.
-/

@[expose] public section

open Real Finset Set MeasureTheory

namespace Percolation.Influence.BondExponent

private theorem exp_ge_quadratic {z : ℝ} (hz : -4 ≤ z) : 1 + z + z ^ 2 / 8 ≤ exp z := by
  calc
    _ ≤ (z / 4 + 1) ^ 4 := by linear_combination sq_nonneg (z * (z + 8)) / 256
    _ ≤ exp (z / 4) ^ 4 := pow_le_pow_left₀ (by linarith only [hz]) (add_one_le_exp _) 4
    _ = exp z := by rw [← exp_natCast_mul]; congr 1; push_cast; ring

private theorem exp_neg_ge_centered {t s : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 3) (hs : s ≤ 4) :
    (1 - t + t ^ 2 / 2 - t ^ 3 / 6) * (1 + (t - s)) + (t - s) ^ 2 / 12 ≤ exp (-s) := by
  have h₀ : 2 / 3 ≤ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 := by
    have h₃ : t ≤ 3 := by linarith only [ht']
    linear_combination ht' + t ^ 2 / 6 * h₃
  have h₁ : 1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ exp (-t) := by
    have h := (alternating_exp_neg_bounds 2 ht).1
    norm_num [sum_range_succ, Nat.factorial] at h
    linear_combination h
  have h₂ := exp_ge_quadratic (show -4 ≤ t - s by linear_combination ht + hs)
  have hp : 0 ≤ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 := le_trans (by norm_num) h₀
  rw [show -s = -t + (t - s) by ring, exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le)
  linear_combination (1 - t + t ^ 2 / 2 - t ^ 3 / 6) * h₂ + (t - s) ^ 2 / 8 * h₀

private noncomputable def missPolynomial (m q c y : ℝ) : ℝ :=
  1 - ((1 - m * y + (m * y) ^ 2 / 2 - (m * y) ^ 3 / 6) *
    (1 + (m * y - (q * y + c * y ^ 2))) + (m * y - (q * y + c * y ^ 2)) ^ 2 / 12)

private theorem miss_pointwise_le {x y : ℝ} (hx : x ≤ 25) (hy : y ∈ Icc (0 : ℝ) 1) :
    1 - exp (-y * (bAParam * x + 1 / bW) - bC1Param * y ^ 2) ≤
      missPolynomial (27 / 100) (bAParam * x + 1 / bW) bC1Param y := by
  have hq : bAParam * x + 1 / bW ≤ 31 / 10 := by
    unfold bAParam bW
    linarith only [hx]
  have hy₂ : y ^ 2 ≤ 1 := pow_le_one₀ hy.1 hy.2
  rw [missPolynomial, sub_le_sub_iff_left, neg_mul, mul_comm y, ← neg_add']
  apply exp_neg_ge_centered (mul_nonneg (by norm_num) hy.1) (by linarith only [hy.2])
  have hy₀ := hy.1
  unfold bC1Param
  linarith only [mul_le_mul_of_nonneg_right hq hy₀, hy.2, hy₂]

private theorem integral_quintic (a b c d e : ℝ) :
    (∫ y in (0 : ℝ)..1, a * y + b * y ^ 2 + c * y ^ 3 + d * y ^ 4 + e * y ^ 5) =
      a / 2 + b / 3 + c / 4 + d / 5 + e / 6 := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add, intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_const_mul a (fun y => y), integral_id]
    simp only [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

private theorem integral_missPolynomial (m q c : ℝ) :
    (∫ y in (0 : ℝ)..1, missPolynomial m q c y) = q / 2 +
      (m ^ 2 / 2 + c - m * q - (q - m) ^ 2 / 12) / 3 +
      (-m ^ 3 / 3 - m * c + m ^ 2 * q / 2 - (q - m) * c / 6) / 4 +
      (m ^ 4 / 6 - m ^ 3 * q / 6 + m ^ 2 * c / 2 - c ^ 2 / 12) / 5 +
      (-m ^ 3 * c / 6) / 6 := by
  rw [← integral_quintic]
  apply intervalIntegral.integral_congr
  intro y _
  unfold missPolynomial
  ring

/-- A concave quadratic majorant for the two-arm loss through score `25`. -/
theorem bMissG_le_quadratic {x : ℝ} (hx : 0 ≤ x) (hx25 : x ≤ 25) :
    bMissG x ≤ 278 / 10000 + 10387 / 100000 * x - 8 / 10000 * x ^ 2 := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  rw [bMissG_apply, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h01]
  have h := intervalIntegral.integral_mono_on (μ := volume) h01
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold missPolynomial; fun_prop) _ _)
    (fun _ hy => miss_pointwise_le hx25 hy)
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [integral_missPolynomial]
  unfold bAParam bW bC1Param
  rw [← sub_nonneg]
  ring_nf
  positivity

/-- The loss never exceeds the number of arms, regardless of the score. -/
theorem bMissG_le_two (x : ℝ) : bMissG x ≤ 2 := by
  rw [bMissG_apply, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  refine mul_le_of_le_one_right (by norm_num) ?_
  refine le_trans (intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (intervalIntegrable_const (c := (1 : ℝ))) (fun y _ => sub_le_self _ (exp_pos _).le)) ?_
  simp

end Percolation.Influence.BondExponent
