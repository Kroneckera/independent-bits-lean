/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# One-sided exponential Taylor estimates

The Lagrange remainder gives both signs for the alternating series, even before its terms
start decreasing. See `GUIDE.md` §11.
-/

@[expose] public section

open Finset

namespace Real

private theorem exp_remainder (x : ℝ) (n : ℕ) :
    ∃ t ∈ Set.uIcc 0 x, exp x - ∑ j ∈ range n, x ^ j / (j.factorial : ℝ) =
      x ^ n / (n.factorial : ℝ) * exp t := by
  cases n with
  | zero => exact ⟨x, Set.right_mem_uIcc, by simp⟩
  | succ n =>
    by_cases hx : 0 = x
    · subst x
      refine ⟨0, Set.left_mem_uIcc, ?_⟩
      rw [sum_range_succ']
      simp
    obtain ⟨t, ht, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hx
      contDiff_exp.contDiffOn
    have hp : taylorWithinEval exp n (Set.uIcc 0 x) 0 x =
        ∑ j ∈ range (n + 1), x ^ j / (j.factorial : ℝ) := by
      rw [taylor_within_apply]
      refine sum_congr rfl fun j _ => ?_
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
        contDiff_exp.contDiffAt Set.left_mem_uIcc, iteratedDeriv_eq_iterate, iter_deriv_exp,
        exp_zero, smul_eq_mul, mul_one, sub_zero, div_eq_mul_inv, mul_comm]
    refine ⟨t, ⟨ht.1.le, ht.2.le⟩, ?_⟩
    rw [← hp, h, iteratedDeriv_eq_iterate, iter_deriv_exp, sub_zero]
    ring

/-- Consecutive even and odd truncations bracket the negative exponential on `[0, ∞)`. -/
theorem alternating_exp_neg_bounds (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (∑ j ∈ range (2 * N), (-1 : ℝ) ^ j * u ^ j / (j.factorial : ℝ)) ≤ exp (-u) ∧
      exp (-u) ≤ ∑ j ∈ range (2 * N + 1), (-1 : ℝ) ^ j * u ^ j / (j.factorial : ℝ) := by
  obtain ⟨t, ht, e⟩ := exp_remainder (-u) (2 * N)
  rw [Set.uIcc_of_ge (neg_nonpos.mpr hu)] at ht
  have hp (j : ℕ) : (-u) ^ j = (-1 : ℝ) ^ j * u ^ j := by rw [← mul_pow, neg_one_mul]
  simp only [hp, Even.neg_one_pow (even_two_mul N), one_mul] at e
  rw [sum_range_succ, Even.neg_one_pow (even_two_mul N), one_mul]
  exact ⟨sub_nonneg.mp (e.symm ▸ mul_nonneg (by positivity) (exp_pos t).le),
    sub_le_iff_le_add'.mp (e.le.trans (mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr ht.2)))⟩

/-- The error at an even truncation is at most the next term. -/
theorem exp_sub_alternating_abs_le (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |exp (-u) - ∑ j ∈ range (2 * m), (-1 : ℝ) ^ j * u ^ j / (j.factorial : ℝ)| ≤
      u ^ (2 * m) / ((2 * m).factorial : ℝ) := by
  obtain ⟨hl, hr⟩ := alternating_exp_neg_bounds m hu
  rw [sum_range_succ, Even.neg_one_pow (even_two_mul m), one_mul] at hr
  rwa [abs_of_nonneg (sub_nonneg.mpr hl), sub_le_iff_le_add']

/-- Positive Taylor remainder with an exponential bound at the right endpoint. -/
theorem exp_taylor_upper_of_nonneg (N : ℕ) {u R : ℝ} (hu : 0 ≤ u) (huR : u ≤ R) :
    exp u ≤ (∑ j ∈ range N, u ^ j / (j.factorial : ℝ)) + u ^ N / (N.factorial : ℝ) * exp R := by
  obtain ⟨t, ht, e⟩ := exp_remainder u N
  rw [Set.uIcc_of_le hu] at ht
  rw [← sub_le_iff_le_add', e]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (ht.2.trans huR)) (by positivity)

/-- Rational coefficient of `x ^ (2 * j)` in the centered Gaussian series. -/
def gaussCoeff (j : ℕ) : ℚ := (-1 : ℚ) ^ j / (2 ^ j * (j.factorial : ℚ))

/-- Convert the Gaussian polynomial to an exponential Taylor sum. -/
theorem sum_gaussCoeff_mul_pow (n : ℕ) (x : ℝ) :
    (∑ j ∈ range n, (gaussCoeff j : ℝ) * x ^ (2 * j)) =
      ∑ j ∈ range n, (-1 : ℝ) ^ j * (x ^ 2 / 2) ^ j / (j.factorial : ℝ) := by
  refine sum_congr rfl fun j _ => ?_
  unfold gaussCoeff
  push_cast
  rw [div_pow, pow_mul]
  ring

end Real
