/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Estimates for exponentials and powers

* `Real.pow_le_exp_natCast`: `2.718 ^ n ≤ e ^ n`, which turns a numerical lower bound for `e ^ n`
  into a statement about rational numbers.
* `Real.pow_mul_exp_neg_le`: `x ^ n e ^ (-κ x)` is at most its value at `x₀` for `x ≥ x₀ ≥ n / κ`,
  so that one evaluation at the start of a range covers the whole range.
* `Real.one_lt_log_of_three_le`: `ln x > 1` for `x ≥ 3`, so that `ln ln x > 0`.
* `Real.natCast_rpow_le_rpow_of_exponent_le`: the powers of a natural number increase with the
  exponent, for positive exponents.
-/

@[expose] public section

namespace Real

/-- `2.718 ^ n ≤ e ^ n` for a natural number `n`. -/
theorem pow_le_exp_natCast (n : ℕ) : (2.718 : ℝ) ^ n ≤ exp n := by
  rw [← exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) n

/-- `x ^ n e ^ (-κ x)` is at most its value at `x₀` for `x ≥ x₀ ≥ n / κ`. -/
theorem pow_mul_exp_neg_le {n : ℕ} {κ x₀ x : ℝ} (hx₀ : 0 < x₀) (hn : n ≤ κ * x₀) (hx : x₀ ≤ x) :
    x ^ n * exp (-(κ * x)) ≤ x₀ ^ n * exp (-(κ * x₀)) := by
  have ht : 0 ≤ x / x₀ - 1 := by
    rw [sub_nonneg, le_div_iff₀ hx₀]
    linarith
  have h1 : x / x₀ ≤ exp (x / x₀ - 1) := by
    linarith [add_one_le_exp (x / x₀ - 1)]
  have h2 : (x / x₀) ^ n ≤ exp (n * (x / x₀ - 1)) := by
    calc (x / x₀) ^ n ≤ exp (x / x₀ - 1) ^ n :=
          pow_le_pow_left₀ (div_nonneg (by linarith) hx₀.le) h1 n
      _ = exp (n * (x / x₀ - 1)) := by rw [← exp_natCast_mul]
  have h3 : (n : ℝ) * (x / x₀ - 1) ≤ κ * (x - x₀) := by
    have e : κ * x₀ * (x / x₀ - 1) = κ * (x - x₀) := by
      field_simp
    calc (n : ℝ) * (x / x₀ - 1) ≤ κ * x₀ * (x / x₀ - 1) :=
          mul_le_mul_of_nonneg_right hn ht
      _ = κ * (x - x₀) := e
  have hxn : x ^ n = x₀ ^ n * (x / x₀) ^ n := by
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero n hx₀.ne')]
  rw [hxn]
  calc x₀ ^ n * (x / x₀) ^ n * exp (-(κ * x))
      ≤ x₀ ^ n * exp (n * (x / x₀ - 1)) * exp (-(κ * x)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (pow_nonneg hx₀.le n))
          (exp_pos _).le
    _ = x₀ ^ n * exp (n * (x / x₀ - 1) + -(κ * x)) := by
        rw [exp_add, mul_assoc]
    _ ≤ x₀ ^ n * exp (κ * (x - x₀) + -(κ * x)) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (pow_nonneg hx₀.le n)
    _ = x₀ ^ n * exp (-(κ * x₀)) := by
        rw [show κ * (x - x₀) + -(κ * x) = -(κ * x₀) by ring]

/-- `ln x > 1` for `x ≥ 3`, so that `ln ln x > 0`. -/
theorem one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < log x :=
  (lt_log_iff_exp_lt (by linarith)).2 (exp_one_lt_three.trans_le hx)

/-- The powers of a natural number increase with the exponent, for positive exponents. -/
theorem natCast_rpow_le_rpow_of_exponent_le (n : ℕ) {γ γ' : ℝ} (hγ : 0 < γ) (h : γ ≤ γ') :
    (n : ℝ) ^ γ ≤ (n : ℝ) ^ γ' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, zero_rpow hγ.ne', zero_rpow (hγ.trans_le h).ne']
  · exact rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hn) h

end Real
