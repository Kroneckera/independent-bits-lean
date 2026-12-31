/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Laurent integrals and rational enclosures of logarithms

A Laurent monomial on a positive interval integrates to an endpoint term or a logarithm.
`evalLog` evaluates rational pairs representing these two contributions. The logarithms
needed by the two Mellin estimates are reduced to three small arguments. See `GUIDE.md` §11.
-/

@[expose] public section

open Finset

namespace Real

/-- Endpoint formula for the integral of a Laurent monomial. -/
noncomputable def laurentInt (k : ℤ) (a b : ℝ) : ℝ :=
  if k = -1 then log (b / a) else (b ^ (k + 1) - a ^ (k + 1)) / ((k : ℝ) + 1)

/-- The exceptional exponent contributes the logarithmic term. -/
@[simp] theorem laurentInt_neg_one (a b : ℝ) : laurentInt (-1) a b = log (b / a) :=
  ite_eq_left rfl

/-- Evaluate a Laurent monomial, in either orientation, between positive endpoints. -/
theorem integral_zpow_eq_laurentInt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℤ) :
    ∫ x in a..b, x ^ k = laurentInt k a b := by
  by_cases hk : k = -1
  · subst k
    simp only [zpow_neg_one, laurentInt_neg_one, integral_inv_of_pos ha hb]
  rw [laurentInt, ite_eq_right hk]
  exact integral_zpow (.inr ⟨hk, fun h => (lt_min ha hb).not_ge h.1⟩)

/-- Evaluate a rational affine expression in `log x`. -/
noncomputable def evalLog (x : ℝ) (p : ℚ × ℚ) : ℝ := (p.1 : ℝ) + p.2 * log x

/-- Evaluation on an explicit pair. -/
@[simp] theorem evalLog_mk (x : ℝ) (a b : ℚ) :
    evalLog x (a, b) = (a : ℝ) + (b : ℝ) * log x := rfl

/-- Evaluate finite sums of rational coefficients without expanding their index sets. -/
theorem evalLog_sum {ι : Type*} (x : ℝ) (s : Finset ι) (f g : ι → ℚ) :
    evalLog x (∑ i ∈ s, f i, ∑ i ∈ s, g i) = ∑ i ∈ s, evalLog x (f i, g i) := by
  simp only [evalLog_mk, Rat.cast_sum, sum_mul, sum_add_distrib]

private theorem log_ten_ninths :
    105360515657 / 10 ^ 12 ≤ log (10 / 9) ∧ log (10 / 9) ≤ 105360515658 / 10 ^ 12 := by
  have hl := sum_range_le_log_div (x := 1 / 19) (by norm_num) (by norm_num) 5
  have hu := log_div_le_sum_range_add (x := 1 / 19) (by norm_num) (by norm_num) 5
  norm_num [sum_range_succ] at hl hu
  constructor <;> linarith

private theorem log_twenty_five_over_twenty_four :
    40821994520 / 10 ^ 12 ≤ log (25 / 24) ∧ log (25 / 24) ≤ 40821994521 / 10 ^ 12 := by
  have hl := sum_range_le_log_div (x := 1 / 49) (by norm_num) (by norm_num) 4
  have hu := log_div_le_sum_range_add (x := 1 / 49) (by norm_num) (by norm_num) 4
  norm_num [sum_range_succ] at hl hu
  constructor <;> linarith

private theorem log_eighty_one_over_eighty :
    12422519998 / 10 ^ 12 ≤ log (81 / 80) ∧ log (81 / 80) ≤ 12422519999 / 10 ^ 12 := by
  have hl := sum_range_le_log_div (x := 1 / 161) (by norm_num) (by norm_num) 3
  have hu := log_div_le_sum_range_add (x := 1 / 161) (by norm_num) (by norm_num) 3
  norm_num [sum_range_succ] at hl hu
  constructor <;> linarith

private theorem log_factorization {x : ℝ} (a b c : ℕ)
    (hx : x = (10 / 9 : ℝ) ^ a / (25 / 24 : ℝ) ^ b * (81 / 80 : ℝ) ^ c) :
    log x = a * log (10 / 9) - b * log (25 / 24) + c * log (81 / 80) := by
  rw [hx, log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_pow, log_pow, log_pow]

/-- Rational bounds for the logarithm at the upper endpoint of the tail integral. -/
theorem log_six_bounds :
    17917594692 / 10 ^ 10 ≤ log 6 ∧ log 6 ≤ 17917594693 / 10 ^ 10 := by
  rw [log_factorization (x := 6) 18 5 8 (by norm_num)]
  push_cast
  constructor <;> linarith [log_ten_ninths, log_twenty_five_over_twenty_four,
    log_eighty_one_over_eighty]

/-- Rational bounds for the logarithm of the reciprocal threshold `200 / 9`. -/
theorem log_200_9_bounds :
    3101092789 / 10 ^ 9 ≤ log (200 / 9) ∧ log (200 / 9) ≤ 3101092790 / 10 ^ 9 := by
  rw [log_factorization (x := 200 / 9) 31 8 13 (by norm_num)]
  push_cast
  constructor <;> linarith [log_ten_ninths, log_twenty_five_over_twenty_four,
    log_eighty_one_over_eighty]

/-- Rational bounds for the logarithm of the reciprocal threshold `25 / 3`. -/
theorem log_25_3_bounds :
    2120263536 / 10 ^ 9 ≤ log (25 / 3) ∧ log (25 / 3) ≤ 2120263537 / 10 ^ 9 := by
  rw [log_factorization (x := 25 / 3) 21 5 9 (by norm_num)]
  push_cast
  constructor <;> linarith [log_ten_ninths, log_twenty_five_over_twenty_four,
    log_eighty_one_over_eighty]

end Real
