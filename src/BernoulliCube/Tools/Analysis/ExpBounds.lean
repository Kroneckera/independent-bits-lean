/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Bounds for logarithms, exponentials and Chernoff factors

Mathlib-only tool. See `GUIDE.md`, section 20.

* `Real.neg_log_one_sub_le`: `-log (1 - z) ≤ z + z ^ 2` for `|z| ≤ 1 / 2`;
  `Real.one_sub_prod_one_sub_le`: `1 - ∏ (1 - zᵢ) ≤ ∑ (zᵢ + zᵢ ^ 2)`.
* `Real.one_sub_add_div_exp_one_pow_le`: `(1 - u + u / e) ^ k ≤ e ^ (-(1 - 1 / e) k u)` for `u ≤ 1`.
* `Real.sqrt_one_add_pow_le`: `√((1 + ρ) ^ k) ≤ e ^ (k ρ / 2)`.
* `Real.one_add_pow_add_one_sub_pow_le`: the two-point inequality
  `((1 + t) ^ q + (1 - t) ^ q) / 2 ≤ e ^ (q (q - 1) t ^ 2 / 2)`.
* `Real.sum_choose_mul_pow_le`: tails of the binomial expansion of `(1 + a) ^ n` are at most their
  first term `(n a) ^ k / k!`, without the constraint on the indices, times `e ^ (n a)`.
* `le_two_mul_sqrt_of_forall_pos`: if `m ≤ a z + b / z` for every `z > 0`, then `m ≤ 2 √(a b)`.
-/

@[expose] public section

open Finset
open scoped Nat

namespace Real

/-- `-log (1 - z) ≤ z + z ^ 2` for `|z| ≤ 1 / 2`. -/
theorem neg_log_one_sub_le {z : ℝ} (hz : |z| ≤ 1 / 2) : -log (1 - z) ≤ z + z ^ 2 := by
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  have hpos : 0 < 1 - z := by linarith
  rw [← log_inv, log_le_iff_le_exp (inv_pos.2 hpos), inv_le_iff_one_le_mul₀' hpos]
  -- `1 + w ≤ e ^ w` for `z ≤ 0`, and `1 + w + w ^ 2 / 2 ≤ e ^ w` for `z ≥ 0`, with `w = z + z ^ 2`
  rcases le_total z 0 with h0 | h0
  · have h3 : z ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) h0
    calc (1 : ℝ) ≤ (1 - z) * (z + z ^ 2 + 1) := by linear_combination h3
      _ ≤ (1 - z) * exp (z + z ^ 2) := by gcongr; exact add_one_le_exp _
  · have h1 : z ^ 2 ≤ 1 / 4 := by nlinarith
    have h2 : z ^ 3 ≤ 1 / 8 := by nlinarith
    have h3 : 0 ≤ z ^ 2 * (1 - z - z ^ 2 - z ^ 3) := by
      have : 0 ≤ 1 - z - z ^ 2 - z ^ 3 := by linarith
      positivity
    calc (1 : ℝ) ≤ (1 - z) * (1 + (z + z ^ 2) + (z + z ^ 2) ^ 2 / 2) := by
          linear_combination h3 / 2
      _ ≤ (1 - z) * exp (z + z ^ 2) := by
          gcongr
          exact quadratic_le_exp_of_nonneg (by positivity)

/-- `1 - ∏ (1 - zᵢ) ≤ ∑ (zᵢ + zᵢ ^ 2)` if `|zᵢ| ≤ 1 / 2` for every `i`. -/
theorem one_sub_prod_one_sub_le {α : Type*} (s : Finset α) {z : α → ℝ}
    (hz : ∀ i ∈ s, |z i| ≤ 1 / 2) : 1 - ∏ i ∈ s, (1 - z i) ≤ ∑ i ∈ s, (z i + z i ^ 2) := by
  have hpos : ∀ i ∈ s, 0 < 1 - z i := fun i hi => by linarith [(abs_le.1 (hz i hi)).2]
  calc 1 - ∏ i ∈ s, (1 - z i) ≤ -log (∏ i ∈ s, (1 - z i)) := by
        linarith [log_le_sub_one_of_pos (prod_pos hpos)]
    _ = ∑ i ∈ s, -log (1 - z i) := by
        rw [log_prod fun i hi => (hpos i hi).ne', sum_neg_distrib]
    _ ≤ ∑ i ∈ s, (z i + z i ^ 2) := sum_le_sum fun i hi => neg_log_one_sub_le (hz i hi)

/-- The Chernoff factor `1 - u + u / e` is nonnegative for `u ≤ 1`. -/
theorem one_sub_add_div_exp_one_nonneg {u : ℝ} (hu : u ≤ 1) : 0 ≤ 1 - u + u / exp 1 := by
  have h : (exp 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_exp zero_le_one)
  calc (0 : ℝ) ≤ (1 - u) * (1 - (exp 1)⁻¹) + (exp 1)⁻¹ :=
        add_nonneg (mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 h)) (inv_nonneg.2 (exp_pos 1).le)
    _ = 1 - u + u / exp 1 := by ring

/-- **The Chernoff factor**: `(1 - u + u / e) ^ k ≤ e ^ (-(1 - 1 / e) k u)` for `u ≤ 1`. -/
theorem one_sub_add_div_exp_one_pow_le {u : ℝ} (hu : u ≤ 1) (k : ℕ) :
    (1 - u + u / exp 1) ^ k ≤ exp (-((1 - exp (-1)) * (k * u))) := by
  have h : 1 - u + u / exp 1 ≤ exp (-((1 - exp (-1)) * u)) :=
    calc 1 - u + u / exp 1 = 1 - (1 - exp (-1)) * u := by rw [exp_neg]; ring
      _ ≤ exp (-((1 - exp (-1)) * u)) := one_sub_le_exp_neg _
  calc (1 - u + u / exp 1) ^ k ≤ exp (-((1 - exp (-1)) * u)) ^ k :=
        pow_le_pow_left₀ (one_sub_add_div_exp_one_nonneg hu) h k
    _ = exp (-((1 - exp (-1)) * (k * u))) := by
        rw [← exp_natCast_mul]
        ring_nf

/-- `√((1 + ρ) ^ k) ≤ e ^ (k ρ / 2)` for `ρ ≥ 0`. -/
theorem sqrt_one_add_pow_le {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) : √((1 + ρ) ^ k) ≤ exp (k * ρ / 2) := by
  rw [sqrt_le_iff]
  refine ⟨(exp_pos _).le, ?_⟩
  calc (1 + ρ) ^ k ≤ exp ρ ^ k := by gcongr; linarith [add_one_le_exp ρ]
    _ = exp (k * ρ / 2) ^ 2 := by
        rw [← exp_natCast_mul, ← exp_natCast_mul]
        push_cast
        ring_nf

/-- **The two-point inequality**: `(1 + t) ^ q + (1 - t) ^ q ≤ 2 e ^ (q (q - 1) t ^ 2 / 2)`. -/
theorem one_add_pow_add_one_sub_pow_le (t : ℝ) (q : ℕ) :
    (1 + t) ^ q + (1 - t) ^ q ≤ 2 * exp (q * (q - 1) / 2 * t ^ 2) := by
  wlog ht : 0 ≤ t generalizing t
  · have h := this (-t) (by linarith)
    rwa [neg_sq, sub_neg_eq_add, ← sub_eq_add_neg, add_comm] at h
  -- half the sum is at most `e ^ (q (q - 1) t ^ 2 / 2)`, half the difference at most `q t` times it
  suffices h : (1 + t) ^ q + (1 - t) ^ q ≤ 2 * exp (q * (q - 1) / 2 * t ^ 2) ∧
      (1 + t) ^ q - (1 - t) ^ q ≤ 2 * (q * t * exp (q * (q - 1) / 2 * t ^ 2)) from h.1
  induction q with
  | zero => norm_num
  | succ q ih =>
    obtain ⟨h1, h2⟩ := ih
    set e := exp (q * (q - 1) / 2 * t ^ 2)
    have he : e * (1 + q * t ^ 2) ≤ exp (((q + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) - 1) / 2 * t ^ 2) := by
      rw [show ((q + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) - 1) / 2 * t ^ 2 =
        q * (q - 1) / 2 * t ^ 2 + q * t ^ 2 by push_cast; ring, exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (q * t ^ 2)]) (exp_pos _).le
    have he' : e ≤ e * (1 + q * t ^ 2) :=
      le_mul_of_one_le_right (exp_pos _).le (by linarith [show 0 ≤ q * t ^ 2 by positivity])
    have h3 := mul_le_mul_of_nonneg_left h2 ht
    have h4 := mul_le_mul_of_nonneg_left h1 ht
    refine ⟨?_, ?_⟩
    · calc (1 + t) ^ (q + 1) + (1 - t) ^ (q + 1)
          = ((1 + t) ^ q + (1 - t) ^ q) + t * ((1 + t) ^ q - (1 - t) ^ q) := by ring
        _ ≤ 2 * e + t * (2 * (q * t * e)) := add_le_add h1 h3
        _ = 2 * (e * (1 + q * t ^ 2)) := by ring
        _ ≤ _ := by gcongr
    · calc (1 + t) ^ (q + 1) - (1 - t) ^ (q + 1)
          = ((1 + t) ^ q - (1 - t) ^ q) + t * ((1 + t) ^ q + (1 - t) ^ q) := by ring
        _ ≤ 2 * (q * t * e) + t * (2 * e) := add_le_add h2 h4
        _ = 2 * (((q + 1 : ℕ) : ℝ) * t * e) := by push_cast; ring
        _ ≤ _ := by gcongr; exact he'.trans he

/-- Tails of the binomial expansion are at most tails of the exponential series, and these are at
most their first term times the exponential. -/
theorem sum_choose_mul_pow_le {a : ℝ} (ha : 0 ≤ a) (n k : ℕ) :
    ∑ m ∈ Icc k n, n.choose m * a ^ m ≤ (n * a) ^ k / k ! * exp (n * a) := by
  have hx : (0 : ℝ) ≤ n * a := mul_nonneg n.cast_nonneg ha
  have hterm : ∀ i, (n.choose (k + i) : ℝ) * a ^ (k + i) ≤
      (n * a) ^ k / k ! * ((n * a) ^ i / i !) := fun i =>
    calc (n.choose (k + i) : ℝ) * a ^ (k + i)
        ≤ n ^ (k + i) / (k + i)! * a ^ (k + i) := by
          gcongr
          exact Nat.choose_le_pow_div _ _
      _ = (n * a) ^ (k + i) / (k + i)! := by rw [div_mul_eq_mul_div, ← mul_pow]
      _ ≤ (n * a) ^ (k + i) / (k ! * i ! : ℕ) := by
          gcongr
          exact Nat.le_of_dvd (Nat.factorial_pos _)
            (Nat.factorial_mul_factorial_dvd_factorial_add k i)
      _ = (n * a) ^ k / k ! * ((n * a) ^ i / i !) := by
          rw [div_mul_div_comm, pow_add, Nat.cast_mul]
  calc ∑ m ∈ Icc k n, (n.choose m : ℝ) * a ^ m
      = ∑ i ∈ range (n + 1 - k), (n.choose (k + i) : ℝ) * a ^ (k + i) := by
        rw [← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
        rfl
    _ ≤ ∑ i ∈ range (n + 1 - k), (n * a) ^ k / k ! * ((n * a) ^ i / i !) :=
        sum_le_sum fun i _ => hterm i
    _ ≤ (n * a) ^ k / k ! * exp (n * a) := by
        rw [← mul_sum]
        gcongr
        exact sum_le_exp_of_nonneg hx _

end Real

/-- If `m ≤ a z + b / z` for every `z > 0`, with `a, b ≥ 0`, then `m ≤ 2 √(a b)`. -/
theorem le_two_mul_sqrt_of_forall_pos {m a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ z, 0 < z → m ≤ a * z + b / z) : m ≤ 2 * √(a * b) := by
  rcases le_or_gt m 0 with hm | hm
  · exact hm.trans (by positivity)
  -- the quadratic `a z ^ 2 - m z + b` is nonnegative on the whole line
  have hd : discrim a (-m) b ≤ 0 := discrim_le_zero fun z => by
    rcases le_or_gt z 0 with hz | hz
    · nlinarith [mul_nonneg ha (mul_self_nonneg z), mul_nonneg hm.le (neg_nonneg.2 hz)]
    · have h1 := mul_le_mul_of_nonneg_right (h z hz) hz.le
      rw [add_mul, div_mul_cancel₀ _ hz.ne'] at h1
      linarith
  rw [discrim] at hd
  calc m ≤ √(2 ^ 2 * (a * b)) := Real.le_sqrt_of_sq_le (by linarith)
    _ = 2 * √(a * b) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
