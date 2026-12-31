/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Tactic.Positivity

/-!
# Inequalities between means, without denominators

Mathlib-only tool. Outline: `GUIDE.md` §15.

* `succ_pow_mul_mul_pow_le`: the inequality of arithmetic and geometric means for `p` and `n` equal
  numbers `q / n`.
* `card_pow_succ_le_sum_pow_mul_sum_inv_pow`: Jensen's inequality for `y ↦ y⁻¹ ^ n`.
* `one_le_mul_sum_inv_rpow_pow`: a lower bound for a sum of `(-1 / n)`-th powers in terms of an
  upper bound for the mean.
* `add_sq_le_one_add_mul`: the Peter–Paul inequality `(a + b)² ≤ (1 + l) a² + (1 + l⁻¹) b²`.
-/

@[expose] public section

open Finset

namespace BernoulliCube

/-- The inequality of arithmetic and geometric means for `p` and `n` copies of `q / n`. -/
theorem succ_pow_mul_mul_pow_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) :
    (n + 1 : ℝ) ^ (n + 1) * (p * q ^ n) ≤ n ^ n * (p + q) ^ (n + 1) := by
  obtain rfl | hn := n.eq_zero_or_pos
  · simpa using hq
  have h : ((n + 1) * q) ^ (n + 1) + (n + 1 : ℕ) * ((n + 1) * q) ^ n * (n * p - q) ≤
      ((n + 1) * q + (n * p - q)) ^ (n + 1) :=
    pow_add_mul_le_add_pow (by positivity)
      (by linarith [mul_nonneg n.cast_nonneg hp, mul_nonneg n.cast_nonneg hq]) (n + 1)
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hn : (0 : ℝ) < n)
  calc (n : ℝ) * ((n + 1 : ℝ) ^ (n + 1) * (p * q ^ n))
      = ((n + 1) * q) ^ (n + 1) + (n + 1 : ℕ) * ((n + 1) * q) ^ n * (n * p - q) := by
        rw [mul_pow, mul_pow]
        push_cast
        ring
    _ ≤ ((n + 1) * q + (n * p - q)) ^ (n + 1) := h
    _ = n * (n ^ n * (p + q) ^ (n + 1)) := by
        rw [show (n + 1) * q + (n * p - q) = n * (p + q) by ring, mul_pow]
        ring

/-- **Jensen's inequality** for the function `y ↦ y⁻¹ ^ n`, without denominators. -/
theorem card_pow_succ_le_sum_pow_mul_sum_inv_pow {α : Type*} {R : Finset α} {y : α → ℝ}
    (hy : ∀ t ∈ R, 0 < y t) (n : ℕ) :
    (#R : ℝ) ^ (n + 1) ≤ (∑ t ∈ R, y t) ^ n * ∑ t ∈ R, (y t ^ n)⁻¹ := by
  obtain rfl | hR := R.eq_empty_or_nonempty
  · simp
  have hr : (0 : ℝ) < #R := Nat.cast_pos.2 hR.card_pos
  have hS : 0 < ∑ t ∈ R, y t := sum_pos hy hR
  have h := Real.zpow_arith_mean_le_arith_mean_zpow R (fun _ => (#R : ℝ)⁻¹) y
    (fun _ _ => inv_nonneg.2 hr.le) (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hr.ne']) hy
    (-n)
  simp only [← mul_sum, zpow_neg, zpow_natCast, mul_pow, mul_inv, inv_pow, inv_inv] at h
  rw [← div_eq_mul_inv, ← div_eq_inv_mul, div_le_div_iff₀ (pow_pos hS n) hr, ← pow_succ] at h
  rwa [mul_comm]

/-- If the mean of `M` over a finite set `R` is at most `c * |R| ^ n`, then the sum of
`M ^ (-1 / n)` over `R` is at least `c ^ (-1 / n)`. -/
theorem one_le_mul_sum_inv_rpow_pow {α : Type*} {R : Finset α} (hR : R.Nonempty) {M : α → ℝ}
    (hM : ∀ t ∈ R, 0 < M t) {n : ℕ} (hn : n ≠ 0) {c : ℝ}
    (h : ∑ t ∈ R, M t ≤ c * #R ^ (n + 1)) :
    1 ≤ c * (∑ t ∈ R, (M t)⁻¹ ^ (n⁻¹ : ℝ)) ^ n := by
  have hy : ∀ t ∈ R, 0 < (M t)⁻¹ ^ (n⁻¹ : ℝ) := fun t ht =>
    Real.rpow_pos_of_pos (inv_pos.2 (hM t ht)) _
  have hinv : ∑ t ∈ R, (((M t)⁻¹ ^ (n⁻¹ : ℝ)) ^ n)⁻¹ = ∑ t ∈ R, M t := sum_congr rfl fun t ht => by
    rw [Real.rpow_inv_natCast_pow (inv_nonneg.2 (hM t ht).le) hn, inv_inv]
  refine le_of_mul_le_mul_right ?_ (pow_pos (Nat.cast_pos.2 hR.card_pos) (n + 1) : (0 : ℝ) < _)
  calc 1 * (#R : ℝ) ^ (n + 1)
      ≤ (∑ t ∈ R, (M t)⁻¹ ^ (n⁻¹ : ℝ)) ^ n * ∑ t ∈ R, M t := by
        rw [one_mul, ← hinv]
        exact card_pow_succ_le_sum_pow_mul_sum_inv_pow hy n
    _ ≤ (∑ t ∈ R, (M t)⁻¹ ^ (n⁻¹ : ℝ)) ^ n * (c * #R ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg (sum_nonneg fun t ht => (hy t ht).le) n)
    _ = c * (∑ t ∈ R, (M t)⁻¹ ^ (n⁻¹ : ℝ)) ^ n * #R ^ (n + 1) := by ring

/-- The **Peter–Paul inequality** for squares: `(a + b)² ≤ (1 + l) a² + (1 + l⁻¹) b²` for
`l > 0`. -/
theorem add_sq_le_one_add_mul {a b l : ℝ} (hl : 0 < l) :
    (a + b) ^ 2 ≤ (1 + l) * a ^ 2 + (1 + l⁻¹) * b ^ 2 := by
  have h : (1 + l) * a ^ 2 + (1 + l⁻¹) * b ^ 2 - (a + b) ^ 2 = (l * a - b) ^ 2 / l := by
    field_simp
    ring
  have : 0 ≤ (l * a - b) ^ 2 / l := by positivity
  linarith

end BernoulliCube
