/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Ring.RingNF

/-!
# Scalar steps of a rounding argument

Outline: GUIDE.md §6.7.

Statements in words:
* `mul_mul_abs_sub_le`: for `a, s ∈ [0, 1]` and `b ≥ 0`,
  `s · a |a - s| ≤ a |b - s| + b |a - s|`
  (write `s = (s - b) + b`);
* `le_or_abs_sub_le_of_mul_abs_sub_le`: if `a ≥ 0` and `a |a - s| ≤ ε` with `s > 0`, then `a`
  is within `2ε/s` of `0` or of `s` (one of `a`, `|a - s|` is at least `s/2`);
* `exists_nat_abs_sum_sub_le`: if finitely many numbers are each within `η` of `0` or of `s`, then
  their sum is within `η` times their number of a natural multiple of `s`;
* `exists_int_abs_inv_sub_le`: if `M` numbers summing to one are each within `η` of `0` or of
  `s > 0`, then `1/s` is within `M η / s` of an integer (the number of those near `s`);
* `abs_sub_toNat_le`: for `y ≥ 0`, the natural number `max m 0` is at least as close to `y` as
  the integer `m`.
-/

@[expose] public section

open Finset

namespace PosetLaws.Tools

theorem mul_mul_abs_sub_le {s a b : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) : s * (a * |a - s|) ≤ a * |b - s| + b * |a - s| := by
  have hA : 0 ≤ |a - s| := abs_nonneg _
  have hB : 0 ≤ |b - s| := abs_nonneg _
  have h1 : |a - s| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hsb : s - b ≤ |b - s| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  have key : s * (a * |a - s|) = (s - b) * (a * |a - s|) + b * (a * |a - s|) := by ring
  have f1 := mul_le_mul_of_nonneg_right hsb (mul_nonneg ha0 hA)
  have f2 := mul_le_of_le_one_right (mul_nonneg ha0 hB) h1
  have f3 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hA ha1) hb0
  nlinarith

theorem le_or_abs_sub_le_of_mul_abs_sub_le {s a ε : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (h : a * |a - s| ≤ ε) : a ≤ 2 * ε / s ∨ |a - s| ≤ 2 * ε / s := by
  by_cases h' : s / 2 ≤ a
  · right
    rw [le_div_iff₀ hs]
    nlinarith [mul_le_mul_of_nonneg_right h' (abs_nonneg (a - s))]
  · left
    have hsa : s / 2 ≤ |a - s| := by
      rw [abs_sub_comm]
      exact le_trans (by linarith [not_le.mp h'] : s / 2 ≤ s - a) (le_abs_self _)
    rw [le_div_iff₀ hs]
    nlinarith [mul_le_mul_of_nonneg_left hsa ha]

/-- If finitely many numbers are each within `η` of `0` or of `s`, then their sum is within `#S * η`
of a natural multiple of `s`, with the number of those that are not near `0`. -/
theorem exists_nat_abs_sum_sub_le {ι : Type*} (S : Finset ι) {a : ι → ℝ} {s η : ℝ}
    (hη : ∀ k ∈ S, |a k| ≤ η ∨ |a k - s| ≤ η) : ∃ N : ℕ, |∑ k ∈ S, a k - N * s| ≤ #S * η := by
  classical
  have hterm : ∀ k ∈ S, |a k - (if ¬|a k| ≤ η then 1 else 0) * s| ≤ η := fun k hk => by
    split_ifs with h0
    · simpa using h0
    · simpa using (hη k hk).resolve_left h0
  refine ⟨#{k ∈ S | ¬|a k| ≤ η}, ?_⟩
  rw [← sum_boole, sum_mul, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans_eq (by simp))

theorem exists_int_abs_inv_sub_le {M : ℕ} {s η : ℝ} (hs : 0 < s) (a : Fin M → ℝ)
    (ha : ∑ k, a k = 1) (hη : ∀ k, |a k| ≤ η ∨ |a k - s| ≤ η) :
    ∃ N : ℤ, |1 / s - N| ≤ M * η / s := by
  obtain ⟨N, hN⟩ := exists_nat_abs_sum_sub_le univ fun k _ => hη k
  rw [ha, card_univ, Fintype.card_fin] at hN
  refine ⟨N, ?_⟩
  rw [Int.cast_natCast, show 1 / s - N = (1 - N * s) / s by field_simp, abs_div, abs_of_pos hs]
  exact div_le_div_of_nonneg_right hN hs.le

/-- For `y ≥ 0`, the natural number `max m 0` is at least as close to `y` as the integer `m`. -/
theorem abs_sub_toNat_le {y : ℝ} (hy : 0 ≤ y) (m : ℤ) : |y - (m.toNat : ℝ)| ≤ |y - m| := by
  have h : (m.toNat : ℝ) = max (m : ℝ) 0 := by exact_mod_cast Int.toNat_eq_max m
  rw [h]
  simpa only [max_eq_left hy] using abs_max_sub_max_le_abs y (m : ℝ) 0

end PosetLaws.Tools
