/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Tactic.Ring

/-!
# Roots of a log-concave sequence

Mathlib-only tool. Outline: `GUIDE.md` §1.8.

A sequence `f : ℕ → R` of nonnegative numbers is log-concave if `f k * f (k + 2) ≤ f (k + 1) ^ 2`.
If moreover `1 ≤ f 0` and zeros persist, then `f k ^ (1 / k)` does not increase with `k`. This is
`pow_succ_le_pow_of_logConcave`, stated without roots. This property in turn implies
`f (k + m) ≤ f k * f m` when `f 0 = 1` (`le_mul_of_pow_succ_le_pow`).
-/

@[expose] public section

namespace Percolation

/-- **Root monotonicity of a log-concave sequence**: if `f` is nonnegative and log-concave with
`1 ≤ f 0`, and if `f` stays zero once it is zero, then `f (k + 1) ^ k ≤ f k ^ (k + 1)`. -/
theorem pow_succ_le_pow_of_logConcave {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {f : ℕ → R} (hf : ∀ k, 0 ≤ f k) (h0 : 1 ≤ f 0)
    (hz : ∀ k, f k = 0 → f (k + 1) = 0) (h : ∀ k, f k * f (k + 2) ≤ f (k + 1) ^ 2) (k : ℕ) :
    f (k + 1) ^ k ≤ f k ^ (k + 1) := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    rcases (hf (k + 1)).eq_or_lt with h1 | h1
    · rw [hz _ h1.symm, zero_pow k.succ_ne_zero]
      exact pow_nonneg (hf _) _
    have hk : 0 < f k := (hf k).lt_of_ne fun h2 => h1.ne' (hz k h2.symm)
    refine le_of_mul_le_mul_left ?_ (pow_pos hk (k + 1))
    calc f k ^ (k + 1) * f (k + 2) ^ (k + 1) = (f k * f (k + 2)) ^ (k + 1) := (mul_pow ..).symm
      _ ≤ (f (k + 1) ^ 2) ^ (k + 1) := pow_le_pow_left₀ (mul_nonneg (hf _) (hf _)) (h k) _
      _ = f (k + 1) ^ k * f (k + 1) ^ (k + 2) := by ring
      _ ≤ f k ^ (k + 1) * f (k + 1) ^ (k + 2) := mul_le_mul_of_nonneg_right ih (pow_nonneg h1.le _)

/-- **Decreasing roots give submultiplicativity**: if `f` is nonnegative with `f 0 = 1` and
`f (k + 1) ^ k ≤ f k ^ (k + 1)` for all `k`, that is, if `f k ^ (1 / k)` does not increase, then
`f (k + m) ≤ f k * f m`. -/
theorem le_mul_of_pow_succ_le_pow {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {f : ℕ → R} (hf : ∀ k, 0 ≤ f k) (h0 : f 0 = 1)
    (h : ∀ k, f (k + 1) ^ k ≤ f k ^ (k + 1)) (k m : ℕ) : f (k + m) ≤ f k * f m := by
  have key (k n : ℕ) : f (k + n) ^ k ≤ f k ^ (k + n) := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [h0]
      refine le_of_pow_le_pow_left₀ (Nat.add_pos_left hk n).ne' (pow_nonneg (hf _) _) ?_
      calc (f (k + (n + 1)) ^ k) ^ (k + n) = (f (k + n + 1) ^ (k + n)) ^ k := by
            rw [← pow_mul, ← pow_mul, mul_comm, add_assoc]
        _ ≤ (f (k + n) ^ (k + n + 1)) ^ k := pow_le_pow_left₀ (pow_nonneg (hf _) _) (h _) _
        _ = (f (k + n) ^ k) ^ (k + n + 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (f k ^ (k + n)) ^ (k + n + 1) := pow_le_pow_left₀ (pow_nonneg (hf _) _) ih _
        _ = (f k ^ (k + (n + 1))) ^ (k + n) := by rw [← pow_mul, ← pow_mul, mul_comm, add_assoc]
  rcases Nat.eq_zero_or_pos (k + m) with h1 | h1
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 h1
    simp [h0]
  refine le_of_pow_le_pow_left₀ h1.ne' (mul_nonneg (hf _) (hf _)) ?_
  calc f (k + m) ^ (k + m) = f (k + m) ^ k * f (m + k) ^ m := by rw [pow_add, add_comm m k]
    _ ≤ f k ^ (k + m) * f m ^ (m + k) :=
      mul_le_mul (key k m) (key m k) (pow_nonneg (hf _) _) (pow_nonneg (hf _) _)
    _ = (f k * f m) ^ (k + m) := by rw [mul_pow, add_comm m k]

end Percolation
