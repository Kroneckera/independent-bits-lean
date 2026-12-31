/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.Nat.Choose.Central

/-!
# Even dimensions with many central subsets

For every `L` there is an even `d ≥ 4` with `4 d² L ≤ C(d, d/2)`: the central binomial
coefficient grows like `4^(d/2) / √d`, faster than any polynomial (Mathlib-only tool).

Used for the existence of an admissible dimension, GUIDE.md §11.3.
-/

@[expose] public section

namespace Nat

/-- Polynomial against exponential growth: `32 n³ ≤ 2ⁿ` for `n ≥ 20`. -/
private theorem thirty_two_mul_pow_three_le_two_pow {n : ℕ} (hn : 20 ≤ n) :
    32 * n ^ 3 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h5 : 3 * m ^ 2 + 3 * m + 1 ≤ m ^ 3 := by nlinarith
    have h3 : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by
      have e : (m + 1) ^ 3 = m ^ 3 + (3 * m ^ 2 + 3 * m + 1) := by ring
      rw [e]
      linarith
    have h6 : 32 * (m + 1) ^ 3 ≤ 2 * (32 * m ^ 3) := by linarith
    rw [pow_succ (2 : ℕ) m]
    linarith

/-- **Existence of an admissible dimension.** For every `L` there is an even `d ≥ 4` with
`4 d² L ≤ C(d, d/2)`: take `d = 2n` with `n = max 20 L`, so that
`4 d² L · d = 32 n³ L ≤ 2ⁿ · 2ⁿ = 4ⁿ ≤ 2n C(2n, n)`. -/
theorem exists_even_four_mul_sq_mul_le_choose (L : ℕ) :
    ∃ d, Even d ∧ 4 ≤ d ∧ 4 * d ^ 2 * L ≤ d.choose (d / 2) := by
  obtain ⟨n, hn20, hnL⟩ : ∃ n, 20 ≤ n ∧ L ≤ n := ⟨max 20 L, le_max_left _ _, le_max_right _ _⟩
  refine ⟨2 * n, even_two_mul n, by omega, ?_⟩
  rw [Nat.mul_div_cancel_left n two_pos, ← centralBinom_eq_two_mul_choose]
  refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < 2 * n)
  calc 4 * (2 * n) ^ 2 * L * (2 * n) = 32 * n ^ 3 * L := by ring
    _ ≤ 32 * n ^ 3 * 2 ^ n := Nat.mul_le_mul_left _ (hnL.trans n.lt_two_pow_self.le)
    _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ (thirty_two_mul_pow_three_le_two_pow hn20)
    _ = 4 ^ n := by rw [← mul_pow]; rfl
    _ ≤ 2 * n * centralBinom n := four_pow_le_two_mul_self_mul_centralBinom n (by omega)
    _ = centralBinom n * (2 * n) := mul_comm _ _

end Nat
