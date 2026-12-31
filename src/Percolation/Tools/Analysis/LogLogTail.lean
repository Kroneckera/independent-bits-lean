/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Percolation.Tools.Analysis.ExpEstimates

/-!
# Tails of series with two logarithms

If `0 ≤ M m ≤ C √(m / ln m) / ln ln m` for `m > N`, `N ≥ 3`, then the terms of the series
`∑ M(m) ^ 2 / m ^ 2` beyond `N` are at most `C ^ 2 / (m ln m (ln ln m) ^ 2)`, and this series
telescopes:

* `inv_mul_log_mul_log_log_sq_le_sub`:
  `1 / ((x + 1) ln (x + 1) (ln ln (x + 1)) ^ 2) ≤ 1 / ln ln x - 1 / ln ln (x + 1)` for `x ≥ 3`;
* `summable_sq_div_sq`, `tsum_ite_sq_div_sq_le`: hence the series converges, and its tail beyond `N`
  is at most `C ^ 2 / ln ln N`.

The nets of the law spaces use such a series (`GUIDE.md` §10.3 and §11.4).
-/

@[expose] public section

open Finset

namespace Percolation

/-! ### Telescoping -/

/-- `(b - a) / b ≤ ln b - ln a` for `a, b > 0`. -/
private theorem sub_div_le_log_sub_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b - a) / b ≤ Real.log b - Real.log a := by
  rw [← Real.log_div hb.ne' ha.ne', sub_div, div_self hb.ne', ← inv_div]
  exact Real.one_sub_inv_le_log_of_pos (div_pos hb ha)

/-- **The step of the telescoping sum**: for `x ≥ 3`,
`1 / ((x + 1) ln (x + 1) (ln ln (x + 1)) ^ 2) ≤ 1 / ln ln x - 1 / ln ln (x + 1)`. -/
theorem inv_mul_log_mul_log_log_sq_le_sub {x : ℝ} (hx : 3 ≤ x) :
    ((x + 1) * Real.log (x + 1) * Real.log (Real.log (x + 1)) ^ 2)⁻¹ ≤
      (Real.log (Real.log x))⁻¹ - (Real.log (Real.log (x + 1)))⁻¹ := by
  have hx1 : 0 < x + 1 := by linarith
  have hp := Real.one_lt_log_of_three_le hx
  have hpq := Real.log_le_log (by linarith) (by linarith : x ≤ x + 1)
  have h1 := sub_div_le_log_sub_log (by linarith : 0 < x) hx1
  generalize Real.log (x + 1) = q at hpq h1 ⊢
  generalize Real.log x = p at hp hpq h1 ⊢
  have hq : 0 < q := by linarith
  have h2 := sub_div_le_log_sub_log (by linarith : 0 < p) hq
  have ha : 0 < Real.log p := Real.log_pos hp
  have hac : Real.log p ≤ Real.log q := Real.log_le_log (by linarith) hpq
  generalize Real.log p = a at ha hac h2 ⊢
  generalize Real.log q = c at hac h2 ⊢
  have hc : 0 < c := ha.trans_le hac
  have hd : ((x + 1) * q)⁻¹ ≤ c - a :=
    calc ((x + 1) * q)⁻¹ = (x + 1 - x) / (x + 1) / q := by
          rw [add_sub_cancel_left, div_div, one_div]
      _ ≤ (q - p) / q := by gcongr
      _ ≤ c - a := h2
  calc ((x + 1) * q * c ^ 2)⁻¹ = ((x + 1) * q)⁻¹ / c ^ 2 := by rw [mul_inv, ← div_eq_mul_inv]
    _ ≤ (c - a) / c ^ 2 := by gcongr
    _ ≤ (c - a) / (a * c) := div_le_div_of_nonneg_left (sub_nonneg.2 hac) (mul_pos ha hc)
        (by rw [sq]; gcongr)
    _ = a⁻¹ - c⁻¹ := by field_simp

/-- The partial sums of `∑_{m > N} 1 / (m ln m (ln ln m) ^ 2)` telescope. -/
private theorem sum_range_ite_inv_le {N : ℕ} (hN : 3 ≤ N) (k : ℕ) :
    ∑ m ∈ range (N + 1 + k),
        (if N < m then ((m : ℝ) * Real.log m * Real.log (Real.log m) ^ 2)⁻¹ else 0) ≤
      (Real.log (Real.log N))⁻¹ - (Real.log (Real.log (N + k : ℕ)))⁻¹ := by
  induction k with
  | zero =>
    rw [sum_eq_zero fun m hm => ite_eq_right (by have := mem_range.1 hm; omega)]
    simp
  | succ k ih =>
    have h := inv_mul_log_mul_log_log_sq_le_sub
      (Nat.ofNat_le_cast.2 (hN.trans (Nat.le_add_right N k)) : (3 : ℝ) ≤ (N + k : ℕ))
    rw [← Nat.cast_succ] at h
    rw [← add_assoc, sum_range_succ, ite_eq_left (by omega), show N + 1 + k = (N + k).succ by omega]
    rw [show N + 1 + k = (N + k).succ by omega] at ih
    exact (add_le_add ih h).trans_eq (sub_add_sub_cancel _ _ _)

/-! ### The tail -/

section Tail

variable {M : ℕ → ℝ} {C : ℝ} {N : ℕ}

/-- One term: `M ^ 2 / m ^ 2 ≤ C ^ 2 / (m ln m (ln ln m) ^ 2)` if
`0 ≤ M ≤ C √(m / ln m) / ln ln m`. -/
private theorem sq_div_sq_le {M : ℝ} {m : ℕ} (hM0 : 0 ≤ M)
    (hM : M ≤ C * √(m / Real.log m) / Real.log (Real.log m)) :
    M ^ 2 / (m : ℝ) ^ 2 ≤ C ^ 2 * ((m : ℝ) * Real.log m * Real.log (Real.log m) ^ 2)⁻¹ := by
  have hlog : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  calc M ^ 2 / (m : ℝ) ^ 2
      ≤ (C * √(m / Real.log m) / Real.log (Real.log m)) ^ 2 / (m : ℝ) ^ 2 := by gcongr
    _ = C ^ 2 * (m / m ^ 2 * (Real.log m)⁻¹ * (Real.log (Real.log m) ^ 2)⁻¹) := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
        ring
    _ = _ := by
        rw [sq (m : ℝ), div_self_mul_self', mul_inv, mul_inv]

/-- The partial sums of the tail beyond `N` are at most `C ^ 2 / ln ln N`. -/
private theorem sum_range_ite_sq_div_sq_le (hN : 3 ≤ N) (hM0 : ∀ m, 0 ≤ M m)
    (hM : ∀ m, N < m → M m ≤ C * √(m / Real.log m) / Real.log (Real.log m)) (n : ℕ) :
    ∑ m ∈ range n, (if N < m then M m ^ 2 / (m : ℝ) ^ 2 else 0) ≤
      C ^ 2 / Real.log (Real.log N) := by
  have hlog : 0 ≤ Real.log (Real.log (N + n : ℕ)) := Real.log_nonneg
    (Real.one_lt_log_of_three_le (Nat.ofNat_le_cast.2 (hN.trans (Nat.le_add_right N n)))).le
  calc _ ≤ ∑ m ∈ range (N + 1 + n), (if N < m then M m ^ 2 / (m : ℝ) ^ 2 else 0) :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun m _ _ => by positivity
    _ ≤ ∑ m ∈ range (N + 1 + n), C ^ 2 *
          (if N < m then ((m : ℝ) * Real.log m * Real.log (Real.log m) ^ 2)⁻¹ else 0) :=
        sum_le_sum fun m _ => by
          split_ifs with h
          · exact sq_div_sq_le (hM0 m) (hM m h)
          · rw [mul_zero]
    _ ≤ C ^ 2 * (Real.log (Real.log N))⁻¹ := by
        rw [← mul_sum]
        gcongr
        exact (sum_range_ite_inv_le hN n).trans (sub_le_self _ (inv_nonneg.2 hlog))
    _ = _ := (div_eq_mul_inv _ _).symm

/-- **The tail of a series with two logarithms**: if `M m ≤ C √(m / ln m) / ln ln m` for
`m > N`, `N ≥ 3`, then the tail of `∑ M(m) ^ 2 / m ^ 2` beyond `N` is at most `C ^ 2 / ln ln N`. -/
theorem tsum_ite_sq_div_sq_le (hN : 3 ≤ N) (hM0 : ∀ m, 0 ≤ M m)
    (hM : ∀ m, N < m → M m ≤ C * √(m / Real.log m) / Real.log (Real.log m)) :
    ∑' m : ℕ, (if N < m then M m ^ 2 / (m : ℝ) ^ 2 else 0) ≤ C ^ 2 / Real.log (Real.log N) :=
  Real.tsum_le_of_sum_range_le (fun m => by positivity) (sum_range_ite_sq_div_sq_le hN hM0 hM)

/-- **The convergence of a series with two logarithms**: `∑ M(m) ^ 2 / m ^ 2 < ∞` if
`M m ≤ C √(m / ln m) / ln ln m` for `m > N`, `N ≥ 3`. -/
theorem summable_sq_div_sq (hN : 3 ≤ N) (hM0 : ∀ m, 0 ≤ M m)
    (hM : ∀ m, N < m → M m ≤ C * √(m / Real.log m) / Real.log (Real.log m)) :
    Summable fun m : ℕ => M m ^ 2 / (m : ℝ) ^ 2 := by
  have h := summable_of_sum_range_le (f := fun m : ℕ => if N < m then M m ^ 2 / (m : ℝ) ^ 2 else 0)
    (fun m => by positivity) (sum_range_ite_sq_div_sq_le hN hM0 hM)
  exact (summable_nat_add_iff (N + 1)).1 (((summable_nat_add_iff (N + 1)).2 h).congr fun m =>
    ite_eq_left (by omega))

end Tail

end Percolation
