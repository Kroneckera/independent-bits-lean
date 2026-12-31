/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Estimates for powers

* Approximate squaring chains: if `c₀, …, cₙ` lie in `[0, B]`, `B ≥ 1`, and every `c_{k+1}` is
  within `η` of `cₖ²`, then `cₙ` is within `(2B)ⁿ |c₀ - x| + (∑_{i<n} (2B)ⁱ) η` of `x ^ 2ⁿ` for
  every `x ∈ [0, 1]` (`abs_sub_pow_two_pow_le_add`); in `[0, 1]`, started at `x = c₀`, the error is
  `(2ⁿ - 1) η` (`abs_sub_pow_two_pow_le`).
* Approximate product chains: if every `c_{k+1}` is within `η` of `cₖ bₖ` with `|bₖ| ≤ B`, `B ≥ 1`,
  then `|cₙ - c₀ ∏_{k<n} bₖ| ≤ n Bⁿ η` (`abs_sub_mul_prod_le_of_chain`).
* First-order bounds: `(1 + a)^M ≤ 1 + 2 M a` for `a ≥ 0` and `M a ≤ 1/2`
  (`one_add_pow_le_of_mul_le_half`), and `(1 - a)⁻¹ ≤ 1 + 2 a` for `0 ≤ a ≤ 1/2`
  (`inv_one_sub_le_one_add_two_mul`).
* `mul_rpow_neg_one_sub_le_sub`: for `α, x > 0`, `α (x + 1)^(-1-α) ≤ x^(-α) - (x + 1)^(-α)`; summed
  over consecutive integers it bounds `∑_{N < n ≤ M} n^(-1-α)` by `(N^(-α) - M^(-α)) / α`.
* `(1 - σ/u) u^p` is nondecreasing in `u ≥ σ` for `p ≥ 0` (`one_sub_div_mul_rpow_le`), and at most
  `(u - σ)^p` for `p ≤ 1` (`one_sub_div_mul_rpow_le_rpow_sub`).
-/

@[expose] public section

open Finset

namespace PosetLaws.Tools

/-- **Approximate squaring chains.** If `c` takes values in `[0, B]` up to `n`, `B ≥ 1`, and each
step of `c` squares up to `η`, then `cₙ` is within `(2B)ⁿ |c₀ - x| + (∑_{i<n} (2B)ⁱ) η` of `x ^ 2ⁿ`,
for every `x ∈ [0, 1]`. -/
theorem abs_sub_pow_two_pow_le_add {c : ℕ → ℝ} {x B η : ℝ} {n : ℕ} (hB : 1 ≤ B)
    (hc : ∀ k ≤ n, 0 ≤ c k ∧ c k ≤ B) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (h : ∀ k < n, |c (k + 1) - c k ^ 2| ≤ η) :
    |c n - x ^ 2 ^ n| ≤ (2 * B) ^ n * |c 0 - x| + (∑ i ∈ range n, (2 * B) ^ i) * η := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun k hk => hc k (by omega)) fun k hk => h k (by omega)
    have hcn := hc n (by omega)
    have hpow : 0 ≤ x ^ 2 ^ n := pow_nonneg hx0 _
    have hsq : |c n ^ 2 - x ^ 2 ^ (n + 1)| ≤ 2 * B * |c n - x ^ 2 ^ n| := by
      rw [pow_succ 2 n, pow_mul, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hcn.1 hpow)]
      exact mul_le_mul_of_nonneg_right (by linarith [hcn.2, pow_le_one₀ hx0 hx1 (n := 2 ^ n)])
        (abs_nonneg _)
    calc |c (n + 1) - x ^ 2 ^ (n + 1)|
        ≤ |c (n + 1) - c n ^ 2| + |c n ^ 2 - x ^ 2 ^ (n + 1)| := abs_sub_le _ _ _
      _ ≤ η + 2 * B * ((2 * B) ^ n * |c 0 - x| + (∑ i ∈ range n, (2 * B) ^ i) * η) :=
          add_le_add (h n (by omega)) (hsq.trans (mul_le_mul_of_nonneg_left ih' (by linarith)))
      _ = (2 * B) ^ (n + 1) * |c 0 - x| + (∑ i ∈ range (n + 1), (2 * B) ^ i) * η := by
          rw [geom_sum_succ]
          ring

/-- Approximate squaring in `[0, 1]`: if `cₖ₊₁` is within `η` of `cₖ²` for `k < n`, then `cₙ` is
within `(2ⁿ - 1) η` of `c₀ ^ 2ⁿ`. -/
theorem abs_sub_pow_two_pow_le {c : ℕ → ℝ} {η : ℝ} {n : ℕ}
    (hc : ∀ k ≤ n, 0 ≤ c k ∧ c k ≤ 1) (h : ∀ k < n, |c (k + 1) - c k ^ 2| ≤ η) :
    |c n - c 0 ^ 2 ^ n| ≤ (2 ^ n - 1) * η := by
  have hc0 := hc 0 (Nat.zero_le n)
  have hs : ∑ i ∈ range n, (2 : ℝ) ^ i = 2 ^ n - 1 := by
    rw [← mul_geom_sum]
    norm_num
  simpa [hs] using abs_sub_pow_two_pow_le_add le_rfl hc hc0.1 hc0.2 h

/-- `α (x + 1) ^ (-1 - α) ≤ x ^ (-α) - (x + 1) ^ (-α)` for `α > 0`, `x > 0`: the mean value
theorem for the convex decreasing function `t ↦ t ^ (-α)`. -/
theorem mul_rpow_neg_one_sub_le_sub {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    α * (x + 1) ^ (-1 - α) ≤ x ^ (-α) - (x + 1) ^ (-α) := by
  have hd : ∀ t ∈ Set.Ioo x (x + 1), HasDerivAt (fun t : ℝ => t ^ (-α)) (-α * t ^ (-α - 1)) t :=
    fun t ht => Real.hasDerivAt_rpow_const (Or.inl (hx.trans ht.1).ne')
  have hc : ContinuousOn (fun t : ℝ => t ^ (-α)) (Set.Icc x (x + 1)) := fun t ht =>
    (Real.continuousAt_rpow_const _ _ (Or.inl (hx.trans_le ht.1).ne')).continuousWithinAt
  obtain ⟨c, hc', hcd⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (-α))
    (fun t => -α * t ^ (-α - 1)) (by linarith) hc hd
  have hmono : (x + 1) ^ (-α - 1) ≤ c ^ (-α - 1) :=
    Real.rpow_le_rpow_of_nonpos (hx.trans hc'.1) hc'.2.le (by linarith)
  rw [add_sub_cancel_left, div_one] at hcd
  rw [show -1 - α = -α - 1 by ring]
  nlinarith

/-- `(1 - σ/u) u^p` is nondecreasing in `u ≥ σ` for `p ≥ 0`. -/
theorem one_sub_div_mul_rpow_le {σ u δ p : ℝ} (hp : 0 ≤ p) (hσ : 0 ≤ σ) (hσu : σ ≤ u)
    (huδ : u ≤ δ) (hu : 0 < u) :
    (1 - σ / u) * u ^ p ≤ (1 - σ / δ) * δ ^ p := by
  have hδ : 0 < δ := hu.trans_le huδ
  have hB0 : 0 ≤ 1 - σ / δ := sub_nonneg.2 ((div_le_one hδ).2 (hσu.trans huδ))
  have h1 : 1 - σ / u ≤ 1 - σ / δ := by
    have : σ / δ ≤ σ / u := by gcongr
    linarith
  exact mul_le_mul h1 (Real.rpow_le_rpow hu.le huδ hp) (Real.rpow_nonneg hu.le _) hB0

/-- `(1 - δ/v) v^p ≤ (v - δ)^p` for `0 ≤ δ < v` and `p ≤ 1`. -/
theorem one_sub_div_mul_rpow_le_rpow_sub {δ v p : ℝ} (hp : p ≤ 1) (hδ : 0 ≤ δ) (hδv : δ < v) :
    (1 - δ / v) * v ^ p ≤ (v - δ) ^ p := by
  have hx : 0 < v - δ := sub_pos.2 hδv
  have hv : 0 < v := hδ.trans_lt hδv
  -- `u ↦ u^(p - 1)` is nonincreasing, and `(1 - δ/v) v = v - δ`
  have key : v ^ (p - 1) ≤ (v - δ) ^ (p - 1) :=
    Real.rpow_le_rpow_of_nonpos hx (by linarith) (by linarith)
  have e : (1 - δ / v) * v = v - δ := by
    field_simp
  calc (1 - δ / v) * v ^ p = (1 - δ / v) * v * v ^ (p - 1) := by
        rw [Real.rpow_sub_one hv.ne']
        field_simp
    _ = (v - δ) * v ^ (p - 1) := by rw [e]
    _ ≤ (v - δ) * (v - δ) ^ (p - 1) := mul_le_mul_of_nonneg_left key hx.le
    _ = (v - δ) ^ p := by
        rw [Real.rpow_sub_one hx.ne']
        field_simp

end PosetLaws.Tools

/-- **Approximate product chains.** If each `c_{k+1}` is within `η` of `cₖ bₖ` with `|bₖ| ≤ B`,
`B ≥ 1`, then `|cₙ - c₀ ∏_{k<n} bₖ| ≤ n Bⁿ η`. -/
theorem abs_sub_mul_prod_le_of_chain {c b : ℕ → ℝ} {B η : ℝ} {n : ℕ} (hB : 1 ≤ B)
    (hb : ∀ k < n, |b k| ≤ B) (h : ∀ k < n, |c (k + 1) - c k * b k| ≤ η) :
    |c n - c 0 * ∏ k ∈ range n, b k| ≤ n * B ^ n * η := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun k hk => hb k (by omega)) (fun k hk => h k (by omega))
    have hη : 0 ≤ η := le_trans (abs_nonneg _) (h n (by omega))
    have hbn := hb n (by omega)
    have hB0 : 0 ≤ B := by linarith
    have hpow1 : 1 ≤ B ^ (n + 1) := one_le_pow₀ hB
    have hn1 := h n (by omega)
    have hmul : |b n| * |c n - c 0 * ∏ k ∈ range n, b k| ≤ B * (n * B ^ n * η) :=
      mul_le_mul hbn ih' (abs_nonneg _) hB0
    have key : c (n + 1) - c 0 * ((∏ k ∈ range n, b k) * b n)
        = (c (n + 1) - c n * b n) + b n * (c n - c 0 * ∏ k ∈ range n, b k) := by ring
    rw [Finset.prod_range_succ, key]
    calc |(c (n + 1) - c n * b n) + b n * (c n - c 0 * ∏ k ∈ range n, b k)|
        ≤ |c (n + 1) - c n * b n| + |b n * (c n - c 0 * ∏ k ∈ range n, b k)| := abs_add_le _ _
      _ = |c (n + 1) - c n * b n| + |b n| * |c n - c 0 * ∏ k ∈ range n, b k| := by
          rw [abs_mul]
      _ ≤ η + B * (n * B ^ n * η) := by linarith
      _ = η + (n : ℝ) * B ^ (n + 1) * η := by ring
      _ ≤ ((n + 1 : ℕ) : ℝ) * B ^ (n + 1) * η := by
          have h3 := mul_le_mul_of_nonneg_right hpow1 hη
          push_cast
          linarith

/-- A first-order upper bound for inverses: `(1 - a)⁻¹ ≤ 1 + 2 a` for `0 ≤ a ≤ 1/2`. -/
theorem inv_one_sub_le_one_add_two_mul {a : ℝ} (ha : 0 ≤ a) (ha2 : a ≤ 1 / 2) :
    (1 - a)⁻¹ ≤ 1 + 2 * a := by
  have hpos : 0 < 1 - a := by linarith
  rw [inv_eq_one_div, div_le_iff₀ hpos]
  nlinarith [mul_nonneg ha (show (0 : ℝ) ≤ 1 - 2 * a by linarith)]

/-- A first-order upper bound for powers: `(1 + a)^M ≤ 1 + 2 M a` for `a ≥ 0` and `M a ≤ 1/2`,
via `(1 + a)^M ≤ exp (M a) ≤ (1 - M a)⁻¹`. -/
theorem one_add_pow_le_of_mul_le_half {a : ℝ} {M : ℕ} (ha : 0 ≤ a) (hMa : M * a ≤ 1 / 2) :
    (1 + a) ^ M ≤ 1 + 2 * M * a := by
  have hx0 : 0 ≤ (M : ℝ) * a := mul_nonneg (Nat.cast_nonneg M) ha
  calc (1 + a) ^ M ≤ (Real.exp a) ^ M :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp a]) M
    _ = Real.exp ((M : ℝ) * a) := by rw [Real.exp_natCast_mul]
    _ ≤ (1 - M * a)⁻¹ := by
        simpa only [one_div] using Real.exp_bound_div_one_sub_of_interval hx0 (by linarith)
    _ ≤ 1 + 2 * (M * a) := inv_one_sub_le_one_add_two_mul hx0 hMa
    _ = 1 + 2 * M * a := by ring
