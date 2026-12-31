/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The sum of a two-sided exponential

Mathlib-only tool. Outline: `GUIDE.md` §12.5.

For `s > 0` the sum of `exp (-s |n|)` over the integers `n` is at most
`1 + 2 / s` (`Real.tsum_exp_neg_mul_natAbs_le`).
-/

@[expose] public section

namespace Real

/-- The two-sided exponential `exp (-s |n|)` is summable over the integers, with the sum
`(1 + exp (-s)) / (1 - exp (-s))`. -/
theorem hasSum_exp_neg_mul_natAbs {s : ℝ} (hs : 0 < s) :
    HasSum (fun n : ℤ => exp (-(s * n.natAbs)))
      ((1 - exp (-s))⁻¹ + (1 - exp (-s))⁻¹ * exp (-s)) := by
  have hpow : ∀ n : ℕ, exp (-(s * n)) = exp (-s) ^ n := fun n => by
    rw [← exp_natCast_mul]
    congr 1
    ring
  have hgeom := hasSum_geometric_of_lt_one (exp_pos (-s)).le (exp_lt_one_iff.2 (neg_lt_zero.2 hs))
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · simpa only [Int.natAbs_natCast, hpow] using hgeom
  · have h : ∀ n : ℕ, (-((n : ℤ) + 1)).natAbs = n + 1 := fun n => by omega
    simpa only [h, hpow, pow_succ] using hgeom.mul_right (exp (-s))

/-- The sum of `exp (-s |n|)` over the integers is at most `1 + 2 / s`. -/
theorem tsum_exp_neg_mul_natAbs_le {s : ℝ} (hs : 0 < s) :
    ∑' n : ℤ, exp (-(s * n.natAbs)) ≤ 1 + 2 / s := by
  rw [(hasSum_exp_neg_mul_natAbs hs).tsum_eq]
  set x := exp (-s) with hx
  have h1 : 0 < 1 - x := sub_pos.2 (exp_lt_one_iff.2 (neg_lt_zero.2 hs))
  have h2 : x * (s + 1) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp s) (exp_pos (-s)).le
    rwa [← exp_add, neg_add_cancel, exp_zero] at h
  have h3 : x / (1 - x) ≤ 1 / s := by
    rw [div_le_div_iff₀ h1 hs]
    linarith
  calc (1 - x)⁻¹ + (1 - x)⁻¹ * x = 1 + 2 * (x / (1 - x)) := by
        field_simp
        ring
    _ ≤ 1 + 2 * (1 / s) := by gcongr
    _ = 1 + 2 / s := by ring

end Real
