/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Peierls.Main
public import Percolation.Lattice.ShortSteps

/-!
# Short steps in the subcritical phase

Outline: `GUIDE.md` §12.10.

The residual test `Lattice.shortStepResidual` recognizes short steps at the biases `p ≤ q₀` for a
given `q₀ < 1`. By the Peierls bound `p_c ≤ 39 / 40` the value `q₀ = 39 / 40` serves all subcritical
biases, so the constants of the test depend only on the dimension.

* `subcriticalStepRate d = 1 / (2 ^ 14 d ^ 11 40 ^ (4 d))`: if a triple `a ≠ b ≠ c` passes the test
  at a bias `0 < p < p_c`, then `τ(a, b) ^ 3 > subcriticalStepRate d * p ^ 4`
  (`subcriticalStepRate_mul_pow_four_lt`).
* `subcriticalStepBias d = 1 / (2 ^ 23 d ^ 17 40 ^ (4 d))`: at the biases below it, the test
  recognizes the pairs of neighbours (`oneNorm_sub_eq_one_of_le_subcriticalStepBias`); at the other
  subcritical biases `τ(a, b) > (subcriticalStepBias d)²` (`sq_subcriticalStepBias_lt`).
-/

@[expose] public section

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval} {a b c x y : Site d}

/-- The constant `1 / (2 ^ 14 d ^ 11 40 ^ (4 d))` of the residual test in the subcritical phase. -/
def subcriticalStepRate (d : ℕ) : ℚ := 1 / (2 ^ 14 * d ^ 11 * 40 ^ (4 * d))

/-- The bias `1 / (2 ^ 23 d ^ 17 40 ^ (4 d))` below which the residual test recognizes the
neighbours. -/
def subcriticalStepBias (d : ℕ) : ℚ := 1 / (2 ^ 23 * d ^ 17 * 40 ^ (4 * d))

/-- The constant in the subcritical phase is the value of `Lattice.shortStepRate` at
`q₀ = 39 / 40`. -/
theorem shortStepRate_eq_subcriticalStepRate (d : ℕ) :
    shortStepRate d (39 / 40) = subcriticalStepRate d := by
  rw [shortStepRate, subcriticalStepRate, show (1 - 39 / 40 : ℚ) = 1 / 40 by norm_num, one_div_pow,
    div_div, mul_comm (40 ^ (4 * d) : ℚ)]

/-- The bias in the subcritical phase is the value of `Lattice.shortStepBias` at `q₀ = 39 / 40`. -/
theorem shortStepBias_eq_subcriticalStepBias (d : ℕ) :
    shortStepBias d (39 / 40) = subcriticalStepBias d := by
  rw [shortStepBias, subcriticalStepBias, show (1 - 39 / 40 : ℚ) = 1 / 40 by norm_num, one_div_pow,
    div_div, mul_comm (40 ^ (4 * d) : ℚ)]

/-- The constant `subcriticalStepRate d` is positive. -/
theorem subcriticalStepRate_pos (hd : d ≠ 0) : 0 < subcriticalStepRate d :=
  shortStepRate_eq_subcriticalStepRate d ▸ shortStepRate_pos hd (by norm_num)

/-- The bias `subcriticalStepBias d` is positive. -/
theorem subcriticalStepBias_pos (hd : d ≠ 0) : 0 < subcriticalStepBias d :=
  shortStepBias_eq_subcriticalStepBias d ▸ shortStepBias_pos hd (by norm_num)

/-- A subcritical bias is at most `39 / 40`, as a rational number. -/
private theorem le_of_lt_criticalBias (hd : 2 ≤ d) (hpc : p < criticalBias d) :
    (p : ℝ) ≤ ((39 / 40 : ℚ) : ℝ) :=
  (show (p : ℝ) < criticalBias d from hpc).le.trans
    ((criticalBias_le hd).trans_eq (by norm_num))

/-- **Passing the test bounds the step from below, in the subcritical phase.** Let `d ≥ 2` and
`0 < p < p_c`. If the residual of a triple with `a ≠ b` and `b ≠ c` is less than `1`, then
`τ(a, b) ^ 3 > subcriticalStepRate d * p ^ 4`. -/
theorem subcriticalStepRate_mul_pow_four_lt (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d)
    (hab : a ≠ b) (hbc : b ≠ c) (h : shortStepResidual p a b c < 1) :
    (subcriticalStepRate d : ℝ) * p ^ 4 < twoPoint p a b ^ 3 :=
  shortStepRate_eq_subcriticalStepRate d ▸ mul_pow_four_lt_of_shortStepResidual_lt_one hd hp
    (le_of_lt_criticalBias hd hpc) (by norm_num) hab hbc h

/-- **Recognition of neighbours in the subcritical phase.** Let `d ≥ 2`, `0 < p < p_c` and
`p ≤ subcriticalStepBias d`. If a triple `a ≠ b ≠ c` passes the residual test, then every pair of
different sites with `τ(x, y) > τ(a, b) / 2` is a pair of neighbours. -/
theorem oneNorm_sub_eq_one_of_le_subcriticalStepBias (hd : 2 ≤ d) (hp : 0 < p)
    (hpc : p < criticalBias d) (hpb : (p : ℝ) ≤ subcriticalStepBias d) (hab : a ≠ b) (hbc : b ≠ c)
    (h : shortStepResidual p a b c < 1) (hxy : x ≠ y) (hτ : twoPoint p a b / 2 < twoPoint p x y) :
    oneNorm (y - x) = 1 :=
  oneNorm_sub_eq_one_of_shortStepResidual hd hp (le_of_lt_criticalBias hd hpc) (by norm_num)
    (hpb.trans_eq (congrArg _ (shortStepBias_eq_subcriticalStepBias d).symm)) hab hbc h hxy hτ

/-- **A lower bound at the other subcritical biases.** Let `d ≥ 2` and
`subcriticalStepBias d ≤ p < p_c`. If a triple `a ≠ b ≠ c` passes the residual test, then
`τ(a, b) > (subcriticalStepBias d)²`. -/
theorem sq_subcriticalStepBias_lt (hd : 2 ≤ d) (hpc : p < criticalBias d)
    (hpb : (subcriticalStepBias d : ℝ) ≤ p) (hab : a ≠ b) (hbc : b ≠ c)
    (h : shortStepResidual p a b c < 1) : (subcriticalStepBias d : ℝ) ^ 2 < twoPoint p a b := by
  rw [← shortStepBias_eq_subcriticalStepBias] at hpb ⊢
  exact sq_shortStepBias_lt hd (le_of_lt_criticalBias hd hpc) (by norm_num) hpb hab hbc h

end Percolation.Lattice
