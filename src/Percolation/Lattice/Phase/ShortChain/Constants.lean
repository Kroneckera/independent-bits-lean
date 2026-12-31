/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Percolation.Lattice.Phase.Constants

/-!
# Constants of the short chain test

Outline: `GUIDE.md` §12.15a.

The test of `Percolation.Lattice.Phase.ShortChain.Test` uses a chain of `m + 1` sites, where
`m = 4 b + 2` and `b = 2 d (d - 1)`. All constants are rational and computable functions of the
dimension, given by those of the bound for one arm (`Lattice.armConst`, `Lattice.armExp`). In what
follows only the lemmas of this file are used. The constant `Lattice.shortChainConst` contains a
power with a very large exponent. It is irreducible, and `Lattice.shortChainConst_def` gives its
value.

* `Lattice.shortChainLen`, `Lattice.shortChainEps`, `Lattice.shortChainConst`: the length `m`, the
  number `ε` and the constant `c` of the test.
* `Lattice.shortChainConst_bounds`, `Lattice.shortChainConst_le`: `0 < c < 1 / 2`, and the bounds
  for `c` by the constants of the single steps.
-/

@[expose] public section

namespace Percolation.Lattice

variable {d : ℕ}

/-- The exponent `b = 2 d (d - 1)` of the lower bound for the two-point function in a box. -/
def shortChainExp (d : ℕ) : ℕ := 2 * d * (d - 1)

/-- Unfolding of `Lattice.shortChainExp`. -/
theorem shortChainExp_def (d : ℕ) : shortChainExp d = 2 * d * (d - 1) := rfl

/-- The number `m = 8 d (d - 1) + 2` of links of the short chain. -/
def shortChainLen (d : ℕ) : ℕ := 8 * d * (d - 1) + 2

/-- Unfolding of `Lattice.shortChainLen`. -/
theorem shortChainLen_def (d : ℕ) : shortChainLen d = 8 * d * (d - 1) + 2 := rfl

/-- The number of links is `m = 4 b + 2`. -/
theorem shortChainLen_eq (d : ℕ) : shortChainLen d = 4 * shortChainExp d + 2 := by
  rw [shortChainLen_def, shortChainExp_def]; ring

/-- In dimension at least two the exponent `b` is at least `4`. -/
theorem four_le_shortChainExp (hd : 2 ≤ d) : 4 ≤ shortChainExp d := by
  rw [shortChainExp_def]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd) (by omega : 1 ≤ d - 1)

/-- The number `N = 8 b (b + 3 d) a`, `a = armExp d`: two long links gain the factor
`t ^ (-1 / N)`. -/
def shortGainExp (d : ℕ) : ℕ := 8 * shortChainExp d * (shortChainExp d + 3 * d) * armExp d

/-- Unfolding of `Lattice.shortGainExp`. -/
theorem shortGainExp_def (d : ℕ) :
    shortGainExp d = 8 * shortChainExp d * (shortChainExp d + 3 * d) * armExp d := rfl

/-- The exponent `N` is positive in dimension at least two. -/
theorem shortGainExp_pos (hd : 2 ≤ d) : 0 < shortGainExp d := by
  have := four_le_shortChainExp hd
  have := armExp_pos d
  rw [shortGainExp_def]
  positivity

/-- The number `ε = 1 / (4 N)` in the exponent of the short chain test. -/
def shortChainEps (d : ℕ) : ℚ := 1 / (4 * shortGainExp d)

/-- Unfolding of `Lattice.shortChainEps`. -/
theorem shortChainEps_def (d : ℕ) : shortChainEps d = 1 / (4 * shortGainExp d) := rfl

/-- In dimension at least two `0 < ε ≤ 1 / 4`. -/
theorem shortChainEps_bounds (hd : 2 ≤ d) : 0 < shortChainEps d ∧ shortChainEps d ≤ 1 / 4 := by
  have hN : (1 : ℚ) ≤ shortGainExp d := by exact_mod_cast shortGainExp_pos hd
  rw [shortChainEps_def]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

/-- The constant of the lower bound for the two-point function in a box. -/
def shortBoxConst (d : ℕ) : ℚ := 1 / ((2 * d) ^ (2 * d) * 3 ^ d)

/-- Unfolding of `Lattice.shortBoxConst`. -/
theorem shortBoxConst_def (d : ℕ) : shortBoxConst d = 1 / ((2 * d) ^ (2 * d) * 3 ^ d) := rfl

/-- The constant `shortBoxConst` is positive. -/
theorem shortBoxConst_pos (hd : 0 < d) : 0 < shortBoxConst d := by
  rw [shortBoxConst_def]; positivity

/-- The constant of the bound for the probability that a closed bond is pivotal. -/
def shortPivotalConst (d : ℕ) : ℚ := 45 * d ^ 2 * 3 ^ d

/-- Unfolding of `Lattice.shortPivotalConst`. -/
theorem shortPivotalConst_def (d : ℕ) : shortPivotalConst d = 45 * d ^ 2 * 3 ^ d := rfl

/-- The constant `shortPivotalConst` is positive. -/
theorem shortPivotalConst_pos (hd : 0 < d) : 0 < shortPivotalConst d := by
  rw [shortPivotalConst_def]; positivity

/-- The constant of the main term in the gain at a junction. -/
def shortJunctionBase (d : ℕ) : ℚ := 1 / (4 * armConst d ^ 2)

/-- Unfolding of `Lattice.shortJunctionBase`. -/
theorem shortJunctionBase_def (d : ℕ) : shortJunctionBase d = 1 / (4 * armConst d ^ 2) := rfl

/-- The constant `shortJunctionBase` is positive. -/
theorem shortJunctionBase_pos (d : ℕ) : 0 < shortJunctionBase d := by
  have : (0 : ℚ) < armConst d := by exact_mod_cast one_le_armConst d
  rw [shortJunctionBase_def]; positivity

/-- The constant of the error term in the gain at a junction. -/
def shortJunctionErr (d : ℕ) : ℚ :=
  (4 * d) ^ d * 3 ^ (shortChainExp d + 2 * d) * d * 11 ^ d * shortPivotalConst d / shortBoxConst d

/-- Unfolding of `Lattice.shortJunctionErr`. -/
theorem shortJunctionErr_def (d : ℕ) : shortJunctionErr d = (4 * d) ^ d *
    3 ^ (shortChainExp d + 2 * d) * d * 11 ^ d * shortPivotalConst d / shortBoxConst d := rfl

/-- The constant `shortJunctionErr` is positive. -/
theorem shortJunctionErr_pos (hd : 0 < d) : 0 < shortJunctionErr d := by
  have := shortBoxConst_pos hd
  have := shortPivotalConst_pos hd
  rw [shortJunctionErr_def]; positivity

/-- The bound for `t ^ (1 / N)` that makes the error term at a junction smaller than half the main
term. -/
def shortGainRatio (d : ℕ) : ℚ :=
  min (shortJunctionBase d / (2 * (shortJunctionErr d * 2 ^ (shortChainExp d + 3 * d)))) (1 / 2)

/-- Unfolding of `Lattice.shortGainRatio`. -/
theorem shortGainRatio_def (d : ℕ) : shortGainRatio d = min (shortJunctionBase d /
    (2 * (shortJunctionErr d * 2 ^ (shortChainExp d + 3 * d)))) (1 / 2) := rfl

/-- The constant of the lower bound for a chain with at most one long link. -/
def shortLinkConst (d : ℕ) : ℚ :=
  shortBoxConst d / ((4 * d) ^ d * (3 * shortChainLen d) ^ shortChainExp d)

/-- Unfolding of `Lattice.shortLinkConst`. -/
theorem shortLinkConst_def (d : ℕ) : shortLinkConst d =
    shortBoxConst d / ((4 * d) ^ d * (3 * shortChainLen d) ^ shortChainExp d) := rfl

/-- The constant `c` of the short chain test. -/
@[irreducible, no_expose]
def shortChainConst (d : ℕ) : ℚ :=
  min (min (1 / 80) (shortGainRatio d ^ shortGainExp d))
    (min (min (shortJunctionBase d / 2) (shortLinkConst d))
      (1 / (42 + 2 * d + 2 * shortChainLen d)))

/-- Defining expression for `shortChainConst`, kept opaque to importing modules. -/
theorem shortChainConst_def (d : ℕ) :
    shortChainConst d =
      min (min (1 / 80) (shortGainRatio d ^ shortGainExp d))
        (min (min (shortJunctionBase d / 2) (shortLinkConst d))
          (1 / (42 + 2 * d + 2 * shortChainLen d))) := by
  rw [shortChainConst]

/-- The number of links `m` is positive. -/
theorem shortChainLen_pos (d : ℕ) : 0 < shortChainLen d := by
  rw [shortChainLen_def]; positivity

/-- The ratio `shortGainRatio d` is positive. -/
theorem shortGainRatio_pos (hd : 0 < d) : 0 < shortGainRatio d := by
  rw [shortGainRatio_def]
  exact lt_min (div_pos (shortJunctionBase_pos d)
    (mul_pos two_pos (mul_pos (shortJunctionErr_pos hd) (by positivity)))) (by norm_num)

/-- The link constant `shortLinkConst d` is positive. -/
theorem shortLinkConst_pos (hd : 0 < d) : 0 < shortLinkConst d := by
  rw [shortLinkConst_def]
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have hm : (0 : ℚ) < shortChainLen d := by exact_mod_cast shortChainLen_pos d
  exact div_pos (shortBoxConst_pos hd)
    (mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _))

/-- The constant `c` of the short chain test lies between `0` and `1 / 2`. -/
theorem shortChainConst_bounds (hd : 2 ≤ d) :
    0 < shortChainConst d ∧ shortChainConst d < 1 / 2 := by
  have hd0 : 0 < d := by omega
  rw [shortChainConst_def]
  refine ⟨lt_min (lt_min (by norm_num) (pow_pos (shortGainRatio_pos hd0) _))
    (lt_min (lt_min (div_pos (shortJunctionBase_pos d) two_pos) (shortLinkConst_pos hd0))
      (by positivity)), ?_⟩
  exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by norm_num)

/-- The bounds for the constant `c` that the short chain test uses. -/
theorem shortChainConst_le (d : ℕ) : (shortChainConst d : ℝ) ≤ 1 / 80 ∧
    (shortChainConst d : ℝ) ≤ (shortGainRatio d : ℝ) ^ shortGainExp d ∧
    (shortChainConst d : ℝ) ≤ shortJunctionBase d / 2 ∧
    (shortChainConst d : ℝ) ≤ shortLinkConst d ∧
    (shortChainConst d : ℝ) ≤ 1 / (42 + 2 * d + 2 * shortChainLen d) := by
  have h1 : shortChainConst d ≤ 1 / 80 := by
    rw [shortChainConst_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have h2 : shortChainConst d ≤ shortGainRatio d ^ shortGainExp d := by
    rw [shortChainConst_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have h3 : shortChainConst d ≤ shortJunctionBase d / 2 := by
    rw [shortChainConst_def]
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have h4 : shortChainConst d ≤ shortLinkConst d := by
    rw [shortChainConst_def]
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have h5 : shortChainConst d ≤ 1 / (42 + 2 * d + 2 * shortChainLen d) := by
    rw [shortChainConst_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h : ((shortChainConst d : ℚ) : ℝ) ≤ ((1 / 80 : ℚ) : ℝ) := Rat.cast_le.2 h1
    push_cast at h ⊢; exact h
  · have h : ((shortChainConst d : ℚ) : ℝ) ≤
        (((shortGainRatio d) ^ shortGainExp d : ℚ) : ℝ) := Rat.cast_le.2 h2
    push_cast at h ⊢; exact h
  · have h : ((shortChainConst d : ℚ) : ℝ) ≤ ((shortJunctionBase d / 2 : ℚ) : ℝ) :=
      Rat.cast_le.2 h3
    push_cast at h ⊢; exact h
  · exact Rat.cast_le.2 h4
  · have h : ((shortChainConst d : ℚ) : ℝ) ≤
        ((1 / (42 + 2 * d + 2 * shortChainLen d) : ℚ) : ℝ) := Rat.cast_le.2 h5
    push_cast at h ⊢; exact h

end Percolation.Lattice
