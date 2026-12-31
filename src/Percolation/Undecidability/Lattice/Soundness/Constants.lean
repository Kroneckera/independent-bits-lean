/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Renewal.Constants
public import Percolation.Lattice.Subcritical.Scale
public import Percolation.Tools.Analysis.ClockRigidity
public import Percolation.Tools.Interpolation.CoefficientBound
public import Percolation.Tools.Interpolation.FrequentIncrement

/-!
# The constants of the reader

Outline: `GUIDE.md` §10.13.

All constants of the reader are explicit functions of the dimension `d`, of the bound `L` for the
length of the short steps, and of the degree `r` of the arithmetic test. They are chosen in this
order.

* `clockSide d`: the side `m` of the grid of a clock. `timeConst d`: the constant `C₁` in the bound
  of the time of a clock by the logarithm of its distances.
* `Reader.order d`: the order `k` of the differences of the two-point function that are used.
  `Reader.fitDegree d`: the degree of the polynomials that interpolate the readings.
* `Reader.gridSide d L`: the side `l` of the grid of the reader. `Reader.denom d L`: a common
  denominator of the values of the reader.
* `Reader.radius d L`: the radius `ρ` of a box that contains all walks used in the proof.
* `Reader.boundExp`, `Reader.interpExp`, `Reader.stepExp`, `Reader.fitExp`, `Reader.totalExp`: the
  errors in the proof are at most powers of one number `Z`, and these are the exponents.
* `Reader.margin d L r`: the factor `M` in the comparison of the scales. It is chosen last, and it
  does not depend on the coefficients of the arithmetic test.

The constants are very large numbers. They are used only through the inequalities of this file.
-/

@[expose] public section

open scoped Nat

namespace Percolation.Lattice

/-- The side `m = 2 d (17 d³) ^ (d - 1) + 1` of the grid of a clock. -/
def clockSide (d : ℕ) : ℕ := 2 * d * (17 * d ^ 3) ^ (d - 1) + 1

/-- Unfolding of `clockSide`. -/
theorem clockSide_def (d : ℕ) :
    clockSide d = 2 * d * (17 * d ^ 3) ^ (d - 1) + 1 :=
  rfl

/-- The side of the grid of a clock is at least `2`. -/
theorem two_le_clockSide {d : ℕ} (hd : 0 < d) : 2 ≤ clockSide d := by
  have h : 0 < d * (17 * d ^ 3) ^ (d - 1) := by positivity
  rw [clockSide, mul_assoc]
  omega

/-- The constant `C₁` in the bound of the time of a clock by the logarithm of its distances. -/
def timeConst (d : ℕ) : ℕ := 2 * (clockConst d (clockSide d) + 2) * (correctionExponent d + 1)

/-- Unfolding of `timeConst`. -/
theorem timeConst_def (d : ℕ) :
    timeConst d = 2 * (clockConst d (clockSide d) + 2) * (correctionExponent d + 1) :=
  rfl

namespace Reader

/-- The order `k = 130 C₁` of the differences of the two-point function used by the reader. -/
def order (d : ℕ) : ℕ := 130 * timeConst d

/-- Unfolding of `Reader.order`. -/
theorem order_def (d : ℕ) :
    order d = 130 * timeConst d :=
  rfl

/-- The total degree `d (k - 1)` of the polynomials that interpolate the readings. -/
def fitDegree (d : ℕ) : ℕ := d * (order d - 1)

/-- Unfolding of `Reader.fitDegree`. -/
theorem fitDegree_def (d : ℕ) :
    fitDegree d = d * (order d - 1) :=
  rfl

/-- The side of the grid of the reader, for steps of length at most `L`. -/
def gridSide (d L : ℕ) : ℕ := frequentIncrementSide d L (2 * fitDegree d)

/-- Unfolding of `Reader.gridSide`. -/
theorem gridSide_def (d L : ℕ) :
    gridSide d L = frequentIncrementSide d L (2 * fitDegree d) :=
  rfl

/-- A common denominator `(d! L^d)!` of the values of the reader. -/
def denom (d L : ℕ) : ℕ := (d ! * L ^ d)!

/-- Unfolding of `Reader.denom`. -/
theorem denom_def (d L : ℕ) :
    denom d L = (d ! * L ^ d)! :=
  rfl

/-- The bound `d! L ^ (d - 1)` for the row sums of the inverse of an invertible integer matrix with
entries at most `L`. -/
def rowConst (d L : ℕ) : ℕ := d ! * L ^ (d - 1)

/-- The radius of a box that contains all walks used by the reader. -/
def radius (d L : ℕ) : ℕ :=
  d ! * L ^ d + d * L * (gridSide d L + fitDegree d + 1) + order d

/-- The exponent for the size of the tilted two-point function on the box of radius `radius d L`. -/
def boundExp (d L : ℕ) : ℕ := 2 * d * radius d L + d * L

/-- The exponent for the error of the interpolation on the box of radius `radius d L`. -/
def interpExp (d L : ℕ) : ℕ := 2 * radius d L * (d * order d) + d * L

/-- The exponent for the error of one frequent step. -/
def stepExp (d L : ℕ) : ℕ :=
  MvPolynomial.samplingConst d (2 * fitDegree d) (d * L * gridSide d L) +
    2 * fitDegree d * radius d L + 4 * boundExp d L + d * L + 4 + interpExp d L

/-- The exponent for the error of the affine approximation at the labels of the unknowns. -/
def fitExp (d L : ℕ) : ℕ :=
  MvPolynomial.samplingConst d (fitDegree d + 1) (fitDegree d + 1) +
    (rowConst d L + 1) * (fitDegree d + 1) + boundExp d L + radius d L + stepExp d L +
    2 * (d * order d) + 2 * (d * L) + rowConst d L + d + 4

/-- The exponent for the error of an arithmetic test of degree at most `r`. -/
def totalExp (d L r : ℕ) : ℕ := fitExp d L + d + (rowConst d L + 3) * r + 2

/-- The factor `M` in the comparison of the scales of the reader, for steps of length at most `L`
and an arithmetic test of degree at most `r`. -/
def margin (d L r : ℕ) : ℕ :=
  timeConst d * (smoothExponent d (order d) + 2 * timeConst d + 1) +
    (12 * timeConst d * d * totalExp d L r) ^ 2

/-- Unfolding of `Reader.margin`. -/
theorem margin_def (d L r : ℕ) :
    margin d L r = timeConst d * (smoothExponent d (order d) + 2 * timeConst d + 1) +
      (12 * timeConst d * d * totalExp d L r) ^ 2 :=
  rfl

end Reader

end Percolation.Lattice
