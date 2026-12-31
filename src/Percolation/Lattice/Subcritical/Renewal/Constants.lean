/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Percolation.Lattice.Defs

/-!
# The constants of the renewal estimates

Outline: `GUIDE.md` §12.12.

All constants below criticality are explicit functions of the dimension `d`, the order `k` of the
differences and the parameter `B = subcriticalScale d p`.

* `Lattice.cutExponent d`, `Lattice.cutLength d p`: the tilted weight of the clusters of `0` that
  contain `v` and have no clean site between `0` and `v` decays exponentially in `v` on the scale
  `cutLength d p = exp (B ^ cutExponent d)`.
* `Lattice.smoothExponent d k`: the `k`-th differences of the tilted two-point function are small at
  the distance `n ≥ exp (B ^ smoothExponent d k)`.
* `Lattice.surgeryBonds d L Q`, `Lattice.surgeryCost d β L Q`: the number of bonds that one surgery
  in a slab may change, and its cost in probability.
-/

@[expose] public section

namespace Percolation.Lattice

/-- The exponent `(d + 9) (4 d² + 12 d + 10)` of `B` in the scale `cutLength d p`. -/
def cutExponent (d : ℕ) : ℕ := (d + 9) * (4 * d ^ 2 + 12 * d + 10)

/-- The exponent `(d + 9) (4 d² + 12 d + 12 + k)` of `B` in the distance from which on the `k`-th
differences of the tilted two-point function are small. -/
def smoothExponent (d k : ℕ) : ℕ := (d + 9) * (4 * d ^ 2 + 12 * d + 12 + k)

/-- The scale `exp (B ^ cutExponent d)`, `B = subcriticalScale d p`, on which the tilted weight of
the clusters without a clean site decays. -/
noncomputable def cutLength (d : ℕ) (p : unitInterval) : ℝ :=
  Real.exp (subcriticalScale d p ^ cutExponent d)

/-- A bound for the number of bonds that one surgery changes in a slab of thickness `L` with at most
`Q` sites of the cluster: the bonds that touch the boxes of radius `L + d Q` around `Q` sites. -/
def surgeryBonds (d L Q : ℕ) : ℕ := 2 * d * Q * (2 * (L + d * Q) + 1) ^ d

/-- The cost of one surgery when the probabilities `p` and `1 - p` are at least `1 / β`: a factor
`β` for the state of every changed bond, and a factor `2` for its state before the change. -/
def surgeryCost (d β L Q : ℕ) : ℕ := (2 * β) ^ surgeryBonds d L Q

/-- Unfolding of `Lattice.cutExponent`. -/
theorem cutExponent_def (d : ℕ) : cutExponent d = (d + 9) * (4 * d ^ 2 + 12 * d + 10) :=
  rfl

/-- Unfolding of `Lattice.smoothExponent`. -/
theorem smoothExponent_def (d k : ℕ) :
    smoothExponent d k = (d + 9) * (4 * d ^ 2 + 12 * d + 12 + k) :=
  rfl

/-- Unfolding of `Lattice.cutLength`. -/
theorem cutLength_def (d : ℕ) (p : unitInterval) :
    cutLength d p = Real.exp (subcriticalScale d p ^ cutExponent d) :=
  rfl

/-- Unfolding of `Lattice.surgeryBonds`. -/
theorem surgeryBonds_def (d L Q : ℕ) :
    surgeryBonds d L Q = 2 * d * Q * (2 * (L + d * Q) + 1) ^ d :=
  rfl

/-- Unfolding of `Lattice.surgeryCost`. -/
theorem surgeryCost_def (d β L Q : ℕ) : surgeryCost d β L Q = (2 * β) ^ surgeryBonds d L Q :=
  rfl

end Percolation.Lattice
