/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Parameters of the bond clock

The ordinary density and its comparison kernel, and the two factors used to bound the
loss from retiming the exterior search. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory

namespace Percolation.Influence.BondExponent

/-- Minimum log-age. -/
noncomputable def bL0 : ℝ := 10

/-- Rank threshold coefficient. -/
noncomputable def bThresh : ℝ := 12 / 100

/-- Exponential rate of the ordinary age. -/
noncomputable def bAlpha : ℝ := 35 / 10000

/-- Mean operational duration. -/
noncomputable def bW : ℝ := 136

/-- Budget for the ordinary step. -/
noncomputable def bC0 : ℝ := 218 / 1000

/-- Mellin comparison coefficient. -/
noncomputable def bC : ℝ := 2135 / 10000

/-- Linear coefficient for the log likelihood. -/
noncomputable def bAParam : ℝ := 120001 / 1000000

/-- Quadratic remainder for the log likelihood. -/
noncomputable def bC1Param : ℝ := 722 / 100000

/-- Stopping threshold for the expected open rank. -/
noncomputable def bZStar : ℝ := Real.exp 40000

/-- Rank kernel. -/
noncomputable def bKernel (x : ℝ) : ℝ := 1 / max bThresh x ^ 2

/-- Formula for the rank kernel. -/
theorem bKernel_apply (x : ℝ) : bKernel x =
    1 / max bThresh x ^ 2 := rfl

/-- Ordinary age density above the minimum age. -/
noncomputable def bDens (L : ℝ) : ℝ := bAlpha * Real.exp (-bAlpha * (L - bL0))

/-- Formula for the ordinary age density above the minimum age. -/
theorem bDens_apply (L : ℝ) : bDens L =
    bAlpha * Real.exp (-bAlpha * (L - bL0)) := rfl

/-- Two-arm loss function. -/
noncomputable def bMissG (x : ℝ) : ℝ :=
  2 * ∫ ξ in Set.Ioo (0 : ℝ) 1,
    (1 - Real.exp (-ξ * (bAParam * x + 1 / bW) - bC1Param * ξ ^ 2))

/-- Formula for the two-arm loss function. -/
theorem bMissG_apply (x : ℝ) : bMissG x =
    2 * ∫ ξ in Set.Ioo (0 : ℝ) 1,
      (1 - Real.exp (-ξ * (bAParam * x + 1 / bW) - bC1Param * ξ ^ 2)) := rfl

/-- Mean transfer factor over the residual waiting time. -/
noncomputable def bTransA (x : ℝ) : ℝ :=
  ∫ y in Set.Ioi (0 : ℝ), (1 / bW) * Real.exp (-y / bW) *
    Real.exp (-bAParam * x * Real.exp (-y) - bC1Param * Real.exp (-2 * y))

/-- Formula for the mean transfer factor over the residual waiting time. -/
theorem bTransA_apply (x : ℝ) : bTransA x =
    ∫ y in Set.Ioi (0 : ℝ), (1 / bW) * Real.exp (-y / bW) *
      Real.exp (-bAParam * x * Real.exp (-y) - bC1Param * Real.exp (-2 * y)) := rfl

end Percolation.Influence.BondExponent
