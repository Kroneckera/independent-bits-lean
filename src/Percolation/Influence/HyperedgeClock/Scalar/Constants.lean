/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Parameters of the hyperedge clock

The ordinary density and its comparison kernel, and the two factors used to bound the
loss from retiming the exterior search. See `GUIDE.md` §11.6.
-/

@[expose] public section

namespace Percolation.Influence.HyperedgeClock

/-- Exponential rate of the ordinary age. -/
noncomputable def hAlpha : ℝ := 15 / 10000

/-- Mass threshold coefficient. -/
noncomputable def hThresh : ℝ := 45 / 1000

/-- Mean operational duration. -/
noncomputable def hW : ℝ := 380

/-- Mellin comparison coefficient. -/
noncomputable def hC0 : ℝ := 303 / 1000

/-- Linear coefficient for the log likelihood. -/
noncomputable def hAParam : ℝ := 45001 / 1000000

/-- Quadratic remainder for the log likelihood. -/
noncomputable def hC1Param : ℝ := 102 / 100000

/-- Atom mass kernel. -/
noncomputable def hKernel (x : ℝ) : ℝ :=
  (5 / 100 : ℝ) / max hThresh x ^ 2 + if hThresh ≤ x then 2 / x ^ 2 else 0

/-- Formula for the atom mass kernel. -/
theorem hKernel_apply (x : ℝ) : hKernel x =
    (5 / 100 : ℝ) / max hThresh x ^ 2 + if hThresh ≤ x then 2 / x ^ 2 else 0 := rfl

/-- Envelope of the uncensored age density after averaging the offset. -/
noncomputable def hDens (L : ℝ) : ℝ :=
  Real.exp (3 / 100) * hAlpha * Real.exp (-hAlpha * (L - 12))

/-- Formula for the envelope of the uncensored age density after averaging the offset. -/
theorem hDens_apply (L : ℝ) : hDens L =
    Real.exp (3 / 100) * hAlpha * Real.exp (-hAlpha * (L - 12)) := rfl

/-- Two-arm loss function. -/
noncomputable def hMissG (x : ℝ) : ℝ :=
  2 * (1 - Real.exp (-(9 / 8 : ℝ) * (hAParam * x + 4 / hW) - (61 / 48 : ℝ) * hC1Param))

/-- Formula for the two-arm loss function. -/
theorem hMissG_apply (x : ℝ) : hMissG x =
    2 * (1 - Real.exp (-(9 / 8 : ℝ) * (hAParam * x + 4 / hW) - (61 / 48 : ℝ) * hC1Param)) := rfl

/-- Lower transfer factor from the exponential mean. -/
noncomputable def hTransASmall (x : ℝ) : ℝ :=
  Real.exp (-4 / hW - 1 / 10 ^ 6 - hAParam * x / (hW + 1) - hC1Param / (2 * hW + 1))

/-- Formula for the lower transfer factor from the exponential mean. -/
theorem hTransASmall_apply (x : ℝ) : hTransASmall x =
    Real.exp (-4 / hW - 1 / 10 ^ 6 - hAParam * x / (hW + 1) - hC1Param / (2 * hW + 1)) := rfl

/-- Lower transfer factor from the residual exponential tail. -/
noncomputable def hTransALarge (x : ℝ) : ℝ :=
  Real.exp (-4 / hW - 1 / 10 ^ 6 - 1 / (hW + 1) - hC1Param / (2 * hW + 1)) *
    (hAParam * x) ^ (-(1 / hW))

/-- Formula for the lower transfer factor from the residual exponential tail. -/
theorem hTransALarge_apply (x : ℝ) : hTransALarge x =
    Real.exp (-4 / hW - 1 / 10 ^ 6 - 1 / (hW + 1) - hC1Param / (2 * hW + 1)) *
      (hAParam * x) ^ (-(1 / hW)) := rfl

end Percolation.Influence.HyperedgeClock
