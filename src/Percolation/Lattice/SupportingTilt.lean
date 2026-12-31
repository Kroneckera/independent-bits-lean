/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Defs

/-!
# Supporting tilts of the decay rate

Outline: `GUIDE.md` §12.5.

A vector `t` is a supporting tilt of the decay rate `ξ_p` at the site `x` if the linear form
`y ↦ t · y` is at most `ξ_p` on the lattice and agrees with `ξ_p` at `x`. Tilting the two-point
function by `exp (t · y)` removes its exponential decay in the direction of `x` and keeps it bounded
in all directions.
-/

@[expose] public section

namespace Percolation.Lattice

variable {d : ℕ}

/-- The vector `t` is a supporting tilt of the decay rate at the site `x`: the linear form of `t` is
at most the decay rate everywhere and equals it at `x`. -/
structure IsSupportingTilt (p : unitInterval) (x : Site d) (t : Fin d → ℝ) : Prop where
  /-- The linear form of `t` is at most the decay rate. -/
  le_decayRate : ∀ y : Site d, ∑ i, t i * y i ≤ decayRate p y
  /-- The linear form of `t` agrees with the decay rate at `x`. -/
  eq_decayRate : ∑ i, t i * x i = decayRate p x

end Percolation.Lattice
