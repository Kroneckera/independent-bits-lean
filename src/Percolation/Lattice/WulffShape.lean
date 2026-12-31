/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Defs

/-!
# The Wulff shape and its support function

Outline: `GUIDE.md` §12.5. The defining inequalities use only the decay rates at integer sites.
The support function therefore makes sense before constructing a seminorm on real vectors.
-/

@[expose] public section

namespace Percolation.Lattice

variable {d : ℕ} (p : unitInterval)

/-- The Wulff shape: linear forms dominated on the lattice by the rate of decay. -/
def wulffShape : Set (Fin d → ℝ) :=
  {t | ∀ y : Site d, ∑ i, t i * y i ≤ decayRate p y}

/-- The inequalities defining membership in the Wulff shape. -/
@[simp] theorem mem_wulffShape {t : Fin d → ℝ} :
    t ∈ wulffShape p ↔ ∀ y : Site d, ∑ i, t i * y i ≤ decayRate p y := Iff.rfl

/-- The support function of the Wulff shape, evaluated in a real direction. -/
noncomputable def wulffDecayNorm (v : Fin d → ℝ) : ℝ :=
  sSup ((fun t => ∑ i, t i * v i) '' wulffShape p)

/-- The support function as a supremum over admissible linear forms. -/
theorem wulffDecayNorm_apply (v : Fin d → ℝ) :
    wulffDecayNorm p v = sSup ((fun t => ∑ i, t i * v i) '' wulffShape p) := rfl

end Percolation.Lattice
