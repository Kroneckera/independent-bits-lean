/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.QuadValidity.Layout
public import PosetLaws.Undecidability.Display.Centers
public import Mathlib.Tactic.NormNum.Prime

/-!
# The 1260 display centers on 22 tag bits

The display system of the thirty-four-bit construction: `numDisplays = 1260` centers on 22 tag bits
(`center`, `isDisplaySystem_center`), found by the search `Displays.displayCenters` with the prime
`23`; the search succeeds since `23² · 1260 = 666540 ≤ C(22, 11) = 705432`. The display of a center
is `Displays.NearCenter`; it contains the center and its tag neighbours (`nearCenter_flipTag`).

Outline: GUIDE.md §6.8.
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Displays

/-- The number of displays. -/
def numDisplays : ℕ := 1260

/-- The list of the centers: the tag patterns with `11` ones for which the sum and the sum of
squares of the positions of the ones have the first pair of residues modulo `23` that occurs at
least `1260` times. -/
def centers : List (Cube 22) := displayCenters 23 22 numDisplays

/-- The `k`-th center, for `k < numDisplays`. -/
def center (k : ℕ) : Cube 22 := centers.getD k ⊥

/-- The centers form a display system: `23² · 1260 ≤ C(22, 11)`. -/
theorem isDisplaySystem_center : IsDisplaySystem fun k : Fin numDisplays => center k := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  refine isDisplaySystem_displayCenters (p := 23) (by norm_num) (by norm_num) (by norm_num) ?_
  rw [Nat.choose_eq_descFactorial_div_factorial]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ,
    Nat.factorial_zero, numDisplays]
  norm_num

/-- The tag neighbours of a center lie in its display. -/
theorem nearCenter_flipTag (c : Cube 22) (i : Fin 22) : NearCenter c (flipTag c i) :=
  nearCenter_update c i

end PosetLaws.Undecidability
