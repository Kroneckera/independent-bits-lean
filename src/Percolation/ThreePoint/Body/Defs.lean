/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Percolation.ThreePoint.Defs

/-!
# The definitions of the body of bond laws of three terminals

The coordinates of a law on three terminals and the base of the body, as in GUIDE.md §7.7
(*Floor and roof*), are defined here; their basic properties are proved in `Body/Coordinates`
and `Body/Triangle`.

* `lawOver P w` is the law of total mass one with the connection probabilities `P` and the mass
  `w` at `⊤`.
* `bodyBase` is the set of all `P ∈ [0, 1]³` with `P j * P k ≤ P i` for `{i, j, k} = {0, 1, 2}`, and
  `openBodyBase` the set of all `P ∈ (0, 1)³` for which these inequalities are strict.
* `starHeight P = √(P 0 * P 1 * P 2)` is the height of the star over `P`.
* `minHeight P = max 0 ((∑ P i - 1) / 2)` is the least height with nonnegative masses, and
  `triangleHeight P` is the height of the triangle over an open-base point `P`.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions

namespace Percolation

/-- The masses of the law of total mass one with the connection probabilities `P` and the mass `w`
at `⊤`. -/
noncomputable def lawOver (P : Fin 3 → ℝ) (w : ℝ) (π : Setoid (Fin 3)) : ℝ :=
  if π = ⊤ then w else if π = ⊥ then 1 - ∑ i, P i + 2 * w else
    ∑ i, if π = alone i then P i - w else 0

/-- The mass `√(P 0 * P 1 * P 2)` at `⊤` of the star with the connection probabilities `P`. -/
noncomputable def starHeight (P : Fin 3 → ℝ) : ℝ := √(∏ i, P i)

/-- **The base** of the body: the points `P ∈ [0, 1]³` with `P j * P k ≤ P i` for all three choices
of `i` and the two others `j, k`. -/
def bodyBase : Set (Fin 3 → ℝ) :=
  {P | ∀ i, P i ∈ Set.Icc 0 1 ∧ P (i + 1) * P (i + 2) ≤ P i}

/-- The points `P ∈ (0, 1)³` with `P j * P k < P i` for all three choices of `i`. -/
def openBodyBase : Set (Fin 3 → ℝ) :=
  {P | ∀ i, P i ∈ Set.Ioo 0 1 ∧ P (i + 1) * P (i + 2) < P i}

/-- The least height at which all masses of `lawOver P w` are nonnegative: the larger of `0` and the
zero of the mass at `⊥`. -/
noncomputable def minHeight (P : Fin 3 → ℝ) : ℝ := max 0 ((∑ i, P i - 1) / 2)

/-- **The height of the triangle** over the point `P` of the open base: the zero of
`o ^ 2 - I₀ * I₁ * I₂` between `minHeight P` and the least `P i`. -/
noncomputable def triangleHeight (P : Fin 3 → ℝ) : ℝ :=
  sInf {w | w ∈ Set.Icc (minHeight P) (univ.inf' univ_nonempty P) ∧
    ∏ i, isolProb (lawOver P w) i ≤ lawOver P w ⊥ ^ 2}

end Percolation
