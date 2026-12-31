/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.CombLaw.Defs
public import PosetLaws.Undecidability.CombLaw.Names
public import PosetLaws.Undecidability.CombLaw.Law
public import PosetLaws.Undecidability.CombLaw.Coefficients
public import PosetLaws.Undecidability.CombLaw.Realization

/-!
# The twelve-bit comparison law `w₁₂(s, t)`

The twelve-bit comparison law `w₁₂(s, t)` (GUIDE.md §6.7): the umbrella module.

Three types get independent counts `0, …, 3` with weights `1, t, b t², t³`, `b = (1 - s)/2`;
a type with count one or two has that many slots, the weak orders of the slots get the weights
of independent uniform names at `s = 1/n`, and `w₁₂(s, t)` reports the three presence bits and,
for each pair of types and each sign `<, =, >`, whether the sign occurs between their slots.

Statements: `w₁₂(s, t)` is a probability law for `0 < s < 1/6`, `t > 0` (`w12_nonneg`,
`sum_w12`); `720 D₀³ w₁₂(s, t)(y)` is the integer polynomial `∑ combCoeff y a j · sᵃ tʲ`
(`w12_eq_combCoeff`); and at `s = 1/n`, `n ≥ 7`, `0 < t ≤ 1` it is a finite image law
(`w12_mem_finiteImageLaws`).

Files: `CombLaw/Defs` (definitions and basic bounds), `CombLaw/Names` (the name experiment),
`CombLaw/Law` (the order sums; a probability law), `CombLaw/Coefficients` (the integer
polynomial), `CombLaw/Realization` (the finite realization at `s = 1/n`).
-/
