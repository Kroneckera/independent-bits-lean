/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Jones.FourteenUnknowns.Poly
public import Mrdp.Jones.UniversalPair

/-!
# The universal pair `(14, 226572)`

J. P. Jones, *Universal Diophantine equation*, J. Symbolic Logic 47 (1982), Theorem 4, announces a
universal pair with `14` unknowns and degree `2.0 · 10⁵`; the details are omitted (p. 570). This
file proves the pair `(14, 226572)` (`Mrdp.FourteenUnknownsPair`); note `226572 < 2¹⁸`.

Every recursively enumerable set has a `Mrdp.Jones.UniversalPair.Setup` whose `z` exceeds
`4 (|P_α| + 1)` (`Mrdp.Jones.UniversalPair.exists_setup`). Its solutions are those of the four
conditions of the fourteen-unknown system
(`Mrdp.Jones.FourteenUnknowns.exists_eval_eq_zero_iff_exists_holds`), which are the zeros of
`Mrdp.Jones.FourteenUnknowns.fourteenPoly`
(`Mrdp.Jones.FourteenUnknowns.exists_eval_fourteenPoly_eq_zero_iff`), a polynomial of degree at most
`226572` (`Mrdp.Jones.FourteenUnknowns.totalDegree_fourteenPoly_le`).

## Main statements

* `Mrdp.Jones.fourteenUnknownsPair`: the pair `(14, 226572)` is universal.
-/

@[expose] public section

namespace Mrdp.Jones

open UniversalPair FourteenUnknowns

/-- **A universal pair with fourteen unknowns** (Jones (1982), Theorem 4 announces
`(14, 2.0 · 10⁵)`): every recursively enumerable set is the set of positive `x` for which a fixed
polynomial of degree at most `226572` in `x` and `14` unknowns has a zero in natural numbers. -/
theorem fourteenUnknownsPair : FourteenUnknownsPair := by
  intro W hW
  obtain ⟨d, hz, hrep⟩ := exists_setup W hW
  refine ⟨fourteenPoly d, totalDegree_fourteenPoly_le d, fun x _ => ?_⟩
  rw [hrep x, exists_eval_eq_zero_iff_exists_holds hz x, exists_eval_fourteenPoly_eq_zero_iff]

end Mrdp.Jones
