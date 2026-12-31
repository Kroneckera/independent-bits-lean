/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Jones.FourteenUnknowns
public import Mrdp.Jones.NineUnknowns.Pair

/-!
# Jones's universal Diophantine equations: the main theorems

The statements of `Mrdp.Jones.Statements` and where they are proved:
* `Mrdp.Jones.jonesNineUnknowns : JonesNineUnknowns`, Jones (1982), equation (3.14)
  (`Mrdp.Jones.NineUnknowns`);
* `Mrdp.Jones.jonesUniversalPair : JonesUniversalPair`, Jones (1982), Theorem 4 for the pair
  `(58, 4)` (`Mrdp.Jones.UniversalPair`);
* `Mrdp.Jones.jonesNineUnknownsPair : JonesNineUnknownsPair`, the pair `(9, 306000 · 5⁵⁸ + 29196)`
  (`Mrdp.Jones.NineUnknowns.Pair`);
* `Mrdp.Jones.fourteenUnknownsPair : FourteenUnknownsPair`, the pair `(14, 226572)`
  (`Mrdp.Jones.FourteenUnknowns`).

All four start from the degree-four normal form (`Dioph.exists_degree_four_of_rePred`) and use the
coding of `Mrdp.Jones.Coding` and Jones's lemmas on the Pell equation (`Mrdp.Jones.Pell`). This file
only collects them.
-/
