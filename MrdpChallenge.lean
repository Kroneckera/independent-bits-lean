/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Statements
public import Mrdp.Jones.Statements

/-! The ten theorems that the tool Comparator checks (`comparator-mrdp.json`), with `sorry` in
place of
their proofs: the six theorems of `src/Mrdp/Main.lean`, Jones's two theorems, proved in
`src/Mrdp/Jones/NineUnknowns.lean` and `src/Mrdp/Jones/UniversalPair.lean`, and the universal pairs
with nine and fourteen unknowns, proved in `src/Mrdp/Jones/NineUnknowns/Pair.lean` and
`src/Mrdp/Jones/FourteenUnknowns.lean`. This file imports only `src/Mrdp/Statements.lean`,
whose import cone holds, of this project, only `src/Mrdp/Computability/PolyExpr.lean`, and
`src/Mrdp/Jones/Statements.lean`, which imports only Mathlib; the
rest is Mathlib. Nothing imports this file, and `lake build` does not build it. It is not named
`Challenge`, so that it cannot shadow the module `Challenge` of a project that depends on this
one. -/

@[expose] public section

namespace Mrdp

theorem rePredImpliesDioph : REPredImpliesDioph := by sorry
theorem diophImpliesREPred : DiophImpliesREPred := by sorry
theorem hilbertTenth : HilbertTenth := by sorry
theorem hilbertTenthUniform : HilbertTenthUniform := by sorry
theorem hilbertTenthUniformNat : HilbertTenthUniformNat := by sorry
theorem hatamiNorineLemma51 : HatamiNorineLemma51 := by sorry

namespace Jones

theorem jonesNineUnknowns : JonesNineUnknowns := by sorry
theorem jonesUniversalPair : JonesUniversalPair := by sorry
theorem jonesNineUnknownsPair : JonesNineUnknownsPair := by sorry
theorem fourteenUnknownsPair : FourteenUnknownsPair := by sorry

end Jones

end Mrdp
