/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Tarski.Statements
public import Tarski.StatementsRealClosed

/-! The theorems of `src/Tarski/Main.lean`, with `sorry` in place of their proofs, for the
tool Comparator (`comparator-tarski.json`). This file imports only `Tarski.Statements` and
`Tarski.StatementsRealClosed`, whose import cone holds, of this project, only the definitions
`Tarski.RealAlgebraicGeometry.Semialgebraic.Defs` and
`Tarski.ModelTheory.Formula.Defs`; the rest is Mathlib. Nothing imports this file, and
`lake build` does not build it. It is not named `Challenge`, so that it cannot shadow the module
`Challenge` of a project depending on this one. -/

@[expose] public section

namespace Tarski

universe u v

theorem tarskiSeidenberg : TarskiSeidenberg := by sorry
theorem existsAlgebraicPoint : ExistsAlgebraicPoint := by sorry
theorem tarskiSeidenbergRealClosed : TarskiSeidenbergRealClosed.{u, v} := by sorry
theorem effectiveQE : EffectiveQE.{u} := by sorry
theorem realTheoryDecidable : RealTheoryDecidable := by sorry
theorem realClosedTransfer : RealClosedTransfer.{u} := by sorry
theorem positivstellensatz : Positivstellensatz.{u} := by sorry

end Tarski
