/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Tarski.Statements
public import Tarski.RealAlgebraicGeometry.Semialgebraic.AlgebraicPoints
public import Tarski.RealAlgebraicGeometry.Semialgebraic.TarskiSeidenbergRealClosed
public import Tarski.ModelTheory.RealClosed.Decidable
public import Tarski.RealAlgebraicGeometry.Positivstellensatz

/-!
# Proofs of the main statements

* `Tarski.tarskiSeidenberg`: the projection theorem (`IsSemialgebraicIn.image_init`).
* `Tarski.existsAlgebraicPoint`: nonempty `ℚ`-semialgebraic sets have points with algebraic
  coordinates (`IsSemialgebraic.exists_mem_forall_isAlgebraic`).

The statements of `Tarski.StatementsRealClosed` are proved in their own modules, imported here so
that this module holds every main theorem (for Comparator, `comparator.json`):
`Tarski.tarskiSeidenbergRealClosed` (`Semialgebraic.TarskiSeidenbergRealClosed`),
`Tarski.effectiveQE` (`RealClosed.QuantifierElimination`), `Tarski.realTheoryDecidable` and
`Tarski.realClosedTransfer` (`RealClosed.Decidable`), `Tarski.positivstellensatz`
(`RealAlgebraicGeometry.Positivstellensatz`).

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu06], Ch. 2.
-/

@[expose] public section

namespace Tarski

/-- **Tarski–Seidenberg**: projections of semialgebraic sets are semialgebraic. -/
theorem tarskiSeidenberg : TarskiSeidenberg :=
  fun _ _ _ _ _ hs => hs.image_init

/-- A nonempty `ℚ`-semialgebraic set has a point with algebraic coordinates. -/
theorem existsAlgebraicPoint : ExistsAlgebraicPoint :=
  fun _ _ hs hne => hs.exists_mem_forall_isAlgebraic hne

end Tarski
