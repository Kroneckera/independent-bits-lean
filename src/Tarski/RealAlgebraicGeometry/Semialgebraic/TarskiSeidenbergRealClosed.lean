/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Tarski.StatementsRealClosed
public import Tarski.RealAlgebraicGeometry.Semialgebraic.TarskiSeidenberg

/-!
# The projection theorem over a real closed field

Proof of the statement `Tarski.TarskiSeidenbergRealClosed` (`Tarski.StatementsRealClosed`):
over every real closed ordered field `K` and every commutative ring `R` with a ring map to `K`,
forgetting the last coordinate maps `R`-semialgebraic subsets of `Kⁿ⁺¹` to `R`-semialgebraic
subsets of `Kⁿ` (`IsSemialgebraicIn.image_init`).

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu06], §2.4,
  Theorem 2.92.
-/

@[expose] public section

namespace Tarski

universe u v

/-- **Tarski–Seidenberg** over a real closed ordered field: projections of semialgebraic sets are
semialgebraic. -/
theorem tarskiSeidenbergRealClosed : TarskiSeidenbergRealClosed.{u, v} :=
  fun _ _ _ _ _ _ _ _ _ _ hs => hs.image_init

end Tarski
