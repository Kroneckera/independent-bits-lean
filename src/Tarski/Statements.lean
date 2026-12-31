/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Tarski.RealAlgebraicGeometry.Semialgebraic.Defs
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# The main statements

The main statements of this library over `ℝ`, as propositions; `Tarski.Main` proves them.

* `Tarski.TarskiSeidenberg`: the projection of an `R`-semialgebraic subset of `ℝⁿ⁺¹` that forgets
  the last coordinate is `R`-semialgebraic, for every commutative ring `R` with a ring map to `ℝ`.
* `Tarski.ExistsAlgebraicPoint`: a nonempty `ℚ`-semialgebraic subset of `ℝⁿ` contains a point
  whose coordinates are algebraic over `ℚ`.

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu06], Ch. 2.
* [C. Cohen, A. Mahboubi, *Formal proofs in real algebraic geometry*][cohen12].
-/

@[expose] public section

namespace Tarski

/-- **Tarski–Seidenberg**, the projection theorem: forgetting the last coordinate maps
`R`-semialgebraic subsets of `ℝⁿ⁺¹` to `R`-semialgebraic subsets of `ℝⁿ`. -/
def TarskiSeidenberg : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra R ℝ] (n : ℕ) (s : Set (Fin (n + 1) → ℝ)),
    IsSemialgebraic R s → IsSemialgebraic R (Fin.init '' s)

/-- **Transfer to algebraic points**: a nonempty `ℚ`-semialgebraic subset of `ℝⁿ` contains a
point whose coordinates are algebraic over `ℚ`. -/
def ExistsAlgebraicPoint : Prop :=
  ∀ (n : ℕ) (s : Set (Fin n → ℝ)), IsSemialgebraic ℚ s → s.Nonempty →
    ∃ x ∈ s, ∀ i, IsAlgebraic ℚ (x i)

end Tarski
