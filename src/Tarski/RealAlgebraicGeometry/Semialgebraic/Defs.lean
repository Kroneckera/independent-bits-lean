/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic

/-!
# Semialgebraic sets

For an ordered commutative ring `K` (in the applications, a real closed field) and a commutative
ring `R` with a ring map to `K`, the `R`-semialgebraic subsets of `Kⁿ` (here `Fin n → K`) form the
smallest family of sets that contains `{x | 0 < p x}` and `{x | p x = 0}` for every polynomial `p`
in `n` variables with coefficients in `R`, and is closed under complements and intersections. For
`K = ℝ` and `R = ℚ` these are the `ℚ`-semialgebraic sets, for `R = K` the semialgebraic sets of real
algebraic geometry.

## Main definitions

* `IsSemialgebraicIn K R s`: the set `s ⊆ Kⁿ` is `R`-semialgebraic.
* `IsSemialgebraic R s`: the set `s ⊆ ℝⁿ` is `R`-semialgebraic, that is, `IsSemialgebraicIn ℝ R s`.
* `IsSemialgebraicSet R s`: a set of real vectors indexed by a finite type is `R`-semialgebraic
  after a numbering of the coordinates.

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu06], §2.1 and
  §2.3 (semialgebraic sets over a real closed field `R`, with coefficients in a subring of `R`).
-/

@[expose] public section

open MvPolynomial

/-- The `R`-semialgebraic subsets of `Kⁿ`: the smallest family of sets containing
`{x | 0 < p x}` and `{x | p x = 0}` for every `p : MvPolynomial (Fin n) R`, closed under
complements and intersections. -/
inductive IsSemialgebraicIn (K : Type*) (R : Type*) [CommRing K] [LT K] [CommRing R]
    [Algebra R K] {n : ℕ} : Set (Fin n → K) → Prop
  /-- The set where a polynomial is positive. -/
  | pos (p : MvPolynomial (Fin n) R) : IsSemialgebraicIn K R {x | 0 < aeval x p}
  /-- The set where a polynomial vanishes. -/
  | zero (p : MvPolynomial (Fin n) R) : IsSemialgebraicIn K R {x | aeval x p = 0}
  /-- Complements. -/
  | compl {s : Set (Fin n → K)} : IsSemialgebraicIn K R s → IsSemialgebraicIn K R sᶜ
  /-- Intersections. -/
  | inter {s t : Set (Fin n → K)} :
      IsSemialgebraicIn K R s → IsSemialgebraicIn K R t → IsSemialgebraicIn K R (s ∩ t)

/-- The `R`-semialgebraic subsets of `ℝⁿ`: the smallest family of sets containing
`{x | 0 < p x}` and `{x | p x = 0}` for every `p : MvPolynomial (Fin n) R`, closed under
complements and intersections. All lemmas on `IsSemialgebraicIn` apply. -/
abbrev IsSemialgebraic (R : Type*) [CommRing R] [Algebra R ℝ] {n : ℕ} (s : Set (Fin n → ℝ)) :
    Prop :=
  IsSemialgebraicIn ℝ R s

/-- A set of real vectors indexed by `ι` is `R`-semialgebraic: after some numbering `ι ≃ Fin n`
of the coordinates it is an `R`-semialgebraic subset of `ℝⁿ`. With `R = ℝ` this is
semialgebraicity with real parameters. -/
def IsSemialgebraicSet (R : Type*) [CommRing R] [Algebra R ℝ] {ι : Type*}
    (s : Set (ι → ℝ)) : Prop :=
  ∃ (n : ℕ) (e : ι ≃ Fin n), IsSemialgebraic R {x : Fin n → ℝ | x ∘ e ∈ s}

/-- Unfolding of `IsSemialgebraicSet`. -/
theorem isSemialgebraicSet_iff (R : Type*) [CommRing R] [Algebra R ℝ] {ι : Type*}
    (s : Set (ι → ℝ)) :
    IsSemialgebraicSet R s ↔
      ∃ (n : ℕ) (e : ι ≃ Fin n), IsSemialgebraic R {x : Fin n → ℝ | x ∘ e ∈ s} :=
  Iff.rfl
