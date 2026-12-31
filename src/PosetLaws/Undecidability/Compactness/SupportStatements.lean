/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Compactness.Statements

/-!
# Statements of the support form of computable compactness

Outline: GUIDE.md §7.7.

For a finite poset `P` and a set `S ⊆ P` with the induced order, the probability vectors on `P`
that vanish off `S` form a face of the simplex of `P`, identified with the simplex of `S`. On this
face the closure `U(P)` of the finite image laws of `P` is the closure `U(S)` of those of `S`.
Consequently the fair budget `FairBudgetTV` of `Compactness/Statements` holds with the size `s`
of the support of the law in place of `m = |P|`, in the radius and in the threshold
`N ≥ 2^(s+1)`.

Statements:
* `ClosureFace`: for every `S : Finset P` and every `v : P → ℝ` vanishing off `S`,
  `v ∈ U(P) ↔ v|_S ∈ U(S)`, that is `U(P) ∩ Δ_S = U(S)`. For `S = ∅` both sides are
  false.
* `FairBudgetTVSupport`: every law `v` of `U(P)` with `s = #{a | v a ≠ 0}` is within total
  variation `s √(2(s+1)) N^(-1/(s+1))`, for every `N ≥ 2^(s+1)`, of the law of a fair `N`-input
  monotone map into the support of `v`.
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset PosetLaws.Laws

/-- **The closure on a face**: for a finite poset `P` and a set `S ⊆ P` with the
induced order, a vector `v` on `P` vanishing off `S` lies in `U(P)` iff its restriction to `S`
lies in `U(S)`; that is, `U(P) ∩ Δ_S = U(S)`. -/
def ClosureFace : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] [MeasurableSpace P]
    (S : Finset P) (v : P → ℝ), (∀ a ∉ S, v a = 0) →
      (v ∈ closure (finiteImageLaws P) ↔ (fun a : S => v a) ∈ closure (finiteImageLaws S))

/-- **A fair image within the radius of the support**: every law `v` of `U(P)`
whose support has `s` points is within total variation `s √(2(s+1)) N^(-1/(s+1))`,
`N ≥ 2^(s+1)`, of the law of a monotone map `Cube N → P` with values in the support of `v`. -/
def FairBudgetTVSupport : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] [MeasurableSpace P],
    ∀ v ∈ closure (finiteImageLaws P), ∀ N : ℕ, 2 ^ (#{a | v a ≠ 0} + 1) ≤ N →
      ∃ f : Cube N → P, Monotone f ∧ (∀ ω, v (f ω) ≠ 0) ∧
        tvDist (fairImageLaw f) v ≤
          #{a | v a ≠ 0} * √(2 * (#{a | v a ≠ 0} + 1)) *
            (N : ℝ) ^ (-(1 : ℝ) / (#{a | v a ≠ 0} + 1))

end PosetLaws.Undecidability
