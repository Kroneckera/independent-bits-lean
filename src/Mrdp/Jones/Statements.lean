/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Computability.Halting

/-!
# The statements of Jones's universal Diophantine equations

This file states, as propositions, the results of J. P. Jones, *Universal Diophantine
equation*, J. Symbolic Logic 47 (1982), 549–571, that the library proves (`Mrdp.Jones.Main`):

* `Mrdp.JonesNineUnknowns`: equation (3.14), *nine unknowns* (Matiyasevich's theorem in Jones's
  form). For every recursively enumerable set `W` there is an integer polynomial
  `M(x, u₁, …, u₉)` such that a positive integer `x` lies in `W` if and only if `M(x, u) = 0` for
  some positive integers `u₁, …, u₉`.
* `Mrdp.IsUniversalPair ν δ`: Jones's notion of a *universal pair* `(ν, δ)`, in the form (3.1).
  Every recursively enumerable set `W` has an integer polynomial `P(x, z₁, …, z_ν)` of total degree
  at most `δ`, the degree counting the variable `x`, such that a positive integer `x` lies in `W`
  if and only if `P(x, z) = 0` for some natural numbers `z₁, …, z_ν`.
* `Mrdp.JonesUniversalPair`: Theorem 4 for the pair `(58, 4)`.
* `Mrdp.JonesNineUnknownsPair`: `(9, 306000 · 5⁵⁸ + 29196)`, Jones's equation (3.14) built from a
  representation with `58` unknowns, with its total degree counted. Theorem 4 announces
  `(9, 1.6 · 10⁴⁵)`; Jones gives the degree `47216 · 5^ν + 9728` for his variant of the polynomial
  (p. 563).
* `Mrdp.FourteenUnknownsPair`: `(14, 226572)`, a derivation of a pair with `14` unknowns that
  combines the code of §5 with the relation combining of §3. Theorem 4 announces
  `(14, 2.0 · 10⁵)`, and p. 570 says that the details of the calculation are omitted.

The conventions are the paper's: in (3.14) the unknowns range over the positive integers; in (3.1)
they range over the natural numbers, and "the numbers 4 and 58 take into account the degree of
occurrence of x" (p. 567). Jones's `W` is a set of positive integers; here `W` is any
recursively enumerable set of natural numbers and the equivalence is asserted for positive `x`,
which is the same statement, since `W ∩ {x | 0 < x}` is recursively enumerable whenever `W` is.
"Recursively enumerable" is Mathlib's `REPred`; polynomials are `MvPolynomial (Fin (k + 1)) ℤ`
with the variable `0` standing for `x`, so that "total degree counting `x`" is
`MvPolynomial.totalDegree`. A polynomial need not use all its variables, so `IsUniversalPair ν δ`
allows at most `ν` unknowns. The degree bounds are written with symbolic powers; nothing here
evaluates `5 ^ 58`.
-/

@[expose] public section

namespace Mrdp

/-- **Jones (1982), equation (3.14): nine unknowns.** For every recursively enumerable set `W` of
natural numbers there is an integer polynomial `M(x, u₁, …, u₉)` such that, for every positive
integer `x`, `x ∈ W` if and only if `M(x, u) = 0` for some positive integers `u₁, …, u₉`. -/
def JonesNineUnknowns : Prop :=
  ∀ W : Set ℕ, REPred (· ∈ W) →
    ∃ M : MvPolynomial (Fin 10) ℤ, ∀ x : ℕ, 0 < x →
      (x ∈ W ↔ ∃ u : Fin 9 → ℕ, (∀ i, 0 < u i) ∧
        MvPolynomial.eval (Fin.cons (x : ℤ) fun i => (u i : ℤ)) M = 0)

/-- **Universal pair** `(ν, δ)` (Jones 1982, (3.1)): every recursively enumerable set `W` of
natural numbers has an integer polynomial `P(x, z₁, …, z_ν)` of total degree at most `δ`, counting
the variable `x`, such that for every positive integer `x`, `x ∈ W` if and only if `P(x, z) = 0`
for some natural numbers `z₁, …, z_ν`. -/
def IsUniversalPair (ν δ : ℕ) : Prop :=
  ∀ W : Set ℕ, REPred (· ∈ W) →
    ∃ P : MvPolynomial (Fin (ν + 1)) ℤ, P.totalDegree ≤ δ ∧ ∀ x : ℕ, 0 < x →
      (x ∈ W ↔ ∃ z : Fin ν → ℕ, MvPolynomial.eval (Fin.cons (x : ℤ) fun i => (z i : ℤ)) P = 0)

/-- **Jones (1982), Theorem 4, the pair `(58, 4)`**: every recursively enumerable set is
represented by a polynomial equation of total degree at most `4` (counting `x`) in at most `58`
unknowns ranging over the natural numbers. -/
def JonesUniversalPair : Prop := IsUniversalPair 58 4

/-- **Nine unknowns with a degree bound**: the pair `(9, 306000 · 5⁵⁸ + 29196)` is universal
(Jones (1982), Theorem 4 announces `(9, 1.6 · 10⁴⁵)`). -/
def JonesNineUnknownsPair : Prop := IsUniversalPair 9 (306000 * 5 ^ 58 + 29196)

/-- **Fourteen unknowns**: the pair `(14, 226572)` is universal (Jones (1982), Theorem 4 announces
`(14, 2.0 · 10⁵)`). -/
def FourteenUnknownsPair : Prop := IsUniversalPair 14 226572

end Mrdp
