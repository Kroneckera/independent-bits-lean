/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.TotalVariation
public import PosetLaws.Undecidability.Statements
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Statements of computable compactness of the closure of the finite image laws

Outline: GUIDE.md §7.

For a nonempty finite poset `P` of size `m`, `F(P) = finiteImageLaws P` and
`U(P) = closure F(P)`. `A_N(P)` is the finite set of laws `fairImageLaw f` of monotone maps
`f : Cube N → P` under `N` independent fair bits. Distances are the Euclidean norm of law vectors
and the total variation `tvDist x y = ½ ∑ₐ |x a - y a|`. A rational vector is given as syntax
(`RatVec P`: integer terms `(a, c)` and a denominator `H`, value `(∑ c at a) / H`). A finite
poset is given as data by `PosetCode`: a size `m` and the list of its order pairs on `Fin m`.

Statements:
* `FairBudget`: every law of `U(P)` is the exact barycenter of a
  distribution on `A_N(P)`, `N ≥ 2^(m+1)`, with mean squared error `≤ 8m(m+1) N^(-2/(m+1))`.
* `FairBudgetTV`: every law `v` of `U(P)` is within total variation
  `m √(2(m+1)) N^(-1/(m+1))` of the law of a fair `N`-input monotone map into the support of `v`.
* `ClosureComputablyCompact`, `ClosureComputablyCompactUniform`: a computable function lists, for
  each accuracy `1/(k+1)`, finitely many rational finite image laws within that total variation of
  every law of `U(P)`; for a fixed poset, and uniformly in a poset given as data.
* `RationalNonmemberRE`, `RationalNonmemberREUniform`: the rational
  vectors outside `U(P)` form a computably enumerable set; for a fixed poset, and uniformly.
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset PosetLaws.Laws

/-- The law of a map `f : Cube N → P` under `N` independent fair bits: the mass of `v` is the
number of points of the cube sent to `v`, divided by `2^N`. -/
noncomputable def fairImageLaw {P : Type*} [DecidableEq P] {N : ℕ} (f : Cube N → P) (v : P) :
    ℝ :=
  (#{ω | f ω = v} : ℝ) / 2 ^ N

/-- A rational vector on `P`, given as syntax: a list of integer terms `(a, c)` and a denominator
`H`. -/
abbrev RatVec (P : Type*) : Type _ := List (P × ℤ) × ℕ

/-- The value of a rational vector: at `a`, the sum of the terms at `a`, divided by `H` (all
values are `0` when `H = 0`). -/
noncomputable def RatVec.toFun {P : Type*} [DecidableEq P] (q : RatVec P) (a : P) : ℝ :=
  (((q.1.filter fun t => t.1 = a).map fun t => (t.2 : ℝ)).sum) / q.2

/-- **A fixed fair budget at every accuracy**: for every law `v` of `U(P)`,
`m = |P|`, and every `N ≥ 2^(m+1)` there is a probability distribution `w` on the monotone maps
`Cube N → P` whose random law `W` has mean exactly `v` and `E‖W - v‖² ≤ 8m(m+1) N^(-2/(m+1))`. -/
def FairBudget : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] [MeasurableSpace P],
    ∀ v ∈ closure (finiteImageLaws P), ∀ N : ℕ, 2 ^ (Fintype.card P + 1) ≤ N →
      ∃ w : (Cube N → P) → ℝ, (∀ f, 0 ≤ w f) ∧ (∀ f, w f ≠ 0 → Monotone f) ∧
        ∑ f, w f = 1 ∧ (∀ a, ∑ f, w f * fairImageLaw f a = v a) ∧
        ∑ f, w f * ∑ a, (fairImageLaw f a - v a) ^ 2 ≤
          8 * Fintype.card P * (Fintype.card P + 1) *
            (N : ℝ) ^ (-(2 : ℝ) / (Fintype.card P + 1))

/-- **A fair image within an effective radius**: every law `v` of `U(P)` is
within total variation `m √(2(m+1)) N^(-1/(m+1))`, `m = |P|`, `N ≥ 2^(m+1)`, of the law of a
monotone map `Cube N → P` with values in the support of `v`. -/
def FairBudgetTV : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] [MeasurableSpace P],
    ∀ v ∈ closure (finiteImageLaws P), ∀ N : ℕ, 2 ^ (Fintype.card P + 1) ≤ N →
      ∃ f : Cube N → P, Monotone f ∧ (∀ ω, v (f ω) ≠ 0) ∧
        tvDist (fairImageLaw f) v ≤
          Fintype.card P * √(2 * (Fintype.card P + 1)) *
            (N : ℝ) ^ (-(1 : ℝ) / (Fintype.card P + 1))

/-- **`U(P)` is computable as a compact set**, for a fixed finite poset: a
computable function lists, for each `k`, finitely many rational finite image laws such that every
law of `U(P)` is within total variation `1/(k+1)` of one of them. -/
def ClosureComputablyCompact : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] [MeasurableSpace P] [Primcodable P],
    ∃ net : ℕ → List (RatVec P), Computable net ∧ ∀ k,
      (∀ q ∈ net k, q.toFun ∈ finiteImageLaws P) ∧
        ∀ v ∈ closure (finiteImageLaws P), ∃ q ∈ net k, tvDist v q.toFun ≤ 1 / (k + 1)

/-- **Rational nonmembership in `U(P)` is computably enumerable**,
for a fixed finite poset. -/
def RationalNonmemberRE : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] [MeasurableSpace P] [Primcodable P],
    REPred fun q : RatVec P => q.toFun ∉ closure (finiteImageLaws P)

/-! ### Uniformly in the poset -/

/-- A finite poset given as data: a size `m` and a list of pairs `(i, j)`, read as `i ≤ j` on
`Fin m`. -/
abbrev PosetCode : Type := ℕ × List (ℕ × ℕ)

/-- The relation of a poset code on `Fin m`. -/
def PosetCode.le (c : PosetCode) (i j : Fin c.1) : Prop :=
  ((i : ℕ), (j : ℕ)) ∈ c.2

/-- A poset code is valid when its relation is a partial order on `Fin m`. -/
def PosetCode.IsPartialOrder (c : PosetCode) : Prop :=
  (∀ i, c.le i i) ∧ (∀ i j, c.le i j → c.le j i → i = j) ∧
    ∀ i j k, c.le i j → c.le j k → c.le i k

/-- The finite poset of a valid code: `Fin m` with the coded order. -/
@[nolint unusedArguments]
def PosetCode.Poset (c : PosetCode) (_ : c.IsPartialOrder) : Type :=
  Fin c.1

instance (c : PosetCode) (h : c.IsPartialOrder) : PartialOrder (c.Poset h) where
  le := c.le
  le_refl := h.1
  le_trans := h.2.2
  le_antisymm := h.2.1

instance (c : PosetCode) (h : c.IsPartialOrder) : Fintype (c.Poset h) :=
  inferInstanceAs (Fintype (Fin c.1))

instance (c : PosetCode) (h : c.IsPartialOrder) : DecidableEq (c.Poset h) :=
  inferInstanceAs (DecidableEq (Fin c.1))

instance (c : PosetCode) (h : c.IsPartialOrder) : MeasurableSpace (c.Poset h) := ⊤

/-- A rational vector on `ℕ`, read on the poset of a valid code through `Fin m ⊆ ℕ`. -/
noncomputable def RatVec.onPoset (q : RatVec ℕ) (c : PosetCode) (h : c.IsPartialOrder) :
    c.Poset h → ℝ :=
  fun i => q.toFun (Fin.val (n := c.1) i)

/-- **`U(P)` is computable as a compact set, uniformly in the poset**: a
computable function of a poset code and `k` lists rational vectors that, for a valid code, are
finite image laws with every law of `U(P)` within total variation `1/(k+1)` of one of them. -/
def ClosureComputablyCompactUniform : Prop :=
  ∃ net : PosetCode × ℕ → List (RatVec ℕ), Computable net ∧
    ∀ (c : PosetCode) (h : c.IsPartialOrder) (k : ℕ),
      (∀ q ∈ net (c, k), q.onPoset c h ∈ finiteImageLaws (c.Poset h)) ∧
        ∀ v ∈ closure (finiteImageLaws (c.Poset h)), ∃ q ∈ net (c, k),
          tvDist v (q.onPoset c h) ≤ 1 / (k + 1)

/-- **Rational nonmembership in `U(P)` is computably enumerable, uniformly in the poset**:
the pairs of a valid poset code and a rational vector outside `U(P)` form a
computably enumerable set. -/
def RationalNonmemberREUniform : Prop :=
  REPred fun x : PosetCode × RatVec ℕ =>
    ∃ h : x.1.IsPartialOrder, x.2.onPoset x.1 h ∉ closure (finiteImageLaws (x.1.Poset h))

end PosetLaws.Undecidability
