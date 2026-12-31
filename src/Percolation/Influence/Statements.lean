/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Influence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Percolation.FourPoint.Defs
public import Percolation.Network.Cluster

/-!
# The statements of the influence bounds

Catalog: `docs/04-four-point-covariance-and-influences.md`, Theorem 4.1 (the explicit weaker
bound).

This file imports only definitions. The proofs are in `Percolation.Influence.Main`, which also
proves two propositions that are stated elsewhere: `InfluencePowerSaving` and `FourPointPowerRate`
(`Percolation.FourPoint.Statements`), and `BondInfluenceLowerBound` is proved in
`Percolation.Influence.LowerBound.Main`.

* `ExplicitInfluenceBound`: in a finite hyperedge network with at most `m ≥ 3` random hyperedges,
  all fair, the influences on the event that two vertices are joined satisfy
  `∑ᵢ Iᵢ ≤ 3000 √(m / ln m) / ln ln m`.
* `BondInfluenceNorm`: in a finite bond network, the influences of the fair edges on the event that
  two vertices are joined have a `1000 / 501`-norm bounded by `2 max (P, 1 - P)`, where `P` is the
  probability of that event; the other edges have arbitrary biases.
* `BondInfluenceLowerBound`: every positive edge budget admits a connected fair bond network whose
  total connection influence is at least `10 ^ (-8) m ^ (851 / 2500)`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

universe u v

/-- **Explicit influence bound** (the explicit weaker form of Theorem 4.1 of the catalog): in a
finite hyperedge network whose random hyperedges are fair, with at most `m ≥ 3` of them, the
influences of the random hyperedges on the event that the vertices `x` and `y` are joined satisfy
`∑ᵢ Iᵢ ≤ 3000 √(m / ln m) / ln ln m`. Hyperedges of probability `0` or `1` are allowed in any
number; bond and site percolation (`Network.ofSites`) are special cases. -/
def ExplicitInfluenceBound : Prop :=
  ∀ {V : Type u} {E : Type v} [Finite V] [Fintype E] [DecidableEq E] (G : Network V E)
    {p : E → ℝ}, (∀ e, p e = 0 ∨ p e = 1 / 2 ∨ p e = 1) → ∀ (x y : V) (m : ℕ),
      (randomEdges p).card ≤ m → 3 ≤ m →
        ∑ e ∈ randomEdges p, influence p ({ω | G.conn ω x y}.indicator 1) e ≤
          3000 * √(m / Real.log m) / Real.log (Real.log m)

/-- **Bond connection norm bound**: in every finite bond network, the influences of the fair edges
`S` on the event that `x` and `y` are joined satisfy
`(∑ e ∈ S, Iₑ ^ (1000 / 501)) ^ (501 / 1000) ≤ 2 max (P, 1 - P)`, where `P` is the probability of
that event. The other edges may have arbitrary biases, and the vertex and edge types are
independent universes. -/
def BondInfluenceNorm : Prop :=
  ∀ {V : Type u} {E : Type v} [Finite V] [Fintype E] [DecidableEq E] {G : Network V E},
    G.IsBond → ∀ {p : E → ℝ}, IsBias p → ∀ {S : Finset E}, (∀ e ∈ S, p e = 1 / 2) →
      ∀ x y : V,
        (∑ e ∈ S, influence p ({ω | G.conn ω x y}.indicator 1) e ^ (1000 / 501 : ℝ)) ^
            (501 / 1000 : ℝ) ≤
          2 * max (bernProb p {ω | G.conn ω x y}) (1 - bernProb p {ω | G.conn ω x y})

/-- A connected fair bond network of every positive edge budget achieves the stated
polynomial lower bound on total connection influence. -/
def BondInfluenceLowerBound : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ (k j : ℕ) (G : Network (Fin k) (Fin j)) (a b : Fin k), G.IsBond ∧ j ≤ m ∧
    (∀ x y, G.conn (fun _ => true) x y) ∧
    (10 : ℝ) ^ (-8 : ℤ) * (m : ℝ) ^ (851 / 2500 : ℝ) ≤
      ∑ e, influence (fun _ => 1 / 2) ({ω | G.conn ω a b}.indicator 1) e

end Percolation
