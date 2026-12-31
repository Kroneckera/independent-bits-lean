/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import BernoulliCube.Influence
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Percolation.FourPoint.Defs
public import Percolation.Network.Cluster

/-!
# Statements on four terminals

Outline: `GUIDE.md` §9.9.

The headline theorems on four terminals are recorded here as `def … : Prop`. This file imports only
definitions, and `PercolationChallenge.lean` tests the proofs of `Percolation.FourPoint.Main` and
`Percolation.Influence.Main` against it.

Throughout, `A` is the event that `a` and `b` are joined, `B` the event that `c` and `d` are joined,
`v` their covariance, and `ε` the probability of a crossing: `a` and `b` are not joined, and each of
them is joined to one of `c`, `d`.

* Influences: the weighted power saving `∑ 2 min (pₑ, 1 - pₑ) Iₑ ≤ e ^ 60 (∑ 2 min (pₑ, 1 - pₑ))
  ^ (49975 / 100000)` over any subset of hyperedges, and the four-point inequality
  `v ≤ 1018 ε ^ (1 / 1001)` on the closed law space. They are proved in
  `Percolation.Influence.Main` (`influencePowerSaving`, `fourPointPowerRate`).
* Counterexamples that bound the four-point inequality: the doubled ladder has
  `v ≥ ε log (1 / ε) / (4 log 2)`, so no rate `o(ε log (1 / ε))` holds, and four hyperedges with
  three members have `ε = 0 < v`.

The intermediate results (near misses, pivotal edges and crossings, the bounds `v ≤ 2 ^ (m - 1) ε`
and `v ≤ 2 (m + 2) ^ 2 ε` with `m` random edges, zero crossing, two outer clusters, the bound by one
terminal, the transfer from any bound on influences to the covariance, and the power rate from a
power bound on influences) are library theorems of the modules of `Percolation.FourPoint`.

Statements about one network hold for arbitrary vertices `a, b, c, d`. A law in
`bondClosure (Fin 4)` has the terminals `0, 1, 2, 3 = a, b, c, d`.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions Topology

namespace Percolation

universe u v

/-! ### Influences and the four-point inequality -/

/-- **Influence power saving** (Theorem 4.1, part 2, of the catalog): in every finite hyperedge
network, for every set `S` of hyperedges, the weighted influences of `S` on the event that two
vertices are joined satisfy `∑ᵢ∈S 2 min (pᵢ, 1 - pᵢ) Iᵢ ≤ e ^ 60 (∑ᵢ∈S 2 min (pᵢ, 1 - pᵢ))
^ (49975 / 100000)`. Hyperedges with probability `0` or `1` have weight `0`. Site percolation is
the case `Network.ofSites`. -/
def InfluencePowerSaving : Prop :=
  ∀ {V : Type u} {E : Type v} [Finite V] [Fintype E] [DecidableEq E]
    (G : Network V E) {p : E → ℝ}, IsBias p → ∀ (S : Finset E) (x y : V),
      ∑ e ∈ S, 2 * min (p e) (1 - p e) * influence p ({ω | G.conn ω x y}.indicator 1) e ≤
        Real.exp 60 * (∑ e ∈ S, 2 * min (p e) (1 - p e)) ^ (49975 / 100000 : ℝ)

/-- **The four-point inequality with a power rate** (Theorem 4.3 of the catalog): every law of four
terminals in the closed law space of bond percolation satisfies `0 ≤ v ≤ 1018 ε ^ (1 / 1001)`. -/
def FourPointPowerRate : Prop :=
  ∀ μ ∈ bondClosure (Fin 4), 0 ≤ fourCov μ ∧
    fourCov μ ≤ 1018 * crossProb μ ^ (1 / 1001 : ℝ)

/-! ### Counterexamples -/

/-- **A lower bound for the rate of the four-point inequality**: let `μₙ` be the law of the
terminals `(0, false), (0, true), (n, false), (n, true)` of the doubled ladder with `n` fair cells.
Then `ε = 8 ^ (-n)` and `ε log (1 / ε) ≤ 4 log 2 · v`, that is, `v ≥ ε log (1 / ε) / (4 log 2)`.
Consequently no bound `v ≤ f(ε)` with `f(ε) = o(ε log (1 / ε))` as `ε → 0⁺` holds on the laws of
finite bond networks: for every such `f` some law has `0 < ε` and `f(ε) < v`. -/
def FourPointRateLowerBound : Prop :=
  (∀ n : ℕ,
    let μ := (doubledLadder n).termLaw
      ![(0, false), (0, true), (Fin.last n, false), (Fin.last n, true)] fun _ => (1 / 2 : ℝ)
    crossProb μ = (1 / 8 : ℝ) ^ n ∧
      crossProb μ * Real.log (1 / crossProb μ) ≤ 4 * Real.log 2 * fourCov μ) ∧
    ∀ f : ℝ → ℝ, f =o[𝓝[>] 0] (fun ε => ε * Real.log (1 / ε)) →
      ∃ μ ∈ bondLaws (Fin 4), 0 < crossProb μ ∧ f (crossProb μ) < fourCov μ

/-- **The four-point inequality fails for hyperedges with three members**: the four hyperedges with
three of the four terminals never give a crossing, and with fair hyperedges `v = 7 / 256`. -/
def HyperedgeFourPointFails : Prop :=
  let G : Network (Fin 4) (Fin 4) := ⟨fun i => univ.erase i⟩
  (∀ {p : Fin 4 → ℝ}, IsBias p → bernProb p {ω | IsCrossing (G.conn ω) 0 1 2 3} = 0) ∧
    bernCov (fun _ => 1 / 2) ({ω | G.conn ω 0 1}.indicator 1) ({ω | G.conn ω 2 3}.indicator 1) =
      7 / 256

end Percolation
