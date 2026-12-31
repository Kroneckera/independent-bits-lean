/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.DisjointOccurrence
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Percolation.Network.Basic

/-!
# Disjoint open paths: definitions

Outline: `GUIDE.md` §6.2.

* `IsOpenVertexPath N A B l`: the list `l` is an open path from `A` to `B` in a directed graph whose
  vertices have the states `N`.
* `Network.disjointPathProb G p s t k`: the probability that `s` and `t` are joined `k` times
  disjointly in a network with countably many hyperedges.
-/

@[expose] public section

open BernoulliCube MeasureTheory ProbabilityTheory

namespace Percolation

/-- An open path from `A` to `B` in a directed graph with random vertices. The state `N v` of a
vertex is `none` if `v` is closed, and `some S` if `v` is open with the set `S` of out-neighbours.
The path is the list of its vertices, which are distinct and open. -/
structure IsOpenVertexPath {V : Type*} (N : V → Option (Set V)) (A B : Set V) (l : List V) :
    Prop where
  /-- The vertices are distinct. -/
  nodup : l.Nodup
  /-- All vertices are open. -/
  isOpen : ∀ v ∈ l, N v ≠ none
  /-- Every vertex of the path is an out-neighbour of the preceding one. -/
  isChain : l.IsChain fun v w => ∃ S ∈ N v, w ∈ S
  /-- The path starts in `A`. -/
  head_mem : ∃ v ∈ l.head?, v ∈ A
  /-- The path ends in `B`. -/
  last_mem : ∃ v ∈ l.getLast?, v ∈ B

/-- The probability that `s` and `t` are joined `k` times disjointly in a network with countably
many hyperedges, which are open independently with the probabilities `p e`. In a graph this is the
probability of `k` edge-disjoint open paths from `s` to `t`. -/
noncomputable def Network.disjointPathProb {V : Type*} {E : Type*} (G : Network V E)
    (p : E → unitInterval) (s t : V) (k : ℕ) : ℝ :=
  (Measure.infinitePi fun e => Ber(true, false, p e)).real (boxPow {ω | G.conn ω s t} k)

/-- Unfolding of `Network.disjointPathProb`. -/
theorem Network.disjointPathProb_def {V E : Type*} (G : Network V E) (p : E → unitInterval)
    (s t : V) (k : ℕ) : G.disjointPathProb p s t k =
      (Measure.infinitePi fun e => Ber(true, false, p e)).real (boxPow {ω | G.conn ω s t} k) :=
  rfl

end Percolation
