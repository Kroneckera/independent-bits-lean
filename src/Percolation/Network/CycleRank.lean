/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.Cluster

/-!
# The cycle rank of a component

Outline: `GUIDE.md` §8.4.

`Network.cycleRank G v` is the number of independent cycles in the component of `v` in a bond
network. Its properties are in `Percolation.Network.SpanningForest`; this file is imported by
statements.
-/

@[expose] public section

open Finset

namespace Percolation

open Classical in
/-- The cycle rank of the component of `v` in a bond network: the number of its edges that are not
loops, minus the number of its vertices, plus one. A network is a forest when all its cycle ranks
are zero. -/
noncomputable def Network.cycleRank {V E : Type*} [Fintype V] [Fintype E] (G : Network V E)
    (v : V) : ℕ :=
  #{e | 2 ≤ #(G.members e) ∧ ¬Disjoint (G.members e) (G.cluster (fun _ => true) {v})} + 1 -
    #(G.cluster (fun _ => true) {v})

end Percolation
