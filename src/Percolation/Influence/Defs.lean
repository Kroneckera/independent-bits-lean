/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Influence
public import Percolation.Network.Cluster

/-!
# Influences of a connection: definitions

Outline: `GUIDE.md` §11.2. Catalog: `docs/04-four-point-covariance-and-influences.md`, Theorems 4.1
and 4.3. Sources: the thinned-arm influence bound and the logarithmic gain for influences.

* Give the vertices of a network the masses `w` and the hyperedges the masses `ν`. The mass of the
  cluster of `U` is `clusterMass w ν ω U`: the masses of its vertices and of its open hyperedges.
* `adjClusters ω i` is the set of the clusters that meet the hyperedge `i` once `i` is closed, and
  `contacts w ν s ω i` is the number `k_{i,s}` of those of mass at least `s`. It does not read the
  state of `i` (`dependsOn_contacts`).
* `clusterSum w ν φ ω` is the sum of `φ (mass C)` over the clusters `C`, and `excessMass w ν s ω` is
  the case `G_s = ∑_C (mass C - s)₊`.
* `terminalMass x y m` gives the mass `m` to `x` and to `y` and `0` to the other vertices.
-/

@[expose] public section

open Finset

namespace Percolation

/-! ### Masses of clusters and contacts -/

/-- The masses of the explicit influence bound: `m` at the two terminals `x`, `y`, and `0` at the
other vertices. -/
def terminalMass {V : Type*} [DecidableEq V] (x y : V) (m : ℝ) (v : V) : ℝ :=
  if v = x ∨ v = y then m else 0

namespace Network

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (G : Network V E)

/-- The mass of the cluster of `U`, for the masses `w` of the vertices and `ν` of the hyperedges:
the masses of its vertices and of its open hyperedges. -/
noncomputable def clusterMass (w : V → ℝ) (ν : E → ℝ) (ω : E → Bool) (U : Finset V) : ℝ :=
  ∑ v ∈ G.cluster ω U, w v + ∑ e ∈ G.openCluster ω U, ν e

/-- Unfolding of `Network.clusterMass`. -/
theorem clusterMass_def (w : V → ℝ) (ν : E → ℝ) (ω : E → Bool) (U : Finset V) :
    G.clusterMass w ν ω U = ∑ v ∈ G.cluster ω U, w v + ∑ e ∈ G.openCluster ω U, ν e :=
  rfl

/-- A cluster with nonnegative masses has nonnegative mass. -/
theorem clusterMass_nonneg {w : V → ℝ} {ν : E → ℝ} (hw : ∀ v, 0 ≤ w v) (hν : ∀ e, 0 ≤ ν e)
    (ω : E → Bool) (U : Finset V) : 0 ≤ G.clusterMass w ν ω U :=
  add_nonneg (sum_nonneg fun v _ => hw v) (sum_nonneg fun e _ => hν e)

/-- The sum `∑_C φ(mass C)` over the clusters of `ω`, for a function `φ` of the mass. -/
noncomputable def clusterSum (w : V → ℝ) (ν : E → ℝ) (φ : ℝ → ℝ) (ω : E → Bool) : ℝ :=
  ∑ C ∈ univ.image (fun v => G.cluster ω {v}), φ (G.clusterMass w ν ω C)

/-- Unfolding of `Network.clusterSum`. -/
theorem clusterSum_def (w : V → ℝ) (ν : E → ℝ) (φ : ℝ → ℝ) (ω : E → Bool) :
    G.clusterSum w ν φ ω = ∑ C ∈ univ.image (fun v => G.cluster ω {v}), φ (G.clusterMass w ν ω C) :=
  rfl

/-- A sum of nonnegative terms over the clusters is nonnegative. -/
theorem clusterSum_nonneg (w : V → ℝ) (ν : E → ℝ) {φ : ℝ → ℝ} (hφ : ∀ y, 0 ≤ φ y) (ω : E → Bool) :
    0 ≤ G.clusterSum w ν φ ω :=
  sum_nonneg fun _ _ => hφ _

/-- The sum over the clusters of the excess of their mass over `s`:
`G_s = ∑_C (mass C - s)₊`. -/
noncomputable def excessMass (w : V → ℝ) (ν : E → ℝ) (s : ℝ) : (E → Bool) → ℝ :=
  G.clusterSum w ν fun y => max (y - s) 0

/-- Unfolding of `Network.excessMass`. -/
theorem excessMass_def (w : V → ℝ) (ν : E → ℝ) (s : ℝ) (ω : E → Bool) :
    G.excessMass w ν s ω =
      ∑ C ∈ univ.image (fun v => G.cluster ω {v}), max (G.clusterMass w ν ω C - s) 0 :=
  rfl

/-- The excess is nonnegative. -/
theorem excessMass_nonneg (w : V → ℝ) (ν : E → ℝ) (s : ℝ) (ω : E → Bool) :
    0 ≤ G.excessMass w ν s ω :=
  G.clusterSum_nonneg w ν (fun _ => le_max_right _ _) ω

variable [DecidableEq E]

/-- The clusters that meet the hyperedge `i` once `i` is closed. -/
noncomputable def adjClusters (ω : E → Bool) (i : E) : Finset (Finset V) :=
  (G.members i).image fun v => G.cluster (Function.update ω i false) {v}

omit [Fintype E] in
/-- Unfolding of `Network.adjClusters`. -/
theorem adjClusters_def (ω : E → Bool) (i : E) :
    G.adjClusters ω i = (G.members i).image fun v => G.cluster (Function.update ω i false) {v} :=
  rfl

/-- The number `k_{i,s}` of the clusters of mass at least `s` that meet the hyperedge `i` once `i`
is closed. -/
noncomputable def contacts (w : V → ℝ) (ν : E → ℝ) (s : ℝ) (ω : E → Bool) (i : E) : ℕ :=
  #{C ∈ G.adjClusters ω i | s ≤ G.clusterMass w ν (Function.update ω i false) C}

/-- Unfolding of `Network.contacts`. -/
theorem contacts_def (w : V → ℝ) (ν : E → ℝ) (s : ℝ) (ω : E → Bool) (i : E) :
    G.contacts w ν s ω i =
      #{C ∈ G.adjClusters ω i | s ≤ G.clusterMass w ν (Function.update ω i false) C} :=
  rfl

/-- **The contacts of `i` do not read the state of `i`.** -/
theorem dependsOn_contacts (w : V → ℝ) (ν : E → ℝ) (s : ℝ) (i : E) :
    DependsOn (fun ω : E → Bool => G.contacts w ν s ω i) ({i}ᶜ : Set E) := by
  simp only [contacts, adjClusters]
  exact _root_.dependsOn_comp_update (fun ω => #{C ∈ (G.members i).image
    fun v => G.cluster ω {v} | s ≤ G.clusterMass w ν ω C}) i false

end Network

end Percolation
