/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.DecisionTree
public import Percolation.Network.EdgeInduction
public import Percolation.Network.FreshExterior

/-!
# The exploration of a cluster is a decision tree

Outline: `GUIDE.md` §9.5.

A *decision tree* reads the coordinates of a Bernoulli product one at a time, each choice depending
on the values read so far (`BernoulliCube.IsDecisionTree`).

* `Network.isDecisionTree_avoidExploredEdges`: the exploration of the cluster `K_U(ω - S)` is a
  decision tree; it reads one hyperedge at the current cluster at a time.
* `Network.isDecisionTree_exploredEdges`: the same without a deletion.

So Harris' inequality for the conditional means along a decision tree
(`BernoulliCube.IsDecisionTree.bernExp_bernCov_le`) holds along the exploration of a cluster.
-/

@[expose] public section

open Finset

namespace Percolation.Network

open BernoulliCube

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E)

/-- **The exploration of a cluster is a decision tree.** The hyperedges read by the exploration of
`K_U(ω - S)` are read one at a time: a hyperedge without members in `S` that meets the current
cluster is read, and the exploration goes on in the network without it, from `U` if it is closed
and from `U` and its members if it is open. -/
theorem isDecisionTree_avoidExploredEdges (S U : Finset V) :
    IsDecisionTree (G.avoidExploredEdges S U) := by
  refine induction_rootSet (P := fun G U => IsDecisionTree (G.avoidExploredEdges S U))
    (fun G U hU => ?_) (fun G U e he ih₀ ih₁ => ?_) G U
  · -- no hyperedge meets the roots: nothing is read
    refine (IsDecisionTree.const ∅).congr fun x => ?_
    have hK : G.cluster (G.avoid S x) U = U :=
      subset_antisymm (G.cluster_subset subset_rfl fun f _ hf => absurd (hU f) hf)
        (G.subset_cluster _ U)
    ext f
    simp [hK, hU f]
  -- the clusters of `G.erase e` do not see the state of `e`
  have hav : ∀ x, (G.erase e).cluster (G.avoid S x) =
      (G.erase e).cluster ((G.erase e).avoid S x) := fun x => by
    have h : G.avoid S x = Function.update ((G.erase e).avoid S x) e (G.avoid S x e) := by
      funext f
      by_cases hf : f = e <;> simp [avoid_apply, hf]
    funext W
    rw [h, erase_cluster_update]
  by_cases hS : Disjoint (G.members e) S
  · -- the hyperedge `e` is read first
    have hupd : ∀ (W : Finset V) x b, (G.erase e).avoidExploredEdges S W
        (Function.update x e b) = (G.erase e).avoidExploredEdges S W x := fun W x b => by
      have h : (G.erase e).avoid S (Function.update x e b) =
          Function.update ((G.erase e).avoid S x) e b := by
        funext f
        by_cases hf : f = e <;> simp [avoid_apply, hf]
      ext f
      simp only [mem_avoidExploredEdges, h, erase_cluster_update]
    refine .node e ih₀ ih₁ (hupd U) (hupd _) fun x => ?_
    have hK : G.cluster (G.avoid S x) U = (G.erase e).cluster ((G.erase e).avoid S x)
        (if x e then U ∪ G.members e else U) := by
      cases hx : x e
      · rw [G.cluster_eq_erase_of_closed (e := e) (by simp [avoid_apply, hx]), hav]
        rfl
      · rw [G.cluster_eq_erase_union (by simp [avoid_apply, hx, hS]) he, hav]
        rfl
    ext f
    rcases eq_or_ne f e with rfl | hf
    · simp only [mem_insert_self, iff_true, mem_avoidExploredEdges]
      exact ⟨hS, fun hd => he (hd.mono_right (G.subset_cluster _ U))⟩
    · rw [mem_avoidExploredEdges, mem_insert, or_iff_right hf, hK]
      cases x e <;> simp [hf]
  · -- the hyperedge `e` has a member in `S`: it is never read
    refine ih₀.congr fun x => ?_
    have hK : G.cluster (G.avoid S x) U = (G.erase e).cluster ((G.erase e).avoid S x) U := by
      rw [G.cluster_eq_erase_of_closed (e := e) (by simp [avoid_apply, hS]), hav]
    ext f
    rcases eq_or_ne f e with rfl | hf
    · simp [hS]
    · rw [mem_avoidExploredEdges (G := G), hK]
      simp [hf]

/-- The exploration of the cluster of `U` in the whole network is a decision tree. -/
theorem isDecisionTree_exploredEdges (U : Finset V) : IsDecisionTree (G.exploredEdges U) :=
  G.isDecisionTree_avoidExploredEdges ∅ U

end Percolation.Network
