/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Fresh
public import Percolation.Network.Cluster

/-!
# The fresh exterior of an explored cluster

Outline: `GUIDE.md` §2.3.

The exploration of the cluster `K_U(ω - S)` reads only the hyperedges without members in `S` that
meet the cluster. When the cluster is `W`, these are the hyperedges in `Network.readSet G S W`
(`Network.dependsOn_cluster_avoid_eq`). As a random set of hyperedges they form a stopping set
(`Network.isStoppingSet_avoidExploredEdges`, and `Network.isStoppingSet_exploredEdges` for
`S = ∅`), so `BernoulliCube.bernExp_stoppingSet` applies to them.

The consequences for expectations hold for every real vector `p`, without `IsBias p`.

* `Network.bernExp_cluster_strong`: a function of the other hyperedges may be replaced by its mean.
* `Network.bernExp_cluster_fresh`: given `W = K_B(ω - S)`, the configuration `ω - W` has the law of
  `ω' - W` for a fresh `ω'`. The hyperedges at `S` that were deleted for the exploration are
  restored.
* `Network.bernExp_two_clusters`: on the event that `A` is not joined to `B`, the cluster of
  `A` may be explored in a fresh configuration off the cluster of `B`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} (G : Network V E)

/-! ### The hyperedges read by an exploration -/

/-- The hyperedges read by the exploration of `K_U(ω - S)` when its value is `W`: they have no
member in `S` and meet `W`. -/
def readSet (S W : Finset V) : Set E :=
  {e | Disjoint (G.members e) S ∧ ¬Disjoint (G.members e) W}

variable {G} in
/-- Unfolding of `Network.readSet`. -/
@[simp]
theorem mem_readSet {S W : Finset V} {e : E} :
    e ∈ G.readSet S W ↔ Disjoint (G.members e) S ∧ ¬Disjoint (G.members e) W :=
  Iff.rfl

variable [DecidableEq V] [Fintype V]

/-- **The read set of a cluster.** Whether `K_U(ω - S) = W` is decided by the hyperedges in
`G.readSet S W`. -/
theorem dependsOn_cluster_avoid_eq (S U W : Finset V) :
    DependsOn (fun ω : E → Bool => G.cluster (G.avoid S ω) U = W) (G.readSet S W) := by
  have key : ∀ ω ω' : E → Bool, (∀ e ∈ G.readSet S W, ω e = ω' e) →
      G.cluster (G.avoid S ω) U = W → G.cluster (G.avoid S ω') U = W := by
    rintro ω ω' h rfl
    have hsub : G.cluster (G.avoid S ω') U ⊆ G.cluster (G.avoid S ω) U := by
      refine G.cluster_subset (G.subset_cluster _ U) fun e he hW => ?_
      obtain ⟨ho, hS⟩ := G.avoid_eq_true.1 he
      exact G.members_subset_cluster (G.avoid_eq_true.2 ⟨(h e ⟨hS, hW⟩).trans ho, hS⟩) hW
    refine subset_antisymm hsub (G.cluster_subset (G.subset_cluster _ U) fun e he hW => ?_)
    obtain ⟨ho, hS⟩ := G.avoid_eq_true.1 he
    have hW' : ¬Disjoint (G.members e) (G.cluster (G.avoid S ω) U) :=
      fun hd => hW (hd.mono_right hsub)
    exact G.members_subset_cluster (G.avoid_eq_true.2 ⟨(h e ⟨hS, hW'⟩).symm.trans ho, hS⟩) hW
  exact fun ω ω' h => propext ⟨key ω ω' h, key ω' ω fun e he => (h e he).symm⟩

variable [Fintype E]

/-- The hyperedges read by the exploration of `K_U(ω - S)`: they have no member in `S` and meet
that cluster. -/
noncomputable def avoidExploredEdges (S U : Finset V) (ω : E → Bool) : Finset E :=
  {e | Disjoint (G.members e) S ∧ ¬Disjoint (G.members e) (G.cluster (G.avoid S ω) U)}

variable {G} in
/-- Unfolding of `Network.avoidExploredEdges`. -/
@[simp]
theorem mem_avoidExploredEdges {S U : Finset V} {ω : E → Bool} {e : E} :
    e ∈ G.avoidExploredEdges S U ω ↔
      Disjoint (G.members e) S ∧ ¬Disjoint (G.members e) (G.cluster (G.avoid S ω) U) := by
  simp [avoidExploredEdges]

/-- The explored hyperedges form the read set of the cluster that was found. -/
theorem coe_avoidExploredEdges (S U : Finset V) (ω : E → Bool) :
    (G.avoidExploredEdges S U ω : Set E) = G.readSet S (G.cluster (G.avoid S ω) U) := by
  ext e
  simp

/-- The hyperedges read by the exploration of the cluster of `U`: those that meet it. -/
noncomputable def exploredEdges (U : Finset V) (ω : E → Bool) : Finset E :=
  G.avoidExploredEdges ∅ U ω

variable {G} in
/-- A hyperedge is explored when it meets the cluster, whether it is open or not. -/
@[simp]
theorem mem_exploredEdges {U : Finset V} {ω : E → Bool} {e : E} :
    e ∈ G.exploredEdges U ω ↔ ¬Disjoint (G.members e) (G.cluster ω U) := by
  simp [exploredEdges]

/-- **The exploration of a cluster is a stopping set**: two configurations that agree on the
hyperedges explored in one of them have the same explored hyperedges. -/
theorem isStoppingSet_avoidExploredEdges (S U : Finset V) :
    IsStoppingSet (G.avoidExploredEdges S U) := fun ω ω' h => by
  have hK : (G.cluster (G.avoid S ω) U = G.cluster (G.avoid S ω) U) =
      (G.cluster (G.avoid S ω') U = G.cluster (G.avoid S ω) U) :=
    G.dependsOn_cluster_avoid_eq S U _ fun e he => h e (mem_avoidExploredEdges.2 he)
  rw [avoidExploredEdges, hK.mp rfl, avoidExploredEdges]

/-- The exploration of the cluster of `U` in the whole network is a stopping set. -/
theorem isStoppingSet_exploredEdges (U : Finset V) : IsStoppingSet (G.exploredEdges U) :=
  G.isStoppingSet_avoidExploredEdges ∅ U

/-! ### Resampling the exterior -/

variable [DecidableEq E]

/-- **Fresh exterior, general form.** Let `W = K_B(ω - S)`. If `φ W` reads only the hyperedges
read by the exploration and `H W` reads only the others, then `H W` may be replaced by its
mean. -/
theorem bernExp_cluster_strong (p : E → ℝ) (S B : Finset V) (φ H : Finset V → (E → Bool) → ℝ)
    (hφ : ∀ W, DependsOn (φ W) (G.readSet S W)) (hH : ∀ W, DependsOn (H W) (G.readSet S W)ᶜ) :
    bernExp p (fun ω => φ (G.cluster (G.avoid S ω) B) ω * H (G.cluster (G.avoid S ω) B) ω) =
      bernExp p (fun ω => φ (G.cluster (G.avoid S ω) B) ω *
        bernExp p (H (G.cluster (G.avoid S ω) B))) := by
  refine bernExp_fresh p (fun ω => G.cluster (G.avoid S ω) B) (G.readSet S) φ H
    (fun W ω ω' h => ?_) hH
  have hW := G.dependsOn_cluster_avoid_eq S B W h
  simp only [hφ W h, hW]

/-- **Fresh exterior with restoration.** Given `W = K_B(ω - S)`, the configuration `ω - W` has the
law of `ω' - W` for a fresh `ω'`, also on the hyperedges at `S` that were deleted for the
exploration. -/
theorem bernExp_cluster_fresh (p : E → ℝ) (S B : Finset V)
    (φ : Finset V → ℝ) (H : Finset V → (E → Bool) → ℝ) :
    bernExp p (fun ω => φ (G.cluster (G.avoid S ω) B) *
        H (G.cluster (G.avoid S ω) B) (G.avoid (G.cluster (G.avoid S ω) B) ω)) =
      bernExp p (fun ω => φ (G.cluster (G.avoid S ω) B) *
        bernExp p (fun ω' => H (G.cluster (G.avoid S ω) B)
          (G.avoid (G.cluster (G.avoid S ω) B) ω'))) :=
  G.bernExp_cluster_strong p S B (fun W _ => φ W) (fun W ω => H W (G.avoid W ω))
    (fun _ _ _ _ => rfl) fun W _ _ h =>
      congrArg (H W) (G.dependsOn_avoid W fun e he => h e fun h' => h'.2 he)

/-- **Two alternating explorations**, for sets of roots. On the event that `A` is not joined to
`B`, a function of the cluster of `A` may be replaced by its mean in a fresh configuration off the
cluster of `B`. -/
theorem bernExp_two_clusters (p : E → ℝ) (A B : Finset V) (φ g : Finset V → ℝ) :
    bernExp p (fun ω => if Disjoint A (G.cluster ω B) then
        φ (G.cluster ω B) * g (G.cluster ω A) else 0) =
      bernExp p (fun ω => if Disjoint A (G.cluster ω B) then φ (G.cluster ω B) *
        bernExp p (fun ω' => g (G.cluster (G.avoid (G.cluster ω B) ω') A)) else 0) := by
  have h := G.bernExp_cluster_fresh p ∅ B (fun W => if Disjoint A W then φ W else 0)
    fun _ ω => g (G.cluster ω A)
  simp only [avoid_empty, ite_mul, zero_mul] at h
  refine Eq.trans (bernExp_congr p fun ω => ?_) h
  split_ifs with hd
  · rw [G.cluster_avoid_cluster A B ω hd]
  · rfl

end Percolation.Network
