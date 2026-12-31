/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.DisjointOccurrence
public import Percolation.Network.FreshExterior

/-!
# Executable clusters and cluster certificates

Outline: `GUIDE.md` §2.5.

Let `G` be a network with finitely many vertices and hyperedges. The cluster `K_U(ω)` is the result
of a finite closure process, which can be run by the kernel and by compiled code.

* `Network.step G ω S` adds to `S` the members of all open hyperedges that meet `S`. Its fixed
  points are the sets closed under open hyperedges (`Network.step_eq_self_iff`), and after
  `Fintype.card V` rounds nothing is added (`Network.step_iterate_card`).
* `Network.clusterExec G ω U` is the result of `Fintype.card V` rounds from `U`. It is the cluster
  of `U` (`Network.clusterExec_eq_cluster`), so connectivity is decidable (`Network.decidableConn`).

The exploration also gives certificates in the sense of `BernoulliCube.Certifies`, which are used
for disjoint occurrence.

* `Network.certifies_mem_cluster_of_openCluster`: the open hyperedges that meet the cluster of `U`
  certify that the cluster of `U` is at least as large. In particular they certify every connection
  of a vertex to the points of its cluster (`Network.certifies_conn_of_mem_cluster`).
* `Network.certifies_cluster_eq_of_exploredEdges`: all hyperedges that meet the cluster of `U`,
  open or not, certify the exact value of the cluster.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [DecidableEq V] [Fintype E] (G : Network V E)

/-! ### One round of closure -/

/-- One round of closure: add to `S` the members of the open hyperedges that meet `S`. -/
def step (ω : E → Bool) (S : Finset V) : Finset V :=
  S ∪ ({e | ω e = true ∧ ¬Disjoint (G.members e) S} : Finset E).biUnion G.members

variable {G} in
/-- A vertex is present after one round when it was present before or belongs to an open hyperedge
that meets the set. -/
@[simp]
theorem mem_step {ω : E → Bool} {S : Finset V} {v : V} :
    v ∈ G.step ω S ↔
      v ∈ S ∨ ∃ e, (ω e = true ∧ ¬Disjoint (G.members e) S) ∧ v ∈ G.members e := by
  simp [step]

/-- A round of closure only adds vertices. -/
theorem subset_step (ω : E → Bool) (S : Finset V) : S ⊆ G.step ω S :=
  subset_union_left

/-- A round of closure is monotone in the set. -/
theorem step_mono (ω : E → Bool) : Monotone (G.step ω) := fun S S' h v hv => by
  rw [mem_step] at hv ⊢
  exact hv.imp (@h v) fun ⟨e, ⟨he, hd⟩, hve⟩ => ⟨e, ⟨he, fun hd' => hd (hd'.mono_right h)⟩, hve⟩

/-- The sets found in successive rounds of closure increase. -/
theorem monotone_iterate_step (ω : E → Bool) (U : Finset V) :
    Monotone fun n => (G.step ω)^[n] U :=
  fun _ _ h => Function.monotone_iterate_of_id_le (G.subset_step ω) h U

/-- The fixed points of a round of closure are the sets closed under open hyperedges. -/
theorem step_eq_self_iff {ω : E → Bool} {S : Finset V} :
    G.step ω S = S ↔ ∀ e, ω e = true → ¬Disjoint (G.members e) S → G.members e ⊆ S := by
  constructor
  · intro h e he hd v hv
    have hv' : v ∈ G.step ω S := mem_step.2 (Or.inr ⟨e, ⟨he, hd⟩, hv⟩)
    rw [h] at hv'
    exact hv'
  · intro h
    refine subset_antisymm (fun v hv => ?_) (G.subset_step ω S)
    rcases mem_step.1 hv with hv | ⟨e, ⟨he, hd⟩, hve⟩
    · exact hv
    · exact h e he hd hve

variable [Fintype V]

/-- After `Fintype.card V` rounds of closure nothing is added. -/
theorem step_iterate_card (ω : E → Bool) (U : Finset V) :
    G.step ω ((G.step ω)^[Fintype.card V] U) = (G.step ω)^[Fintype.card V] U := by
  -- a round that does not change the number of vertices does not change the set
  have hfix : ∀ n, #((G.step ω)^[n] U) = #((G.step ω)^[n + 1] U) →
      G.step ω ((G.step ω)^[n] U) = (G.step ω)^[n] U := fun n h => by
    rw [Function.iterate_succ_apply'] at h
    exact (eq_of_subset_of_card_le (G.subset_step ω _) h.ge).symm
  refine hfix _ (Nat.stabilises_of_monotone (f := fun n => #((G.step ω)^[n] U))
    (card_mono.comp (G.monotone_iterate_step ω U)) (fun _ => card_le_univ _) (fun n h => ?_)
    (Nat.le_succ _)).symm
  simp only [Function.iterate_succ_apply', hfix n h]

/-! ### The executable cluster -/

/-- The executable cluster of `U`: the result of `Fintype.card V` rounds of closure. -/
def clusterExec (ω : E → Bool) (U : Finset V) : Finset V :=
  (G.step ω)^[Fintype.card V] U

/-- All rounds of closure from `U` stay in the cluster of `U`. -/
theorem iterate_step_subset_cluster (ω : E → Bool) (U : Finset V) (n : ℕ) :
    (G.step ω)^[n] U ⊆ G.cluster ω U := by
  induction n with
  | zero => exact G.subset_cluster ω U
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (G.step_mono ω ih).trans
      (G.step_eq_self_iff.2 fun e he hd => G.members_subset_cluster he hd).le

/-- **Correctness of the executable cluster.** -/
theorem clusterExec_eq_cluster (ω : E → Bool) (U : Finset V) : G.clusterExec ω U = G.cluster ω U :=
  subset_antisymm (G.iterate_step_subset_cluster ω U _)
    (G.cluster_subset (G.monotone_iterate_step ω U (Nat.zero_le _))
      (G.step_eq_self_iff.1 (G.step_iterate_card ω U)))

/-- Membership in a cluster is decided by the executable cluster. This is not an instance, because
`Finset.decidableMem` already applies to `v ∈ G.cluster ω U`; that instance does not reduce. -/
@[instance_reducible]
def decidableMemCluster (ω : E → Bool) (U : Finset V) (v : V) : Decidable (v ∈ G.cluster ω U) :=
  decidable_of_iff (v ∈ G.clusterExec ω U) (by rw [clusterExec_eq_cluster])

/-- Connectivity is decided by the executable cluster of a point. -/
instance decidableConn (ω : E → Bool) : DecidableRel (G.conn ω) := fun u v =>
  decidable_of_iff (v ∈ G.clusterExec ω {u}) (by simp [clusterExec_eq_cluster])

/-! ### Certificates -/

/-- The open hyperedges of the cluster of `U` certify that the cluster is at least as large. -/
theorem certifies_mem_cluster_of_openCluster (ω : E → Bool) (U : Finset V) :
    Certifies {ω' | G.cluster ω U ⊆ G.cluster ω' U} (G.openCluster ω U) ω := fun _ h =>
  cluster_subset_of_forall_not_disjoint fun e he hd =>
    (h e (mem_openCluster.2 ⟨he, hd⟩)).trans he

/-- The open hyperedges of the cluster of `u` certify each connection of `u`. -/
theorem certifies_conn_of_mem_cluster {ω : E → Bool} {u v : V} (h : v ∈ G.cluster ω {u}) :
    Certifies {ω' | G.conn ω' u v} (G.openCluster ω {u}) ω :=
  (G.certifies_mem_cluster_of_openCluster ω {u}).mono
    (fun _ hω' => by simpa using hω' h) subset_rfl

/-- The explored hyperedges of the cluster of `U` certify the exact value of the cluster. -/
theorem certifies_cluster_eq_of_exploredEdges (ω : E → Bool) (U : Finset V) :
    Certifies {ω' | G.cluster ω' U = G.cluster ω U} (G.exploredEdges U ω) ω := by
  intro ω' h
  change G.cluster ω' U = G.cluster ω U
  have hdep : (G.cluster (G.avoid ∅ ω') U = G.cluster ω U) =
      (G.cluster (G.avoid ∅ ω) U = G.cluster ω U) :=
    G.dependsOn_cluster_avoid_eq ∅ U (G.cluster ω U) fun e he =>
      h e (mem_exploredEdges.2 (mem_readSet.1 he).2)
  rw [G.avoid_empty ω', G.avoid_empty ω] at hdep
  exact hdep.to_iff.mpr rfl

end Percolation.Network
