/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Logic.Function.DependsOn
public import Percolation.Network.Basic

/-!
# The open cluster of a set of roots

Outline: `GUIDE.md` §2.2.

Let `G` be a network on a finite vertex set.

* `Network.avoid G S ω` is the configuration `ω - S`: every hyperedge with a member in `S` is
  closed.
* `Network.cluster G ω U` is the cluster `K_U(ω)` of the root set `U`: all vertices joined to `U`,
  the roots included. It is the least set that contains `U` and is closed under open hyperedges
  (`Network.cluster_subset`).
* `Network.openCluster G ω U` is the set of the open hyperedges that meet the cluster of `U`.

The main results describe sequential exploration. Write `W = K_B(ω - S)`. If `U` does not meet
`W`, then deleting `W` in place of `S` can only enlarge the cluster of `U`
(`Network.cluster_avoid_subset_restore`). If `U` is not joined to `B` in `ω`, then deleting any
part of the cluster of `B` does not change the cluster of `U` (`Network.cluster_avoid_of_subset`);
in particular `K_U(ω - K_B(ω - S)) = K_U(ω)` for every `S`
(`Network.cluster_avoid_cluster_avoid`).
-/

@[expose] public section

open Finset

namespace Percolation.Network

variable {V E E' : Type*} (G : Network V E)

/-! ### Deleting the hyperedges at a set -/

section Avoid

variable [DecidableEq V]

/-- The configuration `ω - S`: every hyperedge with a member in `S` is closed. -/
def avoid (S : Finset V) (ω : E → Bool) : E → Bool :=
  fun e => ω e && decide (Disjoint (G.members e) S)

/-- Unfolding of `Network.avoid`. -/
theorem avoid_apply (S : Finset V) (ω : E → Bool) (e : E) :
    G.avoid S ω e = (ω e && decide (Disjoint (G.members e) S)) :=
  rfl

/-- A hyperedge is open in `ω - S` when it is open in `ω` and has no member in `S`. -/
@[simp]
theorem avoid_eq_true {S : Finset V} {ω : E → Bool} {e : E} :
    G.avoid S ω e = true ↔ ω e = true ∧ Disjoint (G.members e) S := by
  simp [avoid]

/-- `ω - S` grows with `ω`. -/
theorem avoid_mono (S : Finset V) : Monotone (G.avoid S) := fun ω ω' h e => by
  simp only [Bool.le_iff_imp, avoid_eq_true]
  exact fun h' => ⟨Bool.le_iff_imp.1 (h e) h'.1, h'.2⟩

/-- `ω - S` decreases as `S` grows. -/
theorem avoid_anti {S S' : Finset V} (h : S ⊆ S') (ω : E → Bool) :
    G.avoid S' ω ≤ G.avoid S ω := fun e => by
  simp only [Bool.le_iff_imp, avoid_eq_true]
  exact fun h' => ⟨h'.1, h'.2.mono_right h⟩

/-- Deletion only closes hyperedges. -/
theorem avoid_le (S : Finset V) (ω : E → Bool) : G.avoid S ω ≤ ω := fun _ =>
  Bool.le_iff_imp.2 fun h => (G.avoid_eq_true.1 h).1

/-- Deleting the empty set changes nothing. -/
@[simp]
theorem avoid_empty (ω : E → Bool) : G.avoid ∅ ω = ω := by
  funext e
  simp [avoid]

/-- `ω - S` reads only the hyperedges without members in `S`. -/
theorem dependsOn_avoid (S : Finset V) :
    DependsOn (G.avoid S) {e | Disjoint (G.members e) S} := fun ω ω' h => by
  funext e
  by_cases he : Disjoint (G.members e) S
  · simp [avoid, h e he]
  · simp [avoid, he]

end Avoid

variable [Fintype V]

/-! ### The cluster of a set of roots -/

open Classical in
/-- The cluster `K_U(ω)`: the vertices joined to a point of `U`, the points of `U` included. -/
noncomputable def cluster (ω : E → Bool) (U : Finset V) : Finset V :=
  {v | ∃ u ∈ U, G.conn ω u v}

variable {G} in
/-- A vertex lies in the cluster of `U` when it is joined to a point of `U`. -/
@[simp]
theorem mem_cluster {ω : E → Bool} {U : Finset V} {v : V} :
    v ∈ G.cluster ω U ↔ ∃ u ∈ U, G.conn ω u v := by
  simp [cluster]

/-- A cluster contains its roots. -/
theorem subset_cluster (ω : E → Bool) (U : Finset V) : U ⊆ G.cluster ω U :=
  fun u hu => mem_cluster.2 ⟨u, hu, (G.conn ω).refl' u⟩

/-- The cluster of no roots is empty. -/
@[simp]
theorem cluster_empty (ω : E → Bool) : G.cluster ω ∅ = ∅ := by
  simp [cluster]

/-- Opening more hyperedges enlarges a cluster. -/
theorem cluster_mono {ω ω' : E → Bool} (h : ω ≤ ω') (U : Finset V) :
    G.cluster ω U ⊆ G.cluster ω' U := fun v hv => by
  obtain ⟨u, hu, huv⟩ := mem_cluster.1 hv
  exact mem_cluster.2 ⟨u, hu, G.conn_mono h huv⟩

/-- A cluster is a union of open hyperedges: an open hyperedge that meets it lies in it. -/
theorem members_subset_cluster {ω : E → Bool} {U : Finset V} {e : E} (he : ω e = true)
    (h : ¬Disjoint (G.members e) (G.cluster ω U)) : G.members e ⊆ G.cluster ω U := by
  obtain ⟨x, hx, hxK⟩ := Finset.not_disjoint_iff.1 h
  obtain ⟨u, hu, hux⟩ := mem_cluster.1 hxK
  exact fun y hy => mem_cluster.2 ⟨u, hu, (G.conn ω).trans' hux (.rel _ _ ⟨e, he, hx, hy⟩)⟩

/-- The cluster of `U` is the least set that contains `U` and is closed under open hyperedges. -/
theorem cluster_subset {ω : E → Bool} {U W : Finset V} (hU : U ⊆ W)
    (hW : ∀ e, ω e = true → ¬Disjoint (G.members e) W → G.members e ⊆ W) :
    G.cluster ω U ⊆ W := fun v hv => by
  obtain ⟨u, hu, huv⟩ := mem_cluster.1 hv
  replace huv := G.conn_iff_reflTransGen.1 huv
  clear hv
  induction huv with
  | refl => exact hU hu
  | tail _ h ih =>
    obtain ⟨e, he, hx, hy⟩ := h
    exact hW e he (Finset.not_disjoint_iff.2 ⟨_, hx, ih⟩) hy

/-- A cluster grows with its set of roots. -/
theorem cluster_mono_right (ω : E → Bool) {W W' : Finset V} (h : W ⊆ W') :
    G.cluster ω W ⊆ G.cluster ω W' :=
  G.cluster_subset (h.trans (G.subset_cluster ω W')) fun _ he => G.members_subset_cluster he

/-- A cluster whose roots lie in the cluster of `W` lies in the cluster of `W`. -/
theorem cluster_subset_cluster {ω : E → Bool} {U W : Finset V} (h : U ⊆ G.cluster ω W) :
    G.cluster ω U ⊆ G.cluster ω W :=
  G.cluster_subset h fun _ he => G.members_subset_cluster he

/-- The cluster of a cluster is the cluster itself. -/
@[simp]
theorem cluster_cluster (ω : E → Bool) (U : Finset V) :
    G.cluster ω (G.cluster ω U) = G.cluster ω U :=
  (G.cluster_subset_cluster subset_rfl).antisymm (G.subset_cluster ω _)

/-- A cluster depends only on the partition into open clusters. -/
theorem cluster_congr {G : Network V E} {G' : Network V E'} {ω : E → Bool} {ω' : E' → Bool}
    (h : G.conn ω = G'.conn ω') (U : Finset V) : G.cluster ω U = G'.cluster ω' U := by
  ext v
  rw [mem_cluster, mem_cluster, h]

/-- To lie in the cluster of a point is a symmetric relation. -/
theorem mem_cluster_comm {ω : E → Bool} {x y : V} :
    x ∈ G.cluster ω {y} ↔ y ∈ G.cluster ω {x} := by
  simpa using (G.conn ω).comm'

variable {G} in
/-- If `a` is joined to `c` and `c` to `B`, then `a` is joined to `B`. -/
theorem mem_cluster_of_mem_cluster_singleton {ω : E → Bool} {a c : V} {B : Finset V}
    (ha : a ∈ G.cluster ω {c}) (hc : c ∈ G.cluster ω B) : a ∈ G.cluster ω B :=
  G.cluster_subset_cluster (singleton_subset_iff.2 hc) ha

/-- Joined vertices have the same cluster. -/
theorem cluster_singleton_eq {ω : E → Bool} {u z : V} (h : u ∈ G.cluster ω {z}) :
    G.cluster ω {u} = G.cluster ω {z} := by
  have hzu : G.conn ω z u := by simpa using h
  ext v
  simp only [mem_cluster, mem_singleton, exists_eq_left]
  exact ⟨(G.conn ω).trans' hzu, (G.conn ω).trans' ((G.conn ω).symm' hzu)⟩

/-- The cluster of the members of an open hyperedge is the cluster of each of its members. -/
theorem cluster_members_eq_of_mem {ω : E → Bool} {e : E} {v : V} (he : ω e = true)
    (hv : v ∈ G.members e) : G.cluster ω (G.members e) = G.cluster ω {v} :=
  (G.cluster_subset_cluster (G.members_subset_cluster he (Finset.not_disjoint_iff.2
    ⟨v, hv, G.subset_cluster ω {v} (mem_singleton_self v)⟩))).antisymm
      (G.cluster_mono_right ω (singleton_subset_iff.2 hv))

/-- Two open hyperedges, one of which meets the cluster of the other, have the same cluster. -/
theorem cluster_members_eq_of_not_disjoint_cluster {ω : E → Bool} {e f : E} (he : ω e = true)
    (hf : ω f = true) (h : ¬Disjoint (G.members e) (G.cluster ω (G.members f))) :
    G.cluster ω (G.members e) = G.cluster ω (G.members f) := by
  obtain ⟨x, hxe, hxf⟩ := Finset.not_disjoint_iff.1 h
  obtain ⟨u, hu, hux⟩ := mem_cluster.1 hxf
  rw [G.cluster_members_eq_of_mem he hxe, G.cluster_members_eq_of_mem hf hu,
    G.cluster_singleton_eq (z := u) (mem_cluster.2 ⟨u, mem_singleton_self u, hux⟩)]

/-- Two clusters are disjoint when no root of the first lies in the second. -/
theorem disjoint_cluster_iff {ω : E → Bool} {U B : Finset V} :
    Disjoint (G.cluster ω U) (G.cluster ω B) ↔ Disjoint U (G.cluster ω B) := by
  refine ⟨fun h => h.mono_left (G.subset_cluster ω U), fun h => ?_⟩
  rw [Finset.disjoint_left] at h ⊢
  intro v hv hvB
  obtain ⟨u, hu, huv⟩ := mem_cluster.1 hv
  obtain ⟨b, hb, hbv⟩ := mem_cluster.1 hvB
  exact h hu (mem_cluster.2 ⟨b, hb, (G.conn ω).trans' hbv ((G.conn ω).symm' huv)⟩)

/-- "`U` is not joined to `B`" is a symmetric relation. -/
theorem disjoint_cluster_comm {ω : E → Bool} {U B : Finset V} :
    Disjoint U (G.cluster ω B) ↔ Disjoint B (G.cluster ω U) := by
  rw [← G.disjoint_cluster_iff, disjoint_comm, G.disjoint_cluster_iff]

/-- A monotone function of the cluster of `U` is a monotone function of the configuration. -/
theorem monotone_cluster_comp {β : Type*} [Preorder β] {f : Finset V → β} (hf : Monotone f)
    (U : Finset V) : Monotone fun ω : E → Bool => f (G.cluster ω U) :=
  fun _ _ h => hf (G.cluster_mono h U)

/-- A cluster with no root in `W` misses `W`, when `W` is closed under open hyperedges. -/
theorem disjoint_cluster_of_forall {ω : E → Bool} {U W : Finset V}
    (hW : ∀ e, ω e = true → ¬Disjoint (G.members e) W → G.members e ⊆ W) (h : Disjoint U W) :
    Disjoint (G.cluster ω U) W := by
  rw [← (G.cluster_subset subset_rfl hW).antisymm (G.subset_cluster ω W)] at h ⊢
  exact G.disjoint_cluster_iff.2 h

variable {G} in
/-- A vertex lies in the cluster of `u` exactly when it is joined to `u`. -/
theorem mem_cluster_singleton {ω : E → Bool} {u v : V} : v ∈ G.cluster ω {u} ↔ G.conn ω u v := by
  rw [mem_cluster]
  simp only [Finset.mem_singleton, exists_eq_left]

variable {G} in
/-- A vertex lies in the cluster of `u` exactly when it is joined to `u`, in the other order. -/
theorem mem_cluster_singleton_comm {ω : E → Bool} {u v : V} : v ∈ G.cluster ω {u} ↔ G.conn ω v u :=
  mem_cluster_singleton.trans (G.conn ω).comm'

/-- The cluster of a vertex is not empty. -/
theorem card_cluster_singleton_pos (ω : E → Bool) (u : V) : 0 < (G.cluster ω {u}).card :=
  Finset.card_pos.2 ⟨u, G.subset_cluster ω {u} (Finset.mem_singleton_self u)⟩

variable {G} in
/-- The clusters of two vertices are disjoint exactly when the vertices are not joined. -/
theorem disjoint_cluster_singleton {ω : E → Bool} {u v : V} :
    Disjoint (G.cluster ω {u}) (G.cluster ω {v}) ↔ ¬G.conn ω u v := by
  rw [disjoint_cluster_iff, Finset.disjoint_singleton_left, mem_cluster_singleton]
  exact not_congr ⟨fun h => (G.conn ω).symm' h, fun h => (G.conn ω).symm' h⟩

variable {G} in
/-- A set meets the cluster of `M` exactly when it meets the cluster of a point of `M`. -/
theorem not_disjoint_cluster_iff {ω : E → Bool} {S M : Finset V} :
    ¬Disjoint S (G.cluster ω M) ↔ ∃ u ∈ M, ¬Disjoint S (G.cluster ω {u}) := by
  simp only [Finset.not_disjoint_iff, mem_cluster, Finset.mem_singleton, exists_eq_left]
  exact ⟨fun ⟨x, hx, u, hu, h⟩ => ⟨u, hu, x, hx, h⟩, fun ⟨u, hu, x, hx, h⟩ => ⟨x, hx, u, hu, h⟩⟩

variable {G} in
/-- If every open hyperedge of `ω` that meets the cluster of `U` is open in `ω'`, then the cluster
of `U` in `ω` lies in the cluster of `U` in `ω'`. -/
theorem cluster_subset_of_forall_not_disjoint {ω ω' : E → Bool} {U : Finset V}
    (h : ∀ e, ω e = true → ¬Disjoint (G.members e) (G.cluster ω U) → ω' e = true) :
    G.cluster ω U ⊆ G.cluster ω' U := by
  classical
  have hU : U ⊆ G.cluster ω U ∩ G.cluster ω' U :=
    Finset.subset_inter (G.subset_cluster ω U) (G.subset_cluster ω' U)
  refine (G.cluster_subset hU fun e he hd => ?_).trans Finset.inter_subset_right
  have hmeets : ¬Disjoint (G.members e) (G.cluster ω U) :=
    fun hd' => hd (hd'.mono_right Finset.inter_subset_left)
  have hmeets' : ¬Disjoint (G.members e) (G.cluster ω' U) :=
    fun hd' => hd (hd'.mono_right Finset.inter_subset_right)
  exact Finset.subset_inter (G.members_subset_cluster he hmeets)
    (G.members_subset_cluster (h e he hmeets) hmeets')

variable {G} in
/-- **A cluster is decided by the hyperedges that meet it**: if `ω'` agrees with `ω` on them, then
`U` has the same cluster in `ω'`. -/
theorem cluster_eq_of_forall_not_disjoint {ω ω' : E → Bool} {U : Finset V}
    (h : ∀ e, ¬Disjoint (G.members e) (G.cluster ω U) → ω' e = ω e) :
    G.cluster ω' U = G.cluster ω U :=
  (G.cluster_subset (G.subset_cluster ω U) fun e he hd =>
    G.members_subset_cluster ((h e hd).symm.trans he) hd).antisymm
      (cluster_subset_of_forall_not_disjoint fun e he hd => (h e hd).trans he)

/-- **A cluster is decided by the open hyperedges that meet it**, for two networks on the same
vertices: if every hyperedge that is open in one of them and meets the cluster of `U` is open in
both, with the same members, then `U` has the same cluster in both. -/
theorem cluster_eq_of_forall_members {G H : Network V E} {ω ω' : E → Bool} {U : Finset V}
    (h : ∀ e, ω e = true ∧ ¬Disjoint (G.members e) (G.cluster ω U) ∨
      ω' e = true ∧ ¬Disjoint (H.members e) (G.cluster ω U) →
        ω e = true ∧ ω' e = true ∧ H.members e = G.members e) :
    H.cluster ω' U = G.cluster ω U := by
  classical
  have hle : H.cluster ω' U ⊆ G.cluster ω U :=
    H.cluster_subset (G.subset_cluster ω U) fun e he hd => by
      obtain ⟨ho, -, hm⟩ := h e (.inr ⟨he, hd⟩)
      rw [hm] at hd ⊢
      exact G.members_subset_cluster ho hd
  refine hle.antisymm (G.cluster_subset (H.subset_cluster ω' U) fun e he hd => ?_)
  obtain ⟨-, ho, hm⟩ := h e (.inl ⟨he, fun hd' => hd (hd'.mono_right hle)⟩)
  rw [← hm] at hd ⊢
  exact H.members_subset_cluster ho hd

variable {G} in
/-- The state of a hyperedge that does not meet a cluster does not change the cluster. -/
theorem cluster_update_of_disjoint [DecidableEq E] {ω : E → Bool} {i : E} {U : Finset V}
    (h : Disjoint (G.members i) (G.cluster ω U)) (b : Bool) :
    G.cluster (Function.update ω i b) U = G.cluster ω U :=
  cluster_eq_of_forall_not_disjoint fun _ he =>
    Function.update_of_ne (by rintro rfl; exact he h) _ _

variable {G} in
/-- Closing a hyperedge that does not meet a cluster does not change the cluster. -/
theorem cluster_update_false_of_disjoint [DecidableEq E] {ω : E → Bool} {e : E} {U : Finset V}
    (h : Disjoint (G.members e) (G.cluster ω U)) :
    G.cluster (Function.update ω e false) U = G.cluster ω U :=
  cluster_update_of_disjoint h false

/-- The state of a hyperedge does not change the cluster of its members. -/
theorem cluster_update_members [DecidableEq E] (ω : E → Bool) (i : E) (b : Bool) :
    G.cluster (Function.update ω i b) (G.members i) = G.cluster ω (G.members i) := by
  have key : ∀ ω ω' : E → Bool, (∀ e ≠ i, ω e = ω' e) →
      G.cluster ω (G.members i) ⊆ G.cluster ω' (G.members i) := fun ω ω' h =>
    G.cluster_subset (G.subset_cluster ω' _) fun e he hd => by
      rcases eq_or_ne e i with rfl | hne
      · exact G.subset_cluster ω' _
      · exact G.members_subset_cluster ((h e hne).symm.trans he) hd
  exact (key _ _ fun e he => Function.update_of_ne he b ω).antisymm
    (key _ _ fun e he => (Function.update_of_ne he b ω).symm)

variable [DecidableEq V]

/-- A vertex lies in the cluster of `U ∪ B` when it lies in the cluster of `U` or of `B`. -/
theorem mem_cluster_union {ω : E → Bool} {U B : Finset V} {u : V} :
    u ∈ G.cluster ω (U ∪ B) ↔ u ∈ G.cluster ω U ∨ u ∈ G.cluster ω B := by
  simp only [mem_cluster, mem_union, or_and_right, exists_or]

/-- The cluster of a union of root sets is the union of the clusters. -/
theorem cluster_union (ω : E → Bool) (U B : Finset V) :
    G.cluster ω (U ∪ B) = G.cluster ω U ∪ G.cluster ω B :=
  Finset.ext fun _ => by rw [mem_cluster_union, mem_union]

/-- The root set `{a}` avoids the cluster of `{c, d}` when `a` is joined neither to `c` nor to
`d`. -/
theorem disjoint_singleton_cluster_pair_iff {ω : E → Bool} {a c d : V} :
    Disjoint {a} (G.cluster ω {c, d}) ↔ ¬G.conn ω a c ∧ ¬G.conn ω a d := by
  rw [disjoint_singleton_left, insert_eq, mem_cluster_union, not_or, mem_cluster_singleton_comm,
    mem_cluster_singleton_comm]

/-- The root set `{a}` avoids the cluster of the points `s k`, `k ∈ K`, when `a` is joined to none
of them. -/
theorem disjoint_singleton_cluster_image_iff {κ : Type*} {ω : E → Bool} {a : V} {s : κ → V}
    {K : Finset κ} : Disjoint {a} (G.cluster ω (K.image s)) ↔ ∀ k ∈ K, ¬G.conn ω a (s k) := by
  rw [G.disjoint_cluster_comm, disjoint_left, forall_mem_image]
  simp only [mem_cluster_singleton]

/-- `U` is not joined to `X ∪ Y` when it is joined neither to `X` nor to `Y`. -/
theorem disjoint_cluster_union {ω : E → Bool} {U X Y : Finset V} :
    Disjoint U (G.cluster ω (X ∪ Y)) ↔
      Disjoint U (G.cluster ω X) ∧ Disjoint U (G.cluster ω Y) := by
  simp only [Finset.disjoint_left, mem_cluster_union, not_or, forall_and]

/-- A vertex lies in the cluster of `A` exactly when `A` meets the cluster of that vertex. -/
theorem mem_cluster_iff_inter_nonempty {ω : E → Bool} {A : Finset V} {u : V} :
    u ∈ G.cluster ω A ↔ (A ∩ G.cluster ω {u}).Nonempty := by
  rw [← not_iff_not, ← disjoint_singleton_left, G.disjoint_cluster_comm,
    not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]

/-- A vertex lies in the cluster of `insert z B` when it lies in the cluster of `z` or of `B`. -/
theorem mem_cluster_insert {ω : E → Bool} {B : Finset V} {z u : V} :
    u ∈ G.cluster ω (insert z B) ↔ u ∈ G.cluster ω {z} ∨ u ∈ G.cluster ω B := by
  rw [insert_eq, mem_cluster_union]

/-! ### Sequential exploration -/

/-- One exploration reverses the order of the deleted set. -/
theorem cluster_avoid_anti {S S' : Finset V} (h : S ⊆ S') (ω : E → Bool) (U : Finset V) :
    G.cluster (G.avoid S' ω) U ⊆ G.cluster (G.avoid S ω) U :=
  G.cluster_mono (G.avoid_anti h ω) U

/-- **Restoration is increasing.** Off the cluster `W = K_B(ω - S)`, deleting `W` in place of `S`
can only enlarge the cluster of `U`. -/
theorem cluster_avoid_subset_restore (S U B : Finset V) (ω : E → Bool)
    (h : Disjoint U (G.cluster (G.avoid S ω) B)) :
    G.cluster (G.avoid S ω) U ⊆ G.cluster (G.avoid (G.cluster (G.avoid S ω) B) ω) U := by
  have hd := G.disjoint_cluster_iff.2 h
  set K := G.cluster (G.avoid S ω) U
  set K' := G.cluster (G.avoid (G.cluster (G.avoid S ω) B) ω) U
  -- `K ∩ K'` contains `U` and is closed under the hyperedges that are open in `ω - S`
  suffices hsub : K ⊆ K ∩ K' from hsub.trans inter_subset_right
  refine G.cluster_subset (subset_inter (G.subset_cluster _ U) (G.subset_cluster _ U))
    fun e he hW => ?_
  have hK : G.members e ⊆ K :=
    G.members_subset_cluster he fun hdis => hW (hdis.mono_right inter_subset_left)
  exact subset_inter hK (G.members_subset_cluster
    (G.avoid_eq_true.2 ⟨(G.avoid_eq_true.1 he).1, hd.mono_left hK⟩)
    fun hdis => hW (hdis.mono_right inter_subset_right))

/-- After the cluster of `B` has been removed, a disjoint cluster is unchanged. -/
theorem cluster_avoid_cluster (U B : Finset V) (ω : E → Bool)
    (h : Disjoint U (G.cluster ω B)) :
    G.cluster (G.avoid (G.cluster ω B) ω) U = G.cluster ω U := by
  refine subset_antisymm (G.cluster_mono (G.avoid_le _ ω) U) ?_
  have hsub := G.cluster_avoid_subset_restore ∅ U B ω
  rw [avoid_empty] at hsub
  exact hsub h

/-- **Regeneration.** Deleting a part of a disjoint cluster does not change a cluster. -/
theorem cluster_avoid_of_subset {ω : E → Bool} {U W B : Finset V} (hW : W ⊆ G.cluster ω B)
    (h : Disjoint U (G.cluster ω B)) : G.cluster (G.avoid W ω) U = G.cluster ω U := by
  refine subset_antisymm (G.cluster_mono (G.avoid_le W ω) U) ?_
  rw [← G.cluster_avoid_cluster U B ω h]
  exact G.cluster_avoid_anti hW ω U

/-- One double exploration, from any `S`, returns the cluster of `U` itself if `U` is not joined
to `B`. -/
theorem cluster_avoid_cluster_avoid {ω : E → Bool} {U B : Finset V} (S : Finset V)
    (h : Disjoint U (G.cluster ω B)) :
    G.cluster (G.avoid (G.cluster (G.avoid S ω) B) ω) U = G.cluster ω U :=
  G.cluster_avoid_of_subset (G.cluster_mono (G.avoid_le S ω) B) h

/-! ### The open hyperedges of a cluster -/

section OpenCluster

variable [Fintype E]

/-- The open hyperedges that meet the cluster of `U`. -/
noncomputable def openCluster (ω : E → Bool) (U : Finset V) : Finset E :=
  {e | ω e = true ∧ ¬Disjoint (G.members e) (G.cluster ω U)}

variable {G} in
/-- A hyperedge belongs to the open cluster of `U` when it is open and meets the cluster of
`U`. -/
@[simp]
theorem mem_openCluster {ω : E → Bool} {U : Finset V} {e : E} :
    e ∈ G.openCluster ω U ↔ ω e = true ∧ ¬Disjoint (G.members e) (G.cluster ω U) := by
  simp [openCluster]

/-- Opening more hyperedges enlarges the set of open hyperedges of a cluster. -/
theorem openCluster_mono {ω ω' : E → Bool} (h : ω ≤ ω') (U : Finset V) :
    G.openCluster ω U ⊆ G.openCluster ω' U := fun e he => by
  obtain ⟨ho, hd⟩ := mem_openCluster.1 he
  exact mem_openCluster.2 ⟨Bool.le_iff_imp.1 (h e) ho,
    fun hd' => hd (hd'.mono_right (G.cluster_mono h U))⟩

/-- The open hyperedges of a cluster grow with the roots. -/
theorem openCluster_mono_right (ω : E → Bool) {U W : Finset V} (h : U ⊆ G.cluster ω W) :
    G.openCluster ω U ⊆ G.openCluster ω W := fun e he => by
  obtain ⟨ho, hd⟩ := mem_openCluster.1 he
  exact mem_openCluster.2 ⟨ho, fun hd' => hd (hd'.mono_right (G.cluster_subset_cluster h))⟩

/-- The open hyperedges of a cluster determine the clusters of its roots. -/
theorem cluster_openCluster [DecidableEq E] (ω : E → Bool) {U W : Finset V} (h : U ⊆ W) :
    G.cluster (fun e => decide (e ∈ G.openCluster ω W)) U = G.cluster ω U :=
  cluster_eq_of_forall_not_disjoint fun e he => by
    have hW : ¬Disjoint (G.members e) (G.cluster ω W) := fun hd =>
      he (hd.mono_right (G.cluster_mono_right ω h))
    simp [mem_openCluster, hW]

/-- No hyperedge meets the cluster of no roots. -/
@[simp]
theorem openCluster_empty (ω : E → Bool) : G.openCluster ω ∅ = ∅ := by
  simp [openCluster]

/-- The open hyperedges of the cluster of a cluster are those of the cluster. -/
@[simp]
theorem openCluster_cluster (ω : E → Bool) (U : Finset V) :
    G.openCluster ω (G.cluster ω U) = G.openCluster ω U := by
  simp only [openCluster, cluster_cluster]

/-- The open hyperedges of a cluster in two networks: the companion of
`Network.cluster_eq_of_forall_members`. -/
theorem openCluster_eq_of_forall_members {G H : Network V E} {ω ω' : E → Bool} {U : Finset V}
    (h : ∀ e, ω e = true ∧ ¬Disjoint (G.members e) (G.cluster ω U) ∨
      ω' e = true ∧ ¬Disjoint (H.members e) (G.cluster ω U) →
        ω e = true ∧ ω' e = true ∧ H.members e = G.members e) :
    H.openCluster ω' U = G.openCluster ω U := by
  ext e
  rw [mem_openCluster, mem_openCluster, cluster_eq_of_forall_members h]
  constructor <;> intro he
  · obtain ⟨ho, -, hm⟩ := h e (.inr he)
    exact ⟨ho, hm ▸ he.2⟩
  · obtain ⟨-, ho, hm⟩ := h e (.inl he)
    exact ⟨ho, hm.symm ▸ he.2⟩

variable {G} in
/-- The open hyperedges of a cluster are decided by the hyperedges that meet it. -/
theorem openCluster_eq_of_forall_not_disjoint {ω ω' : E → Bool} {U : Finset V}
    (h : ∀ e, ¬Disjoint (G.members e) (G.cluster ω U) → ω' e = ω e) :
    G.openCluster ω' U = G.openCluster ω U := by
  ext e
  rw [mem_openCluster, mem_openCluster, cluster_eq_of_forall_not_disjoint h]
  exact and_congr_left fun hd => by rw [h e hd]

end OpenCluster

end Percolation.Network
