/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.Cluster
public import Percolation.Tools.Order.SetoidGluing

/-!
# Operations on hyperedge networks

Outline: `GUIDE.md` §2.4.

Each operation comes with its effect on the open clusters, and those that keep bond networks come
with a lemma `isBond_…`.

* `Network.union G H` puts two families of hyperedges on the same vertices. Its cluster partition
  is the join of the two partitions (`Network.conn_union`).
* `Network.map G f` is the image under a vertex map: identification, contraction or relabelling of
  vertices. Its cluster partition is the image partition (`Network.conn_map`).
* `Network.comp G e` relabels the hyperedges (`Network.conn_comp`).
* `Network.glue G H` glues two networks along common terminals. The terminal partition is the join
  of the two terminal partitions (`Network.termPartition_glue`).
* `Network.pend G t` attaches new terminals to the vertices `t s` by hyperedges that are meant to
  be open (`Network.termPartition_pend`). It turns an arbitrary terminal map into an inclusion.
* `Network.setMembers G e M` gives the hyperedge `e` the members `M`.
* `Network.erase G e` empties the hyperedge `e` and keeps the vertices and the labels. The lemmas
  `Network.cluster_eq_erase_of_closed`, `Network.cluster_eq_erase_union` and
  `Network.cluster_eq_erase_of_disjoint` compute clusters after one hyperedge has been peeled off.
* `Network.subdivide G` puts a private vertex into every hyperedge. Its vertex clusters record the
  vertex cluster and the open hyperedges of a root set (`Network.cluster_subdivide`).
-/

@[expose] public section

namespace Percolation.Network

variable {V W E E' T A B : Type*}

/-! ### Union -/

/-- The union of two families of hyperedges on the same vertices. -/
def union (G : Network V E) (H : Network V E') : Network V (E ⊕ E') where
  members := Sum.elim G.members H.members

/-- The hyperedges of the first family. -/
@[simp]
theorem members_union_inl (G : Network V E) (H : Network V E') (e : E) :
    (G.union H).members (.inl e) = G.members e :=
  rfl

/-- The hyperedges of the second family. -/
@[simp]
theorem members_union_inr (G : Network V E) (H : Network V E') (e : E') :
    (G.union H).members (.inr e) = H.members e :=
  rfl

/-- The cluster partition of a union is the join of the two cluster partitions. -/
theorem conn_union (G : Network V E) (H : Network V E') (ω : E ⊕ E' → Bool) :
    (G.union H).conn ω = G.conn (fun e => ω (.inl e)) ⊔ H.conn (fun e => ω (.inr e)) := by
  simp only [conn_eq_iSup, iSup_sum, members_union_inl, members_union_inr]

/-- The union of two bond networks is a bond network. -/
theorem isBond_union {G : Network V E} {H : Network V E'} (hG : G.IsBond) (hH : H.IsBond) :
    (G.union H).IsBond :=
  Sum.forall.2 ⟨hG, hH⟩

/-! ### Image under a vertex map -/

section Map

variable [DecidableEq W]

/-- The image of a network under a vertex map: identification, contraction or relabelling of
vertices. -/
def map (G : Network V E) (f : V → W) : Network W E where
  members e := (G.members e).image f

/-- The members of a hyperedge of the image. -/
@[simp]
theorem members_map (G : Network V E) (f : V → W) (e : E) :
    (G.map f).members e = (G.members e).image f :=
  rfl

/-- The cluster partition of the image is the image of the cluster partition. -/
theorem conn_map (G : Network V E) (f : V → W) (ω : E → Bool) :
    (G.map f).conn ω = (G.conn ω).map f := by
  simp only [conn_eq_iSup, Setoid.map_iSup, Setoid.map_block, members_map, Finset.coe_image]

/-- The clusters of the image under an injective map, on the images of the old vertices. -/
theorem comap_conn_map (G : Network V E) {f : V → W} (hf : f.Injective) (ω : E → Bool) :
    ((G.map f).conn ω).comap f = G.conn ω := by
  rw [conn_map, Setoid.comap_map_eq _ _ hf]

/-- **Finitely many hyperedges need finitely many vertices**: a network with finitely many
hyperedges is the image of a network on a finite set of vertices, which may be chosen to contain a
given finite set. -/
theorem exists_map_subtypeVal_eq [DecidableEq V] [Finite E] (G : Network V E) (A : Finset V) :
    ∃ (S : Finset V) (G' : Network S E), A ⊆ S ∧ G'.map Subtype.val = G := by
  have := Fintype.ofFinite E
  have hS (e : E) : G.members e ⊆ A ∪ Finset.univ.biUnion G.members :=
    (Finset.subset_biUnion_of_mem G.members (Finset.mem_univ e)).trans Finset.subset_union_right
  refine ⟨A ∪ Finset.univ.biUnion G.members, ⟨fun e => (G.members e).subtype _⟩,
    Finset.subset_union_left, Network.ext (funext fun e => Finset.ext fun v => ?_)⟩
  simp only [members_map, Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_left,
    exists_prop, exists_eq_right_right]
  exact and_iff_left_of_imp fun hv => hS e hv

/-- The image of a bond network is a bond network. -/
theorem isBond_map {G : Network V E} (hG : G.IsBond) (f : V → W) : (G.map f).IsBond :=
  fun e => Finset.card_image_le.trans (hG e)

end Map

/-! ### Relabelling of the hyperedges -/

/-- The network whose hyperedge `i` is the hyperedge `e i` of `G`. -/
def comp (G : Network V E) (e : E' → E) : Network V E' where
  members i := G.members (e i)

/-- The members of a relabelled hyperedge. -/
@[simp]
theorem members_comp (G : Network V E) (e : E' → E) (i : E') :
    (G.comp e).members i = G.members (e i) :=
  rfl

/-- Repetition and relabelling of the hyperedges, with the same states, keep the cluster
partition. -/
theorem conn_comp_of_surjective (G : Network V E) {e : E' → E} (he : e.Surjective)
    (ω : E → Bool) : (G.comp e).conn (ω ∘ e) = G.conn ω := by
  simp only [conn_eq_iSup, members_comp, Function.comp_apply]
  exact he.iSup_comp fun e => ⨆ _ : ω e = true, Setoid.block (G.members e : Set V)

/-- Relabelling of the hyperedges keeps the cluster partition. -/
theorem conn_comp (G : Network V E) (e : E' ≃ E) (ω : E → Bool) :
    (G.comp e).conn (ω ∘ e) = G.conn ω :=
  G.conn_comp_of_surjective e.surjective ω

/-- A relabelled bond network is a bond network. -/
theorem isBond_comp {G : Network V E} (hG : G.IsBond) (e : E' → E) : (G.comp e).IsBond :=
  fun i => hG (e i)

/-! ### Gluing along terminals -/

section Glue

variable [DecidableEq T] [DecidableEq A] [DecidableEq B]

/-- Two networks glued along their common terminals `T`. The other vertices stay distinct. -/
def glue (G : Network (T ⊕ A) E) (H : Network (T ⊕ B) E') : Network (T ⊕ (A ⊕ B)) (E ⊕ E') :=
  (G.map (Sum.map id .inl)).union (H.map (Sum.map id .inr))

/-- **Gluing.** The terminal partition of a glued network is the join of the terminal partitions
of its two parts. -/
theorem termPartition_glue (G : Network (T ⊕ A) E) (H : Network (T ⊕ B) E')
    (ω : E ⊕ E' → Bool) :
    (G.glue H).termPartition Sum.inl ω =
      G.termPartition Sum.inl (fun e => ω (.inl e)) ⊔
        H.termPartition Sum.inl (fun e => ω (.inr e)) := by
  rw [termPartition, glue, conn_union, conn_map, conn_map]
  exact Setoid.comap_inl_glue _ _

/-- Two bond networks glued along terminals form a bond network. -/
theorem isBond_glue {G : Network (T ⊕ A) E} {H : Network (T ⊕ B) E'} (hG : G.IsBond)
    (hH : H.IsBond) : (G.glue H).IsBond :=
  isBond_union (isBond_map hG _) (isBond_map hH _)

end Glue

/-! ### New terminals -/

/-- The network `G` with new vertices `T`. The new vertex `s` is joined to `t s` by a hyperedge
with the label `.inr s`. -/
def pend (G : Network V E) (t : T → V) : Network (T ⊕ V) (E ⊕ T) where
  members := Sum.elim (fun e => (G.members e).map .inr) fun s => Finset.disjSum {s} {t s}

/-- The old hyperedges. -/
@[simp]
theorem members_pend_inl (G : Network V E) (t : T → V) (e : E) :
    (G.pend t).members (.inl e) = (G.members e).map .inr :=
  rfl

/-- The new hyperedges. -/
@[simp]
theorem members_pend_inr (G : Network V E) (t : T → V) (s : T) :
    (G.pend t).members (.inr s) = Finset.disjSum {s} {t s} :=
  rfl

/-- When the new hyperedges are open, the partition of the new vertices is the terminal partition
of `t`. -/
theorem termPartition_pend (G : Network V E) (t : T → V) (ω : E → Bool) :
    (G.pend t).termPartition Sum.inl (Sum.elim ω fun _ => true) = G.termPartition t ω := by
  set C := (G.pend t).conn (Sum.elim ω fun _ => true) with hC
  refine le_antisymm (fun x y h => ?_) (fun x y h => ?_)
  · -- move every new vertex `s` to `t s`
    have hle : C ≤ (G.conn ω).comap (Sum.elim t id) := by
      refine Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ => ?_
      rcases e with e | s
      · obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
        obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
        exact .rel _ _ ⟨e, he, ha', hb'⟩
      · have hs : ∀ c ∈ (G.pend t).members (.inr s), Sum.elim t id c = t s := by simp
        rw [Setoid.comap_rel, hs a ha, hs b hb]
    exact hle h
  · have hold : G.conn ω ≤ C.comap Sum.inr := Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ =>
      .rel _ _ ⟨.inl e, he, Finset.mem_map_of_mem _ ha, Finset.mem_map_of_mem _ hb⟩
    have hnew : ∀ s, C (.inl s) (.inr (t s)) := fun s =>
      .rel _ _ ⟨.inr s, rfl, by simp, by simp⟩
    exact C.trans' (hnew x) (C.trans' (hold h) (C.symm' (hnew y)))

/-- New terminals keep bond networks. -/
theorem isBond_pend {G : Network V E} (hG : G.IsBond) (t : T → V) : (G.pend t).IsBond :=
  Sum.forall.2 ⟨fun e => (Finset.card_map _).trans_le (hG e), fun s => by simp⟩

/-! ### Changing the members of one hyperedge -/

section Erase

variable [DecidableEq E]

/-- The network `G` in which the hyperedge `e` has the members `M`. -/
def setMembers (G : Network V E) (e : E) (M : Finset V) : Network V E where
  members := Function.update G.members e M

/-- The new members of the hyperedge `e`. -/
@[simp]
theorem members_setMembers_self (G : Network V E) (e : E) (M : Finset V) :
    (G.setMembers e M).members e = M :=
  Function.update_self ..

/-- The other hyperedges are unchanged. -/
@[simp]
theorem members_setMembers_of_ne (G : Network V E) {e f : E} (h : f ≠ e) (M : Finset V) :
    (G.setMembers e M).members f = G.members f :=
  Function.update_of_ne h ..

/-! ### Peeling one hyperedge -/

/-- The network in which the hyperedge `e` is replaced by the empty hyperedge. -/
def erase (G : Network V E) (e : E) : Network V E :=
  G.setMembers e ∅

/-- The erased hyperedge is empty. -/
@[simp]
theorem members_erase_self (G : Network V E) (e : E) : (G.erase e).members e = ∅ :=
  G.members_setMembers_self e ∅

/-- The other hyperedges are unchanged. -/
@[simp]
theorem members_erase_of_ne (G : Network V E) {e f : E} (h : f ≠ e) :
    (G.erase e).members f = G.members f :=
  G.members_setMembers_of_ne h ∅

variable [Fintype V] (G : Network V E)

/-- The clusters of `G.erase e` do not depend on the state of `e`. -/
theorem erase_cluster_update (e : E) (ω : E → Bool) (b : Bool) (U : Finset V) :
    (G.erase e).cluster (Function.update ω e b) U = (G.erase e).cluster ω U := by
  refine cluster_congr (conn_congr fun x y => exists_congr fun f => ?_) U
  rcases eq_or_ne f e with rfl | hf
  · simp
  · simp [hf]

/-- A closed hyperedge may be erased. -/
theorem cluster_eq_erase_of_closed {e : E} {ω : E → Bool} (h : ω e = false) (U : Finset V) :
    G.cluster ω U = (G.erase e).cluster ω U := by
  refine cluster_congr (conn_congr fun x y => exists_congr fun f => ?_) U
  rcases eq_or_ne f e with rfl | hf
  · simp [h]
  · simp [hf]

/-- The clusters of `G.erase e` are contained in the clusters of `G`. -/
theorem erase_cluster_subset (e : E) (ω : E → Bool) (U : Finset V) :
    (G.erase e).cluster ω U ⊆ G.cluster ω U := by
  refine (G.erase e).cluster_subset (G.subset_cluster ω U) fun f hf hU => ?_
  rcases eq_or_ne f e with rfl | hfe
  · simp
  · rw [G.members_erase_of_ne hfe] at hU ⊢
    exact G.members_subset_cluster hf hU

variable [DecidableEq V]

/-- If `U` is not joined to `W ∪ G.members e` in the network without `e`, then the hyperedge `e`
may be erased, whatever its state is. -/
theorem cluster_eq_erase_of_disjoint {e : E} {ω : E → Bool} {U W : Finset V}
    (hd : Disjoint U ((G.erase e).cluster ω (W ∪ G.members e))) :
    G.cluster ω U = (G.erase e).cluster ω U := by
  have hdd := (G.erase e).disjoint_cluster_iff.2 hd
  refine subset_antisymm (G.cluster_subset ((G.erase e).subset_cluster ω U) fun f hf hU => ?_)
    (G.erase_cluster_subset e ω U)
  rcases eq_or_ne f e with rfl | hfe
  · exact absurd (hdd.mono_right (Finset.subset_union_right.trans
      ((G.erase f).subset_cluster ω _))).symm hU
  · rw [← G.members_erase_of_ne hfe] at hU ⊢
    exact (G.erase e).members_subset_cluster hf hU

/-- An open hyperedge `e` that meets the root set `W` may be erased when its members are added to
the roots. -/
theorem cluster_eq_erase_union {e : E} {ω : E → Bool} (h : ω e = true) {W : Finset V}
    (he : ¬Disjoint (G.members e) W) :
    G.cluster ω W = (G.erase e).cluster ω (W ∪ G.members e) := by
  have hW := (G.erase e).subset_cluster ω (W ∪ G.members e)
  have heW : G.members e ⊆ G.cluster ω W :=
    G.members_subset_cluster h fun hd => he (hd.mono_right (G.subset_cluster ω W))
  refine subset_antisymm (G.cluster_subset (Finset.subset_union_left.trans hW) fun f hf hU => ?_)
    ((G.erase e).cluster_subset (Finset.union_subset (G.subset_cluster ω W) heW)
      fun f hf hU => ?_)
  · rcases eq_or_ne f e with rfl | hfe
    · exact Finset.subset_union_right.trans hW
    · rw [← G.members_erase_of_ne hfe] at hU ⊢
      exact (G.erase e).members_subset_cluster hf hU
  · rcases eq_or_ne f e with rfl | hfe
    · simp
    · rw [G.members_erase_of_ne hfe] at hU ⊢
      exact G.members_subset_cluster hf hU

end Erase

/-! ### Subdivision -/

/-- The network in which every hyperedge `e` has the additional private vertex `.inr e`. -/
def subdivide (G : Network V E) : Network (V ⊕ E) E where
  members e := (G.members e).disjSum {e}

/-- The members of a subdivided hyperedge. -/
@[simp]
theorem members_subdivide (G : Network V E) (e : E) :
    G.subdivide.members e = (G.members e).disjSum {e} :=
  rfl

/-- **Subdivision.** The vertex cluster of `U` in the subdivided network consists of the vertex
cluster of `U` and of the private vertices of the open hyperedges that meet it. -/
theorem cluster_subdivide [Fintype V] [DecidableEq V] [Fintype E] (G : Network V E)
    (ω : E → Bool) (U : Finset V) :
    G.subdivide.cluster ω (U.disjSum ∅) = (G.cluster ω U).disjSum (G.openCluster ω U) := by
  refine subset_antisymm (G.subdivide.cluster_subset
    (Finset.disjSum_mono (G.subset_cluster ω U) (Finset.empty_subset _)) fun e he hW => ?_)
    fun x hx => ?_
  · -- an open hyperedge meets the set only through its own cluster
    have hd : ¬Disjoint (G.members e) (G.cluster ω U) := by
      obtain ⟨v | f, hx, hxW⟩ := Finset.not_disjoint_iff.1 hW
      · exact Finset.not_disjoint_iff.2
          ⟨v, Finset.inl_mem_disjSum.1 hx, Finset.inl_mem_disjSum.1 hxW⟩
      · obtain rfl := Finset.mem_singleton.1 (Finset.inr_mem_disjSum.1 hx)
        exact (mem_openCluster.1 (Finset.inr_mem_disjSum.1 hxW)).2
    exact Finset.disjSum_mono (G.members_subset_cluster he hd)
      (Finset.singleton_subset_iff.2 (mem_openCluster.2 ⟨he, hd⟩))
  · have hlift : ∀ v ∈ G.cluster ω U, Sum.inl v ∈ G.subdivide.cluster ω (U.disjSum ∅) := by
      intro v hv
      obtain ⟨u, hu, huv⟩ := mem_cluster.1 hv
      have hle : G.conn ω ≤ (G.subdivide.conn ω).comap Sum.inl :=
        Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ =>
          .rel _ _ ⟨e, he, Finset.inl_mem_disjSum.2 ha, Finset.inl_mem_disjSum.2 hb⟩
      exact mem_cluster.2 ⟨.inl u, Finset.inl_mem_disjSum.2 hu, hle huv⟩
    rcases x with v | e
    · exact hlift v (Finset.inl_mem_disjSum.1 hx)
    · obtain ⟨ho, hd⟩ := mem_openCluster.1 (Finset.inr_mem_disjSum.1 hx)
      obtain ⟨v, hv, hvK⟩ := Finset.not_disjoint_iff.1 hd
      exact G.subdivide.members_subset_cluster ho (Finset.not_disjoint_iff.2
        ⟨.inl v, Finset.inl_mem_disjSum.2 hv, hlift v hvK⟩) (by simp)

end Percolation.Network
