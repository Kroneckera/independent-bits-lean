/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.Cluster

/-!
# Deleting vertices

Outline: `GUIDE.md` §2.2.

`Network.avoid G S ω` is the configuration `ω - S`, in which every hyperedge with a member in `S`
is closed. This file collects how the clusters and connections of `ω - S` compare with those of
`ω`.

* `Network.avoid_avoid_eq_union`: deleting `S` after `T` is deleting `S ∪ T`.
* `Network.eq_of_conn_avoid`, `Network.mem_of_mem_cluster_avoid`: a deleted vertex is joined only
  to itself, and lies in a cluster of `ω - S` only as a root; `Network.disjoint_cluster_avoid`.
* `Network.cluster_avoid_eq_of_disjoint`: deleting a set that misses a cluster does not change it;
  `Network.conn_avoid_iff_of_subset_cluster`: deleting a part of the cluster of `B` does not change
  the connections of a vertex outside it.
* `Network.bridge_of_lost`: a connection lost by the deletion of `B` leaves the cluster of the
  remaining endpoint through an open hyperedge that meets `B` (`Network.mem_cluster_of_bridge`,
  `Network.exists_bridge_of_not_disjoint`, `Network.exists_exit_of_not_conn_avoid`); in
  particular a connection destroyed by the deletion of `z` passes through `z`
  (`Network.conn_of_not_conn_avoid`).
* `Network.conn_avoid_iff_of_boundary`: if the open hyperedges that meet `W` stay in `insert a W`,
  two vertices outside `W` are joined exactly when they are joined in `ω - W`.
* In a bond network: `Network.mem_cluster_avoid_of_bond` (the path to `B` avoids the cluster of
  `c` in `ω - B`), `Network.IsBond.mem_cluster_avoid`,
  `Network.IsBond.members_subset_insert_cluster_avoid` and the detour through the deleted vertex,
  `Network.IsBond.conn_avoid_of_not_conn_avoid`.
-/

@[expose] public section

open Finset

namespace Percolation.Network

variable {V E : Type*} [DecidableEq V] {G : Network V E}

/-- A deleted vertex is joined only to itself. -/
theorem eq_of_conn_avoid {S : Finset V} {z y : V} (hz : z ∈ S) {ω : E → Bool}
    (h : G.conn (G.avoid S ω) z y) : z = y := by
  have hle : G.conn (G.avoid S ω) ≤ Setoid.ker (· = z) :=
    Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ => by
      have hne : ∀ v ∈ G.members e, v ≠ z := fun v hv hvz =>
        Finset.disjoint_left.1 (G.avoid_eq_true.1 he).2 hv (hvz ▸ hz)
      exact propext ⟨fun h => absurd h (hne a ha), fun h => absurd h (hne b hb)⟩
  exact ((eq_iff_iff.1 (hle h)).1 rfl).symm

/-- After the deletion of `z`, the vertex `z` is joined only to itself. -/
theorem conn_avoid_singleton_left {ω : E → Bool} {z y : V} :
    G.conn (G.avoid {z} ω) z y ↔ z = y :=
  ⟨eq_of_conn_avoid (Finset.mem_singleton_self z), fun h => h ▸ (G.conn _).refl' z⟩

/-- Deleting `S`, then `T`, is deleting `S ∪ T`. -/
theorem avoid_avoid_eq_union (S T : Finset V) (ω : E → Bool) :
    G.avoid S (G.avoid T ω) = G.avoid (S ∪ T) ω := by
  funext e
  simp only [avoid_apply, Finset.disjoint_union_right, Bool.decide_and, Bool.and_comm,
    Bool.and_left_comm]

variable (G) in
/-- Deleting a set twice is deleting it once. -/
@[simp]
theorem avoid_avoid (S : Finset V) (ω : E → Bool) : G.avoid S (G.avoid S ω) = G.avoid S ω := by
  rw [avoid_avoid_eq_union, Finset.union_self]

section Fintype

variable [Fintype V]

/-- In `ω - S`, the cluster of a set disjoint from `S` stays disjoint from `S`. -/
theorem disjoint_cluster_avoid {S U : Finset V} (h : Disjoint U S) (ω : E → Bool) :
    Disjoint (G.cluster (G.avoid S ω) U) S := by
  have hsub : G.cluster (G.avoid S ω) U ⊆ univ \ S :=
    G.cluster_subset (fun u hu => mem_sdiff.2 ⟨mem_univ u, disjoint_left.1 h hu⟩)
      fun e he _ v hv => mem_sdiff.2 ⟨mem_univ v, disjoint_left.1 (G.avoid_eq_true.1 he).2 hv⟩
  exact disjoint_left.2 fun v hv hvS => (mem_sdiff.1 (hsub hv)).2 hvS

/-- Deleting a set that misses a cluster does not change the cluster. -/
theorem cluster_avoid_eq_of_disjoint {S U : Finset V} {ω : E → Bool}
    (h : Disjoint (G.cluster ω U) S) : G.cluster (G.avoid S ω) U = G.cluster ω U := by
  refine subset_antisymm (G.cluster_mono (G.avoid_le S ω) U)
    (G.cluster_subset (G.subset_cluster _ U) fun e he heU => ?_)
  have hsub : G.members e ⊆ G.cluster ω U := G.members_subset_cluster he fun hd =>
    heU (hd.mono_right (G.cluster_mono (G.avoid_le S ω) U))
  exact G.members_subset_cluster (G.avoid_eq_true.2 ⟨he, disjoint_of_subset_left hsub h⟩) heU

/-- A deleted vertex lies in a cluster only as a root. -/
theorem mem_of_mem_cluster_avoid {S U : Finset V} {ω : E → Bool} {z : V} (hz : z ∈ S)
    (h : z ∈ G.cluster (G.avoid S ω) U) : z ∈ U := by
  have hsub : G.cluster (G.avoid S ω) U ⊆ U ∪ (G.cluster (G.avoid S ω) U).erase z := by
    refine G.cluster_subset Finset.subset_union_left fun e he hW => ?_
    have hzM : z ∉ G.members e := fun hm => Finset.disjoint_left.1 (G.avoid_eq_true.1 he).2 hm hz
    have hMK : G.members e ⊆ G.cluster (G.avoid S ω) U := by
      refine G.members_subset_cluster he fun hd => hW (hd.mono_right ?_)
      exact Finset.union_subset (G.subset_cluster _ U) (Finset.erase_subset _ _)
    intro y hy
    exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨fun hyz => hzM (hyz ▸ hy), hMK hy⟩)
  rcases Finset.mem_union.1 (hsub h) with h1 | h1
  · exact h1
  · exact absurd rfl (Finset.ne_of_mem_erase h1)

/-- A cluster of `ω - S` that misses `T` is also the cluster of `ω - (S ∪ T)`. -/
theorem cluster_avoid_union_of_disjoint {S T U : Finset V} {ω : E → Bool}
    (h : Disjoint (G.cluster (G.avoid S ω) U) T) :
    G.cluster (G.avoid (S ∪ T) ω) U = G.cluster (G.avoid S ω) U := by
  rw [Finset.union_comm, ← avoid_avoid_eq_union, cluster_avoid_eq_of_disjoint h]

/-- **An exit hyperedge.** If `y` and `v` are joined, but not after the deletion of `z`, an open
hyperedge through `z` meets the cluster of `y` after the deletion of `z`. -/
theorem exists_exit_of_not_conn_avoid {ω : E → Bool} {y v z : V} (h : G.conn ω y v)
    (h' : ¬G.conn (G.avoid {z} ω) y v) :
    ∃ e, ω e = true ∧ z ∈ G.members e ∧
      ¬Disjoint (G.members e) (G.cluster (G.avoid {z} ω) {y}) := by
  have hvX : v ∉ G.cluster (G.avoid {z} ω) {y} := fun hv => by
    obtain ⟨u, hu, huv⟩ := mem_cluster.1 hv
    rw [Finset.mem_singleton.1 hu] at huv
    exact h' huv
  have hvK : v ∈ G.cluster ω {y} := mem_cluster.2 ⟨y, Finset.mem_singleton_self y, h⟩
  by_contra hno
  have hall : ∀ e, ω e = true → z ∈ G.members e →
      Disjoint (G.members e) (G.cluster (G.avoid {z} ω) {y}) := fun e he hz =>
    not_not.1 fun hd => hno ⟨e, he, hz, hd⟩
  have hsub : G.cluster ω {y} ⊆ G.cluster (G.avoid {z} ω) {y} := by
    refine G.cluster_subset (G.subset_cluster _ {y}) fun e he hd => ?_
    by_cases hz : z ∈ G.members e
    · exact absurd (hall e he hz) hd
    · exact G.members_subset_cluster
        (G.avoid_eq_true.2 ⟨he, Finset.disjoint_singleton_right.2 hz⟩) hd
  exact hvX (hsub hvK)

/-- In bond percolation, the cluster `W` of `U` after the deletion of `a ∉ W` is attached to the
rest only at `a`: an open edge that meets `W` lies in `insert a W`. -/
theorem IsBond.members_subset_insert_cluster_avoid (hG : G.IsBond) {ω : E → Bool}
    {U : Finset V} {a : V} (ha : a ∉ G.cluster (G.avoid {a} ω) U) {e : E} (he : ω e = true)
    (hW : ¬Disjoint (G.members e) (G.cluster (G.avoid {a} ω) U)) :
    G.members e ⊆ insert a (G.cluster (G.avoid {a} ω) U) := by
  by_cases ha' : a ∈ G.members e
  · obtain ⟨w, hwM, hwW⟩ := Finset.not_disjoint_iff.1 hW
    have hwa : w ≠ a := fun h => ha (h ▸ hwW)
    intro x hx
    rw [hG.members_eq_pair ha' hwM hwa.symm, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    · rw [hx]; exact Finset.mem_insert_self _ _
    · rw [hx]; exact Finset.mem_insert_of_mem hwW
  · have he' : G.avoid {a} ω e = true :=
      G.avoid_eq_true.2 ⟨he, Finset.disjoint_singleton_right.2 ha'⟩
    exact (G.members_subset_cluster he' hW).trans (Finset.subset_insert _ _)

variable (G) in
/-- Deleting a part of a cluster that does not contain `c` does not change the vertices joined
to `c`. -/
theorem conn_avoid_iff_of_subset_cluster {ω : E → Bool} {W B : Finset V} {c d : V}
    (hW : W ⊆ G.cluster ω B) (hc : c ∉ G.cluster ω B) :
    G.conn (G.avoid W ω) c d ↔ G.conn ω c d := by
  have h := G.cluster_avoid_of_subset (U := {c}) hW (Finset.disjoint_singleton_left.2 hc)
  have key : ∀ ω' : E → Bool, d ∈ G.cluster ω' {c} ↔ G.conn ω' c d := fun ω' => by
    simp only [mem_cluster, mem_singleton, exists_eq_left]
  rw [← key (G.avoid W ω), ← key ω, h]

/-- An open hyperedge that meets `B` and the cluster of `c` in `ω - B` joins `c` to `B`. -/
theorem mem_cluster_of_bridge {B : Finset V} {c : V} {ω : E → Bool}
    (h : ∃ e, ω e = true ∧ ¬Disjoint (G.members e) B ∧
      ¬Disjoint (G.members e) (G.cluster (G.avoid B ω) {c})) :
    c ∈ G.cluster ω B := by
  obtain ⟨e, he, heB, heK⟩ := h
  have hK : G.members e ⊆ G.cluster ω {c} := G.members_subset_cluster he fun hd =>
    heK (hd.mono_right (G.cluster_mono (G.avoid_le B ω) {c}))
  obtain ⟨b, hbe, hbB⟩ := not_disjoint_iff.1 heB
  have hcb : G.conn ω c b := by simpa using hK hbe
  exact mem_cluster.2 ⟨b, hbB, (G.conn ω).symm' hcb⟩

/-- **A lost connection.** If `a` and `c` are joined through `B` but not in `ω - B`, then `a ∼ B`,
and an open hyperedge meets `B` and the cluster of `c` in `ω - B`. -/
theorem bridge_of_lost {B : Finset V} {a c : V} {ω : E → Bool} (hc : c ∉ B)
    (h : a ∈ G.cluster ω {c} ∨ a ∈ G.cluster ω B ∧ c ∈ G.cluster ω B)
    (ha : a ∉ G.cluster (G.avoid B ω) {c}) :
    a ∈ G.cluster ω B ∧ ∃ e, ω e = true ∧ ¬Disjoint (G.members e) B ∧
      ¬Disjoint (G.members e) (G.cluster (G.avoid B ω) {c}) := by
  have hbr : ∃ e, ω e = true ∧ ¬Disjoint (G.members e) B ∧
      ¬Disjoint (G.members e) (G.cluster (G.avoid B ω) {c}) := by
    by_contra hno
    push Not at hno
    -- otherwise the cluster of `c` in `ω - B` is closed under the open hyperedges
    have hcl : G.cluster ω {c} ⊆ G.cluster (G.avoid B ω) {c} :=
      G.cluster_subset (G.subset_cluster _ {c}) fun e he heK => by
        by_cases heB : Disjoint (G.members e) B
        · exact G.members_subset_cluster (G.avoid_eq_true.2 ⟨he, heB⟩) heK
        · exact absurd (hno e he heB) heK
    rcases h with h | ⟨-, hcB⟩
    · exact ha (hcl h)
    · obtain ⟨b, hb, hbc⟩ := mem_cluster.1 hcB
      have hbK := hcl (mem_cluster.2 ⟨c, mem_singleton_self c, (G.conn ω).symm' hbc⟩)
      exact disjoint_left.1 (disjoint_cluster_avoid (disjoint_singleton_left.2 hc) ω) hbK hb
  refine ⟨?_, hbr⟩
  rcases h with h | ⟨h, -⟩
  · obtain ⟨b, hb, hbc⟩ := mem_cluster.1 (mem_cluster_of_bridge hbr)
    have hca : G.conn ω c a := by simpa using h
    exact mem_cluster.2 ⟨b, hb, (G.conn ω).trans' hbc hca⟩
  · exact h

/-- **The path to `B` avoids the cluster of `c`.** In a bond network, if `a ∼ B` and `a` is not in
the cluster `K` of `c` in `ω - B`, then `a ∼ B` in `ω - K`. -/
theorem mem_cluster_avoid_of_bond (hG : G.IsBond) {B : Finset V} {a c : V} {ω : E → Bool}
    (hc : c ∉ B) (ha : a ∈ G.cluster ω B) (haK : a ∉ G.cluster (G.avoid B ω) {c}) :
    a ∈ G.cluster (G.avoid (G.cluster (G.avoid B ω) {c}) ω) B := by
  set K := G.cluster (G.avoid B ω) {c}
  by_contra hno
  set S := G.cluster (G.avoid K ω) {a}
  have hSB : Disjoint B S := G.disjoint_cluster_comm.1 (disjoint_singleton_left.2 hno)
  have hSK : Disjoint S K := disjoint_cluster_avoid (disjoint_singleton_left.2 haK) ω
  have hKB : Disjoint K B := disjoint_cluster_avoid (disjoint_singleton_left.2 hc) ω
  -- the cluster of `a` in `ω - K` is closed under the open bonds
  have hcl : G.cluster ω {a} ⊆ S := G.cluster_subset (G.subset_cluster _ {a}) fun e he heS => by
    by_cases heK : Disjoint (G.members e) K
    · exact G.members_subset_cluster (G.avoid_eq_true.2 ⟨he, heK⟩) heS
    · -- a bond meeting both `S` and `K` misses `B`, so it lies in `K`, which misses `S`
      obtain ⟨x, hxe, hxS⟩ := not_disjoint_iff.1 heS
      obtain ⟨k, hke, hkK⟩ := not_disjoint_iff.1 heK
      have hxk : x ≠ k := fun h => disjoint_left.1 hSK hxS (h ▸ hkK)
      have heB : Disjoint (G.members e) B := disjoint_left.2 fun z hz hzB => by
        rcases hG.eq_or_eq_of_mem hxe hke hxk hz with rfl | rfl
        · exact disjoint_left.1 hSB hzB hxS
        · exact disjoint_left.1 hKB hkK hzB
      exact (disjoint_left.1 hSK hxS (G.members_subset_cluster (G.avoid_eq_true.2 ⟨he, heB⟩) heK
        hxe)).elim
  obtain ⟨b, hb, hba⟩ := mem_cluster.1 ha
  exact disjoint_left.1 hSB hb (hcl (mem_cluster.2 ⟨a, mem_singleton_self a, (G.conn ω).symm' hba⟩))

/-- **The exit hyperedge.** If the cluster of `c ∉ S` meets `S`, then an open hyperedge meets `S`
and the cluster of `c` in `ω - S`. -/
theorem exists_bridge_of_not_disjoint {ω : E → Bool} {S : Finset V} {c : V} (hc : c ∉ S)
    (h : ¬Disjoint (G.cluster ω {c}) S) :
    ∃ e, ω e = true ∧ ¬Disjoint (G.members e) S ∧
      ¬Disjoint (G.members e) (G.cluster (G.avoid S ω) {c}) := by
  obtain ⟨s, hsK, hs⟩ := Finset.not_disjoint_iff.1 h
  have hs' : s ∉ G.cluster (G.avoid S ω) {c} := fun hm =>
    Finset.disjoint_left.1 (G.disjoint_cluster_avoid (Finset.disjoint_singleton_left.2 hc) ω)
      hm hs
  exact (G.bridge_of_lost hc (Or.inl hsK) hs').2

/-- In a bond network, an open hyperedge with two distinct members `u`, `w` outside `S` carries `w`
into every cluster after the deletion of `S` that contains `u`. -/
theorem IsBond.mem_cluster_avoid (hG : G.IsBond) {ω : E → Bool} {e : E} {S T : Finset V}
    {u w : V} (he : ω e = true) (hu : u ∈ G.members e) (hw : w ∈ G.members e) (huw : u ≠ w)
    (huS : u ∉ S) (hwS : w ∉ S) (huT : u ∈ G.cluster (G.avoid S ω) T) :
    w ∈ G.cluster (G.avoid S ω) T :=
  G.members_subset_cluster (G.avoid_eq_true.2 ⟨he, hG.disjoint_members hu hw huw huS hwS⟩)
    (Finset.not_disjoint_iff.2 ⟨u, hu, huT⟩) hw

end Fintype

section Finite

variable [Finite V]

/-- A connection destroyed by the deletion of `z` passes through `z`. -/
theorem conn_of_not_conn_avoid {ω : E → Bool} {y v z : V} (h : G.conn ω y v)
    (h' : ¬G.conn (G.avoid {z} ω) y v) : G.conn ω y z := by
  have := Fintype.ofFinite V
  obtain ⟨e, he, hz, hw⟩ := exists_exit_of_not_conn_avoid h h'
  obtain ⟨w, hwe, hwX⟩ := Finset.not_disjoint_iff.1 hw
  obtain ⟨v', hv', hyw⟩ := mem_cluster.1 hwX
  rw [Finset.mem_singleton.1 hv'] at hyw
  exact (G.conn ω).trans' (G.conn_mono (G.avoid_le _ ω) hyw)
    (Relation.EqvGen.rel _ _ ⟨e, he, hwe, hz⟩)

/-- **Detour through the deleted vertex.** In bond percolation, let `y` and `v` be joined, but not
after the deletion of `z`, and let `u ≠ z` not be joined to `y` after the deletion of `z`. Then
`z` and `y` are joined after the deletion of `u`. -/
theorem IsBond.conn_avoid_of_not_conn_avoid (hG : G.IsBond) {ω : E → Bool} {y v z u : V}
    (hu : u ≠ z) (h : G.conn ω y v) (h' : ¬G.conn (G.avoid {z} ω) y v)
    (hy : ¬G.conn (G.avoid {z} ω) y u) : G.conn (G.avoid {u} ω) z y := by
  by_cases hyz : y = z
  · subst hyz
    exact (G.conn _).refl' _
  have := Fintype.ofFinite V
  obtain ⟨e, he, hz, hwX⟩ := exists_exit_of_not_conn_avoid h h'
  obtain ⟨w, hwe, hwX⟩ := Finset.not_disjoint_iff.1 hwX
  have hzX : z ∉ G.cluster (G.avoid {z} ω) {y} := fun hzX => hyz
    (Finset.mem_singleton.1 (mem_of_mem_cluster_avoid (Finset.mem_singleton_self z) hzX)).symm
  have hwz : w ≠ z := fun hwz => hzX (by rw [hwz] at hwX; exact hwX)
  have hyw : G.conn (G.avoid {z} ω) y w := by
    obtain ⟨v', hv', hvw⟩ := mem_cluster.1 hwX
    rw [Finset.mem_singleton.1 hv'] at hvw
    exact hvw
  have hmem : G.members e = {z, w} := hG.members_eq_pair hz hwe (Ne.symm hwz)
  have huw : u ≠ w := fun hwu => hy (by rw [hwu]; exact hyw)
  have hue : u ∉ G.members e := by
    rw [hmem, Finset.mem_insert, Finset.mem_singleton]
    rintro (h1 | h1)
    · exact hu h1
    · exact huw h1
  have he' : G.avoid {u} ω e = true :=
    G.avoid_eq_true.2 ⟨he, Finset.disjoint_singleton_right.2 hue⟩
  have hzw : G.conn (G.avoid {u} ω) z w := Relation.EqvGen.rel _ _ ⟨e, he', hz, hwe⟩
  have hXu : Disjoint (G.cluster (G.avoid {z} ω) {y}) {u} := by
    rw [Finset.disjoint_singleton_right]
    intro hu'
    obtain ⟨v', hv', hvu⟩ := mem_cluster.1 hu'
    rw [Finset.mem_singleton.1 hv'] at hvu
    exact hy hvu
  have hcl := cluster_avoid_union_of_disjoint (G := G) hXu
  have hwU : w ∈ G.cluster (G.avoid ({z} ∪ {u}) ω) {y} := by
    rw [hcl]
    exact hwX
  obtain ⟨v', hv', hvw⟩ := mem_cluster.1 hwU
  rw [Finset.mem_singleton.1 hv'] at hvw
  have hyw' : G.conn (G.avoid {u} ω) y w :=
    G.conn_mono (G.avoid_anti (S := {u}) (S' := {z} ∪ {u}) (by simp) ω) hvw
  exact (G.conn (G.avoid {u} ω)).trans' hzw ((G.conn (G.avoid {u} ω)).symm' hyw')

/-- **Path avoidance.** If every open hyperedge that meets `W` lies in `insert a W`, two vertices
outside `W` are joined exactly when they are joined after the deletion of `W`. -/
theorem conn_avoid_iff_of_boundary {W : Finset V} {a x y : V} {ω : E → Bool}
    (hW : ∀ e, ω e = true → ¬Disjoint (G.members e) W → G.members e ⊆ insert a W) (hx : x ∉ W)
    (hy : y ∉ W) : G.conn (G.avoid W ω) x y ↔ G.conn ω x y := by
  have := Fintype.ofFinite V
  refine ⟨fun h => G.conn_mono (G.avoid_le W ω) h, fun h => ?_⟩
  have hCW : ∀ v ∈ W, v ∉ G.cluster (G.avoid W ω) {x} := fun v hv hvC => by
    have hvx := mem_of_mem_cluster_avoid (S := W) (U := {x}) hv hvC
    rw [Finset.mem_singleton.1 hvx] at hv
    exact hx hv
  obtain ⟨M, hCM, hMsub, hclosed⟩ : ∃ M : Finset V,
      G.cluster (G.avoid W ω) {x} ⊆ M ∧ M ⊆ G.cluster (G.avoid W ω) {x} ∪ W ∧
        ∀ e, ω e = true → ¬Disjoint (G.members e) M → G.members e ⊆ M := by
    by_cases ha : a ∈ G.cluster (G.avoid W ω) {x}
    · refine ⟨G.cluster (G.avoid W ω) {x} ∪ W, fun v hv => Finset.mem_union_left _ hv,
        subset_refl _, fun e he hd => ?_⟩
      by_cases hdW : Disjoint (G.members e) W
      · have hC : ¬Disjoint (G.members e) (G.cluster (G.avoid W ω) {x}) :=
          fun h' => hd (Finset.disjoint_union_right.2 ⟨h', hdW⟩)
        exact (G.members_subset_cluster (G.avoid_eq_true.2 ⟨he, hdW⟩) hC).trans
          (fun v hv => Finset.mem_union_left _ hv)
      · intro v hv
        rcases Finset.mem_insert.1 (hW e he hdW hv) with h' | h'
        · rw [h']
          exact Finset.mem_union_left _ ha
        · exact Finset.mem_union_right _ h'
    · refine ⟨G.cluster (G.avoid W ω) {x}, subset_refl _,
        fun v hv => Finset.mem_union_left _ hv, fun e he hd => ?_⟩
      by_cases hdW : Disjoint (G.members e) W
      · exact G.members_subset_cluster (G.avoid_eq_true.2 ⟨he, hdW⟩) hd
      · exfalso
        obtain ⟨v, hve, hvC⟩ := Finset.not_disjoint_iff.1 hd
        rcases Finset.mem_insert.1 (hW e he hdW hve) with h' | h'
        · rw [h'] at hvC
          exact ha hvC
        · exact hCW v h' hvC
  have hroot : G.cluster ω {x} ⊆ M := G.cluster_subset
    (fun v hv => hCM (G.subset_cluster (G.avoid W ω) {x} hv)) hclosed
  have hyM : y ∈ M := hroot (mem_cluster.2 ⟨x, Finset.mem_singleton_self x, h⟩)
  rcases Finset.mem_union.1 (hMsub hyM) with hyC | hyW
  · obtain ⟨u, hu, huy⟩ := mem_cluster.1 hyC
    rw [Finset.mem_singleton.1 hu] at huy
    exact huy
  · exact absurd hyW hy

end Finite

end Percolation.Network
