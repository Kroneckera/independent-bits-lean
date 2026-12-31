/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.ClusterExploration
public import Percolation.Influence.Excess

/-!
# The neighbours of a hyperedge and their clusters

Outline: `GUIDE.md` §11.5. Source: the logarithmic gain for influences, §3 (the representatives
of the large components, and the missed contacts).

Fix a hyperedge `i` and close it. Its *neighbours* (`Network.nbrs`) are the other hyperedges that
meet it, listed in a fixed order (`Network.nbrList`, ranks `Network.nbrRank`). A neighbour is
*first open* (`Network.IsFirstOpen`) when it is open and no open neighbour of smaller rank lies in
its cluster; the first open neighbours (`Network.firstOpen`) represent the clusters that contain an
open hyperedge meeting `i`, one each. The *heavy* ones (`Network.heavyFirst`) have clusters of mass
at least `s`.

* **Contacts** (`Network.contacts_le_card_add_card_heavyFirst`,
  `Network.card_heavyFirst_le_contacts`): `k_{i,s}` is at most the number of the heavy members of
  `i` on no open hyperedge (`Network.isolatedHeavy`) plus the number of heavy first open
  neighbours, and at least the latter.
* **Markers** (`Network.two_le_contacts_of_mem_firstOpen`): two heavy first open neighbours whose
  clusters at a lower level still have mass at least `r` give `k_{i,r} ≥ 2` at that level.
* **Missed markers** (`Network.contacts_sub_one_mul_le`): when the marker of a scale is missed, at
  most one heavy first open neighbour keeps its mass, so `(k_{i,s} - 1)₊` is at most the isolated
  heavy members, twice the losses after the first, the first loss when there are exactly two large
  clusters, and the cut `1[#firstOpen > M]`.

The mean numbers of first open neighbours and of isolated heavy members at the fair level are in
`Percolation.Influence.Uniform.NeighbourCounts`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

namespace Network

variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E] (G : Network V E)

/-! ### Neighbours -/

/-- The **neighbours** of `i`: the hyperedges other than `i` that meet `i`. -/
noncomputable def nbrs (i : E) : Finset E :=
  {z | z ≠ i ∧ ¬Disjoint (G.members z) (G.members i)}

/-- Membership in `Network.nbrs`. -/
theorem mem_nbrs {i z : E} : z ∈ G.nbrs i ↔ z ≠ i ∧ ¬Disjoint (G.members z) (G.members i) := by
  simp [nbrs]

/-- The neighbours of `i` in a fixed order. -/
noncomputable def nbrList (i : E) : List E :=
  (G.nbrs i).toList

/-- The rank of a hyperedge in the list of the neighbours of `i`. -/
noncomputable def nbrRank (i z : E) : ℕ :=
  (G.nbrList i).idxOf z

/-- The ranks of the neighbours are distinct. -/
theorem injOn_nbrRank (i : E) : Set.InjOn (G.nbrRank i) (G.nbrs i) := by
  intro z hz z' hz' h
  exact (List.idxOf_inj (Finset.mem_toList.mpr hz)).mp h

/-- The neighbour of rank `k`. -/
theorem nbrList_getElem?_nbrRank {i z : E} (hz : z ∈ G.nbrs i) :
    (G.nbrList i)[G.nbrRank i z]? = some z :=
  List.getElem?_idxOf (Finset.mem_toList.mpr hz)

/-- Every entry of the list is a neighbour, of its own rank. -/
theorem mem_nbrs_of_getElem? {i z : E} {k : ℕ} (h : (G.nbrList i)[k]? = some z) :
    z ∈ G.nbrs i ∧ G.nbrRank i z = k := by
  obtain ⟨hk, hkz⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨Finset.mem_toList.mp (List.mem_of_getElem? h), ?_⟩
  unfold nbrRank
  rw [← hkz]
  exact (Finset.nodup_toList (G.nbrs i)).idxOf_getElem k hk

/-! ### First open neighbours -/

variable [Fintype V] {w : V → ℝ} {ν : E → ℝ}

/-- The neighbour `z` of `i` is **first open** in `ω`: it is open, and no open neighbour of
smaller rank meets its cluster when `i` is closed. -/
def IsFirstOpen (i z : E) (ω : E → Bool) : Prop :=
  ω z = true ∧ ∀ z' ∈ G.nbrs i, G.nbrRank i z' < G.nbrRank i z → ω z' = true →
    Disjoint (G.members z') (G.cluster (Function.update ω i false) (G.members z))

open Classical in
/-- The **first open neighbours** of `i`: one for each cluster, `i` closed, that contains an open
hyperedge meeting `i`. -/
noncomputable def firstOpen (i : E) (ω : E → Bool) : Finset E :=
  {z ∈ G.nbrs i | G.IsFirstOpen i z ω}

open Classical in
/-- The **heavy first open neighbours** of `i`: those whose cluster, `i` closed, has mass at
least `s`. -/
noncomputable def heavyFirst (w : V → ℝ) (ν : E → ℝ) (s : ℝ) (i : E) (ω : E → Bool) : Finset E :=
  {z ∈ G.firstOpen i ω | s ≤ G.clusterMass w ν (Function.update ω i false) (G.members z)}

open Classical in
/-- The **isolated heavy members** of `i`: the vertices of `i` of mass at least `s` on no open
hyperedge other than `i`. -/
noncomputable def isolatedHeavy (w : V → ℝ) (s : ℝ) (i : E) (ω : E → Bool) : Finset V :=
  {v ∈ G.members i | s ≤ w v ∧ ∀ e, e ≠ i → ω e = true → v ∉ G.members e}

/-- Whether a neighbour `z` of `i` is first open does not read the state of `i`. -/
private theorem isFirstOpen_update {i z : E} (ω : E → Bool) (b : Bool) (hz : z ∈ G.nbrs i) :
    G.IsFirstOpen i z (Function.update ω i b) ↔ G.IsFirstOpen i z ω := by
  have hu : ∀ z' ∈ G.nbrs i, Function.update ω i b z' = ω z' := fun z' hz' =>
    Function.update_of_ne ((G.mem_nbrs.mp hz').1) _ _
  have hc : Function.update (Function.update ω i b) i false = Function.update ω i false :=
    Function.update_idem _ _ _
  unfold IsFirstOpen
  rw [hc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rwa [hu z hz] at h1, fun z' hz' hr hω => h2 z' hz' hr (by rwa [hu z' hz'])⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rwa [hu z hz], fun z' hz' hr hω => h2 z' hz' hr (by rwa [hu z' hz'] at hω)⟩

/-- The first open neighbours do not read the state of `i`. -/
theorem firstOpen_update (i : E) (ω : E → Bool) (b : Bool) :
    G.firstOpen i (Function.update ω i b) = G.firstOpen i ω := by
  classical
  unfold firstOpen
  exact Finset.filter_congr fun z hz => G.isFirstOpen_update ω b hz

/-- A neighbour of `i` meets its own cluster. -/
private theorem not_disjoint_members_cluster {i z : E} (hz : z ∈ G.nbrs i) (ω' : E → Bool) :
    ¬Disjoint (G.members z) (G.cluster ω' (G.members z)) := by
  intro hd
  obtain ⟨v, hv, -⟩ := Finset.not_disjoint_iff.mp (G.mem_nbrs.mp hz).2
  exact Finset.disjoint_left.mp hd hv (G.subset_cluster ω' _ hv)

/-- Two first open neighbours in the same cluster are equal. -/
theorem eq_of_isFirstOpen {i z z' : E} {ω : E → Bool} (hz : z ∈ G.nbrs i) (hz' : z' ∈ G.nbrs i)
    (h : G.IsFirstOpen i z ω) (h' : G.IsFirstOpen i z' ω)
    (hc : G.cluster (Function.update ω i false) (G.members z) =
      G.cluster (Function.update ω i false) (G.members z')) : z = z' := by
  obtain ⟨hoz, hfz⟩ := h
  obtain ⟨hoz', hfz'⟩ := h'
  by_contra hne
  have hr : G.nbrRank i z ≠ G.nbrRank i z' := fun e => hne (G.injOn_nbrRank i hz hz' e)
  rcases lt_or_gt_of_ne hr with hlt | hlt
  · have hd := hfz' z hz hlt hoz
    rw [← hc] at hd
    exact G.not_disjoint_members_cluster hz _ hd
  · have hd := hfz z' hz' hlt hoz'
    rw [hc] at hd
    exact G.not_disjoint_members_cluster hz' _ hd

/-- Membership in `Network.firstOpen`. -/
theorem mem_firstOpen {i z : E} {ω : E → Bool} :
    z ∈ G.firstOpen i ω ↔ z ∈ G.nbrs i ∧ G.IsFirstOpen i z ω := by
  simp only [firstOpen, mem_filter]

/-- Membership in `Network.heavyFirst`. -/
theorem mem_heavyFirst {i z : E} {ω : E → Bool} {s : ℝ} :
    z ∈ G.heavyFirst w ν s i ω ↔ (z ∈ G.nbrs i ∧ G.IsFirstOpen i z ω) ∧
      s ≤ G.clusterMass w ν (Function.update ω i false) (G.members z) := by
  simp only [heavyFirst, mem_filter, mem_firstOpen]

/-- For a neighbour `z` of `i` that is open in `ω`, the cluster of the members of `z`, with `i`
closed, is one of the clusters that meet `i`. -/
private theorem cluster_members_mem_adjClusters {i z : E} {ω : E → Bool} (hz : z ∈ G.nbrs i)
    (hωz : ω z = true) :
    G.cluster (Function.update ω i false) (G.members z) ∈ G.adjClusters ω i := by
  obtain ⟨v, hvz, hvi⟩ := Finset.not_disjoint_iff.1 (G.mem_nbrs.1 hz).2
  have hω' : Function.update ω i false z = true := by
    rw [Function.update_of_ne (G.mem_nbrs.1 hz).1]; exact hωz
  rw [adjClusters_def, mem_image]
  exact ⟨v, hvi, (G.cluster_members_eq_of_mem hω' hvz).symm⟩

/-- **Contacts and first open neighbours.** The clusters of mass at least `s` that meet `i` are
the clusters of the heavy first open neighbours and the isolated heavy members of `i`. -/
theorem contacts_le_card_add_card_heavyFirst (s : ℝ) (i : E) (ω : E → Bool) :
    G.contacts w ν s ω i ≤ #(G.isolatedHeavy w s i ω) + #(G.heavyFirst w ν s i ω) := by
  classical
  rw [contacts_def]
  have hsplit : #({C ∈ G.adjClusters ω i |
      s ≤ G.clusterMass w ν (Function.update ω i false) C}.filter
      (fun C => ∃ z ∈ G.nbrs i, ω z = true ∧ G.members z ⊆ C)) +
      #({C ∈ G.adjClusters ω i |
      s ≤ G.clusterMass w ν (Function.update ω i false) C}.filter
      (fun C => ¬ ∃ z ∈ G.nbrs i, ω z = true ∧ G.members z ⊆ C)) =
      #{C ∈ G.adjClusters ω i | s ≤ G.clusterMass w ν (Function.update ω i false) C} :=
    card_filter_add_card_filter_not _
  have h1 : #({C ∈ G.adjClusters ω i | s ≤ G.clusterMass w ν (Function.update ω i false) C}.filter
      (fun C => ∃ z ∈ G.nbrs i, ω z = true ∧ G.members z ⊆ C)) ≤ #(G.heavyFirst w ν s i ω) := by
    refine card_le_card_of_surjOn (fun z => G.cluster (Function.update ω i false) (G.members z)) ?_
    intro y hy
    obtain ⟨hyT, z₁, hz₁, hωz₁, hsub₁⟩ := mem_filter.1 (Finset.mem_coe.1 hy)
    obtain ⟨hyA, hym⟩ := mem_filter.1 hyT
    rw [adjClusters_def, mem_image] at hyA
    obtain ⟨v, -, hyv⟩ := hyA
    obtain ⟨z₀, hz₀S, hmin⟩ := Finset.exists_min_image
      ((G.nbrs i).filter fun z => ω z = true ∧ G.members z ⊆ y) (G.nbrRank i)
      ⟨z₁, mem_filter.2 ⟨hz₁, hωz₁, hsub₁⟩⟩
    obtain ⟨hz₀n, hωz₀, hsub₀⟩ := mem_filter.1 hz₀S
    obtain ⟨v₀, hv₀z, -⟩ := Finset.not_disjoint_iff.1 (G.mem_nbrs.1 hz₀n).2
    have hω'z₀ : Function.update ω i false z₀ = true := by
      rw [Function.update_of_ne (G.mem_nbrs.1 hz₀n).1]; exact hωz₀
    have hv₀y : v₀ ∈ y := hsub₀ hv₀z
    rw [← hyv] at hv₀y
    have hcl : G.cluster (Function.update ω i false) (G.members z₀) = y := by
      rw [G.cluster_members_eq_of_mem hω'z₀ hv₀z, G.cluster_singleton_eq hv₀y, hyv]
    have hmass : s ≤ G.clusterMass w ν (Function.update ω i false) (G.members z₀) := by
      rw [← G.clusterMass_cluster, hcl]; exact hym
    have hdisj : ∀ z' ∈ G.nbrs i, G.nbrRank i z' < G.nbrRank i z₀ → ω z' = true →
        Disjoint (G.members z') (G.cluster (Function.update ω i false) (G.members z₀)) := by
      intro z' hz'n hlt hωz'
      rw [hcl]
      by_contra hnd
      have hω'z' : Function.update ω i false z' = true := by
        rw [Function.update_of_ne (G.mem_nbrs.1 hz'n).1]; exact hωz'
      rw [← hyv] at hnd
      have hsub' : G.members z' ⊆ y := by
        rw [← hyv]; exact G.members_subset_cluster hω'z' hnd
      have hle := hmin z' (mem_filter.2 ⟨hz'n, hωz', hsub'⟩)
      omega
    exact ⟨z₀, Finset.mem_coe.2 (G.mem_heavyFirst.2 ⟨⟨hz₀n, hωz₀, hdisj⟩, hmass⟩), hcl⟩
  have h2 : #({C ∈ G.adjClusters ω i | s ≤ G.clusterMass w ν (Function.update ω i false) C}.filter
      (fun C => ¬ ∃ z ∈ G.nbrs i, ω z = true ∧ G.members z ⊆ C)) ≤
      #(G.isolatedHeavy w s i ω) := by
    refine card_le_card_of_surjOn (fun v => G.cluster (Function.update ω i false) {v}) ?_
    intro y hy
    obtain ⟨hyT, hyP⟩ := mem_filter.1 (Finset.mem_coe.1 hy)
    obtain ⟨hyA, hym⟩ := mem_filter.1 hyT
    rw [adjClusters_def, mem_image] at hyA
    obtain ⟨v, hvi, hyv⟩ := hyA
    subst hyv
    have hall : ∀ e, e ≠ i → ω e = true → v ∉ G.members e := by
      intro e hei hωe hve
      refine hyP ⟨e, G.mem_nbrs.2 ⟨hei, Finset.not_disjoint_iff.2 ⟨v, hve, hvi⟩⟩, hωe, ?_⟩
      have hω'e : Function.update ω i false e = true := by
        rw [Function.update_of_ne hei]; exact hωe
      exact G.members_subset_cluster hω'e
        (Finset.not_disjoint_iff.2 ⟨v, hve, G.subset_cluster _ _ (Finset.mem_singleton_self v)⟩)
    have hcl1 : G.cluster (Function.update ω i false) {v} = {v} := by
      refine Finset.Subset.antisymm (G.cluster_subset subset_rfl fun f hf hd => ?_)
        (G.subset_cluster _ _)
      have hfi : f ≠ i := fun h => by simp [h] at hf
      have hωf : ω f = true := by
        rw [Function.update_of_ne hfi] at hf; exact hf
      obtain ⟨x, hxf, hxv⟩ := Finset.not_disjoint_iff.1 hd
      rw [Finset.mem_singleton] at hxv
      rw [hxv] at hxf
      exact (hall f hfi hωf hxf).elim
    have hopen0 : ∑ e ∈ G.openCluster (Function.update ω i false) {v}, ν e = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      obtain ⟨hω'e, hd⟩ := mem_openCluster.1 he
      have hei : e ≠ i := fun h => by simp [h] at hω'e
      have hωe : ω e = true := by
        rw [Function.update_of_ne hei] at hω'e; exact hω'e
      rw [hcl1] at hd
      obtain ⟨x, hxe, hxv⟩ := Finset.not_disjoint_iff.1 hd
      rw [Finset.mem_singleton] at hxv
      rw [hxv] at hxe
      exact (hall e hei hωe hxe).elim
    have hmass1 : G.clusterMass w ν (Function.update ω i false) {v} = w v := by
      rw [clusterMass_def, hcl1, Finset.sum_singleton, hopen0, add_zero]
    rw [hcl1, hmass1] at hym
    exact ⟨v, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hvi, hym, hall⟩), rfl⟩
  omega

/-- The heavy first open neighbours give distinct contacts. -/
theorem card_heavyFirst_le_contacts (i : E) (ω : E → Bool) {s : ℝ} :
    #(G.heavyFirst w ν s i ω) ≤ G.contacts w ν s ω i := by
  classical
  rw [contacts_def]
  refine card_le_card_of_injOn (fun z => G.cluster (Function.update ω i false) (G.members z))
    ?_ ?_
  · intro z hz
    obtain ⟨⟨hzn, hfo⟩, hs⟩ := G.mem_heavyFirst.1 (Finset.mem_coe.1 hz)
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨G.cluster_members_mem_adjClusters hzn hfo.1, ?_⟩)
    rw [G.clusterMass_cluster]; exact hs
  · intro z hz z' hz' hc
    obtain ⟨⟨hzn, hfo⟩, -⟩ := G.mem_heavyFirst.1 (Finset.mem_coe.1 hz)
    obtain ⟨⟨hzn', hfo'⟩, -⟩ := G.mem_heavyFirst.1 (Finset.mem_coe.1 hz')
    exact G.eq_of_isFirstOpen hzn hzn' hfo hfo' hc

/-- **Markers from two survivors.** For a lower word `x ≤ ω`, two distinct first open neighbours
of `i` in `ω` whose clusters in `x`, `i` closed, keep mass at least `r > 0` give two contacts at
the threshold `r` in `x`. The mass of the cluster of a neighbour that is closed in `x` is `0`. -/
theorem two_le_contacts_of_mem_firstOpen {r : ℝ} (hr : 0 < r)
    {i z₁ z₂ : E} {ω x : E → Bool} (hx : x ≤ ω) (h₁ : z₁ ∈ G.firstOpen i ω)
    (h₂ : z₂ ∈ G.firstOpen i ω) (hne : z₁ ≠ z₂)
    (hm₁ : r ≤ G.atomMass w ν (Function.update x i false) (.inr z₁))
    (hm₂ : r ≤ G.atomMass w ν (Function.update x i false) (.inr z₂)) :
    2 ≤ G.contacts w ν r x i := by
  have hxω : Function.update x i false ≤ Function.update ω i false :=
    update_le_update_iff.2 ⟨le_rfl, fun e _ => hx e⟩
  -- a neighbour that keeps its mass is open at `x`, and a common member carries its cluster
  have key : ∀ {z : E}, z ∈ G.firstOpen i ω →
      r ≤ G.atomMass w ν (Function.update x i false) (.inr z) → ∃ v ∈ G.members i,
        r ≤ G.clusterMass w ν (Function.update x i false) {v} ∧
          G.cluster (Function.update ω i false) (G.members z) =
            G.cluster (Function.update ω i false) {v} := by
    intro z hz hm
    obtain ⟨v, hvz, hvi⟩ := not_disjoint_iff.1 (G.mem_nbrs.1 (G.mem_firstOpen.1 hz).1).2
    have hxz : Function.update x i false z = true := by
      by_contra h
      rw [atomMass_inr, ite_eq_right h] at hm
      exact hm.not_gt hr
    rw [atomMass_inr, ite_eq_left hxz,
      G.clusterMass_congr (G.cluster_members_eq_of_mem hxz hvz)] at hm
    exact ⟨v, hvi, hm, G.cluster_members_eq_of_mem (Bool.le_iff_imp.1 (hxω z) hxz) hvz⟩
  obtain ⟨v₁, hv₁, hs₁, hc₁⟩ := key h₁ hm₁
  obtain ⟨v₂, hv₂, hs₂, hc₂⟩ := key h₂ hm₂
  obtain ⟨hn₁, hf₁⟩ := G.mem_firstOpen.1 h₁
  obtain ⟨hn₂, hf₂⟩ := G.mem_firstOpen.1 h₂
  refine G.two_le_contacts hv₁ hv₂ (fun h => hne (G.eq_of_isFirstOpen hn₁ hn₂ hf₁ hf₂ ?_)) hs₁ hs₂
  rw [hc₁, hc₂]
  exact (G.cluster_singleton_eq (G.mem_cluster_singleton.2 (G.conn_mono hxω h))).symm

/-! ### Missed markers -/

open Classical in
/-- The heavy first open neighbours of `i` in `ω` that come after another one and whose clusters
at the lower word `x` have mass below `r`: the losses after the first. -/
noncomputable def lostAfterFirst (w : V → ℝ) (ν : E → ℝ) (s : ℝ) (i : E) (ω x : E → Bool)
    (r : ℝ) : ℕ :=
  #{z ∈ G.heavyFirst w ν s i ω | (∃ z' ∈ G.heavyFirst w ν s i ω, G.nbrRank i z' < G.nbrRank i z) ∧
    G.atomMass w ν (Function.update x i false) (.inr z) < r}

open Classical in
/-- The first heavy first open neighbour of `i` in `ω`, if its cluster at the lower word `x` has
mass below `r` (`0` or `1` of them): the first loss. -/
noncomputable def lostFirst (w : V → ℝ) (ν : E → ℝ) (s : ℝ) (i : E) (ω x : E → Bool) (r : ℝ) :
    ℕ :=
  #{z ∈ G.heavyFirst w ν s i ω | (∀ z' ∈ G.heavyFirst w ν s i ω, G.nbrRank i z ≤ G.nbrRank i z') ∧
    G.atomMass w ν (Function.update x i false) (.inr z) < r}

/-- The heavy first open neighbours are first open neighbours. -/
theorem heavyFirst_subset_firstOpen (s : ℝ) (i : E) (ω : E → Bool) :
    G.heavyFirst w ν s i ω ⊆ G.firstOpen i ω :=
  Finset.filter_subset _ _

/-- The heavy first open neighbours are neighbours. -/
theorem heavyFirst_subset_nbrs (s : ℝ) (i : E) (ω : E → Bool) :
    G.heavyFirst w ν s i ω ⊆ G.nbrs i := by
  classical
  refine (G.heavyFirst_subset_firstOpen s i ω).trans ?_
  intro z hz
  unfold firstOpen at hz
  exact (Finset.mem_filter.1 hz).1

/-- The ranks of the heavy first open neighbours are distinct. -/
theorem injOn_rank_heavyFirst (s : ℝ) (i : E) (ω : E → Bool) :
    Set.InjOn (G.nbrRank i) (G.heavyFirst w ν s i ω) :=
  (G.injOn_nbrRank i).mono (Finset.coe_subset.2 (G.heavyFirst_subset_nbrs s i ω))

/-- **Missed markers** (the pointwise inequality behind eq. (4)). Let `x ≤ ω` be a lower word at the
scale `r > 0`, whose marker is `1[k_{i,r} ≥ 2 at x]`. When the marker is missed, `(k_{i,s} - 1)₊`
is at most the number of isolated heavy members of `i`, plus twice the losses after the first, plus
the first loss, counted only when there are exactly two heavy first open neighbours and at most `M`
first open ones, plus `1[#firstOpen > M]`. -/
theorem contacts_sub_one_mul_le {s r : ℝ} (hr : 0 < r) (i : E) {ω x : E → Bool} (hx : x ≤ ω)
    (M : ℕ) :
    ((G.contacts w ν s ω i - 1 : ℕ) : ℝ) * (1 - if 2 ≤ G.contacts w ν r x i then 1 else 0) ≤
      #(G.isolatedHeavy w s i ω) + 2 * (G.lostAfterFirst w ν s i ω x r : ℝ) +
        (if #(G.heavyFirst w ν s i ω) = 2 ∧ #(G.firstOpen i ω) ≤ M then
          (G.lostFirst w ν s i ω x r : ℝ) else 0) +
        if M < #(G.firstOpen i ω) then 1 else 0 := by
  by_cases h2 : 2 ≤ G.contacts w ν r x i
  · simp only [h2, ↓reduceIte, sub_self, mul_zero]
    split_ifs <;> positivity
  simp only [h2, ↓reduceIte, sub_zero, mul_one]
  have hLF : G.lostFirst w ν s i ω x r ≤ 1 := by
    unfold lostFirst
    refine Finset.card_le_one.2 fun z hz z' hz' => ?_
    rw [Finset.mem_filter] at hz hz'
    exact G.injOn_rank_heavyFirst s i ω hz.1 hz'.1
      (le_antisymm (hz.2.1 z' hz'.1) (hz'.2.1 z hz.1))
  -- at most one heavy first open neighbour keeps mass `≥ r`
  have hsurv : #{z ∈ G.heavyFirst w ν s i ω |
      ¬G.atomMass w ν (Function.update x i false) (.inr z) < r} ≤ 1 := by
    refine Finset.card_le_one.2 fun z hz z' hz' => ?_
    rw [Finset.mem_filter] at hz hz'
    by_contra hne
    exact h2 (G.two_le_contacts_of_mem_firstOpen hr hx (G.heavyFirst_subset_firstOpen s i ω hz.1)
      (G.heavyFirst_subset_firstOpen s i ω hz'.1) hne (not_lt.1 hz.2) (not_lt.1 hz'.2))
  have hsplit := card_filter_add_card_filter_not (s := G.heavyFirst w ν s i ω)
    fun z => G.atomMass w ν (Function.update x i false) (.inr z) < r
  -- the losses split into the first loss and the losses after it
  have hloss : #{z ∈ G.heavyFirst w ν s i ω |
      G.atomMass w ν (Function.update x i false) (.inr z) < r} ≤
        G.lostFirst w ν s i ω x r + G.lostAfterFirst w ν s i ω x r := by
    unfold lostFirst lostAfterFirst
    refine (card_le_card fun z hz => ?_).trans (card_union_le _ _)
    obtain ⟨hzh, hlt⟩ := mem_filter.1 hz
    by_cases hd : ∃ z' ∈ G.heavyFirst w ν s i ω, G.nbrRank i z' < G.nbrRank i z
    · exact mem_union_right _ (mem_filter.2 ⟨hzh, hd, hlt⟩)
    · push Not at hd
      exact mem_union_left _ (mem_filter.2 ⟨hzh, hd, hlt⟩)
  have hk : G.contacts w ν s ω i ≤ #(G.isolatedHeavy w s i ω) + #(G.heavyFirst w ν s i ω) :=
    G.contacts_le_card_add_card_heavyFirst s i ω
  have key : G.contacts w ν s ω i - 1 ≤ #(G.isolatedHeavy w s i ω) +
      2 * G.lostAfterFirst w ν s i ω x r +
      (if #(G.heavyFirst w ν s i ω) = 2 ∧ #(G.firstOpen i ω) ≤ M then
        G.lostFirst w ν s i ω x r else 0) + (if M < #(G.firstOpen i ω) then 1 else 0) := by
    split_ifs <;> omega
  exact_mod_cast key

end Network

end Percolation
