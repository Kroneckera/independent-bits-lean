/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Defs
public import Percolation.Network.Residual

/-!
# Masses of clusters

Outline: `GUIDE.md` §11.2. Sources: the thinned-arm influence bound, §3, and the logarithmic gain
for influences, §1 (masses, and sums over the clusters through atoms).

Give the vertices the masses `w` and the hyperedges the masses `ν`; `Network.clusterMass w ν ω U`
is the mass of the cluster of `U`.

* The mass is decided by the hyperedges that meet the cluster
  (`Network.clusterMass_eq_of_forall_not_disjoint`), and for nonnegative masses it grows with the
  configuration and with the roots (`Network.clusterMass_mono`, `Network.clusterMass_mono_right`).
* Two members of a hyperedge `i` that lie, once `i` is closed, in two clusters of mass at least `s`
  give two contacts (`Network.two_le_contacts`).
* The clusters of the points of `M` partition the cluster of `M`, so their masses add up to its mass
  (`Network.sum_clusterMass_image`).
* The *atoms* are the vertices and the hyperedges; `Network.atomMass w ν ω z` is the mass `Y_z` of
  the cluster of the atom `z`, and `0` for a closed hyperedge. If `h 0 = 0`, then
  `∑_C m_C h(m_C) = ∑_z m_z h(Y_z)` (`Network.sum_clusterMass_mul_eq_sum_atomMass`), and the same
  for a function of the masses for two choices of the masses of the atoms
  (`Network.sum_clusterMass_mul_eq_sum_atomMass₂`).
-/

@[expose] public section

open Finset

namespace Percolation

/-! ### Masses at two terminals -/

section Terminal

variable {V : Type*} [DecidableEq V] {x y : V} {m : ℝ}

/-- The terminal masses are nonnegative. -/
theorem terminalMass_nonneg (hm : 0 ≤ m) (v : V) : 0 ≤ terminalMass x y m v := by
  unfold terminalMass
  split_ifs
  exacts [hm, le_rfl]

/-- The terminal masses add up to at most `2 m`. -/
theorem sum_terminalMass_le [Fintype V] (x y : V) (hm : 0 ≤ m) :
    ∑ v, terminalMass x y m v ≤ 2 * m := by
  have hc : (#({v | v = x ∨ v = y} : Finset V) : ℝ) ≤ 2 := by
    exact_mod_cast (card_le_card fun v hv => by simpa using hv).trans
      (card_le_two (a := x) (b := y))
  simp only [terminalMass, ← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc hm

end Terminal

namespace Network

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (G : Network V E)
  {w : V → ℝ} {ν : E → ℝ}

/-! ### The mass of a cluster -/

/-- The mass of the cluster of a cluster is the mass of the cluster. -/
@[simp]
theorem clusterMass_cluster (ω : E → Bool) (U : Finset V) :
    G.clusterMass w ν ω (G.cluster ω U) = G.clusterMass w ν ω U := by
  simp only [clusterMass_def, cluster_cluster, openCluster_cluster]

/-- Two root sets with the same cluster have the same mass. -/
theorem clusterMass_congr {ω : E → Bool} {U U' : Finset V} (h : G.cluster ω U = G.cluster ω U') :
    G.clusterMass w ν ω U = G.clusterMass w ν ω U' := by
  rw [← clusterMass_cluster, h, clusterMass_cluster]

/-- No roots have mass `0`. -/
@[simp]
theorem clusterMass_empty (ω : E → Bool) : G.clusterMass w ν ω ∅ = 0 := by
  simp [clusterMass_def]

/-- With vertex masses `0` and hyperedge masses `1`, the mass of a cluster is the number of its
open hyperedges. -/
theorem clusterMass_zero_one (ω : E → Bool) (U : Finset V) :
    G.clusterMass 0 1 ω U = #(G.openCluster ω U) := by
  simp [clusterMass_def]

variable {G} in
/-- **The mass of a cluster is decided by the hyperedges that meet it**: if `ω'` agrees with `ω`
on them, then `U` has the same mass in `ω'`. -/
theorem clusterMass_eq_of_forall_not_disjoint (w : V → ℝ) (ν : E → ℝ) {ω ω' : E → Bool}
    {U : Finset V} (h : ∀ e, ¬Disjoint (G.members e) (G.cluster ω U) → ω' e = ω e) :
    G.clusterMass w ν ω' U = G.clusterMass w ν ω U := by
  rw [clusterMass_def, clusterMass_def, cluster_eq_of_forall_not_disjoint h,
    openCluster_eq_of_forall_not_disjoint h]

/-- For nonnegative masses, the mass of a cluster grows with the configuration. -/
theorem clusterMass_mono (hw : ∀ v, 0 ≤ w v) (hν : ∀ e, 0 ≤ ν e) {ω ω' : E → Bool} (h : ω ≤ ω')
    (U : Finset V) : G.clusterMass w ν ω U ≤ G.clusterMass w ν ω' U :=
  add_le_add (sum_le_sum_of_subset_of_nonneg (G.cluster_mono h U) fun v _ _ => hw v)
    (sum_le_sum_of_subset_of_nonneg (G.openCluster_mono h U) fun e _ _ => hν e)

/-- For nonnegative masses, the mass of a cluster grows with the roots. -/
theorem clusterMass_mono_right (hw : ∀ v, 0 ≤ w v) (hν : ∀ e, 0 ≤ ν e) {ω : E → Bool}
    {U W : Finset V} (h : U ⊆ G.cluster ω W) : G.clusterMass w ν ω U ≤ G.clusterMass w ν ω W :=
  add_le_add (sum_le_sum_of_subset_of_nonneg (G.cluster_subset_cluster h) fun v _ _ => hw v)
    (sum_le_sum_of_subset_of_nonneg (G.openCluster_mono_right ω h) fun e _ _ => hν e)

/-- For nonnegative masses, a cluster has at least the mass of each of its vertices. -/
theorem le_clusterMass_of_mem (hw : ∀ v, 0 ≤ w v) (hν : ∀ e, 0 ≤ ν e) {ω : E → Bool}
    {U : Finset V} {v : V} (hv : v ∈ G.cluster ω U) : w v ≤ G.clusterMass w ν ω U :=
  (single_le_sum (fun u _ => hw u) hv).trans (le_add_of_nonneg_right (sum_nonneg fun e _ => hν e))

/-- **Emptying hyperedges is closing them**, for the masses of the clusters. -/
theorem clusterMass_restrict {P : E → Prop} [DecidablePred P] {ω ω' : E → Bool}
    (h : ∀ e, ω' e = (ω e && decide (P e))) (U : Finset V) :
    (G.restrict P).clusterMass w ν ω U = G.clusterMass w ν ω' U := by
  rw [clusterMass_def, clusterMass_def, G.cluster_restrict h, G.openCluster_restrict h]

/-- The masses of the clusters of the residual network. -/
theorem clusterMass_residual (w : V → ℝ) (ν : E → ℝ) (W : Finset V) (ω : E → Bool)
    (U : Finset V) : (G.residual W).clusterMass w ν ω U = G.clusterMass w ν (G.avoid W ω) U :=
  G.clusterMass_restrict (G.avoid_apply W ω) U

/-- **Two contacts**: if two members of `i` are not joined once `i` is closed, and their clusters
then have mass at least `s`, then `k_{i,s} ≥ 2`. -/
theorem two_le_contacts [DecidableEq E] {s : ℝ} {ω : E → Bool} {i : E} {v v' : V}
    (hv : v ∈ G.members i) (hv' : v' ∈ G.members i)
    (h : ¬G.conn (Function.update ω i false) v v')
    (hs : s ≤ G.clusterMass w ν (Function.update ω i false) {v})
    (hs' : s ≤ G.clusterMass w ν (Function.update ω i false) {v'}) :
    2 ≤ G.contacts w ν s ω i := by
  have hmem : ∀ u ∈ G.members i, s ≤ G.clusterMass w ν (Function.update ω i false) {u} →
      G.cluster (Function.update ω i false) {u} ∈
        {C ∈ G.adjClusters ω i | s ≤ G.clusterMass w ν (Function.update ω i false) C} :=
    fun u hu hs => mem_filter.2 ⟨mem_image_of_mem _ hu, by rwa [clusterMass_cluster]⟩
  refine one_lt_card.2 ⟨_, hmem v hv hs, _, hmem v' hv' hs', fun heq => h ?_⟩
  rw [← G.mem_cluster_singleton, heq]
  exact G.subset_cluster _ _ (mem_singleton_self v')

/-! ### Sums over the clusters -/

omit [Fintype E] in
/-- A double sum over the clusters of the points of `M` and their vertices is a sum over the
vertices of the cluster of `M`. -/
private theorem sum_image_cluster_sum_vertices (ω : E → Bool) (M : Finset V)
    (f : Finset V → V → ℝ) : ∑ C ∈ M.image (fun v => G.cluster ω {v}), ∑ v ∈ C, f C v =
      ∑ v ∈ G.cluster ω M, f (G.cluster ω {v}) v := by
  rw [sum_comm' (t' := G.cluster ω M) (s' := fun v => {G.cluster ω {v}})]
  · simp only [sum_singleton]
  intro C v
  rw [mem_image, mem_singleton]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hv⟩
    exact ⟨(G.cluster_singleton_eq hv).symm, mem_cluster.2 ⟨u, hu, mem_cluster_singleton.1 hv⟩⟩
  · rintro ⟨rfl, hv⟩
    obtain ⟨u, hu, huv⟩ := mem_cluster.1 hv
    exact ⟨⟨u, hu, (G.cluster_singleton_eq (mem_cluster_singleton.2 huv)).symm⟩,
      G.subset_cluster ω {v} (mem_singleton_self v)⟩

/-- A double sum over the clusters of the points of `M` and their open hyperedges is a sum over
the open hyperedges of the cluster of `M`. -/
private theorem sum_image_cluster_sum_edges (ω : E → Bool) (M : Finset V) (f : Finset V → E → ℝ) :
    ∑ C ∈ M.image (fun v => G.cluster ω {v}), ∑ e ∈ G.openCluster ω C, f C e =
      ∑ e ∈ G.openCluster ω M, f (G.cluster ω (G.members e)) e := by
  rw [sum_comm' (t' := G.openCluster ω M) (s' := fun e => {G.cluster ω (G.members e)})]
  · simp only [sum_singleton]
  intro C e
  rw [mem_image, mem_singleton]
  -- an open hyperedge that meets the cluster of `u` has the same cluster
  have key : ∀ u, e ∈ G.openCluster ω {u} → G.cluster ω {u} = G.cluster ω (G.members e) := by
    intro u he
    obtain ⟨ho, hd⟩ := mem_openCluster.1 he
    obtain ⟨v, hve, hvu⟩ := not_disjoint_iff.1 hd
    rw [G.cluster_members_eq_of_mem ho hve, G.cluster_singleton_eq hvu]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, he⟩
    rw [openCluster_cluster] at he
    exact ⟨key u he, G.openCluster_mono_right ω
      (singleton_subset_iff.2 (G.subset_cluster ω M hu)) he⟩
  · rintro ⟨rfl, he⟩
    obtain ⟨ho, hd⟩ := mem_openCluster.1 he
    obtain ⟨u, hu, hdu⟩ := not_disjoint_cluster_iff.1 hd
    have he' : e ∈ G.openCluster ω {u} := mem_openCluster.2 ⟨ho, hdu⟩
    exact ⟨⟨u, hu, key u he'⟩, by rwa [← key u he', openCluster_cluster]⟩

/-- A cluster of a vertex has the masses of its own vertices and of its open hyperedges. -/
private theorem clusterMass_of_mem_image {ω : E → Bool} {M C : Finset V}
    (hC : C ∈ M.image fun v => G.cluster ω {v}) :
    G.clusterMass w ν ω C = ∑ v ∈ C, w v + ∑ e ∈ G.openCluster ω C, ν e := by
  obtain ⟨u, -, rfl⟩ := mem_image.1 hC
  rw [clusterMass_def, cluster_cluster]

/-- **The clusters of the points of `M` partition the cluster of `M`**: their masses add up to its
mass. -/
theorem sum_clusterMass_image (ω : E → Bool) (M : Finset V) :
    ∑ C ∈ M.image (fun v => G.cluster ω {v}), G.clusterMass w ν ω C = G.clusterMass w ν ω M := by
  rw [sum_congr rfl fun C hC => G.clusterMass_of_mem_image hC, sum_add_distrib,
    G.sum_image_cluster_sum_vertices ω M fun _ => w, G.sum_image_cluster_sum_edges ω M fun _ => ν,
    clusterMass_def]

/-! ### Atoms -/

/-- The mass `Y_z` of the cluster of the atom `z`: the cluster of the vertex `v` for `z = inl v`;
for `z = inr e` the cluster of the members of `e` if `e` is open, and `0` if `e` is closed. -/
noncomputable def atomMass (w : V → ℝ) (ν : E → ℝ) (ω : E → Bool) : V ⊕ E → ℝ
  | .inl v => G.clusterMass w ν ω {v}
  | .inr e => if ω e then G.clusterMass w ν ω (G.members e) else 0

/-- The mass of the cluster of a vertex. -/
@[simp]
theorem atomMass_inl (ω : E → Bool) (v : V) : G.atomMass w ν ω (.inl v) = G.clusterMass w ν ω {v} :=
  rfl

/-- The mass of the cluster of a hyperedge. -/
@[simp]
theorem atomMass_inr (ω : E → Bool) (e : E) :
    G.atomMass w ν ω (.inr e) = if ω e then G.clusterMass w ν ω (G.members e) else 0 :=
  rfl

/-- The mass of the cluster of an atom is nonnegative, for nonnegative masses. -/
theorem atomMass_nonneg (hw : ∀ v, 0 ≤ w v) (hν : ∀ e, 0 ≤ ν e) (ω : E → Bool) (z : V ⊕ E) :
    0 ≤ G.atomMass w ν ω z := by
  rcases z with v | e
  · exact G.clusterMass_nonneg hw hν ω {v}
  · rw [atomMass_inr]
    split_ifs
    exacts [G.clusterMass_nonneg hw hν ω _, le_rfl]

/-- The mass of the cluster of an atom grows with the configuration, for nonnegative masses. -/
theorem monotone_atomMass (hw : ∀ v, 0 ≤ w v) (hν : ∀ e, 0 ≤ ν e) (z : V ⊕ E) :
    Monotone fun ω => G.atomMass w ν ω z := by
  intro ω ω' h
  rcases z with v | e
  · exact G.clusterMass_mono hw hν h {v}
  · simp only [atomMass_inr]
    split_ifs with ho ho'
    exacts [G.clusterMass_mono hw hν h _, absurd (Bool.le_iff_imp.1 (h e) ho) ho',
      G.clusterMass_nonneg hw hν ω' _, le_rfl]

/-- The atom mass of a hyperedge without members is `0`. -/
theorem atomMass_inr_of_members_eq_empty {e : E} (he : G.members e = ∅) (ω : E → Bool) :
    G.atomMass w ν ω (.inr e) = 0 := by
  simp [he]

/-- **Sums over the clusters through the atoms**, for a function `h` of the masses `m_C`, `m'_C` of
a cluster with respect to `w, ν` and `w', ν'`: if `h 0 0 = 0`, then
`∑_C m_C h(m_C, m'_C) = ∑_z m_z h(Y_z, Y'_z)`, the sum over the vertices and the hyperedges with
their masses `m_z`. The atoms of a cluster have its masses, and the other atoms (closed hyperedges,
open ones without members) have the masses `0`. -/
theorem sum_clusterMass_mul_eq_sum_atomMass₂ (w' : V → ℝ) (ν' : E → ℝ) {h : ℝ → ℝ → ℝ}
    (h0 : h 0 0 = 0) (ω : E → Bool) :
    ∑ C ∈ univ.image (fun v => G.cluster ω {v}),
        G.clusterMass w ν ω C * h (G.clusterMass w ν ω C) (G.clusterMass w' ν' ω C) =
      ∑ z, Sum.elim w ν z * h (G.atomMass w ν ω z) (G.atomMass w' ν' ω z) := by
  set H : Finset V → ℝ := fun U => h (G.clusterMass w ν ω U) (G.clusterMass w' ν' ω U) with hH
  have hcl : ∀ U, H (G.cluster ω U) = H U := fun U => by simp only [hH, clusterMass_cluster]
  -- the masses `w v H {v}`, `ν e H (members e)` give the cluster `C` the mass `m_C H C`
  have hC : ∀ C ∈ univ.image (fun v => G.cluster ω {v}), G.clusterMass w ν ω C * H C =
      G.clusterMass (fun v => w v * H {v}) (fun e => ν e * H (G.members e)) ω C := by
    refine forall_mem_image.2 fun v _ => ?_
    rw [clusterMass_def, clusterMass_def, cluster_cluster, openCluster_cluster, add_mul, sum_mul,
      sum_mul]
    congr 1
    · exact sum_congr rfl fun u hu => by rw [← hcl {u}, G.cluster_singleton_eq hu]
    · refine sum_congr rfl fun e he => ?_
      obtain ⟨ho, hd⟩ := mem_openCluster.1 he
      obtain ⟨u, hue, huv⟩ := not_disjoint_iff.1 hd
      rw [← hcl (G.members e), G.cluster_members_eq_of_mem ho hue, G.cluster_singleton_eq huv]
  rw [sum_congr rfl hC, sum_clusterMass_image, clusterMass_def,
    univ_subset_iff.1 (G.subset_cluster ω univ), Fintype.sum_sum_type]
  refine congrArg _ ((sum_congr rfl fun e he => ?_).trans
    (sum_subset (subset_univ (G.openCluster ω univ)) fun e _ he => ?_))
  · simp [hH, (mem_openCluster.1 he).1]
  · -- the other hyperedges are closed or have no members
    suffices hY : ∀ (w : V → ℝ) (ν : E → ℝ), G.atomMass w ν ω (.inr e) = 0 by
      rw [hY, hY, h0, mul_zero]
    intro w ν
    by_cases ho : ω e = true
    · refine G.atomMass_inr_of_members_eq_empty (not_nonempty_iff_eq_empty.1 fun ⟨v, hv⟩ => ?_) ω
      exact he (mem_openCluster.2 ⟨ho, not_disjoint_iff.2
        ⟨v, hv, G.subset_cluster ω univ (mem_univ v)⟩⟩)
    · simp [ho]

/-- **Sums over the clusters through the atoms**: for `h` with `h 0 = 0`,
`∑_C m_C h(m_C) = ∑_z m_z h(Y_z)`, the sum over the vertices and the hyperedges with their masses
`m_z`. -/
theorem sum_clusterMass_mul_eq_sum_atomMass {h : ℝ → ℝ} (h0 : h 0 = 0) (ω : E → Bool) :
    G.clusterSum w ν (fun y => y * h y) ω = ∑ z, Sum.elim w ν z * h (G.atomMass w ν ω z) :=
  G.sum_clusterMass_mul_eq_sum_atomMass₂ 0 0 (h := fun y _ => h y) h0 ω

end Network

end Percolation
