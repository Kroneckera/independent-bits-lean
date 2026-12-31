/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Renewal.Cutting

/-!
# Turning a cluster by 180 degrees

Source: *Monotone Functions of Independent Bits*, the chapter on the renewal structure.

The symmetry `x ↦ v - x` of the lattice `ℤ^d` exchanges `0` and `v` and reverses the heights between
them. It carries the clusters of `0` that contain `v`, have no clean site strictly between `0` and
`v`, and have `0` as their lowest site to those that have `v` as their highest site. So these two
kinds of clusters have the same total weight (`Lattice.Height.direct_true_eq_segment_false`): in a
cluster that is cut at all its clean sites, the piece after the last cut is of the same kind as the
piece before the first cut.

* `Lattice.IsCluster.reroot`: a cluster of `x` is a cluster of each of its sites.
* `Lattice.turnBond v`: the action of `x ↦ v - x` on the bonds.
-/

@[expose] public section

open scoped ENNReal

namespace Percolation.Lattice

variable {d : ℕ} {x y v : Site d} {A : Finset (Bond d)}

/-- **A cluster of `x` is a cluster of each of its sites**, with the same sites. -/
theorem IsCluster.reroot (hA : IsCluster x A) (hy : y ∈ clusterSites x A) :
    IsCluster y A ∧ clusterSites y A = clusterSites x A := by
  have hxy := hA y hy
  have hsub : ∀ z ∈ clusterSites y A, z ∈ clusterSites x A := fun z hz => by
    rcases mem_clusterSites.1 hz with rfl | ⟨e, he, hz⟩
    exacts [hy, mem_clusterSites_of_mem he hz]
  have hc : IsCluster y A := fun z hz =>
    ((network d).conn _).trans' (((network d).conn _).symm' hxy) (hA z (hsub z hz))
  refine ⟨hc, Finset.Subset.antisymm hsub fun z hz => ?_⟩
  exact mem_clusterSites_of_conn
    (((network d).conn _).trans' (((network d).conn _).symm' hxy) (hA z hz))

/-- The symmetry `x ↦ v - x` of the lattice carries the bond from `y` to `y + eᵢ` to the bond from
`v - y - eᵢ` to `v - y`. -/
def turnBond (v : Site d) : Bond d ≃ Bond d where
  toFun e := (v - e.1 - step e.2, e.2)
  invFun e := (v - e.1 - step e.2, e.2)
  left_inv e := Prod.ext (by dsimp only; abel) rfl
  right_inv e := Prod.ext (by dsimp only; abel) rfl

/-- The symmetry `x ↦ v - x` carries the ends of a bond to the ends of its image. -/
theorem sub_mem_members_turnBond (v : Site d) (e : Bond d) (x : Site d) :
    Equiv.subLeft v x ∈ (network d).members (turnBond v e) ↔ x ∈ (network d).members e := by
  simp only [members_network, turnBond, Equiv.coe_fn_mk, Equiv.subLeft_apply, Finset.mem_insert,
    Finset.mem_singleton, sub_add_cancel, sub_right_inj]
  rw [sub_sub, sub_right_inj]
  exact or_comm

/-- The symmetry `x ↦ v - x` carries the clusters of `0` that contain `v` to clusters of the same
kind, and it carries their sites to the sites. -/
private theorem isCluster_turn (hA : IsCluster 0 A) (hv : v ∈ clusterSites 0 A) :
    IsCluster 0 (A.map (turnBond v).toEmbedding) ∧
      v ∈ clusterSites 0 (A.map (turnBond v).toEmbedding) ∧
      (∀ x, v - x ∈ clusterSites 0 (A.map (turnBond v).toEmbedding) ↔ x ∈ clusterSites 0 A) ∧
      ∀ p, clusterWeight p 0 (A.map (turnBond v).toEmbedding) = clusterWeight p 0 A := by
  have h := sub_mem_members_turnBond v
  have h0 : Equiv.subLeft v (0 : Site d) = v := sub_zero v
  have hc := (isCluster_map h (x := 0) (A := A)).2 hA
  have hs := clusterSites_map h 0 A
  rw [h0] at hc hs
  have hmem (x : Site d) : v - x ∈ clusterSites v (A.map (turnBond v).toEmbedding) ↔
      x ∈ clusterSites 0 A := by
    rw [hs]
    exact Finset.mem_map' (Equiv.subLeft v).toEmbedding
  have h0m : (0 : Site d) ∈ clusterSites v (A.map (turnBond v).toEmbedding) := by
    have := (hmem v).2 hv
    rwa [sub_self] at this
  obtain ⟨hc', hs'⟩ := hc.reroot h0m
  refine ⟨hc', hs' ▸ self_mem_clusterSites v _, fun x => hs' ▸ hmem x, fun p => ?_⟩
  have hw := clusterWeight_map h p 0 A
  rw [h0] at hw
  rw [← hw, clusterWeight, clusterWeight, hs']

namespace Height

variable (r : Height d)

/-- **The end pieces of a cluster are of one kind.** The clusters without a cut between `0` and `v`
in which `0` is the lowest site have the same total weight as those in which `v` is the highest
site. -/
theorem direct_true_eq_segment_false (p : unitInterval) (v : Site d) :
    r.direct p true v = r.segment p false v := by
  let τ := Equiv.finsetCongr (turnBond v)
  -- one inclusion of the two sets of clusters, for each direction
  have hinv (A : Finset (Bond d)) :
      (A.map (turnBond v).toEmbedding).map (turnBond v).toEmbedding = A := by
    ext e
    simp only [Finset.mem_map_equiv]
    rw [show (turnBond v).symm ((turnBond v).symm e) = e from (turnBond v).apply_symm_apply e]
  have hclean {S T : Finset (Site d)} (hST : ∀ x, v - x ∈ T ↔ x ∈ S) (z : Site d) :
      r.IsClean T (v - z) ↔ r.IsClean S z := by
    rw [IsClean, (Equiv.subLeft v).surjective.forall]
    simp only [Equiv.subLeft_apply, hST, map_sub, sub_sub_sub_cancel_left, sub_right_inj,
      abs_sub_comm (r z), IsClean]
  have hcut {S T : Finset (Site d)} (hST : ∀ x, v - x ∈ T ↔ x ∈ S) :
      r.NoCut T v ↔ r.NoCut S v := by
    rw [NoCut, (Equiv.subLeft v).surjective.forall]
    simp only [Equiv.subLeft_apply, hclean hST, map_sub, sub_pos, sub_lt_self_iff, NoCut]
    exact forall₂_congr fun z _ => ⟨fun h h0 hz => h hz h0, fun h h0 hz => h hz h0⟩
  have htop {S T : Finset (Site d)} (hST : ∀ x, v - x ∈ T ↔ x ∈ S) :
      r.Topped T v ↔ r.Rooted S := by
    rw [Topped, (Equiv.subLeft v).surjective.forall]
    simp only [Equiv.subLeft_apply, hST, map_sub, sub_le_sub_iff_left, ne_eq, sub_eq_self, Rooted]
  have hiff (A : Finset (Bond d)) (hA : IsCluster 0 A) (hv : v ∈ clusterSites 0 A) :
      (((v ∈ clusterSites 0 A ∧ 0 < r v ∧ (true = true → r.Rooted (clusterSites 0 A))) ∧
        r.NoCut (clusterSites 0 A) v) ↔
      ((v ∈ clusterSites 0 (τ A) ∧ 0 < r v ∧ (false = true → r.Rooted (clusterSites 0 (τ A)))) ∧
        r.NoCut (clusterSites 0 (τ A)) v) ∧ r.Topped (clusterSites 0 (τ A)) v) := by
    obtain ⟨-, hv', hST, -⟩ := isCluster_turn hA hv
    have h1 := hcut hST
    have h2 := htop hST
    simp only [hv, true_and, forall_const, Bool.false_eq_true, false_implies, and_true]
    change _ ↔ ((v ∈ clusterSites 0 (A.map (turnBond v).toEmbedding) ∧ 0 < r v) ∧
      r.NoCut (clusterSites 0 (A.map (turnBond v).toEmbedding)) v) ∧
        r.Topped (clusterSites 0 (A.map (turnBond v).toEmbedding)) v
    rw [h1, h2]
    tauto
  refine ((Equiv.subtypeEquiv τ fun A => ?_).tsum_eq fun A => clusterWeight p 0 A.val).symm.trans
    (tsum_congr fun A => ?_) |>.symm
  · constructor
    · rintro ⟨hA, hP⟩
      exact ⟨(isCluster_turn hA hP.1.1).1, (hiff A hA hP.1.1).1 hP⟩
    · rintro ⟨hA, hP⟩
      have h1 := isCluster_turn hA hP.1.1.1
      change IsCluster 0 ((A.map (turnBond v).toEmbedding).map (turnBond v).toEmbedding) ∧
        v ∈ clusterSites 0 ((A.map (turnBond v).toEmbedding).map (turnBond v).toEmbedding) ∧ _
        at h1
      rw [hinv] at h1
      exact ⟨h1.1, (hiff A h1.1 h1.2.1).2 hP⟩
  · exact (isCluster_turn A.property.1 A.property.2.1.1).2.2.2 p

end Height

end Percolation.Lattice
