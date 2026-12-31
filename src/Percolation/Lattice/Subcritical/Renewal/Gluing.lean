/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Renewal.ClusterWeight

/-!
# Restricted and glued clusters

Outline: `GUIDE.md` §12.11.

Finite open clusters of `ℤ^d` are recorded by their finite sets of open bonds, as in
`Percolation.Lattice.Subcritical.Renewal.ClusterWeight`. This file contains the operations with such
clusters from which the renewal equations are proved.

* `Lattice.clusterSites_map`, `Lattice.isCluster_map`, `Lattice.clusterWeight_map`: a symmetry of
  the lattice, given by a permutation of the sites and a permutation of the bonds, carries clusters
  to clusters of the same weight. Translations are given by `Lattice.shiftBond`.
* `Lattice.clusterWeight_eq_pow_mul_pow`, `Lattice.pow_mul_pow_le_clusterWeight`: the weight as a
  product of powers, and a lower bound.
* `Lattice.clusterMass_eq_add_tsum`: the total weight of clusters that are classified by mutually
  exclusive properties.
* `Lattice.IsCluster.filter`: the part of a cluster in a set of sites that can be entered only
  through one site is a cluster.
* `Lattice.IsCluster.union`, `Lattice.clusterWeight_union`: a cluster of `x` can be glued at a site
  `z` to a cluster of `z`. If only the `2 d` bonds at `z` touch both parts, then the product of the
  two weights is `(1 - p) ^ (2 d)` times the weight of the glued cluster, because these bonds are
  counted twice.
-/

@[expose] public section

open BernoulliCube
open scoped ENNReal

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval} {x y z : Site d} {A A' B : Finset (Bond d)}

/-! ### Symmetries of the lattice -/

section Relabel

variable {φ : Site d ≃ Site d} {ψ : Bond d ≃ Bond d}
  (h : ∀ e v, φ v ∈ (network d).members (ψ e) ↔ v ∈ (network d).members e)

include h

/-- A symmetry of the lattice carries the sites of a cluster to the sites of its image. -/
theorem clusterSites_map (x : Site d) (A : Finset (Bond d)) :
    clusterSites (φ x) (A.map ψ.toEmbedding) = (clusterSites x A).map φ.toEmbedding := by
  ext y
  obtain ⟨y, rfl⟩ := φ.surjective y
  rw [mem_clusterSites, ψ.surjective.exists]
  simp only [Finset.mem_map_equiv, φ.symm_apply_apply, ψ.symm_apply_apply, φ.injective.eq_iff, h,
    mem_clusterSites]

/-- A symmetry of the lattice carries clusters to clusters. -/
theorem isCluster_map : IsCluster (φ x) (A.map ψ.toEmbedding) ↔ IsCluster x A := by
  have hω : onesPoint (A.map ψ.toEmbedding) ∘ ψ = onesPoint A := funext fun e => by simp [onesPoint]
  simp only [IsCluster, clusterSites_map h, Finset.forall_mem_map, Equiv.coe_toEmbedding]
  exact forall₂_congr fun y _ => by rw [Network.conn_relabel φ ψ h, hω]

/-- A symmetry of the lattice preserves the weights of clusters. -/
theorem clusterWeight_map (p : unitInterval) (x : Site d) (A : Finset (Bond d)) :
    clusterWeight p (φ x) (A.map ψ.toEmbedding) = clusterWeight p x A := by
  have hT : touchingBonds (clusterSites (φ x) (A.map ψ.toEmbedding)) =
      (touchingBonds (clusterSites x A)).map ψ.toEmbedding := by
    ext e
    obtain ⟨e, rfl⟩ := ψ.surjective e
    rw [mem_touchingBonds, φ.surjective.exists]
    simp only [clusterSites_map h, Finset.mem_map_equiv, φ.symm_apply_apply, ψ.symm_apply_apply, h,
      mem_touchingBonds]
  simp [clusterWeight, hT]

end Relabel

/-- The translation of bonds by the site `a`. -/
def shiftBond (a : Site d) : Bond d ≃ Bond d := (Equiv.addLeft a).prodCongr (.refl _)

/-- A translation carries the ends of a bond to the ends of its image. -/
theorem add_mem_members_shiftBond (a : Site d) (e : Bond d) (v : Site d) :
    Equiv.addLeft a v ∈ (network d).members (shiftBond a e) ↔ v ∈ (network d).members e := by
  simp [members_network, shiftBond, add_assoc]

/-! ### Weights -/

/-- The weight of a cluster in terms of the number of its bonds and of the bonds that touch it. -/
theorem clusterWeight_eq_pow_mul_pow (p : unitInterval) (x : Site d) (A : Finset (Bond d)) :
    clusterWeight p x A = ENNReal.ofReal p ^ A.card *
      ENNReal.ofReal (1 - p) ^ ((touchingBonds (clusterSites x A)).card - A.card) := by
  have hA := subset_touchingBonds x A
  rw [clusterWeight, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hA, Finset.filter_notMem_eq_sdiff,
    Finset.card_sdiff_of_subset hA]

/-- A cluster with at most `m` bonds and at most `n` sites has a weight of at least
`p ^ m * (1 - p) ^ (2 d n)`. -/
theorem pow_mul_pow_le_clusterWeight (p : unitInterval) {m n : ℕ} (hm : A.card ≤ m)
    (hn : (clusterSites x A).card ≤ n) :
    ENNReal.ofReal p ^ m * ENNReal.ofReal (1 - p) ^ (2 * d * n) ≤ clusterWeight p x A := by
  have hp : ENNReal.ofReal p ≤ 1 := ENNReal.ofReal_le_one.2 p.property.2
  have hq : ENNReal.ofReal (1 - p) ≤ 1 := ENNReal.ofReal_le_one.2 (sub_le_self _ p.property.1)
  rw [clusterWeight_eq_pow_mul_pow]
  refine mul_le_mul' (pow_le_pow_right_of_le_one hp hm) (pow_le_pow_right_of_le_one hq ?_)
  exact (Nat.sub_le _ _).trans ((card_touchingBonds_le _).trans (Nat.mul_le_mul_left _ hn))

/-- If every cluster with the property `P` has exactly one of the mutually exclusive properties `P'`
and `Q i`, then its total weight is the sum of the total weights of these properties. -/
theorem clusterMass_eq_add_tsum {ι : Type*} {P P' : Finset (Bond d) → Prop}
    {Q : ι → Finset (Bond d) → Prop} (h : ∀ A, IsCluster 0 A → (P A ↔ P' A ∨ ∃ i, Q i A))
    (hPQ : ∀ A i, P' A → ¬Q i A) (hQ : ∀ A i j, Q i A → Q j A → i = j) :
    clusterMass p P = clusterMass p P' + ∑' i, clusterMass p (Q i) := by
  have hset : {A : Finset (Bond d) | IsCluster 0 A ∧ P A} =
      {A | IsCluster 0 A ∧ P' A} ∪ ⋃ i, {A | IsCluster 0 A ∧ Q i A} := by
    ext A
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_and_left, ← and_or_left]
    exact and_congr_right (h A)
  have hdisj : Disjoint {A : Finset (Bond d) | IsCluster 0 A ∧ P' A}
      (⋃ i, {A | IsCluster 0 A ∧ Q i A}) := Set.disjoint_left.2 fun A hA hA' => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hA'
    exact hPQ A i hA.2 hi.2
  simp only [clusterMass]
  rw [hset, tsum_union_of_disjoint (f := clusterWeight p 0) hdisj, tsum_iUnion]
  exact fun i _ j _ hij => Set.disjoint_left.2 fun A hA hA' => hij (hQ A i j hA.2 hA'.2)

/-! ### Restriction and gluing -/

/-- **Restriction of a cluster.** Let `P` be a set of sites and `z` a site such that every bond of
the cluster `A` of `x` lies in `P` or has no end in `P` except possibly `z`. Then the bonds of `A`
inside `P` connect `x` if `x ∈ P`, and `z` otherwise, to all sites of the cluster in `P`. -/
theorem IsCluster.conn_filter (hA : IsCluster x A) {P : Site d → Prop} [DecidablePred P]
    (h : ∀ e ∈ A, (∀ y ∈ (network d).members e, P y) ∨
      ∀ y ∈ (network d).members e, P y → y = z) (hy : y ∈ clusterSites x A) (hPy : P y) :
    (network d).conn (onesPoint (A.filter fun e => ∀ y ∈ (network d).members e, P y))
      (if P x then x else z) y := by
  let π : Site d → Site d := fun y => if P y then y else z
  have hle : (network d).conn (onesPoint A) ≤ Setoid.comap π
      ((network d).conn (onesPoint (A.filter fun e => ∀ y ∈ (network d).members e, P y))) :=
    Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ => by
      rw [onesPoint_apply, decide_eq_true_iff] at he
      rcases h e he with h | h
      · have hab : π a = a ∧ π b = b := ⟨ite_eq_left (h a ha), ite_eq_left (h b hb)⟩
        rw [Setoid.comap_rel, hab.1, hab.2]
        exact Network.conn_of_mem_members (decide_eq_true (Finset.mem_filter.2 ⟨he, h⟩)) ha hb
      · have key : ∀ c ∈ (network d).members e, π c = z := fun c hc => by
          by_cases hPc : P c
          · exact (ite_eq_left hPc).trans (h c hc hPc)
          · exact ite_eq_right hPc
        rw [Setoid.comap_rel, key a ha, key b hb]
  have h' := hle (hA y hy)
  rwa [Setoid.comap_rel, show π y = y from ite_eq_left hPy] at h'

/-- The restriction of a cluster in `IsCluster.conn_filter` is a cluster with the sites in `P`. -/
theorem IsCluster.filter (hA : IsCluster x A) {P : Site d → Prop} [DecidablePred P]
    (hz : P z) (hzA : z ∈ clusterSites x A) (h : ∀ e ∈ A, (∀ y ∈ (network d).members e, P y) ∨
      ∀ y ∈ (network d).members e, P y → y = z) :
    clusterSites (if P x then x else z) (A.filter fun e => ∀ y ∈ (network d).members e, P y) =
        (clusterSites x A).filter P ∧
      IsCluster (if P x then x else z)
        (A.filter fun e => ∀ y ∈ (network d).members e, P y) := by
  have hsites : clusterSites (if P x then x else z)
      (A.filter fun e => ∀ y ∈ (network d).members e, P y) = (clusterSites x A).filter P := by
    ext y
    rw [Finset.mem_filter]
    refine ⟨fun hy => ?_, fun hy => mem_clusterSites_of_conn (hA.conn_filter h hy.1 hy.2)⟩
    rcases mem_clusterSites.1 hy with rfl | ⟨e, he, hye⟩
    · split_ifs with hx
      · exact ⟨self_mem_clusterSites _ _, hx⟩
      · exact ⟨hzA, hz⟩
    · obtain ⟨he, hP⟩ := Finset.mem_filter.1 he
      exact ⟨mem_clusterSites_of_mem he hye, hP y hye⟩
  refine ⟨hsites, fun y hy => ?_⟩
  rw [hsites, Finset.mem_filter] at hy
  exact hA.conn_filter h hy.1 hy.2

/-- The sites of a cluster of `x` that is glued at its site `z` to a cluster of `z`. -/
theorem clusterSites_union (hz : z ∈ clusterSites x A) (B : Finset (Bond d)) :
    clusterSites x (A ∪ B) = clusterSites x A ∪ clusterSites z B := by
  ext y
  have h : y = z → y ∈ clusterSites x A := fun h => h ▸ hz
  simp only [mem_clusterSites, Finset.mem_union] at h ⊢
  grind

/-- A cluster of `x` and a cluster of its site `z` form a cluster of `x`. -/
theorem IsCluster.union (hA : IsCluster x A) (hz : z ∈ clusterSites x A) (hB : IsCluster z B) :
    IsCluster x (A ∪ B) := fun y hy => by
  rw [clusterSites_union hz, Finset.mem_union] at hy
  have hA' := (network d).conn_mono (monotone_onesPoint (Finset.subset_union_left (s₂ := B)))
    (hA z hz)
  rcases hy with hy | hy
  · exact (network d).conn_mono (monotone_onesPoint Finset.subset_union_left) (hA y hy)
  · exact Setoid.trans' _ hA'
      ((network d).conn_mono (monotone_onesPoint Finset.subset_union_right) (hB y hy))

/-- **The weight of a glued cluster.** If only the bonds at `z` touch both pieces, the weight of
the glued cluster is the product of the weights of the pieces, divided by the weight
`(1 - p) ^ (2 d)` of the bonds at `z`, which are counted twice. -/
theorem clusterWeight_union (p : unitInterval) (hz : z ∈ clusterSites x A) (hAB : Disjoint A B)
    (hT : touchingBonds (clusterSites x A) ∩ touchingBonds (clusterSites z B) = incidentBonds z) :
    ENNReal.ofReal (1 - p) ^ (2 * d) * clusterWeight p x (A ∪ B) =
      clusterWeight p x A * clusterWeight p z B := by
  have hA := Finset.card_le_card (subset_touchingBonds x A)
  have hB := Finset.card_le_card (subset_touchingBonds z B)
  have hU := Finset.card_le_card (subset_touchingBonds x (A ∪ B))
  have hT' : touchingBonds (clusterSites x (A ∪ B)) =
      touchingBonds (clusterSites x A) ∪ touchingBonds (clusterSites z B) := by
    rw [clusterSites_union hz, touchingBonds, Finset.union_biUnion]
    rfl
  have hcard := Finset.card_union_add_card_inter (touchingBonds (clusterSites x A))
    (touchingBonds (clusterSites z B))
  rw [hT, card_incidentBonds, ← hT'] at hcard
  rw [Finset.card_union_of_disjoint hAB] at hU
  simp only [clusterWeight_eq_pow_mul_pow, Finset.card_union_of_disjoint hAB]
  rw [mul_left_comm, ← pow_add, mul_mul_mul_comm, ← pow_add, ← pow_add]
  congr 2
  omega

end Percolation.Lattice
