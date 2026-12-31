/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Basic

/-!
# Finite open clusters as finite sets of bonds

Outline: `GUIDE.md` §12.11.

A finite open cluster of the site `x` of `ℤ^d` is recorded by the finite set `A` of its open bonds.
Its sites are `x` and the ends of the bonds of `A`, and all other bonds at these sites are closed.
So the probability of the cluster is the finite product `clusterWeight p x A`, and the probability
of an event about finite clusters is a sum of these weights over finite sets of bonds.

* `Lattice.clusterSites x A`, `Lattice.touchingBonds S`, `Lattice.IsCluster x A`.
* `Lattice.clusterCylinder x A`: the event that the cluster of `x` has exactly the open bonds `A`;
  `law_clusterCylinder` (its probability), `cluster_eq_of_mem_clusterCylinder`,
  `eq_of_mem_clusterCylinder` (different clusters exclude each other),
  `exists_mem_clusterCylinder` (every finite cluster occurs).
* `Lattice.clusterMass p P`: the total weight of the clusters `A` of `0` with the property `P A`;
  `clusterMass_le_law`, `clusterMass_mem_clusterSites` (the two-point function).
-/

@[expose] public section

open BernoulliCube MeasureTheory
open scoped ENNReal

namespace Percolation.Lattice

variable {d : ℕ}

/-! ### Clusters -/

/-- The sites of the cluster of `x` with the open bonds `A`: the site `x` and the ends of the
bonds. -/
def clusterSites (x : Site d) (A : Finset (Bond d)) : Finset (Site d) :=
  insert x (A.biUnion (network d).members)

/-- The bonds with an end in `S`. -/
def touchingBonds (S : Finset (Site d)) : Finset (Bond d) :=
  S.biUnion incidentBonds

/-- `A` is the set of the open bonds of a possible finite cluster of `x`: the bonds of `A` connect
`x` to all their ends. -/
def IsCluster (x : Site d) (A : Finset (Bond d)) : Prop :=
  ∀ y ∈ clusterSites x A, (network d).conn (onesPoint A) x y

variable {x y : Site d} {A A' : Finset (Bond d)} {S : Finset (Site d)} {e : Bond d}

/-- The sites of a cluster are its root and the ends of its bonds. -/
theorem mem_clusterSites :
    y ∈ clusterSites x A ↔ y = x ∨ ∃ e ∈ A, y ∈ (network d).members e := by
  simp only [clusterSites, Finset.mem_insert, Finset.mem_biUnion]

/-- The root is a site of the cluster. -/
@[simp]
theorem self_mem_clusterSites (x : Site d) (A : Finset (Bond d)) : x ∈ clusterSites x A :=
  Finset.mem_insert_self _ _

/-- The ends of the bonds are sites of the cluster. -/
theorem mem_clusterSites_of_mem (he : e ∈ A) (hy : y ∈ (network d).members e) :
    y ∈ clusterSites x A :=
  mem_clusterSites.2 (.inr ⟨e, he, hy⟩)

/-- A bond touches `S` when one of its ends lies in `S`. -/
theorem mem_touchingBonds : e ∈ touchingBonds S ↔ ∃ y ∈ S, y ∈ (network d).members e := by
  simp only [touchingBonds, Finset.mem_biUnion, mem_incidentBonds]

/-- A set of sites is touched by at most `2 d` bonds per site. -/
theorem card_touchingBonds_le (S : Finset (Site d)) : (touchingBonds S).card ≤ 2 * d * S.card :=
  (Finset.card_biUnion_le_card_mul S _ _ fun x _ => (card_incidentBonds x).le).trans_eq
    (mul_comm _ _)

/-- The bonds of a cluster touch it. -/
theorem subset_touchingBonds (x : Site d) (A : Finset (Bond d)) :
    A ⊆ touchingBonds (clusterSites x A) := fun e he =>
  have h : e.1 ∈ (network d).members e := by simp [members_network]
  mem_touchingBonds.2 ⟨e.1, mem_clusterSites_of_mem he h, h⟩

/-- A connection by the bonds of `A` that starts in the cluster stays in it. -/
theorem mem_clusterSites_of_conn (h : (network d).conn (onesPoint A) x y) : y ∈ clusterSites x A :=
  Network.mem_of_conn (W := clusterSites x A)
    (fun _ he _ _ _ _ hb => mem_clusterSites_of_mem (of_decide_eq_true he) hb) h
      (self_mem_clusterSites x A)

/-- The sites of a cluster are the sites connected to the root by its bonds. -/
theorem IsCluster.mem_clusterSites_iff (hA : IsCluster x A) :
    y ∈ clusterSites x A ↔ (network d).conn (onesPoint A) x y :=
  ⟨hA y, mem_clusterSites_of_conn⟩

/-- No bonds: the cluster is the single site `x`. -/
theorem isCluster_empty (x : Site d) : IsCluster x (∅ : Finset (Bond d)) := fun y hy => by
  obtain rfl : y = x := by simpa [mem_clusterSites] using hy
  exact Setoid.refl' _ y

/-! ### The event of a cluster -/

/-- The event that the open bonds at the sites `clusterSites x A` are exactly the bonds of `A`. If
`A` is a cluster of `x`, this is the event that the open cluster of `x` has the open bonds `A`. -/
def clusterCylinder (x : Site d) (A : Finset (Bond d)) : Set (Bond d → Bool) :=
  {ω | ∀ e ∈ touchingBonds (clusterSites x A), ω e = decide (e ∈ A)}

variable {ω : Bond d → Bool}

/-- On the event of `A` the bonds of `A` are open. -/
theorem onesPoint_le_of_mem_clusterCylinder (h : ω ∈ clusterCylinder x A) :
    onesPoint A ≤ ω := fun e =>
  Bool.le_iff_imp.2 fun he => (h e (subset_touchingBonds x A (of_decide_eq_true he))).trans he

/-- On the event of a cluster `A` the open cluster of `x` has the sites of `A`. -/
theorem cluster_eq_of_mem_clusterCylinder (hA : IsCluster x A) (h : ω ∈ clusterCylinder x A) :
    cluster ω x = clusterSites x A := by
  refine Set.Subset.antisymm (fun y hy => ?_) fun y hy =>
    (network d).conn_mono (onesPoint_le_of_mem_clusterCylinder h) (hA y hy)
  refine Network.mem_of_conn (W := clusterSites x A) (fun e he a ha haA b hb => ?_) hy
    (self_mem_clusterSites x A)
  have hA' := (h e (mem_touchingBonds.2 ⟨a, haA, ha⟩)).symm.trans he
  exact mem_clusterSites_of_mem (decide_eq_true_iff.1 hA') hb

/-- The events of two different clusters exclude each other. -/
theorem eq_of_mem_clusterCylinder (hA : IsCluster x A) (hA' : IsCluster x A')
    (h : ω ∈ clusterCylinder x A) (h' : ω ∈ clusterCylinder x A') : A = A' := by
  have hS : clusterSites x A = clusterSites x A' := Finset.coe_injective <|
    (cluster_eq_of_mem_clusterCylinder hA h).symm.trans (cluster_eq_of_mem_clusterCylinder hA' h')
  have key : ∀ {B B' : Finset (Bond d)}, clusterSites x B = clusterSites x B' →
      ω ∈ clusterCylinder x B → ω ∈ clusterCylinder x B' → B ⊆ B' := by
    intro B B' hBB' hB hB' e he
    have hT := subset_touchingBonds x B he
    have h1 := hB e hT
    rw [hB' e (hBB' ▸ hT), decide_eq_decide] at h1
    exact h1.2 he
  exact (key hS h h').antisymm (key hS.symm h' h)

/-- A finite open cluster of `x` is recorded by the set of its open bonds. -/
theorem exists_mem_clusterCylinder (h : (cluster ω x).Finite) :
    ∃ A, IsCluster x A ∧ ω ∈ clusterCylinder x A := by
  let A := (touchingBonds h.toFinset).filter fun e => ω e = true
  have hconn : ∀ {y}, (network d).conn ω x y → (network d).conn (onesPoint A) x y := fun hy =>
    Network.conn_of_forall_mem hy fun e he a ha hxa => decide_eq_true
      (Finset.mem_filter.2 ⟨mem_touchingBonds.2 ⟨a, h.mem_toFinset.2 hxa, ha⟩, he⟩)
  have hle : onesPoint A ≤ ω := fun e =>
    Bool.le_iff_imp.2 fun he => (Finset.mem_filter.1 (of_decide_eq_true he)).2
  have hsites : ∀ y ∈ clusterSites x A, (network d).conn ω x y := fun y hy => by
    rcases mem_clusterSites.1 hy with rfl | ⟨e, he, hy⟩
    · exact Setoid.refl' _ y
    · obtain ⟨heT, heω⟩ := Finset.mem_filter.1 he
      obtain ⟨z, hz, hze⟩ := mem_touchingBonds.1 heT
      exact Setoid.trans' _ (h.mem_toFinset.1 hz) (Network.conn_of_mem_members heω hze hy)
  refine ⟨A, fun y hy => hconn (hsites y hy), fun e he => ?_⟩
  obtain ⟨y, hy, hye⟩ := mem_touchingBonds.1 he
  have heT : e ∈ touchingBonds h.toFinset :=
    mem_touchingBonds.2 ⟨y, h.mem_toFinset.2 (hsites y hy), hye⟩
  exact Bool.eq_iff_iff.2 (by simp [A, heT])

/-! ### Weights -/

/-- The probability of the cluster of `x` with the open bonds `A`: a factor `p` for every bond of
`A` and a factor `1 - p` for every other bond at its sites. -/
noncomputable def clusterWeight (p : unitInterval) (x : Site d) (A : Finset (Bond d)) : ℝ≥0∞ :=
  ∏ e ∈ touchingBonds (clusterSites x A),
    if e ∈ A then ENNReal.ofReal p else ENNReal.ofReal (1 - p)

/-- The event of a cluster is measurable. -/
theorem measurableSet_clusterCylinder (x : Site d) (A : Finset (Bond d)) :
    MeasurableSet (clusterCylinder x A) :=
  .pi (touchingBonds (clusterSites x A)).countable_toSet
    fun e _ => measurableSet_singleton (decide (e ∈ A))

/-- The weight of a cluster is the probability of its event. -/
theorem law_clusterCylinder (p : unitInterval) (x : Site d) (A : Finset (Bond d)) :
    law d p (clusterCylinder x A) = clusterWeight p x A := by
  have h : clusterCylinder x A = Set.pi (touchingBonds (clusterSites x A))
      fun e => {decide (e ∈ A)} := rfl
  have hq : ∀ q : unitInterval, ENNReal.ofReal q = (unitInterval.toNNReal q : ℝ≥0∞) := fun q =>
    ENNReal.ofReal_eq_coe_nnreal q.property.1
  rw [h, law_def, bernMeasure_def, Measure.infinitePi_pi _ fun _ _ => .singleton _]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases he : e ∈ A
  · simpa [he] using (hq p).symm
  · simpa [he] using (hq (unitInterval.symm p)).symm

/-- The total weight of the finite clusters `A` of the site `0` with the property `P A`. -/
noncomputable def clusterMass (p : unitInterval) (P : Finset (Bond d) → Prop) : ℝ≥0∞ :=
  ∑' A : {A : Finset (Bond d) | IsCluster 0 A ∧ P A}, clusterWeight p 0 A.val

variable {p : unitInterval} {P Q : Finset (Bond d) → Prop}

/-- The total weight of the clusters with the property `P` is the probability of the union of their
events. -/
theorem clusterMass_eq_law_iUnion (p : unitInterval) (P : Finset (Bond d) → Prop) :
    clusterMass p P =
      law d p (⋃ A : {A : Finset (Bond d) | IsCluster 0 A ∧ P A}, clusterCylinder 0 A.val) := by
  have hdisj : Pairwise (Function.onFun Disjoint
      fun A : {A : Finset (Bond d) | IsCluster 0 A ∧ P A} => clusterCylinder 0 A.val) :=
    fun A B hAB => Set.disjoint_left.2 fun ω hωA hωB => hAB (Subtype.ext
      (eq_of_mem_clusterCylinder A.property.1 B.property.1 hωA hωB))
  rw [measure_iUnion hdisj fun A => measurableSet_clusterCylinder 0 A.val]
  exact tsum_congr fun A => (law_clusterCylinder p 0 A.val).symm

/-- If every cluster with the property `P` forces the event `𝓔`, the total weight of these clusters
is at most the probability of `𝓔`. -/
theorem clusterMass_le_law {𝓔 : Set (Bond d → Bool)}
    (h : ∀ A, IsCluster 0 A → P A → clusterCylinder 0 A ⊆ 𝓔) : clusterMass p P ≤ law d p 𝓔 := by
  rw [clusterMass_eq_law_iUnion]
  exact measure_mono (Set.iUnion_subset fun A => h A A.property.1 A.property.2)

/-- The total weight of any clusters is at most `1`. -/
theorem clusterMass_le_one (p : unitInterval) (P : Finset (Bond d) → Prop) : clusterMass p P ≤ 1 :=
  (clusterMass_eq_law_iUnion p P).trans_le prob_le_one

/-- The total weight of any clusters is finite. -/
theorem clusterMass_ne_top (p : unitInterval) (P : Finset (Bond d) → Prop) : clusterMass p P ≠ ∞ :=
  ((clusterMass_le_one p P).trans_lt ENNReal.one_lt_top).ne

/-- A weaker property has a larger total weight. -/
theorem clusterMass_mono (h : ∀ A, IsCluster 0 A → P A → Q A) :
    clusterMass p P ≤ clusterMass p Q :=
  tsum_mono_subtype (fun A => clusterWeight p 0 A)
    (s := {A | IsCluster 0 A ∧ P A}) (t := {A | IsCluster 0 A ∧ Q A})
    fun A hA => ⟨hA.1, h A hA.1 hA.2⟩

/-- The total weight of the clusters is subadditive in the property. -/
theorem clusterMass_or_le (p : unitInterval) (P Q : Finset (Bond d) → Prop) :
    clusterMass p (fun A => P A ∨ Q A) ≤ clusterMass p P + clusterMass p Q := by
  refine (tsum_mono_subtype (fun A => clusterWeight p 0 A)
    (s := {A | IsCluster 0 A ∧ (P A ∨ Q A)})
    (t := {A | IsCluster 0 A ∧ P A} ∪ {A | IsCluster 0 A ∧ Q A}) fun A hA => ?_).trans
    (tsum_union_le (fun A => clusterWeight p 0 A) _ _)
  exact hA.2.imp (fun h => ⟨hA.1, h⟩) fun h => ⟨hA.1, h⟩

/-- The two-point function dominates the total weight of the clusters of `0` that contain `v`. -/
theorem clusterMass_mem_clusterSites_le (p : unitInterval) (v : Site d) :
    clusterMass p (fun A => v ∈ clusterSites 0 A) ≤ ENNReal.ofReal (twoPoint p 0 v) := by
  rw [twoPoint_def, ofReal_measureReal]
  exact clusterMass_le_law fun A hA hv ω hω =>
    (network d).conn_mono (onesPoint_le_of_mem_clusterCylinder hω) (hA v hv)

/-- If the open cluster of `0` is almost surely finite, the two-point function is the total weight
of the finite clusters of `0` that contain `v`. -/
theorem clusterMass_mem_clusterSites (h : law d p {ω | (cluster ω (0 : Site d)).Infinite} = 0)
    (v : Site d) :
    clusterMass p (fun A => v ∈ clusterSites 0 A) = ENNReal.ofReal (twoPoint p 0 v) := by
  refine (clusterMass_mem_clusterSites_le p v).antisymm ?_
  rw [twoPoint_def, ofReal_measureReal, clusterMass_eq_law_iUnion]
  refine (measure_mono (t := (⋃ A : {A : Finset (Bond d) | IsCluster 0 A ∧ v ∈ clusterSites 0 A},
    clusterCylinder 0 A.val) ∪ {ω | (cluster ω (0 : Site d)).Infinite}) fun ω hω => ?_).trans
    ((measure_union_le _ _).trans_eq (by rw [h, add_zero]))
  by_cases hfin : (cluster ω (0 : Site d)).Finite
  · obtain ⟨A, hA, hωA⟩ := exists_mem_clusterCylinder hfin
    refine .inl (Set.mem_iUnion.2 ⟨⟨A, hA, ?_⟩, hωA⟩)
    exact Finset.mem_coe.1 (cluster_eq_of_mem_clusterCylinder hA hωA ▸ hω)
  · exact .inr hfin

end Percolation.Lattice
