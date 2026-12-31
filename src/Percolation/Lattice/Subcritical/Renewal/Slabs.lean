/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Percolation.Lattice.Subcritical.Renewal.Height
public import Percolation.Network.Inside

/-!
# A cluster in the slabs between two heights

Outline: `GUIDE.md` §12.12.

Let `r` be a height on `ℤ^d` and `L` a natural number. The slab `i` consists of the sites `x` with
`i L ≤ ⌊r x⌋ < (i + 1) L`; its lowest and its highest layer are its walls. A cluster of `0` that
contains a site above the slab crosses it: some component of the cluster inside the slab meets both
walls (`Height.exists_isThrough`). The slab is *double* when two different components do so, and
*single* when exactly one does.

* `Height.slab`, `Height.slabSites` (the sites of the cluster in the slab), `Height.SlabConn` (the
  connection by the bonds of the cluster inside the slab).
* `Height.IsThrough`, `Height.IsSingle`, `Height.IsDouble`; `Height.IsAvailable`: single, with at
  most `Q` sites of the cluster in the slab; `Height.IsCutSlab`: the cluster has a clean site in the
  layer `4` of the slab.
* `Height.supNorm_sub_le_of_slabConn`: the distance of two connected sites in a slab is at most the
  number of the sites of the cluster in the slab.
-/

@[expose] public section

open BernoulliCube
open scoped ENNReal

namespace Percolation.Lattice.Height

variable {d : ℕ} (r : Height d) (L : ℕ) (A : Finset (Bond d)) (i : ℕ)

/-- The slab `i` of thickness `L`: the sites `x` with `i L ≤ ⌊r x⌋ < (i + 1) L`. -/
def slab : Set (Site d) := {x | (i * L : ℤ) ≤ ⌊r x⌋ ∧ ⌊r x⌋ < (i + 1) * L}

open Classical in
/-- The sites of the cluster `A` of `0` in the slab `i`. -/
noncomputable def slabSites : Finset (Site d) :=
  (clusterSites 0 A).filter (· ∈ r.slab L i)

/-- The sites `x` and `y` are connected by bonds of `A` with both ends in the slab `i`. -/
def SlabConn (x y : Site d) : Prop :=
  (network d).conn ((network d).inside (r.slab L i) (onesPoint A)) x y

/-- The pair `(u, w)` crosses the slab `i`: `u` lies in its lowest layer, `w` in its highest layer,
and they are connected inside the slab by the cluster `A` of `0`. -/
def IsThrough (u w : Site d) : Prop :=
  u ∈ clusterSites 0 A ∧ ⌊r u⌋ = i * L ∧ ⌊r w⌋ = (i + 1) * L - 1 ∧ r.SlabConn L A i u w

/-- Exactly one component of the cluster inside the slab crosses it. -/
def IsSingle : Prop :=
  (∃ u w, r.IsThrough L A i u w) ∧
    ∀ u w u' w', r.IsThrough L A i u w → r.IsThrough L A i u' w' → r.SlabConn L A i u u'

/-- Two different components of the cluster inside the slab cross it. -/
def IsDouble : Prop :=
  ∃ u w u' w', r.IsThrough L A i u w ∧ r.IsThrough L A i u' w' ∧ ¬r.SlabConn L A i u u'

/-- The slab is available for a surgery: exactly one component of the cluster crosses it, and it
contains at most `Q` sites of the cluster. -/
def IsAvailable (Q : ℕ) : Prop := r.IsSingle L A i ∧ (r.slabSites L A i).card ≤ Q

/-- The cluster has a clean site in the layer `4` of the slab. -/
def IsCutSlab : Prop := ∃ z, r.IsClean (clusterSites 0 A) z ∧ ⌊r z⌋ = i * L + 4

variable {r L A i}

/-- Unfolding of `Height.slab`. -/
theorem mem_slab {x : Site d} : x ∈ r.slab L i ↔ (i * L : ℤ) ≤ ⌊r x⌋ ∧ ⌊r x⌋ < (i + 1) * L :=
  Iff.rfl

/-- The sites of the cluster in the slab. -/
@[simp]
theorem mem_slabSites {x : Site d} :
    x ∈ r.slabSites L A i ↔ x ∈ clusterSites 0 A ∧ x ∈ r.slab L i := by
  simp only [slabSites, Finset.mem_filter]

/-- Two ends of a bond lie in the same layer or in neighbouring layers. -/
theorem abs_floor_sub_le_one {e : Bond d} {x y : Site d} (hx : x ∈ (network d).members e)
    (hy : y ∈ (network d).members e) : |⌊r y⌋ - ⌊r x⌋| ≤ 1 := by
  have h := abs_le.1 (r.abs_sub_le_one hx hy)
  have h₁ : ⌊r y⌋ ≤ ⌊r x⌋ + 1 := by
    rw [← Int.floor_add_one]
    exact Int.floor_le_floor (by linarith)
  have h₂ : ⌊r x⌋ ≤ ⌊r y⌋ + 1 := by
    rw [← Int.floor_add_one]
    exact Int.floor_le_floor (by linarith)
  exact abs_le.2 ⟨by omega, by omega⟩

/-- The slabs are pairwise disjoint. -/
theorem disjoint_slab {i' : ℕ} (h : i ≠ i') : Disjoint (r.slab L i) (r.slab L i') := by
  wlog hlt : i < i' generalizing i i'
  · exact (this h.symm (by omega)).symm
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  have hL : ((i + 1) * L : ℤ) ≤ i' * L := by
    exact_mod_cast Nat.mul_le_mul_right L (Nat.succ_le_of_lt hlt)
  exact (hx.2.trans_le hL).not_ge hx'.1

/-- The numbers of the sites of the cluster in different slabs sum to at most the size of the
cluster. -/
theorem sum_card_slabSites_le (r : Height d) (L : ℕ) (A : Finset (Bond d)) (s : Finset ℕ) :
    ∑ i ∈ s, (r.slabSites L A i).card ≤ (clusterSites 0 A).card := by
  rw [← Finset.card_biUnion fun i _ i' _ h => Finset.disjoint_left.2 fun x hx hx' =>
    Set.disjoint_left.1 (r.disjoint_slab h) (mem_slabSites.1 hx).2 (mem_slabSites.1 hx').2]
  exact Finset.card_le_card (Finset.biUnion_subset.2 fun i _ x hx => (mem_slabSites.1 hx).1)

/-- A bond of the cluster with both ends in the slab connects its ends inside the slab. -/
theorem slabConn_of_mem {e : Bond d} {x y : Site d} (he : e ∈ A) (hx : x ∈ (network d).members e)
    (hy : y ∈ (network d).members e) (hxS : x ∈ r.slab L i) (hyS : y ∈ r.slab L i) :
    r.SlabConn L A i x y := by
  rcases eq_or_ne x y with rfl | hxy
  · exact Setoid.refl' _ x
  · refine Network.conn_of_mem_members (Network.inside_eq_true.2 ⟨decide_eq_true he, ?_⟩) hx hy
    rw [(isBond_network d).members_eq_pair hx hy hxy, Finset.coe_pair, Set.pair_subset_iff]
    exact ⟨hxS, hyS⟩

/-- Two sites of the cluster that are connected inside the slab have distance at most the number of
the sites of the cluster in the slab. -/
theorem supNorm_sub_le_of_slabConn {x y : Site d} (h : r.SlabConn L A i x y)
    (hx : x ∈ clusterSites 0 A) : supNorm (y - x) ≤ (r.slabSites L A i).card := by
  classical
  rcases eq_or_ne x y with rfl | hne
  · simp
  have hx' : x ∈ r.slabSites L A i := mem_slabSites.2 ⟨hx, Network.mem_of_conn_inside h hne⟩
  -- the distance from `x` takes all values between `0` and `‖y - x‖` on the way
  have key : ∀ k ≤ supNorm (y - x), ∃ z ∈ r.slabSites L A i, supNorm (z - x) = k := by
    rw [SlabConn, Network.conn_iff_reflTransGen] at h
    clear hne
    induction h with
    | refl => exact fun k hk => ⟨x, hx', by simpa [eq_comm] using hk⟩
    | @tail y z _ hyz ih =>
      intro k hk
      obtain ⟨e, he, hy, hz⟩ := hyz
      obtain ⟨heA, heS⟩ := Network.inside_eq_true.1 he
      rcases hk.lt_or_eq with hlt | rfl
      · refine ih k ?_
        have h₁ := supNorm_sub_le_one_of_mem hy hz
        have h₂ := supNorm_add_le (z - y) (y - x)
        rw [sub_add_sub_cancel] at h₂
        omega
      · exact ⟨z, mem_slabSites.2 ⟨mem_clusterSites_of_mem (of_decide_eq_true heA) hz, heS hz⟩, rfl⟩
  have hsub : Finset.range (supNorm (y - x) + 1) ⊆
      (r.slabSites L A i).image fun z => supNorm (z - x) := fun k hk =>
    Finset.mem_image.2 (key k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_range] at hcard
  omega

/-- **Crossing.** A cluster of `0` that contains a site above the slab `i` crosses the slab. -/
theorem exists_isThrough (hA : IsCluster 0 A) (hL : 0 < L) {v : Site d} (hv : v ∈ clusterSites 0 A)
    (h : ((i + 1) * L : ℤ) ≤ ⌊r v⌋) : ∃ u w, r.IsThrough L A i u w := by
  have hLi : (i * L : ℤ) < (i + 1) * L := by
    rw [add_one_mul]
    exact lt_add_of_pos_right _ (by exact_mod_cast hL)
  by_contra hno
  -- along a path from `0`, the site is below the slab or connected in the slab to its lowest layer
  have key : ⌊r v⌋ < i * L ∨ v ∈ r.slab L i ∧
      ∃ u ∈ clusterSites 0 A, ⌊r u⌋ = i * L ∧ r.SlabConn L A i u v := by
    have hstart : ∀ x ∈ clusterSites 0 A, ⌊r x⌋ ≤ i * L → ⌊r x⌋ < i * L ∨ x ∈ r.slab L i ∧
        ∃ u ∈ clusterSites 0 A, ⌊r u⌋ = i * L ∧ r.SlabConn L A i u x := fun x hx hxi =>
      hxi.lt_or_eq.imp_right fun hxi => ⟨⟨hxi.ge, hxi.trans_lt hLi⟩, x, hx, hxi, Setoid.refl' _ x⟩
    have hconn := (network d).conn_iff_reflTransGen.1 (hA v hv)
    clear h hv
    induction hconn with
    | refl => exact hstart 0 (self_mem_clusterSites 0 A) (by
        rw [map_zero, Int.floor_zero]
        positivity)
    | @tail y z _ hyz ih =>
      obtain ⟨e, he, hy, hz⟩ := hyz
      have hzA := mem_clusterSites_of_mem (x := 0) (of_decide_eq_true he) hz
      have hyz := abs_le.1 (r.abs_floor_sub_le_one hy hz)
      rcases ih with hlt | ⟨hyS, u, hu, hui, huy⟩
      · exact hstart z hzA (by omega)
      · rcases le_or_gt ⌊r z⌋ (i * L) with hzi | hzi
        · exact hstart z hzA hzi
        · have hzS : z ∈ r.slab L i := by
            refine ⟨hzi.le, not_le.1 fun hzi' => hno ⟨u, y, hu, hui, ?_, huy⟩⟩
            have := hyS.2
            omega
          exact .inr ⟨hzS, u, hu, hui,
            Setoid.trans' _ huy (slabConn_of_mem (of_decide_eq_true he) hy hz hyS hzS)⟩
  rcases key with hlt | ⟨hvS, -⟩
  · omega
  · exact (hvS.2.trans_le h).false

/-- A slab below a site of the cluster is single or double. -/
theorem isSingle_or_isDouble (hA : IsCluster 0 A) (hL : 0 < L) {v : Site d}
    (hv : v ∈ clusterSites 0 A) (h : ((i + 1) * L : ℤ) ≤ ⌊r v⌋) :
    r.IsSingle L A i ∨ r.IsDouble L A i := by
  by_cases hd : r.IsDouble L A i
  · exact .inr hd
  · refine .inl ⟨exists_isThrough hA hL hv h, fun u w u' w' hu hu' => ?_⟩
    by_contra hne
    exact hd ⟨u, w, u', w', hu, hu', hne⟩

/-- A cluster without a clean site between `0` and `v` has no cut slab below `v`. -/
theorem NoCut.not_isCutSlab {v : Site d} (h : r.NoCut (clusterSites 0 A) v) (hL : 5 ≤ L)
    (hv : ((i + 1) * L : ℤ) ≤ ⌊r v⌋) : ¬r.IsCutSlab L A i := by
  rintro ⟨z, hz, hzi⟩
  have hz' := Int.floor_eq_iff.1 hzi
  have hv' := Int.le_floor.1 hv
  push_cast at hz' hv'
  have hiL : (0 : ℝ) ≤ i * L := by positivity
  have hL' : (5 : ℝ) ≤ L := by exact_mod_cast hL
  exact h z hz (by linarith) (by linarith)

end Percolation.Lattice.Height
