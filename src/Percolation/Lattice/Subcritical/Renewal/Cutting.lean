/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Renewal.Gluing
public import Percolation.Lattice.Subcritical.Renewal.Height
public import Percolation.Tools.Convolution.Basic

/-!
# Cutting a cluster at its lowest clean site

Outline: `GUIDE.md` §12.11.

Let `r` be a height on `ℤ^d` and let `z` be a clean site of a finite open cluster `A` of `0` with
`0 < r z`: all other sites of the cluster are at least one below or at least one above `z`. A bond
changes the height by at most one, so no bond passes `z`, and `A` is the union of two clusters: the
part `A₋` below `z`, a cluster of `0` with the top site `z`, and the part `A₊` above `z`, a cluster
of `z` with the lowest site `z`. Conversely two such clusters can be glued at `z`. The only bonds
that touch both parts are the `2 d` bonds at `z`. In the product of the two weights they are counted
twice, and a bond at `z` that is open in one part is closed in the other, so

`(1 - p) ^ (2 d) * w(A) = w(A₋) * w(A₊)`.

Choose for `z` the lowest clean site strictly between `0` and `v`. Then the lower part has no clean
site strictly between `0` and `z`, so it is counted in the kernel `segment`, and the upper part is a
translate of a cluster counted in `reach` with the flag `true`. This gives the renewal equations.
They are identities between sums of nonnegative terms, and they hold for every bias `p < 1`.

* `Height.IsGluing r z A B`: the clusters `A` of `0` and `B` of `z` lie on the two sides of `z`;
  `Height.IsClean.isGluing`, `Height.IsClean.lower_union_upper` (cutting) and
  `Height.IsGluing.isClean`, `lower_union`, `upper_union` (gluing).
* `Height.IsLowestCut r S v z`: the lowest clean site; `Height.exists_isLowestCut`.
* `Height.reach_eq`: **the renewal equations** for the weights of clusters, and
  `Lattice.tilted_reach_eq`: the same for the tilted kernels, as a convolution.
-/

@[expose] public section

open scoped ENNReal

namespace Percolation.Lattice

variable {d : ℕ} {x y z : Site d} {A B : Finset (Bond d)}

/-! ### The two sides of a clean site -/

namespace Height

variable (r : Height d) {S S' : Finset (Site d)} {v : Site d}

/-- The bonds of `A` with both ends at height at most the height of `z`. -/
noncomputable def lower (z : Site d) (A : Finset (Bond d)) : Finset (Bond d) :=
  A.filter fun e => ∀ y ∈ (network d).members e, r y ≤ r z

/-- The bonds of `A` with both ends at height at least the height of `z`. -/
noncomputable def upper (z : Site d) (A : Finset (Bond d)) : Finset (Bond d) :=
  A.filter fun e => ∀ y ∈ (network d).members e, r z ≤ r y

variable {r}

/-- The other sites are at least one below or at least one above a clean site. -/
theorem IsClean.eq_or (hz : r.IsClean S z) (hx : x ∈ S) :
    x = z ∨ r x ≤ r z - 1 ∨ r z + 1 ≤ r x := by
  by_contra! h
  exact h.1 (hz.2 x hx (abs_lt.2 ⟨by linarith [h.2.1], by linarith [h.2.2]⟩))

/-- A site at the height of a clean site is the clean site. -/
theorem IsClean.eq_of_height_eq (hz : r.IsClean S z) (hx : x ∈ S) (h : r x = r z) : x = z :=
  hz.2 x hx (by simp [h])

/-- No bond of a cluster passes a clean site. -/
theorem IsClean.forall_le_or_forall_ge (hz : r.IsClean (clusterSites x A) z) {e : Bond d}
    (he : e ∈ A) : (∀ y ∈ (network d).members e, r y ≤ r z) ∨
      ∀ y ∈ (network d).members e, r z ≤ r y := by
  by_contra! h
  obtain ⟨⟨a, ha, hza⟩, b, hb, hbz⟩ := h
  have hab := abs_le.1 (r.abs_sub_le_one hb ha)
  rcases hz.eq_or (mem_clusterSites_of_mem he ha) with rfl | h | h
  · exact lt_irrefl _ hza
  · linarith
  · rcases hz.eq_or (mem_clusterSites_of_mem he hb) with rfl | h' | h'
    · exact lt_irrefl _ hbz
    · linarith
    · linarith

variable (r) in
/-- The cluster `A` of `0` and the cluster `B` of `z` lie on the two sides of the site `z` of `A`:
all other sites of `A` are at least one below `z`, all other sites of `B` at least one above. -/
structure IsGluing (z : Site d) (A B : Finset (Bond d)) : Prop where
  isCluster_lower : IsCluster 0 A
  mem_lower : z ∈ clusterSites 0 A
  topped : r.Topped (clusterSites 0 A) z
  isCluster_upper : IsCluster z B
  add_one_le : ∀ y ∈ clusterSites z B, y ≠ z → r z + 1 ≤ r y

/-- **Cutting.** A cluster of `0` is glued from its two parts on the sides of a clean site. -/
theorem IsClean.isGluing (hz : r.IsClean (clusterSites 0 A) z) (hA : IsCluster 0 A)
    (h0 : 0 < r z) : r.IsGluing z (r.lower z A) (r.upper z A) := by
  obtain ⟨hl, hl'⟩ := hA.filter (P := fun y => r y ≤ r z) le_rfl hz.1 fun e he =>
    (hz.forall_le_or_forall_ge he).imp_right fun h y hy hyz =>
      hz.eq_of_height_eq (mem_clusterSites_of_mem he hy) (hyz.antisymm (h y hy))
  obtain ⟨hu, hu'⟩ := hA.filter (P := fun y => r z ≤ r y) le_rfl hz.1 fun e he =>
    (hz.forall_le_or_forall_ge he).symm.imp_right fun h y hy hyz =>
      hz.eq_of_height_eq (mem_clusterSites_of_mem he hy) ((h y hy).antisymm hyz)
  rw [map_zero, ite_eq_left h0.le] at hl hl'
  rw [map_zero, ite_eq_right h0.not_ge] at hu hu'
  refine ⟨hl', ?_, fun y hy hyz => ?_, hu', fun y hy hyz => ?_⟩
  · exact hl ▸ Finset.mem_filter.2 ⟨hz.1, le_rfl⟩
  · obtain ⟨hy, hle⟩ := Finset.mem_filter.1 (hl ▸ hy)
    rcases hz.eq_or hy with h | h | h
    exacts [absurd h hyz, h, by linarith]
  · obtain ⟨hy, hle⟩ := Finset.mem_filter.1 (hu ▸ hy)
    rcases hz.eq_or hy with h | h | h
    exacts [absurd h hyz, by linarith, h]

/-- A cluster is the union of its two parts on the sides of a clean site. -/
theorem IsClean.lower_union_upper (hz : r.IsClean (clusterSites x A) z) :
    r.lower z A ∪ r.upper z A = A := by
  rw [lower, upper, ← Finset.filter_or]
  exact Finset.filter_true_of_mem fun e he => hz.forall_le_or_forall_ge he

namespace IsGluing

variable (h : r.IsGluing z A B)

include h

/-- The sites of `A` are at most as high as `z`. -/
theorem le_height (hy : y ∈ clusterSites 0 A) : r y ≤ r z := by
  rcases eq_or_ne y z with rfl | hne
  · exact le_rfl
  · linarith [h.topped y hy hne]

/-- The sites of `B` are at least as high as `z`. -/
theorem height_le (hy : y ∈ clusterSites z B) : r z ≤ r y := by
  rcases eq_or_ne y z with rfl | hne
  · exact le_rfl
  · linarith [h.add_one_le y hy hne]

/-- The sites of the glued cluster. -/
theorem mem_union_iff :
    y ∈ clusterSites 0 (A ∪ B) ↔ y ∈ clusterSites 0 A ∨ y ∈ clusterSites z B := by
  rw [clusterSites_union h.mem_lower, Finset.mem_union]

/-- The site `z` of the glued cluster is clean. -/
theorem isClean : r.IsClean (clusterSites 0 (A ∪ B)) z := by
  refine ⟨h.mem_union_iff.2 (.inl h.mem_lower), fun y hy hyz => ?_⟩
  by_contra hne
  obtain ⟨h1, h2⟩ := abs_lt.1 hyz
  rcases h.mem_union_iff.1 hy with hy | hy
  · linarith [h.topped y hy hne]
  · linarith [h.add_one_le y hy hne]

/-- Only the bonds at `z` touch both parts. -/
theorem touchingBonds_inter : touchingBonds (clusterSites 0 A) ∩ touchingBonds (clusterSites z B) =
    incidentBonds z := by
  ext e
  simp only [Finset.mem_inter, mem_touchingBonds, mem_incidentBonds]
  refine ⟨fun ⟨⟨a, ha, hae⟩, b, hb, hbe⟩ => ?_, fun he =>
    ⟨⟨z, h.mem_lower, he⟩, z, self_mem_clusterSites z B, he⟩⟩
  rcases eq_or_ne a z with rfl | hne
  · exact hae
  rcases eq_or_ne b z with rfl | hne'
  · exact hbe
  linarith [h.topped a ha hne, h.add_one_le b hb hne', (abs_le.1 (r.abs_sub_le_one hae hbe)).2]

/-- No bond of the two parts has all its ends at the height of `z`. So no bond belongs to both
parts. -/
theorem false_of_forall_height_eq {e : Bond d} (he : ∀ y ∈ (network d).members e, r y = r z)
    (h' : e ∈ A ∨ e ∈ B) : False := by
  have key : ∀ y ∈ (network d).members e, y = z := fun y hy => by
    by_contra hne
    have := he y hy
    rcases h' with h' | h'
    · linarith [h.topped y (mem_clusterSites_of_mem h' hy) hne]
    · linarith [h.add_one_le y (mem_clusterSites_of_mem h' hy) hne]
  have h1 := key e.1 (by simp [members_network])
  have h2 := key (e.1 + step e.2) (by simp [members_network])
  simp [h1] at h2

/-- The lower part of the glued cluster is `A`. -/
theorem lower_union : r.lower z (A ∪ B) = A := by
  ext e
  simp only [lower, Finset.mem_filter, Finset.mem_union]
  refine ⟨fun ⟨he, hle⟩ => he.resolve_right fun he => ?_, fun he =>
    ⟨.inl he, fun y hy => h.le_height (mem_clusterSites_of_mem he hy)⟩⟩
  exact h.false_of_forall_height_eq (fun y hy => (hle y hy).antisymm
    (h.height_le (mem_clusterSites_of_mem he hy))) (.inr he)

/-- The upper part of the glued cluster is `B`. -/
theorem upper_union : r.upper z (A ∪ B) = B := by
  ext e
  simp only [upper, Finset.mem_filter, Finset.mem_union]
  refine ⟨fun ⟨he, hle⟩ => he.resolve_left fun he => ?_, fun he =>
    ⟨.inr he, fun y hy => h.height_le (mem_clusterSites_of_mem he hy)⟩⟩
  exact h.false_of_forall_height_eq
    (fun y hy => (h.le_height (mem_clusterSites_of_mem he hy)).antisymm
      (hle y hy)) (.inl he)

/-- The weight of the glued cluster: the bonds at the cut site are counted twice. -/
theorem weight_union (p : unitInterval) : ENNReal.ofReal (1 - p) ^ (2 * d) *
    clusterWeight p 0 (A ∪ B) = clusterWeight p 0 A * clusterWeight p z B := by
  refine clusterWeight_union p h.mem_lower (Finset.disjoint_left.2 fun e heA heB => ?_)
    h.touchingBonds_inter
  exact h.false_of_forall_height_eq
    (fun y hy => (h.le_height (mem_clusterSites_of_mem heA hy)).antisymm
      (h.height_le (mem_clusterSites_of_mem heB hy))) (.inl heA)

/-- The glued cluster is rooted when its lower part is rooted. -/
theorem rooted_union_iff (h0 : 0 < r z) :
    r.Rooted (clusterSites 0 (A ∪ B)) ↔ r.Rooted (clusterSites 0 A) := by
  refine ⟨fun hr y hy => hr y (h.mem_union_iff.2 (.inl hy)), fun hr y hy hy0 => ?_⟩
  rcases h.mem_union_iff.1 hy with hy | hy
  · exact hr y hy hy0
  · rcases eq_or_ne y z with rfl | hne
    · exact hr y h.mem_lower hy0
    · linarith [h.add_one_le y hy hne]

/-- Below `z` the clean sites of the glued cluster are those of its lower part. -/
theorem noCut_union_iff :
    r.NoCut (clusterSites 0 (A ∪ B)) z ↔ r.NoCut (clusterSites 0 A) z := by
  refine forall_congr' fun y => ?_
  by_cases hyz : r y < r z
  swap
  · simp [hyz]
  have hB : ∀ x ∈ clusterSites z B, x ∈ clusterSites 0 A ∨ r z + 1 ≤ r x := fun x hx =>
    (eq_or_ne x z).imp (fun hxz : x = z => hxz ▸ h.mem_lower) (h.add_one_le x hx)
  have hclean : r.IsClean (clusterSites 0 (A ∪ B)) y ↔ r.IsClean (clusterSites 0 A) y := by
    refine ⟨fun hy => ⟨?_, fun x hx => hy.2 x (h.mem_union_iff.2 (.inl hx))⟩, fun hy =>
      ⟨h.mem_union_iff.2 (.inl hy.1), fun x hx hxy => ?_⟩⟩
    · rcases h.mem_union_iff.1 hy.1 with hy' | hy'
      · exact hy'
      · exact (hB y hy').resolve_right fun hle => by linarith
    · rcases h.mem_union_iff.1 hx with hx | hx
      · exact hy.2 x hx hxy
      · exact (hB x hx).elim (fun hx => hy.2 x hx hxy) fun hle => by
          linarith [(abs_lt.1 hxy).2]
  rw [hclean]

/-- Above `z` the sites of the glued cluster are those of its upper part. -/
theorem mem_union_iff_of_lt (hv : r z < r v) :
    v ∈ clusterSites 0 (A ∪ B) ↔ v ∈ clusterSites z B := by
  rw [h.mem_union_iff]
  exact or_iff_right fun hv' => hv.not_ge (h.le_height hv')

end IsGluing

/-! ### The lowest clean site -/

variable (r) in
/-- The site `z` is the lowest clean site of `S` strictly between `0` and `v`. -/
def IsLowestCut (S : Finset (Site d)) (v z : Site d) : Prop :=
  r.IsClean S z ∧ 0 < r z ∧ r z < r v ∧ r.NoCut S z

/-- If there is a clean site strictly between `0` and `v`, there is a lowest one. -/
theorem exists_isLowestCut (h : ¬r.NoCut S v) : ∃ z, r.IsLowestCut S v z := by
  classical
  simp only [NoCut, not_forall, not_not] at h
  obtain ⟨y, hy, hy0, hyv⟩ := h
  obtain ⟨z, hz, hmin⟩ := (S.filter fun z => r.IsClean S z ∧ 0 < r z ∧ r z < r v).exists_min_image r
    ⟨y, Finset.mem_filter.2 ⟨hy.1, hy, hy0, hyv⟩⟩
  obtain ⟨hzS, hz, hz0, hzv⟩ := Finset.mem_filter.1 hz
  refine ⟨z, hz, hz0, hzv, fun x hx hx0 hxz => (hmin x ?_).not_gt hxz⟩
  exact Finset.mem_filter.2 ⟨hx.1, hx, hx0, hxz.trans hzv⟩

/-- There is at most one lowest clean site. -/
theorem IsLowestCut.unique (hy : r.IsLowestCut S v y) (hz : r.IsLowestCut S v z) : y = z :=
  hz.1.eq_of_height_eq hy.1.1
    ((not_lt.1 (hy.2.2.2 z hz.1 hz.2.1)).antisymm (not_lt.1 (hz.2.2.2 y hy.1 hy.2.1)))

/-- A cluster with the lowest clean site `z` is glued from a segment that ends at `z` and a cluster
of `z` that is rooted there. -/
theorem IsGluing.union_iff (h : r.IsGluing z A B) (c : Bool) :
    ((v ∈ clusterSites 0 (A ∪ B) ∧ 0 < r v ∧ (c = true → r.Rooted (clusterSites 0 (A ∪ B)))) ∧
      r.IsLowestCut (clusterSites 0 (A ∪ B)) v z) ↔
    ((0 < r z ∧ (c = true → r.Rooted (clusterSites 0 A))) ∧ r.NoCut (clusterSites 0 A) z) ∧
      v ∈ clusterSites z B ∧ r z < r v := by
  constructor
  · rintro ⟨⟨hv, -, hr⟩, -, hz0, hzv, hcut⟩
    exact ⟨⟨⟨hz0, fun hc => (h.rooted_union_iff hz0).1 (hr hc)⟩, h.noCut_union_iff.1 hcut⟩,
      (h.mem_union_iff_of_lt hzv).1 hv, hzv⟩
  · rintro ⟨⟨⟨hz0, hr⟩, hcut⟩, hv, hzv⟩
    exact ⟨⟨(h.mem_union_iff_of_lt hzv).2 hv, hz0.trans hzv, fun hc =>
      (h.rooted_union_iff hz0).2 (hr hc)⟩, h.isClean, hz0, hzv, h.noCut_union_iff.2 hcut⟩

/-! ### The renewal equations -/

variable (r)

/-- The rooted clusters at the site `z`: the translates of the clusters counted in `reach`. -/
theorem reach_true_sub (p : unitInterval) (v z : Site d) :
    r.reach p true (v - z) = ∑' B : {B : Finset (Bond d) | IsCluster z B ∧
      (∀ y ∈ clusterSites z B, y ≠ z → r z + 1 ≤ r y) ∧ v ∈ clusterSites z B ∧ r z < r v},
        clusterWeight p z B.val := by
  have hshift := add_mem_members_shiftBond (d := d) z
  have hz : Equiv.addLeft z (0 : Site d) = z := add_zero z
  refine ((Equiv.subtypeEquiv (Equiv.finsetCongr (shiftBond z)) fun B => ?_).tsum_eq
    fun B => clusterWeight p z B.val).symm.trans (tsum_congr fun B => ?_) |>.symm
  · have hs := clusterSites_map hshift 0 B
    have hc := isCluster_map hshift (x := 0) (A := B)
    rw [hz] at hs hc
    have hv : v ∈ (clusterSites 0 B).map (Equiv.addLeft z).toEmbedding ↔
        v - z ∈ clusterSites 0 B := by
      rw [Finset.mem_map_equiv, sub_eq_neg_add]
      rfl
    simp only [Set.mem_ofPred_eq, Equiv.finsetCongr_apply, hs, hc, hv, Finset.forall_mem_map,
      Equiv.coe_toEmbedding, Equiv.coe_addLeft, map_add, map_sub, Rooted, ne_eq, add_eq_left,
      add_le_add_iff_left, sub_pos, forall_const]
    tauto
  · have hw := clusterWeight_map hshift p 0 B.val
    rwa [hz] at hw

/-- The kernel of all clusters is finite. -/
theorem reach_ne_top (p : unitInterval) (c : Bool) (v : Site d) : r.reach p c v ≠ ∞ :=
  clusterMass_ne_top p _

/-- The kernel of the clusters without a cut is finite. -/
theorem direct_ne_top (p : unitInterval) (c : Bool) (v : Site d) : r.direct p c v ≠ ∞ :=
  clusterMass_ne_top p _

/-- The kernel of the segments is finite. -/
theorem segment_ne_top (p : unitInterval) (c : Bool) (v : Site d) : r.segment p c v ≠ ∞ :=
  clusterMass_ne_top p _

/-- The clusters with the lowest clean site `z` factorize. -/
theorem clusterMass_isLowestCut (p : unitInterval) (c : Bool) (v z : Site d) :
    ENNReal.ofReal (1 - p) ^ (2 * d) * clusterMass p (fun A => (v ∈ clusterSites 0 A ∧ 0 < r v ∧
      (c = true → r.Rooted (clusterSites 0 A))) ∧ r.IsLowestCut (clusterSites 0 A) v z) =
        r.segment p c z * r.reach p true (v - z) := by
  let e : {A : Finset (Bond d) | IsCluster 0 A ∧ (v ∈ clusterSites 0 A ∧ 0 < r v ∧
      (c = true → r.Rooted (clusterSites 0 A))) ∧ r.IsLowestCut (clusterSites 0 A) v z} ≃
      {A : Finset (Bond d) | IsCluster 0 A ∧ ((z ∈ clusterSites 0 A ∧ 0 < r z ∧
        (c = true → r.Rooted (clusterSites 0 A))) ∧ r.NoCut (clusterSites 0 A) z) ∧
          r.Topped (clusterSites 0 A) z} ×
      {B : Finset (Bond d) | IsCluster z B ∧
        (∀ y ∈ clusterSites z B, y ≠ z → r z + 1 ≤ r y) ∧ v ∈ clusterSites z B ∧ r z < r v} :=
    { toFun := fun ⟨A, hA, hP⟩ => by
        have hg := hP.2.1.isGluing hA hP.2.2.1
        rw [← hP.2.1.lower_union_upper] at hP
        have hP' := (hg.union_iff c).1 hP
        exact (⟨r.lower z A, hg.isCluster_lower,
          ⟨⟨hg.mem_lower, hP'.1.1⟩, hP'.1.2⟩, hg.topped⟩,
          ⟨r.upper z A, hg.isCluster_upper, hg.add_one_le, hP'.2⟩)
      invFun := fun ⟨⟨A, hA, ⟨⟨hz, hr⟩, hcut⟩, htop⟩, B, hB, hle, hv⟩ =>
        have hg : r.IsGluing z A B := ⟨hA, hz, htop, hB, hle⟩
        ⟨A ∪ B, hA.union hz hB, (hg.union_iff c).2 ⟨⟨hr, hcut⟩, hv⟩⟩
      left_inv := fun ⟨A, hA, hP⟩ => Subtype.ext hP.2.1.lower_union_upper
      right_inv := fun ⟨⟨A, hA, ⟨⟨hz, hr⟩, hcut⟩, htop⟩, B, hB, hle, hv⟩ =>
        have hg : r.IsGluing z A B := ⟨hA, hz, htop, hB, hle⟩
        Prod.ext (Subtype.ext hg.lower_union) (Subtype.ext hg.upper_union) }
  rw [reach_true_sub, segment, clusterMass, clusterMass, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_right]
  simp only [← ENNReal.tsum_mul_left]
  rw [← tsum_prod, ← e.symm.tsum_eq]
  refine tsum_congr fun ⟨⟨A, hA, ⟨⟨hz, hr⟩, hcut⟩, htop⟩, B, hB, hle, hv⟩ => ?_
  exact IsGluing.weight_union ⟨hA, hz, htop, hB, hle⟩ p

/-- **The renewal equations.** A cluster that connects `0` to `v` has no clean site strictly
between `0` and `v`, or it is cut at the lowest one, `z`, into a segment from `0` to `z` and a
rooted cluster from `z` to `v`. -/
theorem reach_eq {p : unitInterval} (hp : p < 1) (c : Bool) (v : Site d) :
    r.reach p c v = r.direct p c v +
      (ENNReal.ofReal (1 - p) ^ (2 * d))⁻¹ * ∑' z, r.segment p c z * r.reach p true (v - z) := by
  have hq : ENNReal.ofReal (1 - p) ^ (2 * d) ≠ 0 :=
    pow_ne_zero _ (ENNReal.ofReal_pos.2 (sub_pos.2 (show (p : ℝ) < 1 from hp))).ne'
  have hq' : ENNReal.ofReal (1 - p) ^ (2 * d) ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  simp only [← r.clusterMass_isLowestCut p c v]
  rw [ENNReal.tsum_mul_left, ← mul_assoc, ENNReal.inv_mul_cancel hq hq', one_mul]
  refine clusterMass_eq_add_tsum (fun A _ => ⟨fun h => ?_, ?_⟩) (fun A z h h' => ?_)
    fun A y z h h' => h.2.unique h'.2
  · by_cases hcut : r.NoCut (clusterSites 0 A) v
    · exact .inl ⟨h, hcut⟩
    · exact .inr ((exists_isLowestCut hcut).imp fun z hz => ⟨h, hz⟩)
  · rintro (h | ⟨z, h⟩)
    exacts [h.1, h.1]
  · exact h.2 z h'.2.1 h'.2.2.1 h'.2.2.2.1

end Height

open DiscreteConvolution in
/-- **The renewal equations for the tilted kernels**: `F = D + E ⋆ H` for `c = false`, and
`H = P + f ⋆ H` for `c = true`. Here `F` and `H` are the tilted weights of all and of the rooted
clusters that connect `0` to a site of positive height, `D` and `P` are the parts without a cut, and
`E` and `f` are the kernels `renewalStep` of the first piece. -/
theorem tilted_reach_eq {p : unitInterval} (hp : p < 1) (t : Fin d → ℝ) (c : Bool) (v : Site d) :
    tilted t ((tiltHeight t).reach p c) v = tilted t ((tiltHeight t).direct p c) v +
      (renewalStep p t c ⋆ᵣ₊ tilted t ((tiltHeight t).reach p true)) v := by
  set r := tiltHeight t
  have hq : (ENNReal.ofReal (1 - p) ^ (2 * d)).toReal = (1 - p : ℝ) ^ (2 * d) := by
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (sub_nonneg.2 p.property.2)]
  have htop : ∀ z, r.segment p c z * r.reach p true (v - z) ≠ ∞ := fun z =>
    ENNReal.mul_ne_top (r.segment_ne_top p c z) (r.reach_ne_top p true _)
  have hsum : (ENNReal.ofReal (1 - p) ^ (2 * d))⁻¹ *
      ∑' z, r.segment p c z * r.reach p true (v - z) ≠ ∞ := fun h =>
    r.reach_ne_top p c v ((r.reach_eq hp c v).trans (by rw [h, add_top]))
  have hexp : ∀ z : Site d, Real.exp (∑ i, t i * v i) =
      Real.exp (∑ i, t i * z i) * Real.exp (∑ i, t i * (v - z) i) := fun z => by
    rw [← Real.exp_add, ← Finset.sum_add_distrib]
    simp [mul_sub]
  rw [addRingConvolution_eq_tsum_sub, tilted, r.reach_eq hp c v,
    ENNReal.toReal_add (r.direct_ne_top p c v) hsum, mul_add, ENNReal.toReal_mul,
    ENNReal.toReal_inv, hq, ENNReal.tsum_toReal_eq htop, ← tsum_mul_left, ← tsum_mul_left]
  refine congrArg (_ + ·) (tsum_congr fun z => ?_)
  rw [renewalStep, tilted, tilted, hexp z, ENNReal.toReal_mul]
  ring

/-- The step kernel is at most the kernel of the clusters without a cut, up to the weight of the
bonds at the cut site. -/
theorem renewalStep_le_mul_tilted_direct (p : unitInterval) (t : Fin d → ℝ) (c : Bool)
    (v : Site d) : renewalStep p t c v ≤
      ((1 - p : ℝ) ^ (2 * d))⁻¹ * tilted t ((tiltHeight t).direct p c) v :=
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (Height.direct_ne_top _ p c v) (Height.segment_le_direct _ p c v))
    (Real.exp_nonneg _)) (inv_nonneg.2 (pow_nonneg (sub_nonneg.2 p.property.2) _))

end Percolation.Lattice
