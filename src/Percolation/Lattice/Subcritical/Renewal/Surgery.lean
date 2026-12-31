/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Renewal.Axial
public import Percolation.Lattice.Subcritical.Renewal.Constants

/-!
# The surgery of a cluster in one slab: the new cluster

Outline: `GUIDE.md` §12.12.

Let `A` be a cluster of `0` and let the slab `i` be available: exactly one component of the cluster
inside the slab crosses it, and the slab contains at most `Q` sites of the cluster. The surgery
replaces the part of the cluster in the interior of the slab by a standard one, which crosses the
middle of the slab only along one axial line.

* The *contacts* are the sites of the cluster in the two walls of the slab, that is, in its lowest
  and its highest layer. They determine the *region* of the surgery, a set of at most
  `surgeryBonds d L Q` bonds.
* The *new sites* are, for every contact, the sites near it in the two layers next to its wall, and
  the axial line through a site `u` where the cluster crosses the slab. The new cluster
  `Height.surgered` has the old bonds outside the region, and in the region all bonds between new
  sites and contacts.

The new cluster keeps all sites outside the interior of the slab, because contacts that were
connected inside the slab stay connected (`Height.HasAxis.conn_surgered_contacts`). Two such
contacts have distance at most `Q`. If they lie in the same wall, the two layers next to the wall
connect them. If they lie in different walls, they belong to the only component that crosses the
slab, hence to the component of `u`, and the axial line connects them.

* `Height.HasAxis.mem_clusterSites_surgered`: the sites of the new cluster;
  `Height.HasAxis.isCluster_surgered`: it is a cluster of `0`.
-/

@[expose] public section

open BernoulliCube

namespace Percolation.Lattice

variable {d : ℕ}

namespace Height

variable {r : Height d} {L i Q : ℕ} {A : Finset (Bond d)} {i₀ : Fin d} {σ : ℤˣ}
  {u w x y : Site d}

/-! ### The region of the surgery -/

/-- The interior of the slab `i`: all its layers except the lowest and the highest. -/
def slabInterior (r : Height d) (L i : ℕ) : Set (Site d) :=
  {x | (i * L : ℤ) < ⌊r x⌋ ∧ ⌊r x⌋ < (i + 1) * L - 1}

open Classical in
/-- The contacts of the cluster `A` of `0` with the walls of the slab `i`: its sites in the lowest
and in the highest layer. -/
noncomputable def contacts (r : Height d) (L : ℕ) (A : Finset (Bond d)) (i : ℕ) :
    Finset (Site d) :=
  (r.slabSites L A i).filter (· ∉ r.slabInterior L i)

open Classical in
/-- The sites in the interior of the slab `i` at distance at most `L + d Q` from a contact. If the
slab contains at most `Q` sites of the cluster, these are all its sites in the interior. -/
noncomputable def surgeryZone (r : Height d) (L : ℕ) (A : Finset (Bond d)) (i Q : ℕ) :
    Finset (Site d) :=
  ((r.contacts L A i).biUnion fun y => (box d (L + d * Q)).image (y + ·)).filter
    (· ∈ r.slabInterior L i)

/-- The bonds that the surgery may change. This set depends on the cluster only through its contacts
with the walls of the slab. -/
noncomputable def surgeryRegion (r : Height d) (L : ℕ) (A : Finset (Bond d)) (i Q : ℕ) :
    Finset (Bond d) :=
  touchingBonds (r.surgeryZone L A i Q)

/-- The interior of a slab is a part of the slab. -/
theorem slabInterior_subset_slab : r.slabInterior L i ⊆ r.slab L i := fun _ hx =>
  ⟨hx.1.le, by have := hx.2; omega⟩

/-- A neighbour of an interior site of the slab lies in the slab. -/
theorem mem_slab_of_mem_slabInterior {e : Bond d} (hx : x ∈ (network d).members e)
    (hy : y ∈ (network d).members e) (h : x ∈ r.slabInterior L i) : y ∈ r.slab L i := by
  have h₁ := abs_le.1 (r.abs_floor_sub_le_one hx hy)
  have h₂ := h.1
  have h₃ := h.2
  exact ⟨by omega, by omega⟩

/-- The site `0` is not in the interior of a slab. -/
theorem zero_notMem_slabInterior : (0 : Site d) ∉ r.slabInterior L i := fun h => by
  have h₁ := h.1
  rw [map_zero, Int.floor_zero] at h₁
  exact h₁.not_ge (by positivity)

/-- The contacts are the sites of the cluster in the slab outside its interior. -/
theorem mem_contacts :
    x ∈ r.contacts L A i ↔ (x ∈ clusterSites 0 A ∧ x ∈ r.slab L i) ∧ x ∉ r.slabInterior L i := by
  classical
  rw [contacts, Finset.mem_filter, mem_slabSites]

/-- A contact lies in the lowest or in the highest layer. -/
theorem floor_of_mem_contacts (h : x ∈ r.contacts L A i) :
    ⌊r x⌋ = i * L ∨ ⌊r x⌋ = (i + 1) * L - 1 := by
  obtain ⟨⟨-, h₁, h₂⟩, h₃⟩ := mem_contacts.1 h
  by_contra! hne
  exact h₃ ⟨lt_of_le_of_ne h₁ hne.1.symm, by omega⟩

/-- The sites of the surgery zone. -/
theorem mem_surgeryZone : x ∈ r.surgeryZone L A i Q ↔
    (∃ y ∈ r.contacts L A i, supNorm (x - y) ≤ L + d * Q) ∧ x ∈ r.slabInterior L i := by
  classical
  simp only [surgeryZone, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, mem_box]
  refine and_congr_left fun _ => exists_congr fun y => and_congr_right fun _ => ?_
  exact ⟨by rintro ⟨z, hz, rfl⟩; rwa [add_sub_cancel_left], fun h => ⟨x - y, h, by abel⟩⟩

/-- A surgery in a slab with at most `Q` sites of the cluster changes at most `surgeryBonds d L Q`
bonds. -/
theorem card_surgeryRegion_le (h : (r.slabSites L A i).card ≤ Q) :
    (r.surgeryRegion L A i Q).card ≤ surgeryBonds d L Q := by
  classical
  have hZ : (r.surgeryZone L A i Q).card ≤ Q * (2 * (L + d * Q) + 1) ^ d := calc
    _ ≤ ((r.contacts L A i).biUnion fun y => (box d (L + d * Q)).image (y + ·)).card :=
      Finset.card_filter_le _ _
    _ ≤ (r.contacts L A i).card * (2 * (L + d * Q) + 1) ^ d :=
      Finset.card_biUnion_le_card_mul _ _ _ fun y _ =>
        Finset.card_image_le.trans_eq (card_box d _)
    _ ≤ Q * (2 * (L + d * Q) + 1) ^ d :=
      Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans h)
  calc _ ≤ 2 * d * (r.surgeryZone L A i Q).card := card_touchingBonds_le _
    _ ≤ 2 * d * (Q * (2 * (L + d * Q) + 1) ^ d) := Nat.mul_le_mul_left _ hZ
    _ = surgeryBonds d L Q := by rw [surgeryBonds_def, mul_assoc (2 * d)]

/-- An interior site of the slab lies in the surgery zone when its coordinates outside the axis
differ from those of a contact by at most `Q`. -/
theorem HasAxis.mem_surgeryZone_of_near (hr : r.HasAxis i₀ σ) (hy : y ∈ r.contacts L A i)
    (hx : x ∈ r.slabInterior L i) (h : ∀ j ≠ i₀, (x j - y j).natAbs ≤ Q) :
    x ∈ r.surgeryZone L A i Q := by
  refine mem_surgeryZone.2 ⟨⟨y, hy, hr.supNorm_sub_le h ?_⟩, hx⟩
  -- two sites of one slab have heights at distance at most `L`
  have h₁ := slabInterior_subset_slab hx
  have h₂ := (mem_contacts.1 hy).1.2
  have hx₁ := Int.floor_le (r x)
  have hx₂ := Int.lt_floor_add_one (r x)
  have hy₁ := Int.floor_le (r y)
  have hy₂ := Int.lt_floor_add_one (r y)
  have hLi : ((i + 1) * L : ℤ) = i * L + L := by ring
  have h₃ : (⌊r x⌋ : ℝ) + 1 ≤ ⌊r y⌋ + L := by
    have h₁ := h₁.2
    have h₂ := h₂.1
    exact_mod_cast (by omega : ⌊r x⌋ + 1 ≤ ⌊r y⌋ + L)
  have h₄ : (⌊r y⌋ : ℝ) + 1 ≤ ⌊r x⌋ + L := by
    have h₁ := h₁.1
    have h₂ := h₂.2
    exact_mod_cast (by omega : ⌊r y⌋ + 1 ≤ ⌊r x⌋ + L)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### The new cluster -/

open Classical in
/-- The sites of the new cluster in the interior of the slab: around every contact the two layers
next to its wall, and the axial line through the site `u`. -/
noncomputable def newSites (r : Height d) (L : ℕ) (A : Finset (Bond d)) (i Q : ℕ) (i₀ : Fin d)
    (σ : ℤˣ) (u : Site d) : Finset (Site d) :=
  (r.surgeryZone L A i Q).filter fun x =>
    (∃ y ∈ r.contacts L A i, |⌊r x⌋ - ⌊r y⌋| ≤ 2 ∧ ∀ j ≠ i₀, (x j - y j).natAbs ≤ Q) ∨
      ∃ k : ℤ, x = u + k • (σ : ℤ) • step i₀

open Classical in
/-- The bonds of the cluster after the surgery: outside the region the bonds of `A`, and in the
region all bonds whose ends are new sites or contacts. -/
noncomputable def surgered (r : Height d) (L : ℕ) (A : Finset (Bond d)) (i Q : ℕ) (i₀ : Fin d)
    (σ : ℤˣ) (u : Site d) : Finset (Bond d) :=
  A \ r.surgeryRegion L A i Q ∪ (r.surgeryRegion L A i Q).filter fun e =>
    (network d).members e ⊆ r.newSites L A i Q i₀ σ u ∪ r.contacts L A i

/-- Outside the region the surgery changes nothing. -/
theorem mem_surgered_of_notMem {e : Bond d} (he : e ∉ r.surgeryRegion L A i Q) :
    e ∈ r.surgered L A i Q i₀ σ u ↔ e ∈ A := by
  simp only [surgered, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, he, not_false_eq_true,
    and_true, false_and, or_false]

/-- In the region the new bonds are those between new sites and contacts. -/
theorem mem_surgered_of_mem {e : Bond d} (he : e ∈ r.surgeryRegion L A i Q) :
    e ∈ r.surgered L A i Q i₀ σ u ↔
      (network d).members e ⊆ r.newSites L A i Q i₀ σ u ∪ r.contacts L A i := by
  simp only [surgered, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, he, not_true_eq_false,
    and_false, true_and, false_or]

/-- Unfolding of `Height.newSites`. -/
theorem mem_newSites : x ∈ r.newSites L A i Q i₀ σ u ↔ x ∈ r.surgeryZone L A i Q ∧
    ((∃ y ∈ r.contacts L A i, |⌊r x⌋ - ⌊r y⌋| ≤ 2 ∧ ∀ j ≠ i₀, (x j - y j).natAbs ≤ Q) ∨
      ∃ k : ℤ, x = u + k • (σ : ℤ) • step i₀) := by
  classical
  rw [newSites, Finset.mem_filter]

/-- The new sites lie in the interior of the slab. -/
theorem mem_slabInterior_of_mem_newSites (h : x ∈ r.newSites L A i Q i₀ σ u) :
    x ∈ r.slabInterior L i :=
  (mem_surgeryZone.1 (mem_newSites.1 h).1).2

/-- Two neighbours are connected after the surgery when one is a new site and the other is a new
site or a contact. -/
theorem conn_surgered_of_mem {e : Bond d} (hx : x ∈ (network d).members e)
    (hy : y ∈ (network d).members e) (hxN : x ∈ r.newSites L A i Q i₀ σ u)
    (hyN : y ∈ r.newSites L A i Q i₀ σ u ∪ r.contacts L A i) :
    (network d).conn (onesPoint (r.surgered L A i Q i₀ σ u)) x y := by
  rcases eq_or_ne x y with rfl | hxy
  · exact Setoid.refl' _ x
  · refine Network.conn_of_mem_members (decide_eq_true ((mem_surgered_of_mem ?_).2 ?_)) hx hy
    · exact mem_touchingBonds.2 ⟨x, (mem_newSites.1 hxN).1, hx⟩
    · rw [(isBond_network d).members_eq_pair hx hy hxy, Finset.insert_subset_iff,
        Finset.singleton_subset_iff]
      exact ⟨Finset.mem_union_left _ hxN, hyN⟩

/-- An interior site in one of the two layers next to the wall of the contact `y`, with coordinates
outside the axis at distance at most `Q` from those of `y`, is a new site. -/
theorem HasAxis.mem_newSites_of_near (hr : r.HasAxis i₀ σ) (hy : y ∈ r.contacts L A i)
    (hx : x ∈ r.slabInterior L i) (hxy : |⌊r x⌋ - ⌊r y⌋| ≤ 2)
    (h : ∀ j ≠ i₀, (x j - y j).natAbs ≤ Q) : x ∈ r.newSites L A i Q i₀ σ u :=
  mem_newSites.2 ⟨hr.mem_surgeryZone_of_near hy hx h, .inl ⟨y, hy, hxy, h⟩⟩

/-- The interior sites of the axial line through the contact `u` are new sites. -/
theorem HasAxis.add_axis_mem_newSites (hr : r.HasAxis i₀ σ) (hu : u ∈ r.contacts L A i) {k : ℤ}
    (hk : u + k • (σ : ℤ) • step i₀ ∈ r.slabInterior L i) :
    u + k • (σ : ℤ) • step i₀ ∈ r.newSites L A i Q i₀ σ u :=
  mem_newSites.2 ⟨hr.mem_surgeryZone_of_near hu hk fun j hj => by
    rw [add_axis_apply hj, sub_self]; exact Nat.zero_le _, .inr ⟨k, rfl⟩⟩

/-- A contact has a neighbour on its axial line in the interior of the slab. -/
theorem HasAxis.exists_add_axis_mem_slabInterior (hr : r.HasAxis i₀ σ) (hL : 9 ≤ L)
    (hy : y ∈ r.contacts L A i) :
    ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧ y + δ • (σ : ℤ) • step i₀ ∈ r.slabInterior L i := by
  have hLi : ((i + 1) * L : ℤ) = i * L + L := by ring
  rcases floor_of_mem_contacts hy with h | h
  · refine ⟨1, .inl rfl, ?_, ?_⟩ <;> rw [hr.floor_add] <;> omega
  · refine ⟨-1, .inr rfl, ?_, ?_⟩ <;> rw [hr.floor_add] <;> omega

/-- After the surgery a contact is connected to all new sites around it. -/
theorem HasAxis.conn_surgered_near (hr : r.HasAxis i₀ σ) (hL : 9 ≤ L) (hy : y ∈ r.contacts L A i)
    (hx : x ∈ r.slabInterior L i) (hxy : |⌊r x⌋ - ⌊r y⌋| ≤ 2)
    (h : ∀ j ≠ i₀, (x j - y j).natAbs ≤ Q) :
    (network d).conn (onesPoint (r.surgered L A i Q i₀ σ u)) y x := by
  have hLi : ((i + 1) * L : ℤ) = i * L + L := by ring
  obtain ⟨δ, hδ, hy₁⟩ := hr.exists_add_axis_mem_slabInterior hL hy
  obtain ⟨e, he, he'⟩ := exists_mem_members_add_axis y i₀ σ hδ
  have hfl := hr.floor_add y δ
  have hy₁N : y + δ • (σ : ℤ) • step i₀ ∈ r.newSites L A i Q i₀ σ u := by
    refine hr.mem_newSites_of_near hy hy₁ ?_ fun j hj => ?_
    · rw [hfl]
      exact abs_le.2 ⟨by omega, by omega⟩
    rw [add_axis_apply hj, sub_self]
    exact Nat.zero_le _
  refine Setoid.trans' _
    (Setoid.symm' _ (conn_surgered_of_mem he' he hy₁N (Finset.mem_union_right _ hy)))
    (Setoid.symm' _ ?_)
  -- the two layers next to the wall of `y`
  obtain ⟨c, hc⟩ : ∃ c : ℤ, ∀ z : Site d,
      z ∈ r.slabInterior L i ∧ |⌊r z⌋ - ⌊r y⌋| ≤ 2 ↔ c ≤ ⌊r z⌋ ∧ ⌊r z⌋ ≤ c + 1 := by
    simp only [slabInterior, Set.mem_ofPred_eq, abs_le]
    rcases floor_of_mem_contacts hy with h | h
    · exact ⟨i * L + 1, fun z => by omega⟩
    · exact ⟨i * L + L - 3, fun z => by omega⟩
  have hsub : ∀ z ∈ r.thickLayer i₀ c Q y, z ∈ r.newSites L A i Q i₀ σ u := fun z hz =>
    have h := (hc z).2 hz.1
    hr.mem_newSites_of_near hy h.1 h.2 hz.2
  exact hr.rel_of_mem_thickLayer (R := (network d).conn (onesPoint (r.surgered L A i Q i₀ σ u)))
    (fun e z hz z' hz' hzT hzT' =>
      conn_surgered_of_mem hz hz' (hsub z hzT) (Finset.mem_union_left _ (hsub z' hzT')))
    ((hc _).1 ⟨hy₁, by rw [hfl]; exact abs_le.2 ⟨by omega, by omega⟩⟩)
    (fun j hj => add_axis_apply hj y δ) ⟨(hc x).1 ⟨hx, hxy⟩, h⟩

/-- After the surgery a contact `u` in the lowest layer is connected to its axial line. -/
theorem HasAxis.conn_surgered_add_axis (hr : r.HasAxis i₀ σ) (hu : u ∈ r.contacts L A i)
    (hu₀ : ⌊r u⌋ = i * L) (k : ℕ) (hk : k + 2 ≤ L) :
    (network d).conn (onesPoint (r.surgered L A i Q i₀ σ u)) u
      (u + (k : ℤ) • (σ : ℤ) • step i₀) := by
  have hLi : ((i + 1) * L : ℤ) = i * L + L := by ring
  have hmem : ∀ k : ℕ, 0 < k → k + 2 ≤ L →
      u + (k : ℤ) • (σ : ℤ) • step i₀ ∈ r.newSites L A i Q i₀ σ u := fun k hk₀ hk =>
    hr.add_axis_mem_newSites hu ⟨by rw [hr.floor_add]; omega, by rw [hr.floor_add]; omega⟩
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_smul, add_zero]
  | succ k ih =>
    obtain ⟨e, he, he'⟩ :=
      exists_mem_members_add_axis (u + (k : ℤ) • (σ : ℤ) • step i₀) i₀ σ (.inl rfl)
    rw [add_assoc, ← add_smul, ← Nat.cast_succ] at he'
    refine Setoid.trans' _ (ih (by omega))
      (Setoid.symm' _ (conn_surgered_of_mem he' he (hmem _ k.succ_pos hk) ?_))
    rcases Nat.eq_zero_or_pos k with rfl | hk₀
    · rw [Nat.cast_zero, zero_smul, add_zero]
      exact Finset.mem_union_right _ hu
    · exact Finset.mem_union_left _ (hmem k hk₀ (by omega))

/-- Two contacts with the same wall that are connected inside the slab stay connected. -/
theorem HasAxis.conn_surgered_of_floor_eq (hr : r.HasAxis i₀ σ) (hL : 9 ≤ L)
    (hQ : (r.slabSites L A i).card ≤ Q) (hx : x ∈ r.contacts L A i) (hy : y ∈ r.contacts L A i)
    (h : ⌊r x⌋ = ⌊r y⌋) (hxy : r.SlabConn L A i x y) :
    (network d).conn (onesPoint (r.surgered L A i Q i₀ σ u)) x y := by
  -- the neighbour of `y` in the interior is near both contacts
  obtain ⟨δ, hδ, hz⟩ := hr.exists_add_axis_mem_slabInterior hL hy
  have hfl : |⌊r (y + δ • (σ : ℤ) • step i₀)⌋ - ⌊r y⌋| ≤ 2 := by
    rw [hr.floor_add]
    exact abs_le.2 ⟨by omega, by omega⟩
  have hd := (supNorm_sub_le_of_slabConn hxy (mem_contacts.1 hx).1.1).trans hQ
  refine Setoid.trans' _ (hr.conn_surgered_near hL hx hz (h ▸ hfl) fun j hj => ?_)
    (Setoid.symm' _ (hr.conn_surgered_near hL hy hz hfl fun j hj => ?_))
  · rw [add_axis_apply hj]
    exact (natAbs_le_supNorm (y - x) j).trans hd
  · rw [add_axis_apply hj, sub_self]
    exact Nat.zero_le _

/-- The lowest site of a crossing is a contact. -/
theorem IsThrough.mem_contacts (hL : 0 < L) (h : r.IsThrough L A i u w) : u ∈ r.contacts L A i := by
  have hLi : ((i + 1) * L : ℤ) = i * L + L := by ring
  have h₀ := h.2.1
  exact Height.mem_contacts.2 ⟨⟨h.1, by omega, by omega⟩, fun h' => h'.1.ne' h₀⟩

/-- **Contacts stay connected.** Two contacts that are connected inside the slab before the surgery
are connected after it. For contacts with different walls this uses that only one component crosses
the slab. -/
theorem HasAxis.conn_surgered_contacts (hr : r.HasAxis i₀ σ) (hL : 9 ≤ L)
    (hav : r.IsAvailable L A i Q) (hu : r.IsThrough L A i u w) (hx : x ∈ r.contacts L A i)
    (hy : y ∈ r.contacts L A i) (hxy : r.SlabConn L A i x y) :
    (network d).conn (onesPoint (r.surgered L A i Q i₀ σ u)) x y := by
  wlog hle : ⌊r x⌋ ≤ ⌊r y⌋ generalizing x y
  · exact Setoid.symm' _ (this hy hx (Setoid.symm' _ hxy) (by omega))
  rcases hle.eq_or_lt with heq | hlt
  · exact hr.conn_surgered_of_floor_eq hL hav.2 hx hy heq hxy
  have hLi : ((i + 1) * L : ℤ) = i * L + L := by ring
  have hx₀ : ⌊r x⌋ = i * L := by
    rcases floor_of_mem_contacts hx with h | h <;> rcases floor_of_mem_contacts hy with h' | h' <;>
      omega
  have hy₀ : ⌊r y⌋ = (i + 1) * L - 1 := by
    rcases floor_of_mem_contacts hy with h' | h' <;> omega
  -- so `x` and `y` belong to the crossing component of `u`
  have huc := hu.mem_contacts (by omega)
  have hux : r.SlabConn L A i u x := hav.1.2 u w x y hu ⟨(mem_contacts.1 hx).1.1, hx₀, hy₀, hxy⟩
  have hd := (supNorm_sub_le_of_slabConn (Setoid.symm' _ (Setoid.trans' _ hux hxy))
    (mem_contacts.1 hy).1.1).trans hav.2
  have hu₀ := hu.2.1
  have hfl := hr.floor_add u ((L - 2 : ℕ) : ℤ)
  refine Setoid.trans' _ (hr.conn_surgered_of_floor_eq hL hav.2 hx huc (hx₀.trans hu₀.symm)
    (Setoid.symm' _ hux)) (Setoid.trans' _ (hr.conn_surgered_add_axis huc hu₀ (L - 2) (by omega))
    (Setoid.symm' _ (hr.conn_surgered_near hL hy ⟨by omega, by omega⟩ ?_ fun j hj => ?_)))
  · exact abs_le.2 ⟨by omega, by omega⟩
  · rw [add_axis_apply hj]
    exact (natAbs_le_supNorm (u - y) j).trans hd

/-- **The outer part of the cluster stays connected.** After the surgery `0` is connected to every
site `x` of the old cluster outside the interior of the slab. A site `x` in the interior was
connected inside the slab to a contact, and this contact is connected to `0` after the surgery. -/
theorem HasAxis.conn_surgered_or (hr : r.HasAxis i₀ σ) (hL : 9 ≤ L) (hA : IsCluster 0 A)
    (hav : r.IsAvailable L A i Q) (hu : r.IsThrough L A i u w) (hx : x ∈ clusterSites 0 A) :
    x ∉ r.slabInterior L i ∧ (network d).conn (onesPoint (r.surgered L A i Q i₀ σ u)) 0 x ∨
      x ∈ r.slabInterior L i ∧ ∃ y ∈ r.contacts L A i, r.SlabConn L A i y x ∧
        (network d).conn (onesPoint (r.surgered L A i Q i₀ σ u)) 0 y := by
  have hconn := (network d).conn_iff_reflTransGen.1 (hA x hx)
  clear hx
  induction hconn with
  | refl => exact .inl ⟨zero_notMem_slabInterior, Setoid.refl' _ 0⟩
  | @tail a b _ hab ih =>
    obtain ⟨e, he, ha, hb⟩ := hab
    have heA := of_decide_eq_true he
    have haC := mem_clusterSites_of_mem (x := 0) heA ha
    have hbC := mem_clusterSites_of_mem (x := 0) heA hb
    by_cases hbi : b ∈ r.slabInterior L i
    · have haS := mem_slab_of_mem_slabInterior hb ha hbi
      have hstep := slabConn_of_mem heA ha hb haS (slabInterior_subset_slab hbi)
      refine .inr ⟨hbi, ?_⟩
      rcases ih with ⟨hai, h⟩ | ⟨-, y, hy, hya, h⟩
      · exact ⟨a, mem_contacts.2 ⟨⟨haC, haS⟩, hai⟩, hstep, h⟩
      · exact ⟨y, hy, Setoid.trans' _ hya hstep, h⟩
    · refine .inl ⟨hbi, ?_⟩
      rcases ih with ⟨hai, h⟩ | ⟨hai, y, hy, hya, h⟩
      · rcases eq_or_ne a b with rfl | hne
        · exact h
        -- a bond outside the interior does not touch the region
        refine Setoid.trans' _ h (Network.conn_of_mem_members
          (decide_eq_true ((mem_surgered_of_notMem fun heF => ?_).2 heA)) ha hb)
        obtain ⟨z, hz, hze⟩ := mem_touchingBonds.1 heF
        rw [(isBond_network d).members_eq_pair ha hb hne, Finset.mem_insert,
          Finset.mem_singleton] at hze
        have hzi := (mem_surgeryZone.1 hz).2
        rcases hze with rfl | rfl
        exacts [hai hzi, hbi hzi]
      · have hbS := mem_slab_of_mem_slabInterior ha hb hai
        refine Setoid.trans' _ h (hr.conn_surgered_contacts hL hav hu hy
          (mem_contacts.2 ⟨⟨hbC, hbS⟩, hbi⟩) (Setoid.trans' _ hya ?_))
        exact slabConn_of_mem heA ha hb (slabInterior_subset_slab hai) hbS

/-- The surgery zone contains all interior sites of the old cluster. -/
theorem HasAxis.mem_surgeryZone_of_mem_clusterSites (hr : r.HasAxis i₀ σ) (hL : 9 ≤ L)
    (hA : IsCluster 0 A) (hav : r.IsAvailable L A i Q) (hx : x ∈ clusterSites 0 A)
    (hxi : x ∈ r.slabInterior L i) : x ∈ r.surgeryZone L A i Q := by
  obtain ⟨u, w, hu⟩ := hav.1.1
  rcases hr.conn_surgered_or hL hA hav hu hx with ⟨h, -⟩ | ⟨-, y, hy, hyx, -⟩
  · exact (h hxi).elim
  · exact hr.mem_surgeryZone_of_near hy hxi fun j _ => (natAbs_le_supNorm (x - y) j).trans
      ((supNorm_sub_le_of_slabConn hyx (mem_contacts.1 hy).1.1).trans hav.2)

/-- After the surgery `0` is connected to all new sites. -/
theorem HasAxis.conn_surgered_of_mem_newSites (hr : r.HasAxis i₀ σ) (hL : 9 ≤ L)
    (hA : IsCluster 0 A) (hav : r.IsAvailable L A i Q) (hu : r.IsThrough L A i u w)
    (hx : x ∈ r.newSites L A i Q i₀ σ u) :
    (network d).conn (onesPoint (r.surgered L A i Q i₀ σ u)) 0 x := by
  have hcontact : ∀ y ∈ r.contacts L A i,
      (network d).conn (onesPoint (r.surgered L A i Q i₀ σ u)) 0 y := fun y hy =>
    ((hr.conn_surgered_or hL hA hav hu (mem_contacts.1 hy).1.1).resolve_right
      fun h => (mem_contacts.1 hy).2 h.1).2
  have hxi := mem_slabInterior_of_mem_newSites hx
  have huc := hu.mem_contacts (by omega)
  rcases (mem_newSites.1 hx).2 with ⟨y, hy, hxy, h⟩ | ⟨k, rfl⟩
  · exact Setoid.trans' _ (hcontact y hy) (hr.conn_surgered_near hL hy hxi hxy h)
  · obtain ⟨h₁, h₂⟩ := hxi
    have hLi : ((i + 1) * L : ℤ) = i * L + L := by ring
    have hu₀ := hu.2.1
    rw [hr.floor_add] at h₁ h₂
    lift k to ℕ using by omega
    exact Setoid.trans' _ (hcontact u huc) (hr.conn_surgered_add_axis huc hu₀ k (by omega))

/-- **The sites of the new cluster**: outside the interior of the slab the sites of the old cluster,
and in the interior the new sites. -/
theorem HasAxis.mem_clusterSites_surgered (hr : r.HasAxis i₀ σ) (hL : 9 ≤ L)
    (hA : IsCluster 0 A) (hav : r.IsAvailable L A i Q) (hu : r.IsThrough L A i u w) :
    x ∈ clusterSites 0 (r.surgered L A i Q i₀ σ u) ↔
      x ∈ clusterSites 0 A ∧ x ∉ r.slabInterior L i ∨ x ∈ r.newSites L A i Q i₀ σ u := by
  constructor
  · intro hx
    rcases mem_clusterSites.1 hx with rfl | ⟨e, he, hxe⟩
    · exact .inl ⟨self_mem_clusterSites 0 A, zero_notMem_slabInterior⟩
    · by_cases heF : e ∈ r.surgeryRegion L A i Q
      · refine (Finset.mem_union.1 ((mem_surgered_of_mem heF).1 he hxe)).symm.imp_left fun hx => ?_
        exact ⟨(mem_contacts.1 hx).1.1, (mem_contacts.1 hx).2⟩
      · have hxC := mem_clusterSites_of_mem (x := 0) ((mem_surgered_of_notMem heF).1 he) hxe
        refine .inl ⟨hxC, fun hxi => heF ?_⟩
        exact mem_touchingBonds.2 ⟨x, hr.mem_surgeryZone_of_mem_clusterSites hL hA hav hxC hxi, hxe⟩
  · rintro (⟨hx, hxi⟩ | hx)
    · exact mem_clusterSites_of_conn
        ((hr.conn_surgered_or hL hA hav hu hx).resolve_right fun h => hxi h.1).2
    · exact mem_clusterSites_of_conn (hr.conn_surgered_of_mem_newSites hL hA hav hu hx)

/-- The new set of bonds is a cluster of `0`. -/
theorem HasAxis.isCluster_surgered (hr : r.HasAxis i₀ σ) (hL : 9 ≤ L) (hA : IsCluster 0 A)
    (hav : r.IsAvailable L A i Q) (hu : r.IsThrough L A i u w) :
    IsCluster 0 (r.surgered L A i Q i₀ σ u) := fun x hx => by
  rcases (hr.mem_clusterSites_surgered hL hA hav hu).1 hx with ⟨hx, hxi⟩ | hx
  · exact ((hr.conn_surgered_or hL hA hav hu hx).resolve_right fun h => hxi h.1).2
  · exact hr.conn_surgered_of_mem_newSites hL hA hav hu hx

end Height

end Percolation.Lattice
