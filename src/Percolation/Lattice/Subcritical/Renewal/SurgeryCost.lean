/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Renewal.Surgery

/-!
# The surgery of a cluster in one slab: effect and cost

Outline: `GUIDE.md` §12.12.

The surgery of `Percolation.Lattice.Subcritical.Renewal.Surgery` has the following properties.

* The slab is cut in the new cluster (`Height.HasAxis.isCutSlab_surgered`): in the layers `3`, `4`
  and `5` the new cluster has only the sites of one axial line, so its site in the layer `4` is
  clean.
* The other slabs and the contacts with the walls do not change (`Height.HasAxis.surgered_congr`,
  `Height.HasAxis.contacts_surgered`).
* The weight of a cluster decreases at most by a factor `β` for every bond of the region, when `p`
  and `1 - p` are at least `1 / β` (`Lattice.clusterWeight_le_pow_mul`).

The theorem `Height.HasAxis.exists_surgery` collects them.
-/

@[expose] public section

open BernoulliCube
open scoped ENNReal

namespace Percolation.Lattice

variable {d : ℕ}

namespace Height

variable {r : Height d} {L i Q : ℕ} {A A' : Finset (Bond d)} {i₀ : Fin d} {σ : ℤˣ}
  {u w x y : Site d}

/-! ### The slabs of the new cluster -/

/-- **The slab is cut.** The site `u + 4 s` of the axial line, with the axis step `s`, is clean: the
other new sites in the layers `3`, `4`, `5` of the slab lie on the same line. -/
theorem HasAxis.isCutSlab_surgered (hr : r.HasAxis i₀ σ) (hL : 9 ≤ L) (hA : IsCluster 0 A)
    (hav : r.IsAvailable L A i Q) (hu : r.IsThrough L A i u w) :
    r.IsCutSlab L (r.surgered L A i Q i₀ σ u) i := by
  have hLi : ((i + 1) * L : ℤ) = i * L + L := by ring
  have hu₀ := hu.2.1
  have hfl : ⌊r (u + (4 : ℤ) • (σ : ℤ) • step i₀)⌋ = i * L + 4 := by rw [hr.floor_add, hu₀]
  refine ⟨u + (4 : ℤ) • (σ : ℤ) • step i₀, ⟨?_, fun x hx hxz => ?_⟩, hfl⟩
  · exact (hr.mem_clusterSites_surgered hL hA hav hu).2
      (.inr (hr.add_axis_mem_newSites (hu.mem_contacts (by omega)) ⟨by omega, by omega⟩))
  -- a site at height distance less than one lies in the layers `3`, `4`, `5`
  have h₁ : ⌊r x⌋ ≤ i * L + 5 := by
    have h := Int.floor_le_floor (show r x ≤ r (u + (4 : ℤ) • (σ : ℤ) • step i₀) + 1 by
      linarith [(abs_lt.1 hxz).2])
    rw [Int.floor_add_one] at h
    omega
  have h₂ : i * L + 3 ≤ ⌊r x⌋ := by
    have h := Int.floor_le_floor (show r (u + (4 : ℤ) • (σ : ℤ) • step i₀) ≤ r x + 1 by
      linarith [(abs_lt.1 hxz).1])
    rw [Int.floor_add_one] at h
    omega
  have hxN := ((hr.mem_clusterSites_surgered hL hA hav hu).1 hx).resolve_left
    fun h => h.2 ⟨by omega, by omega⟩
  rcases (mem_newSites.1 hxN).2 with ⟨y, hy, hxy, -⟩ | ⟨k, rfl⟩
  · have hxy := abs_le.1 hxy
    rcases floor_of_mem_contacts hy with h | h <;> omega
  · -- the heights on the line are integers apart
    have hk : |(k : ℝ) - 4| < 1 := by
      rw [hr.apply_add, hr.apply_add] at hxz
      simpa using hxz
    have hk : |k - 4| < 1 := by exact_mod_cast hk
    rw [show k = 4 by have := abs_lt.1 hk; omega]

/-- The contacts with the walls do not change. -/
theorem HasAxis.contacts_surgered (hr : r.HasAxis i₀ σ) (hL : 9 ≤ L) (hA : IsCluster 0 A)
    (hav : r.IsAvailable L A i Q) (hu : r.IsThrough L A i u w) :
    r.contacts L (r.surgered L A i Q i₀ σ u) i = r.contacts L A i := by
  ext x
  rw [mem_contacts, mem_contacts, hr.mem_clusterSites_surgered hL hA hav hu]
  have := fun h : x ∈ r.newSites L A i Q i₀ σ u => mem_slabInterior_of_mem_newSites h
  tauto

/-- The interior of a slab does not meet the other slabs. -/
theorem notMem_slabInterior_of_mem_slab {i' : ℕ} (h : i' ≠ i) (hx : x ∈ r.slab L i') :
    x ∉ r.slabInterior L i := fun hx' =>
  Set.disjoint_left.1 (r.disjoint_slab h) hx (slabInterior_subset_slab hx')

/-- Two clusters that agree in the slab `i` have the same crossings of the slab. -/
theorem IsThrough.congr (hL : 0 < L) (hS : ∀ x ∈ r.slab L i, x ∈ clusterSites 0 A ↔
      x ∈ clusterSites 0 A')
    (hB : (network d).inside (r.slab L i) (onesPoint A) =
      (network d).inside (r.slab L i) (onesPoint A')) :
    r.IsThrough L A i u w ↔ r.IsThrough L A' i u w := by
  have hLi : ((i + 1) * L : ℤ) = i * L + L := by ring
  rw [IsThrough, IsThrough, SlabConn, SlabConn, hB]
  refine and_congr_left fun h => hS u ⟨h.1.ge, ?_⟩
  have := h.1
  omega

/-- Two clusters that agree in the slab `i`: the slab is available for both or for none. -/
theorem IsAvailable.congr (hL : 0 < L) (hS : ∀ x ∈ r.slab L i, x ∈ clusterSites 0 A ↔
      x ∈ clusterSites 0 A')
    (hB : (network d).inside (r.slab L i) (onesPoint A) =
      (network d).inside (r.slab L i) (onesPoint A')) :
    r.IsAvailable L A i Q ↔ r.IsAvailable L A' i Q := by
  have hcard : r.slabSites L A i = r.slabSites L A' i := by
    ext x
    rw [mem_slabSites, mem_slabSites]
    exact and_congr_left (hS x)
  have hconn : ∀ x y, r.SlabConn L A i x y ↔ r.SlabConn L A' i x y := fun x y => by
    rw [SlabConn, SlabConn, hB]
  rw [IsAvailable, IsAvailable, IsSingle, IsSingle, hcard]
  simp only [IsThrough.congr hL hS hB, hconn]

/-- Two clusters that agree in the slab `i`: the slab is cut for both or for none. -/
theorem IsCutSlab.congr (hL : 6 ≤ L) (hS : ∀ x ∈ r.slab L i, x ∈ clusterSites 0 A ↔
    x ∈ clusterSites 0 A') : r.IsCutSlab L A i ↔ r.IsCutSlab L A' i := by
  have hLi : ((i + 1) * L : ℤ) = i * L + L := by ring
  refine exists_congr fun z => and_congr_left fun hz => and_congr (hS z ⟨by omega, by omega⟩) ?_
  -- a site at height distance less than one from `z` lies in the slab
  have hslab : ∀ x, |r x - r z| < 1 → x ∈ r.slab L i := fun x hx => by
    have h₁ := Int.floor_le_floor (show r x ≤ r z + 1 by linarith [(abs_lt.1 hx).2])
    have h₂ := Int.floor_le_floor (show r z ≤ r x + 1 by linarith [(abs_lt.1 hx).1])
    rw [Int.floor_add_one] at h₁ h₂
    exact ⟨by omega, by omega⟩
  exact forall_congr' fun x => ⟨fun h hx hxz => h ((hS x (hslab x hxz)).2 hx) hxz,
    fun h hx hxz => h ((hS x (hslab x hxz)).1 hx) hxz⟩

/-- The surgery changes nothing in the other slabs. -/
theorem HasAxis.surgered_congr (hr : r.HasAxis i₀ σ) (hL : 9 ≤ L) (hA : IsCluster 0 A)
    (hav : r.IsAvailable L A i Q) (hu : r.IsThrough L A i u w) {i' : ℕ} (h : i' ≠ i) :
    (∀ x ∈ r.slab L i', x ∈ clusterSites 0 (r.surgered L A i Q i₀ σ u) ↔ x ∈ clusterSites 0 A) ∧
      (network d).inside (r.slab L i') (onesPoint (r.surgered L A i Q i₀ σ u)) =
        (network d).inside (r.slab L i') (onesPoint A) := by
  refine ⟨fun x hx => ?_, funext fun e => Bool.eq_iff_iff.2 ?_⟩
  · have hxi := notMem_slabInterior_of_mem_slab h hx
    rw [hr.mem_clusterSites_surgered hL hA hav hu]
    exact ⟨fun h => (h.resolve_right fun h => hxi (mem_slabInterior_of_mem_newSites h)).1,
      fun h => .inl ⟨h, hxi⟩⟩
  · rw [Network.inside_eq_true, Network.inside_eq_true, onesPoint_apply, onesPoint_apply,
      decide_eq_true_iff, decide_eq_true_iff]
    refine and_congr_left fun he => mem_surgered_of_notMem fun heF => ?_
    obtain ⟨z, hz, hze⟩ := mem_touchingBonds.1 heF
    exact notMem_slabInterior_of_mem_slab h (he hze) (mem_surgeryZone.1 hz).2

/-! ### The cost of the surgery -/

/-- The bonds outside the region touch the new cluster when they touch the old one. -/
theorem HasAxis.mem_touchingBonds_surgered (hr : r.HasAxis i₀ σ) (hL : 9 ≤ L) (hA : IsCluster 0 A)
    (hav : r.IsAvailable L A i Q) (hu : r.IsThrough L A i u w) {e : Bond d}
    (he : e ∉ r.surgeryRegion L A i Q) :
    e ∈ touchingBonds (clusterSites 0 (r.surgered L A i Q i₀ σ u)) ↔
      e ∈ touchingBonds (clusterSites 0 A) := by
  rw [mem_touchingBonds, mem_touchingBonds]
  refine exists_congr fun x => and_congr_left fun hx => ?_
  have hxZ : x ∉ r.surgeryZone L A i Q := fun h => he (mem_touchingBonds.2 ⟨x, h, hx⟩)
  rw [hr.mem_clusterSites_surgered hL hA hav hu]
  refine ⟨fun h => (h.resolve_right fun h => hxZ (mem_newSites.1 h).1).1, fun h => .inl ⟨h, ?_⟩⟩
  exact fun hxi => hxZ (hr.mem_surgeryZone_of_mem_clusterSites hL hA hav h hxi)

end Height

/-- **The cost of a local change.** If two clusters of `x` differ only in a set `F` of at most `b`
bonds, and the bonds outside `F` touch both or none, the weight of the first is at most `β ^ b`
times the weight of the second. Here `p` and `1 - p` are at least `1 / β`. -/
theorem clusterWeight_le_pow_mul {p : unitInterval} {β b : ℕ} (hβ : 0 < β) (hp : (β : ℝ)⁻¹ ≤ p)
    (hq : (β : ℝ)⁻¹ ≤ 1 - p) {x : Site d} {A A' F : Finset (Bond d)} (hF : F.card ≤ b)
    (hA : ∀ e ∉ F, e ∈ A' ↔ e ∈ A)
    (hT : ∀ e ∉ F, e ∈ touchingBonds (clusterSites x A') ↔ e ∈ touchingBonds (clusterSites x A)) :
    clusterWeight p x A ≤ β ^ b * clusterWeight p x A' := by
  let f : Finset (Bond d) → Bond d → ℝ≥0∞ := fun A e =>
    if e ∈ A then ENNReal.ofReal p else ENNReal.ofReal (1 - p)
  have hβ' : (0 : ℝ) < β := by exact_mod_cast hβ
  have hf₁ : ∀ A e, f A e ≤ 1 := fun A e => by
    have h₀ := p.property.1
    have h₁ := p.property.2
    simp only [f]
    split_ifs <;> exact ENNReal.ofReal_le_one.2 (by linarith)
  have hf₂ : ∀ A e, 1 ≤ β * f A e := fun A e => by
    have key : ∀ q : ℝ, (β : ℝ)⁻¹ ≤ q → 1 ≤ (β : ℝ≥0∞) * ENNReal.ofReal q := fun q hq => by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hβ'.le, ENNReal.one_le_ofReal]
      exact (inv_le_iff_one_le_mul₀' hβ').1 hq
    simp only [f]
    split_ifs
    exacts [key _ hp, key _ hq]
  let T := touchingBonds (clusterSites x A)
  let T' := touchingBonds (clusterSites x A')
  have hprod : ∏ e ∈ T \ F, f A e = ∏ e ∈ T' \ F, f A' e := by
    refine Finset.prod_congr (Finset.ext fun e => ?_) fun e he => ?_
    · rw [Finset.mem_sdiff, Finset.mem_sdiff]
      exact and_congr_left fun he => (hT e he).symm
    · simp only [f, hA e (Finset.mem_sdiff.1 he).2]
  have hregion : 1 ≤ (β : ℝ≥0∞) ^ b * ∏ e ∈ T' ∩ F, f A' e := calc
    1 ≤ ∏ e ∈ T' ∩ F, (β * f A' e) := Finset.one_le_prod fun e _ => hf₂ A' e
    _ = (β : ℝ≥0∞) ^ (T' ∩ F).card * ∏ e ∈ T' ∩ F, f A' e := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ (β : ℝ≥0∞) ^ b * ∏ e ∈ T' ∩ F, f A' e := by
      gcongr
      · exact_mod_cast hβ
      · exact (Finset.card_le_card Finset.inter_subset_right).trans hF
  calc clusterWeight p x A = (∏ e ∈ T ∩ F, f A e) * ∏ e ∈ T \ F, f A e :=
        (Finset.prod_inter_mul_prod_sdiff _ _ _).symm
    _ ≤ 1 * ∏ e ∈ T' \ F, f A' e := by
      rw [hprod]
      gcongr
      exact Finset.prod_le_one fun e _ => hf₁ A e
    _ ≤ (β ^ b * ∏ e ∈ T' ∩ F, f A' e) * ∏ e ∈ T' \ F, f A' e := by gcongr
    _ = β ^ b * clusterWeight p x A' := by
      rw [mul_assoc]
      exact congrArg _ (Finset.prod_inter_mul_prod_sdiff _ _ _)

namespace Height

variable {r : Height d} {L i Q : ℕ} {A : Finset (Bond d)} {i₀ : Fin d} {σ : ℤˣ} {v : Site d}

/-- **Surgery in one slab.** Let the slab `i`, of thickness at least `9`, lie below the site `v` of
the cluster `A` of `0`, and let it be available. There is a cluster `A'` of `0` that contains `v`,
differs from `A` only in the surgery region, and is cut in the slab `i`. The region is the same for
both clusters, the other slabs are cut or available for both or for none, and the weight decreases
at most by the factor `β ^ surgeryBonds d L Q` when `p` and `1 - p` are at least `1 / β`. -/
theorem HasAxis.exists_surgery (hr : r.HasAxis i₀ σ) (hL : 9 ≤ L) (hA : IsCluster 0 A)
    (hav : r.IsAvailable L A i Q) (hv : v ∈ clusterSites 0 A) (hvi : ((i + 1) * L : ℤ) ≤ ⌊r v⌋) :
    ∃ A', IsCluster 0 A' ∧ v ∈ clusterSites 0 A' ∧ r.IsCutSlab L A' i ∧
      r.surgeryRegion L A' i Q = r.surgeryRegion L A i Q ∧
      (∀ e ∉ r.surgeryRegion L A i Q, e ∈ A' ↔ e ∈ A) ∧
      (∀ i' ≠ i, (r.IsCutSlab L A' i' ↔ r.IsCutSlab L A i') ∧
        (r.IsAvailable L A' i' Q ↔ r.IsAvailable L A i' Q)) ∧
      ∀ {p : unitInterval} {β : ℕ}, 0 < β → (β : ℝ)⁻¹ ≤ p → (β : ℝ)⁻¹ ≤ 1 - p →
        clusterWeight p 0 A ≤ β ^ surgeryBonds d L Q * clusterWeight p 0 A' := by
  obtain ⟨u, w, hu⟩ := hav.1.1
  refine ⟨r.surgered L A i Q i₀ σ u, hr.isCluster_surgered hL hA hav hu, ?_,
    hr.isCutSlab_surgered hL hA hav hu, ?_, fun e he => mem_surgered_of_notMem he, fun i' hi' => ?_,
    fun hβ hp hq => clusterWeight_le_pow_mul hβ hp hq (card_surgeryRegion_le hav.2)
      (fun e he => mem_surgered_of_notMem he)
      fun e he => hr.mem_touchingBonds_surgered hL hA hav hu he⟩
  · exact (hr.mem_clusterSites_surgered hL hA hav hu).2 (.inl ⟨hv, fun h => by have := h.2; omega⟩)
  · rw [surgeryRegion, surgeryRegion, surgeryZone, surgeryZone, hr.contacts_surgered hL hA hav hu]
  · obtain ⟨hS, hB⟩ := hr.surgered_congr hL hA hav hu hi'
    exact ⟨IsCutSlab.congr (by omega) hS, IsAvailable.congr (by omega) hS hB⟩

end Height

end Percolation.Lattice
