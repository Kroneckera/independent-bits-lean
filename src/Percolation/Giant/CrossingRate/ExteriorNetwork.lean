/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.CrossingRate.ClusterMerge
public import Percolation.Giant.CrossingRate.DesignatedRoad
public import Percolation.Giant.CrossingRate.SeededCluster

/-!
# The network outside an exposed cluster

An exposure determines the cluster of its root for every completion. Outside this cluster,
the atom count is the same as in the exterior network. Increasing exterior counts can
therefore increase the designated weight of a bond to the root but cannot decrease it.
See `GUIDE.md` §8, crossing rates.
-/

@[expose] public section

open Finset ProbabilityTheory

namespace Percolation.CrossingRate

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Network V E} {A : Finset V} {κ : incEdges G A → ℕ} {ξ : {f // f ∉ incEdges G A} → ℕ}

section

omit [Fintype V]

/-- Gluing preserves the count on each exposed edge. -/
@[simp]
theorem glueCounts_of_mem {f : E} (hf : f ∈ incEdges G A) :
    glueCounts G A κ ξ f = κ ⟨f, hf⟩ := dite_eq_left hf

/-- Gluing preserves the count on each exterior edge. -/
@[simp]
theorem glueCounts_of_notMem {f : E} (hf : f ∉ incEdges G A) :
    glueCounts G A κ ξ f = ξ ⟨f, hf⟩ := dite_eq_right hf

/-- Gluing the two restrictions of a count vector recovers it. -/
@[simp]
theorem glueCounts_restrict (G : Network V E) (A : Finset V) (k : E → ℕ) :
    glueCounts G A (fun f => k f.val) (fun f => k f.val) = k := by
  funext f
  unfold glueCounts
  split <;> rfl

/-- Gluing is increasing in both count vectors. -/
theorem glueCounts_mono {κ' : incEdges G A → ℕ} {ξ' : {f // f ∉ incEdges G A} → ℕ}
    (hi : κ ≤ κ') (ho : ξ ≤ ξ') : glueCounts G A κ ξ ≤ glueCounts G A κ' ξ' := by
  intro f
  unfold glueCounts
  split
  · exact hi _
  · exact ho _

end

variable {u x : V}

/-- The cluster of the exposed vertex is independent of all exterior counts. -/
theorem IsExposure.clusterSet_glueCounts (hκ : IsExposure G u A κ)
    (ξ : {f // f ∉ incEdges G A} → ℕ) : clusterSet G (glueCounts G A κ ξ) ⟦u⟧ = A := by
  ext v
  rw [mem_clusterSet_iff]
  constructor
  · intro huv
    refine Network.mem_of_conn (W := (A : Set V)) ?_ huv hκ.1
    intro f hf a ha haA b hb
    have hi := mem_incEdges.2 (not_disjoint_iff.2 ⟨a, ha, haA⟩)
    rw [openOfCount_apply, glueCounts_of_mem hi] at hf
    exact hκ.2.2 ⟨f, hi⟩ hf hb
  · intro hv
    exact conn_openOfCount_mono G (glueCounts_mono le_rfl (fun _ => Nat.zero_le _))
      (hκ.2.1 v hv)

/-- The incident counts give a valid exposure precisely for the actual cluster of `u`. -/
theorem isExposure_restrict_iff (G : Network V E) (u : V) (A : Finset V) (k : E → ℕ) :
    IsExposure G u A (fun f => k f.val) ↔ clusterSet G k ⟦u⟧ = A := by
  constructor
  · intro h
    have hc := h.clusterSet_glueCounts (fun f => k f.val)
    rwa [glueCounts_restrict G A k] at hc
  · intro h
    have hu : u ∈ A := h ▸ (mem_clusterSet_eq G k ⟦u⟧ u).2 rfl
    obtain ⟨-, hclosed, hconn⟩ := (isCluster_iff G k A).1 ⟨⟦u⟧, h⟩
    refine ⟨hu, ?_, fun f hf => hclosed _ hf (mem_incEdges.1 f.property)⟩
    have hz : glueCounts G A (fun f => k f.val) (fun _ => 0) =
        fun e => if e ∈ incEdges G A then k e else 0 := by
      funext e
      unfold glueCounts
      split <;> rfl
    rw [hz]
    exact hconn u hu

/-! ## Atom counts outside the exposure -/

private theorem clusterAtoms_glueCounts_zero (G : Network V E) (A : Finset V)
    (ξ : {f // f ∉ incEdges G A} → ℕ) (x : V) :
    clusterAtoms G (glueCounts G A 0 ξ) ⟦x⟧ = clusterAtoms (exterior G A) ξ ⟦x⟧ := by
  have hc : G.conn (openOfCount (glueCounts G A 0 ξ)) = (exterior G A).conn (openOfCount ξ) := by
    refine Network.conn_congr fun a b => ⟨?_, ?_⟩
    · rintro ⟨f, hf, ha, hb⟩
      rw [openOfCount_apply] at hf
      by_cases hi : f ∈ incEdges G A
      · rw [glueCounts_of_mem hi] at hf
        exact (lt_irrefl _ hf).elim
      rw [glueCounts_of_notMem hi] at hf
      exact ⟨⟨f, hi⟩, (openOfCount_apply ..).2 hf, ha, hb⟩
    · rintro ⟨f, hf, ha, hb⟩
      refine ⟨f.val, ?_, ha, hb⟩
      rw [openOfCount_apply, glueCounts_of_notMem f.property]
      exact (openOfCount_apply ..).1 hf
  have hset : clusterSet G (glueCounts G A 0 ξ) ⟦x⟧ = clusterSet (exterior G A) ξ ⟦x⟧ := by
    ext w
    rw [mem_clusterSet_iff, mem_clusterSet_iff, hc]
  rw [clusterAtoms, hset, clusterAtoms]
  rw [incEdges.eq_def G (clusterSet (exterior G A) ξ ⟦x⟧), incEdges.eq_def (exterior G A),
    sum_filter, sum_filter, ← Fintype.sum_subtype_add_sum_subtype (fun f => f ∈ incEdges G A)]
  rw [sum_eq_zero (fun f _ => by rw [glueCounts_of_mem f.property]; exact ite_self _), zero_add]
  refine sum_congr rfl fun f _ => ?_
  rw [glueCounts_of_notMem f.property]
  rfl

/-- Deleting all incident edges cannot increase any vertex's atom count. The exposed
counts need not form a valid exposure; in particular this applies to thinned counts. -/
theorem clusterAtoms_exterior_le (G : Network V E) (A : Finset V) (k : E → ℕ) (x : V) :
    clusterAtoms (exterior G A) (fun f => k f.val) ⟦x⟧ ≤ clusterAtoms G k ⟦x⟧ := by
  rw [← clusterAtoms_glueCounts_zero]
  refine clusterAtoms_mono G x ?_
  intro f
  unfold glueCounts
  split
  · exact Nat.zero_le _
  · exact le_rfl

/-- Removing an exposed cluster preserves every other cluster's atom count. Indeed,
an occupied edge cannot meet two different clusters. -/
theorem IsExposure.clusterAtoms_glueCounts (hκ : IsExposure G u A κ) (hx : x ∉ A)
    (ξ : {f // f ∉ incEdges G A} → ℕ) :
    clusterAtoms G (glueCounts G A κ ξ) ⟦x⟧ = clusterAtoms (exterior G A) ξ ⟦x⟧ := by
  let k := glueCounts G A κ ξ
  let l := glueCounts G A 0 ξ
  let B := clusterSet G k ⟦x⟧
  have hA : clusterSet G k ⟦u⟧ = A := hκ.clusterSet_glueCounts ξ
  have hagree (f : E) (hf : f ∈ incEdges G B) : k f = l f := by
    by_cases hi : f ∈ incEdges G A
    · have hzero : k f = 0 := by
        refine Nat.eq_zero_of_not_pos fun hpos => hx ?_
        obtain ⟨a, ha, haA⟩ := not_disjoint_iff.1 (mem_incEdges.1 hi)
        rw [← hA] at haA ⊢
        exact (mem_clusterSet_eq G k _ x).2
          (((not_disjoint_clusterSet_iff G hpos ha _).1 (mem_incEdges.1 hf)).trans
            ((mem_clusterSet_eq ..).1 haA))
      exact hzero.trans (glueCounts_of_mem (κ := 0) (ξ := ξ) hi).symm
    exact (glueCounts_of_notMem hi).trans (glueCounts_of_notMem hi).symm
  obtain ⟨q, hq⟩ := (isCluster_congr G hagree).1 (isCluster_clusterSet G k ⟦x⟧)
  have hxB : x ∈ B := (mem_clusterSet_eq G k _ x).2 rfl
  have heq : clusterSet G l ⟦x⟧ = B := by
    rw [(mem_clusterSet_eq G l q x).1 (hq.symm ▸ hxB), hq]
  rw [← clusterAtoms_glueCounts_zero, clusterAtoms, clusterAtoms, heq]
  exact sum_congr rfl hagree

/-! ## Designation at a bond -/

omit [DecidableEq E] [DecidableEq V] [Fintype V] in
private theorem edgeCrossingRate_mono_of_not_rel [Finite V] {π ρ : Setoid V} (hG : G.IsBond)
    {r : E → ℝ} (hr : ∀ f, 0 ≤ r f) {e : E} (hx : x ∈ G.members e) (hu : u ∈ G.members e)
    (hle : π ≤ ρ) (hne : ¬ρ x u) : G.edgeCrossingRate r π e ≤ G.edgeCrossingRate r ρ e := by
  classical
  have he (σ : Setoid V) (hs : ¬σ x u) :
      G.edgeCrossingRate r σ e = G.crossingRate r σ s(⟦x⟧, ⟦u⟧) :=
    hG.edgeCrossingRate_eq r (Setoid.mk_mem_classPairs.2 (mt Quotient.exact hs))
      ⟨x, hx, u, hu, rfl⟩
  rw [he π (mt (@hle x u) hne), he ρ hne, Network.crossingRate, Network.crossingRate]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun f _ _ => hr f
  intro f hf
  obtain ⟨⟨a, ha, hax⟩, ⟨b, hb, hbu⟩⟩ := (G.crosses_mk ..).1 (mem_filter.1 hf).2
  exact mem_filter.2 ⟨mem_univ _, (G.crosses_mk ..).2
    ⟨⟨a, ha, Quotient.sound (hle (Quotient.exact hax))⟩,
     ⟨b, hb, Quotient.sound (hle (Quotient.exact hbu))⟩⟩⟩

/-- After exposing the second endpoint, the designated weight is increasing in the
remaining counts. A nonzero weight requires at least `exp n / 4` exterior atoms at the
first endpoint. -/
theorem desigWeight_exterior_mono {G : Network V E} {r : E → ℝ} (hG : G.IsBond)
    (hG2 : ∀ e, (G.members e).card = 2) (hr : ∀ e, 0 < r e) {n : ℝ} {e : E} {u₁ u₂ : V}
    (hm : G.members e = {u₁, u₂}) (hne : u₁ ≠ u₂) {A : Finset V}
    {κ : incEdges G A → ℕ} (hκ : IsExposure G u₂ A κ) :
    Monotone (fun ξ => desigWeight G r n e (glueCounts G A κ ξ)) ∧
      ∀ ξ, desigWeight G r n e (glueCounts G A κ ξ) ≠ 0 →
        Real.exp n / 4 ≤ (clusterAtoms (exterior G A) ξ ⟦u₁⟧ : ℝ) := by
  have _ := hG2
  have h₁ : u₁ ∈ G.members e := hm ▸ mem_insert_self _ _
  have h₂ : u₂ ∈ G.members e := hm ▸ mem_insert_of_mem (mem_singleton_self _)
  by_cases hx : u₁ ∈ A
  · have hz (ξ) : desigWeight G r n e (glueCounts G A κ ξ) = 0 := by
      let k := glueCounts G A κ ξ
      have hin (v : V) (hv : v ∈ G.members e) : G.conn (openOfCount k) u₂ v := by
        rw [← mem_clusterSet_iff, hκ.clusterSet_glueCounts]
        rcases hG.eq_or_eq_of_mem h₁ h₂ hne hv with rfl | rfl
        exacts [hx, hκ.1]
      have hzero : G.edgeCrossingRate r (G.conn (openOfCount k)) e = 0 := by
        refine Network.edgeCrossingRate_eq_zero r fun hc => ?_
        obtain ⟨a, ha, b, hb, hab⟩ := (G.exists_crosses_iff ..).1 hc
        exact hab ((G.conn _).trans' ((G.conn _).symm' (hin a ha)) (hin b hb))
      unfold desigWeight
      split
      · exact hzero
      · rfl
    exact ⟨fun ξ η _ => (hz ξ).trans_le (desigWeight_nonneg ..), fun ξ h => (h (hz ξ)).elim⟩
  refine ⟨fun ξ η hξη => ?_, fun ξ h => ?_⟩
  · have hk := glueCounts_mono (κ := κ) le_rfl hξη
    have hsep : ¬G.conn (openOfCount (glueCounts G A κ η)) u₁ u₂ := by
      intro hc
      exact hx ((hκ.clusterSet_glueCounts η) ▸ (mem_clusterSet_eq ..).2 (Quotient.sound hc))
    have hrate := edgeCrossingRate_mono_of_not_rel hG (fun f => (hr f).le) h₁ h₂
      (conn_openOfCount_mono G hk) hsep
    dsimp only
    unfold desigWeight
    split_ifs with h h'
    · exact hrate
    · exact (h' ⟨h.1.trans hrate, fun v hv =>
        (h.2 v hv).trans (Nat.cast_le.2 (clusterAtoms_mono G v hk))⟩).elim
    · exact G.edgeCrossingRate_nonneg (fun f => (hr f).le) _ _
    · exact le_rfl
  · rw [← hκ.clusterAtoms_glueCounts hx]
    unfold desigWeight at h
    split at h
    · next htest => exact htest.2 u₁ h₁
    · exact (h rfl).elim

end Percolation.CrossingRate
