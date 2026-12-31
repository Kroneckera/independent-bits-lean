/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Percolation.Network.EdgeInduction

/-!
# A graph with a contact to the root at every vertex

Let `Γ` be a finite simple graph. The bond network `rootedNetwork Γ` has the vertices of `Γ` and
a root `none`. It has the edges of `Γ`, each open with probability `r`, and an edge between the root
and every vertex, the contact of this vertex, which is closed with probability `g`.

For a set `U` of vertices and a set `A` of deleted vertices, `missMean Γ r g A φ U` is the mean of
`φ C` over the event that `U` is not joined to the root in the network without `A`, where `C` is the
cluster of `U`.

* `missMean_peel`: the recursion along one edge between `U` and another vertex.
* `missMean_of_closed`: if no edge of `Γ` leads from `U` out of `U ∪ A`, the value is
  `g ^ #U * φ U`.
* `missMean_le`: if `0 ≤ φ ≤ M`, the value is at most `M * g ^ #U`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

variable {W : Type*} [Fintype W] [DecidableEq W]

open Classical in
/-- **The rooted network of a graph** `Γ`: the root `none`, the edges of `Γ`, and an edge between
the root and every vertex. A pair that is not an edge of `Γ` is an empty hyperedge. -/
noncomputable def rootedNetwork (Γ : SimpleGraph W) : Network (Option W) (Sym2 W ⊕ W) where
  members := Sum.elim (fun s => if s ∈ Γ.edgeSet then s.toFinset.map .some else ∅)
    fun w => {none, some w}

/-- The probabilities of the edges: `r` for the edges of the graph, and `1 - g` for the contacts. -/
def rootedBias (W : Type*) (r g : ℝ) : Sym2 W ⊕ W → ℝ :=
  Sum.elim (fun _ => r) fun _ => 1 - g

section Network

variable {Γ : SimpleGraph W}

omit [Fintype W] in
/-- The members of an edge of the graph. -/
theorem members_rootedNetwork_of_adj {x z : W} (h : Γ.Adj x z) :
    (rootedNetwork Γ).members (.inl s(x, z)) = {some x, some z} := by
  have h' : s(x, z) ∈ Γ.edgeSet := h
  ext y
  cases y <;> simp [rootedNetwork, h']

omit [Fintype W] in
/-- The members of a pair that is not an edge. -/
theorem members_rootedNetwork_of_not_mem {s : Sym2 W} (h : s ∉ Γ.edgeSet) :
    (rootedNetwork Γ).members (.inl s) = ∅ := by
  simp [rootedNetwork, h]

omit [Fintype W] in
/-- The members of a contact. -/
@[simp]
theorem members_rootedNetwork_inr (w : W) :
    (rootedNetwork Γ).members (.inr w) = {none, some w} :=
  rfl

omit [Fintype W] in
/-- The rooted network is a bond network. -/
theorem isBond_rootedNetwork (Γ : SimpleGraph W) : (rootedNetwork Γ).IsBond := by
  rintro (s | w)
  · by_cases h : s ∈ Γ.edgeSet
    · induction s with | mk x z
      rw [members_rootedNetwork_of_adj h]
      exact card_le_two
    · rw [members_rootedNetwork_of_not_mem h]
      simp
  · exact card_le_two

omit [Fintype W] in
/-- Erasing an edge of the network is deleting it from the graph. -/
theorem erase_rootedNetwork (Γ : SimpleGraph W) (s : Sym2 W) :
    (rootedNetwork Γ).erase (.inl s) = rootedNetwork (Γ.deleteEdges {s}) := by
  refine congrArg Network.mk (funext fun e => ?_)
  rcases e with t | w
  · rcases eq_or_ne t s with rfl | hts
    · rw [Function.update_self]
      simp
    · rw [Function.update_of_ne (by simpa using hts)]
      have ht : t ∈ (Γ.deleteEdges {s}).edgeSet ↔ t ∈ Γ.edgeSet := by
        simp [SimpleGraph.edgeSet_deleteEdges, hts]
      by_cases ht' : t ∈ Γ.edgeSet
      · simp only [rootedNetwork, Sum.elim_inl, ht', ht.2 ht', ite_true]
      · simp only [rootedNetwork, Sum.elim_inl, ht', ht.not.2 ht', ite_false]
  · rw [Function.update_of_ne (by simp)]
    rfl

omit [Fintype W] [DecidableEq W] in
/-- The probabilities of the rooted network lie in `[0, 1]`. -/
theorem isBias_rootedBias {r g : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hg : g ∈ Set.Icc (0 : ℝ) 1) :
    IsBias (rootedBias W r g) :=
  Sum.forall.2 ⟨fun _ => hr, fun _ => ⟨sub_nonneg.2 hg.2, sub_le_self 1 hg.1⟩⟩

end Network

/-! ### Means over the event that a set misses the root -/

/-- The cluster of `U` in the rooted network without the vertices of `A`. -/
noncomputable def rootedCluster (Γ : SimpleGraph W) (A U : Finset W) (ω : Sym2 W ⊕ W → Bool) :
    Finset (Option W) :=
  (rootedNetwork Γ).cluster ((rootedNetwork Γ).avoid (A.map .some) ω) (U.map .some)

/-- The mean of `φ C` over the event that the cluster `C` of `U` in the rooted network without the
vertices of `A` does not contain the root. -/
noncomputable def missMean (Γ : SimpleGraph W) (r g : ℝ) (A : Finset W) (φ : Finset W → ℝ)
    (U : Finset W) : ℝ :=
  bernExp (rootedBias W r g) fun ω =>
    if none ∈ rootedCluster Γ A U ω then 0 else φ (eraseNone (rootedCluster Γ A U ω))

/-- Unfolding of `missMean`. -/
theorem missMean_def (Γ : SimpleGraph W) (r g : ℝ) (A : Finset W) (φ : Finset W → ℝ)
    (U : Finset W) : missMean Γ r g A φ U = bernExp (rootedBias W r g) fun ω =>
      if none ∈ rootedCluster Γ A U ω then 0 else φ (eraseNone (rootedCluster Γ A U ω)) :=
  rfl

variable (Γ : SimpleGraph W) (r g : ℝ) (A : Finset W) (φ : Finset W → ℝ) {U : Finset W}

/-- **One edge** between `U` and a vertex `z` outside `A`: with probability `1 - r` it is closed and
may be deleted, and with probability `r` it is open and may be deleted when `z` is added to `U`. -/
theorem missMean_peel {x z : W} (hx : x ∈ U) (hxA : x ∉ A) (hzA : z ∉ A) (h : Γ.Adj x z) :
    missMean Γ r g A φ U = (1 - r) * missMean (Γ.deleteEdges {s(x, z)}) r g A φ U +
      r * missMean (Γ.deleteEdges {s(x, z)}) r g A φ (insert z U) := by
  have hm := members_rootedNetwork_of_adj h
  have hS : Disjoint ((rootedNetwork Γ).members (.inl s(x, z))) (A.map .some) := by
    rw [hm, disjoint_insert_left, disjoint_singleton_left]
    simp [hxA, hzA]
  have hU : ¬Disjoint ((rootedNetwork Γ).members (.inl s(x, z))) (U.map .some) := by
    rw [hm, not_disjoint_iff]
    exact ⟨some x, by simp, by simpa using hx⟩
  have hUz : U.map .some ∪ (rootedNetwork Γ).members (.inl s(x, z)) = (insert z U).map .some := by
    rw [hm]
    ext y
    rcases y with - | y
    · simp
    · simp only [mem_union, mem_map, Function.Embedding.some_apply, Option.some.injEq,
        exists_eq_right, mem_insert, mem_singleton]
      constructor
      · rintro (h | rfl | rfl)
        exacts [Or.inr h, Or.inr hx, Or.inl rfl]
      · rintro (rfl | h)
        exacts [Or.inr (Or.inr rfl), Or.inl h]
  have key := (rootedNetwork Γ).bernExp_cluster_avoid_peel (rootedBias W r g) hS hU
    fun C => if none ∈ C then 0 else φ (eraseNone C)
  rw [hUz, erase_rootedNetwork] at key
  exact key

/-- If `U` misses the root, all contacts of `U` are closed. -/
private theorem forall_contact_eq_false (hUA : Disjoint U A) {ω : Sym2 W ⊕ W → Bool}
    (h : none ∉ rootedCluster Γ A U ω) : ∀ e ∈ U.map .inr, ω e = false := by
  intro e he
  obtain ⟨u, hu, rfl⟩ := mem_map.1 he
  by_contra hc
  refine h (((rootedNetwork Γ).members_subset_cluster (e := .inr u)
    ((rootedNetwork Γ).avoid_eq_true.2 ⟨by simpa using hc, ?_⟩) ?_) (mem_insert_self none _))
  · rw [members_rootedNetwork_inr, disjoint_insert_left, disjoint_singleton_left]
    simpa using disjoint_left.1 hUA hu
  · refine not_disjoint_iff.2 ⟨some u, by simp, (rootedNetwork Γ).subset_cluster _ _ ?_⟩
    simpa using hu

/-- The contacts of `U` are closed with probability `g ^ #U`. -/
private theorem bernProb_forall_contact (U : Finset W) :
    bernProb (rootedBias W r g) {ω | ∀ e ∈ U.map .inr, ω e = false} = g ^ #U := by
  rw [bernProb_forall_mem_false, prod_map]
  simp [rootedBias]

variable {r g A φ} in
/-- Means of nonnegative functions are nonnegative. -/
theorem missMean_nonneg (hr : r ∈ Set.Icc (0 : ℝ) 1) (hg : g ∈ Set.Icc (0 : ℝ) 1)
    (hφ : ∀ C, 0 ≤ φ C) (U : Finset W) : 0 ≤ missMean Γ r g A φ U :=
  bernExp_nonneg (isBias_rootedBias hr hg) fun ω => by
    split_ifs
    exacts [le_rfl, hφ _]

variable {r g A φ} in
/-- **The contacts have to be closed.** If `φ ≤ M`, then the mean of `φ C` over the event that `U`
misses the root is at most `M * g ^ #U`. -/
theorem missMean_le (hr : r ∈ Set.Icc (0 : ℝ) 1) (hg : g ∈ Set.Icc (0 : ℝ) 1)
    (hUA : Disjoint U A) {M : ℝ} (hM : 0 ≤ M) (hφ : ∀ C, φ C ≤ M) :
    missMean Γ r g A φ U ≤ M * g ^ #U := by
  classical
  rw [← bernProb_forall_contact r g U, ← bernExp_ite_one, ← bernExp_const_mul]
  refine bernExp_mono (isBias_rootedBias hr hg) fun ω => ?_
  split_ifs with h1 h2 h2
  · simpa using hM
  · simp
  · simpa using hφ _
  · exact absurd (forall_contact_eq_false Γ A hUA h1) h2

/-- **No edge leads out.** If every neighbor in `Γ` of a vertex of `U` lies in `U ∪ A`, then the
cluster of `U` is `U`, unless a contact of `U` is open. -/
theorem missMean_of_closed (hUA : Disjoint U A) (h : ∀ x ∈ U, ∀ z, Γ.Adj x z → z ∈ U ∨ z ∈ A) :
    missMean Γ r g A φ U = g ^ #U * φ U := by
  classical
  rw [mul_comm, ← bernProb_forall_contact r g U, ← bernExp_ite_one, ← bernExp_const_mul]
  refine bernExp_congr _ fun ω => ?_
  by_cases hω : ∀ e ∈ U.map .inr, ω e = false
  · have hC : rootedCluster Γ A U ω = U.map .some := by
      refine ((rootedNetwork Γ).cluster_subset subset_rfl fun e he hd => ?_).antisymm
        ((rootedNetwork Γ).subset_cluster _ _)
      obtain ⟨hoe, hAe⟩ := (rootedNetwork Γ).avoid_eq_true.1 he
      rcases e with s | w
      · by_cases hs : s ∈ Γ.edgeSet
        · induction s with | mk x z
          rw [members_rootedNetwork_of_adj hs] at hAe hd ⊢
          simp only [disjoint_insert_left, disjoint_singleton_left, mem_map,
            Function.Embedding.some_apply, Option.some.injEq, exists_eq_right] at hAe hd
          have hx : x ∈ U ∧ z ∈ U := by
            by_cases hx : x ∈ U
            · exact ⟨hx, (h x hx z hs).resolve_right hAe.2⟩
            · have hz : z ∈ U := by tauto
              exact ⟨(h z hz x hs.symm).resolve_right hAe.1, hz⟩
          simp [insert_subset_iff, hx.1, hx.2]
        · rw [members_rootedNetwork_of_not_mem hs]
          exact empty_subset _
      · have hw : w ∈ U := by
          rw [members_rootedNetwork_inr, disjoint_insert_left, disjoint_singleton_left] at hd
          by_contra hw
          exact hd ⟨by simp, by simpa using hw⟩
        rw [hω (.inr w) (by simpa using hw)] at hoe
        simp at hoe
    rw [ite_eq_left hω, hC, ite_eq_right (by simp), eraseNone_map_some, mul_one]
  · rw [ite_eq_right hω, mul_zero]
    split_ifs with h1
    · rfl
    · exact absurd (forall_contact_eq_false Γ A hUA h1) hω

end Percolation
