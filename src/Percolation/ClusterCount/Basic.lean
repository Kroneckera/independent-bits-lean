/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Percolation.Network.Cluster
public import Percolation.Tools.Order.ClassSum

/-!
# The number of open clusters

Outline: `GUIDE.md` §12.7.

Let `G` be a network on a finite vertex set `V`. `Network.numClusters G ω` is the number of open
clusters, isolated vertices included. This file describes how it changes when hyperedges are
opened.

* `Network.numClusters_eq_sum_inv_card_cluster`: the number of clusters is `∑ v, 1 / |K_v|`.
* `Network.Linked G ω e`: all members of `e` lie in one open cluster.
* `Network.IsBond.numClusters_update_true_sub`: opening the bond `e` lowers the number of clusters
  by one if the ends of `e` lie in different clusters, and does not change it otherwise.
* `Network.metClusters G ω e`: the set of the clusters that `e` meets. Opening `f` links the ends
  of a bond `e` exactly when `e` and `f` join the same two clusters
  (`Network.IsBond.not_linked_and_linked_update_true_iff`).
* `Network.pairForm G a ω`: the sum over the unordered pairs of different clusters of the squares
  `(∑ a e)²`, where `e` runs over the bonds between the two clusters. It is the second difference of
  the number of clusters (`Network.IsBond.sum_mul_linked_update_true_sub`), and it is bounded below
  by the terms of the pairs of isolated vertices (`Network.sum_isolated_le_pairForm`).
-/

@[expose] public section

open Finset

namespace Percolation.Network

variable {V V' E E' : Type*} (G : Network V E)

/-! ### Linked hyperedges -/

/-- All members of the hyperedge `e` lie in one open cluster. For a bond: its ends are joined. -/
def Linked (ω : E → Bool) (e : E) : Prop :=
  ∀ x ∈ G.members e, ∀ y ∈ G.members e, G.conn ω x y

variable {G} in
/-- The bond `{x, y}` is linked when `x` and `y` are joined. -/
theorem linked_iff_of_members_eq [DecidableEq V] {ω : E → Bool} {e : E} {x y : V}
    (he : G.members e = {x, y}) : G.Linked ω e ↔ G.conn ω x y := by
  simp only [Linked, he, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  exact ⟨fun h => h.1.2, fun h => ⟨⟨(G.conn ω).refl' x, h⟩, (G.conn ω).symm' h, (G.conn ω).refl' y⟩⟩

variable {G} in
/-- An open hyperedge is linked. -/
theorem linked_of_eq_true {ω : E → Bool} {e : E} (he : ω e = true) : G.Linked ω e :=
  fun _ hx _ hy => conn_of_mem_members he hx hy

variable {G} in
/-- A hyperedge stays linked when more hyperedges are opened. -/
theorem Linked.mono {ω ω' : E → Bool} {e : E} (h : G.Linked ω e) (hω : ω ≤ ω') : G.Linked ω' e :=
  fun x hx y hy => G.conn_mono hω (h x hx y hy)

/-- To be linked is an increasing event. -/
theorem isUpperSet_setOf_linked (e : E) : IsUpperSet {ω : E → Bool | G.Linked ω e} :=
  fun _ _ h hω => Linked.mono hω h

/-! ### The number of clusters -/

/-- The number of open clusters, isolated vertices included. -/
noncomputable def numClusters (ω : E → Bool) : ℕ :=
  Nat.card (Quotient (G.conn ω))

/-- Unfolding of `Network.numClusters`. -/
theorem numClusters_def (ω : E → Bool) : G.numClusters ω = Nat.card (Quotient (G.conn ω)) :=
  rfl

/-- The number of clusters does not change under a bijection of the vertices that carries clusters
to clusters. -/
theorem numClusters_congr {G : Network V E} {G' : Network V' E'} {ω : E → Bool} {ω' : E' → Bool}
    (f : V ≃ V') (h : ∀ x y, G.conn ω x y ↔ G'.conn ω' (f x) (f y)) :
    G.numClusters ω = G'.numClusters ω' :=
  Nat.card_congr (Quotient.congr f h)

/-- **The number of clusters is the sum of the reciprocal sizes of the clusters of all
vertices.** -/
theorem numClusters_eq_sum_inv_card_cluster [Fintype V] (ω : E → Bool) :
    (G.numClusters ω : ℝ) = ∑ v, ((#(G.cluster ω {v}) : ℝ))⁻¹ := by
  classical
  have hfib : ∀ v, #{u | Quotient.mk (G.conn ω) u = Quotient.mk (G.conn ω) v} =
      #(G.cluster ω {v}) := fun v => congrArg card <| by
    ext u
    rw [mem_filter_univ, mem_cluster_singleton_comm, Quotient.eq]
  rw [← sum_fiberwise univ (Quotient.mk (G.conn ω)), numClusters_def, Nat.card_eq_fintype_card,
    ← card_univ, ← nsmul_one, ← sum_const]
  refine sum_congr rfl fun q _ => ?_
  obtain ⟨v, rfl⟩ := Quotient.exists_rep q
  have hv : ∀ u ∈ ({u | Quotient.mk (G.conn ω) u = Quotient.mk (G.conn ω) v} : Finset V),
      ((#(G.cluster ω {u}) : ℝ))⁻¹ = ((#(G.cluster ω {v}) : ℝ))⁻¹ := fun u hu => by
    rw [← hfib, ← hfib, (mem_filter.1 hu).2]
  rw [sum_congr rfl hv, sum_const, hfib, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (G.card_cluster_singleton_pos ω v).ne')]

variable {G} in
/-- A vertex all of whose hyperedges are closed is joined only to itself. -/
theorem eq_of_conn_of_forall_eq_false {ω : E → Bool} {x y : V}
    (hx : ∀ e, x ∈ G.members e → ω e = false) (h : G.conn ω x y) : x = y := by
  rcases (G.conn_iff_reflTransGen.1 h).cases_head with h | ⟨_, ⟨e, he, hxe, _⟩, _⟩
  · exact h
  · exact absurd (hx e hxe) (by simp [he])

/-! ### Opening one hyperedge -/

section Update

variable [DecidableEq E]

variable {G} in
/-- Opening a linked hyperedge does not change the number of clusters. -/
theorem numClusters_update_true_of_linked {ω : E → Bool} {e : E} (h : G.Linked ω e) :
    G.numClusters (Function.update ω e true) = G.numClusters ω := by
  rw [numClusters, conn_update_true_of_conn G h, numClusters]

variable {G} in
/-- Opening a bond between two different clusters lowers the number of clusters by one. -/
theorem IsBond.numClusters_update_true_add_one [Finite V] (hG : G.IsBond) {ω : E → Bool} {e : E}
    (h : ¬G.Linked ω e) :
    G.numClusters (Function.update ω e true) + 1 = G.numClusters ω := by
  simp only [Linked, not_forall] at h
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  rw [numClusters, hG.conn_update_true hx hy hxy, Setoid.card_quotient_sup_block hxy, numClusters]

variable {G} in
open Classical in
/-- **The first difference of the number of clusters**: opening the bond `e` changes it by
`1[e is linked] - 1`. -/
theorem IsBond.numClusters_update_true_sub [Finite V] (hG : G.IsBond) (ω : E → Bool) (e : E) :
    (G.numClusters (Function.update ω e true) : ℝ) - G.numClusters ω =
      (if G.Linked ω e then 1 else 0) - 1 := by
  split_ifs with h
  · rw [numClusters_update_true_of_linked h, sub_self, sub_self]
  · rw [← hG.numClusters_update_true_add_one h]
    push_cast
    ring

end Update

/-! ### The clusters that a hyperedge meets -/

open Classical in
/-- The set of the open clusters that the hyperedge `e` meets. -/
noncomputable def metClusters (ω : E → Bool) (e : E) : Finset (Quotient (G.conn ω)) :=
  (G.members e).image (Quotient.mk (G.conn ω))

variable {G} in
/-- The hyperedge `e` meets the cluster of `x` when some member of `e` is joined to `x`. -/
theorem mk_mem_metClusters {ω : E → Bool} {e : E} {x : V} :
    Quotient.mk (G.conn ω) x ∈ G.metClusters ω e ↔ ∃ y ∈ G.members e, G.conn ω y x := by
  classical
  simp only [metClusters, mem_image, Quotient.eq]

variable {G} in
/-- A hyperedge is linked when it meets at most one cluster. -/
theorem linked_iff_card_metClusters_le_one {ω : E → Bool} {e : E} :
    G.Linked ω e ↔ #(G.metClusters ω e) ≤ 1 := by
  classical
  simp only [card_le_one, metClusters, forall_mem_image, Quotient.eq]
  rfl

variable {G} in
/-- A bond meets at most two clusters. -/
theorem IsBond.card_metClusters_le_two (hG : G.IsBond) (ω : E → Bool) (e : E) :
    #(G.metClusters ω e) ≤ 2 := by
  classical
  exact card_image_le.trans (hG e)

variable {G} in
/-- Opening `f` links `e` exactly when `e` was linked, or when `f` meets all clusters that `e`
meets. -/
theorem linked_update_true_iff [DecidableEq E] {ω : E → Bool} {e f : E} :
    G.Linked (Function.update ω f true) e ↔
      G.Linked ω e ∨ G.metClusters ω e ⊆ G.metClusters ω f := by
  classical
  have hsup : ∀ x y, G.conn (Function.update ω f true) x y ↔ G.conn ω x y ∨
      Quotient.mk (G.conn ω) x ∈ G.metClusters ω f ∧
        Quotient.mk (G.conn ω) y ∈ G.metClusters ω f := fun x y => by
    rw [conn_update_true_eq_sup, Setoid.sup_block_iff, mk_mem_metClusters, mk_mem_metClusters]
    simp only [mem_coe, (G.conn ω).comm' (x := x)]
  simp only [Linked, hsup]
  refine ⟨fun h => or_iff_not_imp_left.2 fun hne => ?_, fun h x hx y hy => ?_⟩
  · simp only [not_forall] at hne
    obtain ⟨x, hx, y, hy, hxy⟩ := hne
    refine image_subset_iff.2 fun z hz => ?_
    by_cases hzx : G.conn ω z x
    · have hzy : ¬G.conn ω z y := fun hzy => hxy ((G.conn ω).trans' ((G.conn ω).symm' hzx) hzy)
      exact ((h z hz y hy).resolve_left hzy).1
    · exact ((h z hz x hx).resolve_left hzx).1
  · exact h.imp (fun h => h x hx y hy) fun h =>
      ⟨h (mem_image_of_mem _ hx), h (mem_image_of_mem _ hy)⟩

variable {G} in
/-- **The second difference of the number of clusters**: for bonds `e` and `f`, opening `f` links
the ends of `e`, which were not linked, exactly when `e` and `f` join the same two different
clusters. -/
theorem IsBond.not_linked_and_linked_update_true_iff [DecidableEq E] (hG : G.IsBond)
    {ω : E → Bool} {e f : E} :
    ¬G.Linked ω e ∧ G.Linked (Function.update ω f true) e ↔
      #(G.metClusters ω e) = 2 ∧ G.metClusters ω f = G.metClusters ω e := by
  rw [linked_update_true_iff, linked_iff_card_metClusters_le_one, not_le]
  have he := hG.card_metClusters_le_two ω e
  have hf := hG.card_metClusters_le_two ω f
  refine ⟨fun ⟨h1, h2⟩ => ⟨by omega, (eq_of_subset_of_card_le (h2.resolve_left (by omega))
    (by omega)).symm⟩, fun ⟨h1, h2⟩ => ⟨by omega, .inr h2.symm.subset⟩⟩

/-! ### The quadratic form of the second differences -/

variable [Fintype V] [Fintype E]

open Classical in
/-- The sum over the unordered pairs `S` of different open clusters of the squares `(∑ a e)²`, where
`e` runs over the bonds that join the two clusters of `S`. -/
noncomputable def pairForm (a : E → ℝ) (ω : E → Bool) : ℝ :=
  ∑ S ∈ (univ : Finset (Quotient (G.conn ω))).powersetCard 2,
    (∑ e with G.metClusters ω e = S, a e) ^ 2

open Classical in
/-- Unfolding of `Network.pairForm`. -/
theorem pairForm_def (a : E → ℝ) (ω : E → Bool) : G.pairForm a ω =
    ∑ S ∈ (univ : Finset (Quotient (G.conn ω))).powersetCard 2,
      (∑ e with G.metClusters ω e = S, a e) ^ 2 :=
  rfl

/-- The quadratic form of the second differences is nonnegative. -/
theorem pairForm_nonneg (a : E → ℝ) (ω : E → Bool) : 0 ≤ G.pairForm a ω :=
  sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype V] in
/-- Squares of sums over the fibres of `g` over `t`, as a double sum. -/
private theorem sum_sq_sum_fiber {β : Type*} [DecidableEq β] (g : E → β) (a : E → ℝ)
    (t : Finset β) : ∑ b ∈ t, (∑ e with g e = b, a e) ^ 2 =
      ∑ f, ∑ e, a f * (a e * if g e ∈ t ∧ g f = g e then 1 else 0) := by
  have h : ∀ b ∈ t, (∑ e with g e = b, a e) ^ 2 =
      ∑ e with g e = b, a e * ∑ f with g f = g e, a f := fun b _ => by
    rw [sq, sum_mul]
    exact sum_congr rfl fun e he => by rw [(mem_filter.1 he).2]
  rw [sum_congr rfl h, sum_fiberwise_eq_sum_filter, sum_comm, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  split_ifs with he
  · simp only [mul_sum, sum_filter, he, true_and]
    exact sum_congr rfl fun f _ => by split_ifs <;> ring
  · simp [he]

variable {G} in
open Classical in
/-- **The second difference of the number of clusters is a sum of squares.** Differentiate the first
difference `∑ e, a e * (1[e is linked] - 1)` once more in the direction `a`: the result is the sum
over the pairs of different clusters of the squares of the sums of `a` over the bonds between
them. -/
theorem IsBond.sum_mul_linked_update_true_sub [DecidableEq E] (hG : G.IsBond) (a : E → ℝ)
    (ω : E → Bool) :
    ∑ f, a f * (∑ e, a e * ((if G.Linked (Function.update ω f true) e then 1 else 0) - 1) -
      ∑ e, a e * ((if G.Linked ω e then 1 else 0) - 1)) = G.pairForm a ω := by
  rw [pairForm, sum_sq_sum_fiber]
  refine sum_congr rfl fun f _ => ?_
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  have hiff : G.metClusters ω e ∈ powersetCard 2 univ ∧ G.metClusters ω f = G.metClusters ω e ↔
      ¬G.Linked ω e ∧ G.Linked (Function.update ω f true) e := by
    rw [hG.not_linked_and_linked_update_true_iff, mem_powersetCard_univ]
  rw [if_congr hiff rfl rfl, ← mul_sub]
  congr 2
  by_cases h : G.Linked ω e
  · simp [h, h.mono (le_update_iff.2 ⟨Bool.le_true _, fun _ _ => le_rfl⟩ :
      ω ≤ Function.update ω f true)]
  · by_cases h' : G.Linked (Function.update ω f true) e <;> simp [h, h']

open Classical in
/-- **The pairs of isolated vertices.** The quadratic form of the second differences is at least the
sum of `(∑ a e)²` over the pairs `s` of vertices such that every hyperedge that meets `s` is closed,
where `e` runs over the hyperedges with the members `s`. -/
theorem sum_isolated_le_pairForm (a : E → ℝ) (ω : E → Bool) :
    ∑ s ∈ (univ : Finset V).powersetCard 2,
      (if ∀ e, ¬Disjoint (G.members e) s → ω e = false then
        (∑ e with G.members e = s, a e) ^ 2 else 0) ≤ G.pairForm a ω := by
  set mk := Quotient.mk (G.conn ω)
  set I : Finset (Finset V) := {s ∈ (univ : Finset V).powersetCard 2 |
    ∀ e, ¬Disjoint (G.members e) s → ω e = false}
  -- a point of an isolated pair is alone in its cluster
  have hiso : ∀ s ∈ I, ∀ x ∈ s, ∀ y, mk x = mk y → x = y := fun s hs x hx y hxy =>
    eq_of_conn_of_forall_eq_false (fun e he => (mem_filter.1 hs).2 e
      (not_disjoint_iff.2 ⟨x, he, hx⟩)) (Quotient.exact hxy)
  have hsub : ∀ s ∈ I, ∀ t : Finset V, s.image mk = t.image mk → s = t := fun s hs t hst => by
    refine Subset.antisymm (fun x hx => ?_) fun y hy => ?_
    · obtain ⟨y, hy, hxy⟩ := mem_image.1 (hst ▸ mem_image_of_mem mk hx)
      rwa [hiso s hs x hx y hxy.symm]
    · obtain ⟨x, hx, hxy⟩ := mem_image.1 (hst ▸ mem_image_of_mem mk hy : mk y ∈ s.image mk)
      rwa [← hiso s hs x hx y hxy]
  rw [← sum_filter]
  calc ∑ s ∈ I, (∑ e with G.members e = s, a e) ^ 2
      = ∑ s ∈ I, (∑ e with G.metClusters ω e = s.image mk, a e) ^ 2 :=
        sum_congr rfl fun s hs => by
          refine congrArg (· ^ 2) (sum_congr (filter_congr fun e _ => ?_) fun _ _ => rfl)
          exact ⟨fun h => by rw [metClusters, h], fun h => (hsub s hs _ h.symm).symm⟩
    _ = ∑ S ∈ I.image (image mk), (∑ e with G.metClusters ω e = S, a e) ^ 2 :=
        (sum_image (f := fun S => (∑ e with G.metClusters ω e = S, a e) ^ 2)
          fun s hs t _ hst => hsub s hs t hst).symm
    _ ≤ G.pairForm a ω := by
        refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun s hs => ?_)
          fun _ _ _ => sq_nonneg _
        rw [mem_powersetCard_univ, card_image_of_injOn fun x hx y _ => hiso s hs x hx y]
        exact mem_powersetCard_univ.1 (mem_filter.1 hs).1

end Percolation.Network
