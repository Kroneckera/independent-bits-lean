/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.Operations

/-!
# Detaching hyperedges from their members

Outline: `GUIDE.md` §5.6.

* `Network.subdivideOn G K`: the network in which every hyperedge of `K` has an additional member of
  its own, a private vertex. If the hyperedge is then detached from one of its members, its state
  remains random, and the private vertex records it.
* `Network.subdivide_eq_subdivideOn_univ`: with private vertices in all hyperedges this is
  `Network.subdivide G`.
-/

@[expose] public section

open Finset

namespace Percolation.Network

variable {V E : Type*} [DecidableEq E]

/-- The network in which every hyperedge `e` of `K` has the additional private vertex `.inr e`. -/
def subdivideOn (G : Network V E) (K : Finset E) : Network (V ⊕ E) E where
  members e := (G.members e).disjSum (if e ∈ K then {e} else ∅)

/-- The members of a hyperedge of `K`. -/
theorem members_subdivideOn_of_mem (G : Network V E) {K : Finset E} {e : E} (h : e ∈ K) :
    (G.subdivideOn K).members e = (G.members e).disjSum {e} := by
  simp only [subdivideOn, h, ite_true]

/-- The members of a hyperedge outside `K`. -/
theorem members_subdivideOn_of_notMem (G : Network V E) {K : Finset E} {e : E} (h : e ∉ K) :
    (G.subdivideOn K).members e = (G.members e).disjSum ∅ := by
  simp only [subdivideOn, h, ite_false]

/-- `Network.subdivide` puts a private vertex into every hyperedge. -/
theorem subdivide_eq_subdivideOn_univ [Fintype E] (G : Network V E) :
    G.subdivide = G.subdivideOn univ :=
  Network.ext (funext fun e => (G.members_subdivideOn_of_mem (mem_univ e)).symm)

/-- The old vertices of a hyperedge. -/
@[simp]
theorem inl_mem_subdivideOn {G : Network V E} {K : Finset E} {e : E} {v : V} :
    Sum.inl v ∈ (G.subdivideOn K).members e ↔ v ∈ G.members e :=
  inl_mem_disjSum

/-- The private vertex of a hyperedge. -/
@[simp]
theorem inr_mem_subdivideOn {G : Network V E} {K : Finset E} {e f : E} :
    Sum.inr f ∈ (G.subdivideOn K).members e ↔ f = e ∧ e ∈ K := by
  refine inr_mem_disjSum.trans ?_
  split_ifs with h <;> simp [h]

/-- A hyperedge outside `K` may be erased before or after the subdivision. -/
theorem erase_subdivideOn (G : Network V E) {K : Finset E} {e : E} (h : e ∉ K) :
    (G.subdivideOn K).erase e = (G.erase e).subdivideOn K := by
  ext f v
  rcases eq_or_ne f e with rfl | hf
  · rcases v with v | g <;> simp [h]
  · rcases v with v | g <;> simp [hf]

/-- After the hyperedge `e` has been erased, neither its members nor its private vertex matter. -/
theorem erase_subdivideOn_insert (G : Network V E) {K : Finset E} {e : E} (h : e ∉ K)
    (M : Finset V) :
    ((G.setMembers e M).subdivideOn (insert e K)).erase e = (G.erase e).subdivideOn K := by
  ext f v
  rcases eq_or_ne f e with rfl | hf
  · rcases v with v | g <;> simp [h]
  · rcases v with v | g <;> simp [hf]

/-- Without private vertices the clusters are those of `G`. -/
theorem conn_subdivideOn_empty (G : Network V E) (ω : E → Bool) {a b : V} :
    (G.subdivideOn ∅).conn ω (.inl a) (.inl b) ↔ G.conn ω a b := by
  classical
  have h : G.subdivideOn ∅ = G.map Sum.inl := by
    ext f v
    rcases v with v | g <;> simp
  rw [h, conn_map, Setoid.map_rel_map_iff _ Sum.inl_injective]

/-- If the hyperedges of `K` have at most one member in a bond network, the subdivided network is
a bond network. -/
theorem IsBond.subdivideOn {G : Network V E} (hG : G.IsBond) {K : Finset E}
    (hK : ∀ e ∈ K, #(G.members e) ≤ 1) : (G.subdivideOn K).IsBond := fun e => by
  by_cases h : e ∈ K
  · rw [members_subdivideOn_of_mem G h, card_disjSum, card_singleton]
    exact Nat.add_le_add_right (hK e h) 1
  · rw [members_subdivideOn_of_notMem G h, card_disjSum, card_empty]
    exact hG e

omit [DecidableEq E] in
/-- A network with fewer members has a smaller open graph. -/
theorem openGraph_le_of_members_subset {G H : Network V E} (h : ∀ e, G.members e ⊆ H.members e)
    (ω : E → Bool) : G.openGraph ω ≤ H.openGraph ω := fun x y hxy => by
  rw [openGraph_adj] at hxy ⊢
  obtain ⟨hne, e, he, hx, hy⟩ := hxy
  exact ⟨hne, e, he, h e hx, h e hy⟩

/-- If every hyperedge of `G` at `x` has the only member `x`, then in the subdivided network `x` is
joined to no other old vertex. -/
theorem not_conn_subdivideOn {G : Network V E} {K : Finset E} {x a : V}
    (hx : ∀ e, x ∈ G.members e → G.members e = {x}) (ha : a ≠ x) (ω : E → Bool) :
    ¬(G.subdivideOn K).conn ω (.inl x) (.inl a) := fun h => by
  -- the cluster of `x` consists of `x` and of private vertices of the hyperedges at `x`
  let g : V ⊕ E → Prop := Sum.elim (· = x) fun e => x ∈ G.members e
  have key : ∀ e, ∀ w ∈ (G.subdivideOn K).members e, g w = (x ∈ G.members e) := fun e w hw => by
    rcases w with w | f
    · have hw := inl_mem_subdivideOn.1 hw
      refine propext ⟨fun h : w = x => h ▸ hw, fun h => ?_⟩
      exact mem_singleton.1 (hx e h ▸ hw)
    · rw [(inr_mem_subdivideOn.1 hw).1]
      rfl
  have hle : (G.subdivideOn K).conn ω ≤ Setoid.ker g := Setoid.eqvGen_le
    fun u v ⟨e, _, hu, hv⟩ => (key e u hu).trans (key e v hv).symm
  exact ha ((eq_iff_iff.1 (hle h)).1 rfl)

end Percolation.Network
