/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.Basic

/-!
# Networks that are simple graphs

* `edgeNetwork H`: the bond network of the edges of a simple graph `H`.

A network in which every hyperedge has exactly two members, and in which different hyperedges have
different members, is the bond network `edgeNetwork H` of a simple graph `H`: the graph in which two
different vertices are adjacent when some hyperedge joins them, which is the open graph for the
configuration with all hyperedges open.

* `Network.exists_equiv_edgeSet`: a bijection of the hyperedges with the edges of `H` that respects
  membership.
* `Network.connected_openGraph_true`: the graph is connected when all vertices are in one cluster.
-/

@[expose] public section

namespace Percolation

variable {V E : Type*} [DecidableEq V]

/-- The bond network of the edges of a simple graph. -/
abbrev edgeNetwork (H : SimpleGraph V) : Network V H.edgeSet :=
  .ofBonds Subtype.val

/-- The edges of the open graph of `edgeNetwork H` are the open edges of `H`. -/
theorem mem_edgeSet_openGraph_edgeNetwork {H : SimpleGraph V} {ω : H.edgeSet → Bool} {e : Sym2 V} :
    e ∈ ((edgeNetwork H).openGraph ω).edgeSet ↔ ∃ h : e ∈ H.edgeSet, ω ⟨e, h⟩ = true := by
  induction e with | mk x y
  rw [SimpleGraph.mem_edgeSet, Network.openGraph_adj, Network.joins_iff]
  constructor
  · rintro ⟨hxy, e, he, hx, hy⟩
    have h : e.val = s(x, y) := (Sym2.mem_and_mem_iff hxy).1
      ⟨Network.mem_ofBonds.1 hx, Network.mem_ofBonds.1 hy⟩
    exact ⟨h ▸ e.property, (congrArg ω (Subtype.ext h.symm)).trans he⟩
  · rintro ⟨h, he⟩
    exact ⟨H.ne_of_adj h, ⟨s(x, y), h⟩, he, Network.mem_ofBonds.2 (Sym2.mem_mk_left x y),
      Network.mem_ofBonds.2 (Sym2.mem_mk_right x y)⟩

namespace Network

/-- **A network without loops and parallel edges is a simple graph.** If every hyperedge has two
members, and different hyperedges have different members, then the hyperedges correspond to the
edges of the graph of all pairs that are joined by a hyperedge. -/
theorem exists_equiv_edgeSet {G : Network V E} (h2 : ∀ e, (G.members e).card = 2)
    (hG : Function.Injective G.members) :
    ∃ g : E ≃ (G.openGraph fun _ => true).edgeSet,
      ∀ e v, v ∈ (edgeNetwork (G.openGraph fun _ => true)).members (g e) ↔ v ∈ G.members e := by
  choose x y hxy hmem using fun e => Finset.card_eq_two.1 (h2 e)
  have hadj : ∀ e, s(x e, y e) ∈ (G.openGraph fun _ => true).edgeSet := fun e =>
    G.openGraph_adj.2 ⟨hxy e, e, rfl, by simp [hmem], by simp [hmem]⟩
  have hv : ∀ e v, v ∈ s(x e, y e) ↔ v ∈ G.members e := fun e v => by simp [hmem]
  refine ⟨Equiv.ofBijective (fun e => ⟨s(x e, y e), hadj e⟩) ⟨fun e e' h => hG ?_, ?_⟩,
    fun e v => mem_ofBonds.trans (hv e v)⟩
  · have h : s(x e, y e) = s(x e', y e') := congrArg Subtype.val h
    exact Finset.ext fun v => by rw [← hv, ← hv, h]
  · rintro ⟨z, hz⟩
    induction z with | mk a b
    obtain ⟨hab, e, -, ha, hb⟩ := G.openGraph_adj.1 hz
    exact ⟨e, Subtype.ext ((Sym2.mem_and_mem_iff hab).1 ⟨(hv e a).2 ha, (hv e b).2 hb⟩)⟩

omit [DecidableEq V] in
/-- If all vertices are in one cluster when every hyperedge is open, the graph of all pairs that are
joined by a hyperedge is connected. -/
theorem connected_openGraph_true [Nonempty V] {G : Network V E}
    (hG : ∀ u v, G.conn (fun _ => true) u v) : (G.openGraph fun _ => true).Connected :=
  ⟨fun u v => G.conn_iff_reachable.1 (hG u v)⟩

end Network

end Percolation
