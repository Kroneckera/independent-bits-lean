/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.Countable
public import Percolation.Network.OfSimpleGraph

/-!
# Retractions and isomorphisms of countable networks

Outline: `GUIDE.md` §12.2.

* `Network.conn_iff_of_retraction`, `Network.connProb_eq_of_retraction`: if a part `G` of a network
  `G'` is a retract, that is, if a map of the vertices back to `G` contracts every hyperedge outside
  of `G` to one vertex, then percolation between vertices of `G` is the same in `G'` and in `G`
  alone. This is so if whoever leaves `G` has to come back through the same vertex.
* `connProb_edgeNetwork_iso`: percolation with one bias on a simple graph is invariant under
  isomorphisms of graphs.
-/

@[expose] public section

open BernoulliCube

namespace Percolation

/-- **Retraction of a configuration.** Let `f` embed the network `G` in `G'`, with the map `g` of
the hyperedges, and let `r` be a map of the vertices back with `r ∘ f = id` that sends every
hyperedge of `G'` into its preimage in `G`, or to a single vertex. Then two vertices of `G` are
joined in `G'` exactly when they are joined in `G`. -/
theorem Network.conn_iff_of_retraction {V V' E E' : Type*} {G : Network V E} {G' : Network V' E'}
    (f : V → V') {g : E → E'} (h : ∀ e, ∀ v ∈ G.members e, f v ∈ G'.members (g e)) (r : V' → V)
    (hr : ∀ v, r (f v) = v)
    (hr' : ∀ e', (∃ e, g e = e' ∧ ∀ v ∈ G'.members e', r v ∈ G.members e) ∨
      ∀ v ∈ G'.members e', ∀ w ∈ G'.members e', r v = r w)
    (ω : E' → Bool) (x y : V) : G'.conn ω (f x) (f y) ↔ G.conn (ω ∘ g) x y := by
  refine ⟨fun hω => ?_, fun hω => conn_of_hom f g h hω⟩
  have hmem : f y ∈ {v | G.conn (ω ∘ g) x (r v)} := by
    refine G'.mem_of_conn (fun e he a ha hax b hb => ?_) hω ?_
    · rcases hr' e with ⟨e₀, rfl, he₀⟩ | hc
      · exact (G.conn _).trans' hax (conn_of_mem_members he (he₀ a ha) (he₀ b hb))
      · change G.conn (ω ∘ g) x (r b)
        rwa [← hc a ha b hb]
    · change G.conn (ω ∘ g) x (r (f x))
      rw [hr]
  change G.conn (ω ∘ g) x (r (f y)) at hmem
  rwa [hr] at hmem

/-- **Retraction.** If the network `G` is a retract of `G'` as in `Network.conn_iff_of_retraction`,
embedded injectively on the hyperedges, then the connection probabilities between vertices of `G`
are the same in `G'` and in `G`. -/
theorem Network.connProb_eq_of_retraction {V V' E E' : Type*} [Countable E] {G : Network V E}
    {G' : Network V' E'} (f : V → V') {g : E → E'} (hg : Function.Injective g)
    (h : ∀ e, ∀ v ∈ G.members e, f v ∈ G'.members (g e)) (r : V' → V) (hr : ∀ v, r (f v) = v)
    (hr' : ∀ e', (∃ e, g e = e' ∧ ∀ v ∈ G'.members e', r v ∈ G.members e) ∨
      ∀ v ∈ G'.members e', ∀ w ∈ G'.members e', r v = r w)
    (p : E' → unitInterval) (x y : V) :
    G'.connProb p (f x) (f y) = G.connProb (p ∘ g) x y := by
  rw [connProb_def, connProb_def, ← (measurePreserving_bernMeasure_comp p hg).measureReal_preimage
    (G.measurableSet_setOf_conn x y).nullMeasurableSet]
  exact congrArg _ (Set.ext fun ω => conn_iff_of_retraction f h r hr hr' ω x y)

/-- An isomorphism of simple graphs preserves the connection probabilities of percolation with one
bias. -/
theorem connProb_edgeNetwork_iso {V V' : Type*} [DecidableEq V] [DecidableEq V'] [Countable V]
    {H : SimpleGraph V} {H' : SimpleGraph V'} (φ : H ≃g H') (p : unitInterval) (x y : V) :
    (edgeNetwork H').connProb (fun _ => p) (φ x) (φ y) =
      (edgeNetwork H).connProb (fun _ => p) x y := by
  refine Network.connProb_relabel φ.toEquiv φ.mapEdgeSet (fun e v => ?_) (fun _ => p) x y
  rw [Network.mem_ofBonds, Network.mem_ofBonds]
  change φ v ∈ Sym2.map φ e.val ↔ v ∈ e.val
  rw [Sym2.mem_map]
  exact ⟨fun ⟨a, ha, hav⟩ => φ.injective hav ▸ ha, fun hv => ⟨v, hv, rfl⟩⟩

end Percolation
