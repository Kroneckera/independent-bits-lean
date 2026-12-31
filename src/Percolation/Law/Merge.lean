/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Product
public import Percolation.Law.Classes

/-!
# Merging parallel hyperedges

Hyperedges with the same members can be replaced by one hyperedge, which is open if one of them is
open (`Network.termLaw_eq_of_members_eq`). So the laws of all networks with the vertices `V` and
members of the hyperedges in a finite list are the laws of one network with these hyperedges, for
instance the laws of all networks with a given number of hidden vertices.
-/

@[expose] public section

open BernoulliCube

namespace Percolation.Network

variable {V T E E' : Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']

/-- **Merging parallel hyperedges.** Let every hyperedge `e` of `G` have the members of the
hyperedge `f e` of `G'`. Then the law of the terminals in `G` is the law in `G'`, if a hyperedge
`e'` of `G'` is open with the probability that some `e` with `f e = e'` is open. -/
theorem termLaw_eq_of_members_eq (G : Network V E) (G' : Network V E') (f : E → E')
    (hf : ∀ e, G.members e = G'.members (f e)) (t : T → V) (p : E → ℝ) :
    G.termLaw t p = G'.termLaw t fun e' => bernProb p {ω | ∃ e, f e = e' ∧ ω e = true} := by
  let z : (E → Bool) → E' → Bool := fun ω e' => decide (∃ e, f e = e' ∧ ω e = true)
  have hconn (ω : E → Bool) : G.conn ω = G'.conn (z ω) := conn_congr fun x y => by
    constructor
    · rintro ⟨e, he, hx, hy⟩
      exact ⟨f e, decide_eq_true ⟨e, rfl, he⟩, hf e ▸ hx, hf e ▸ hy⟩
    · rintro ⟨e', he', hx, hy⟩
      obtain ⟨e, rfl, he⟩ := of_decide_eq_true he'
      exact ⟨e, he, (hf e).symm ▸ hx, (hf e).symm ▸ hy⟩
  have hD : Pairwise (Function.onFun Disjoint fun e' => {e | f e = e'}) := fun a b hab =>
    Set.disjoint_left.2 fun e (ha : f e = a) (hb : f e = b) => hab (ha.symm.trans hb)
  have hz (e' : E') : DependsOn (fun ω => z ω e') {e | f e = e'} := fun ω ω' h => by
    simp only [z, decide_eq_decide]
    exact exists_congr fun e => and_congr_right fun he => by rw [h e he]
  funext π
  have h := bernExp_comp_of_dependsOn p z hD hz ({ω' | G'.termPartition t ω' = π}.indicator 1)
  simp only [z, decide_eq_true_eq] at h
  rw [termLaw_apply, termLaw_apply]
  refine Eq.trans ?_ h
  refine bernExp_congr p fun ω => ?_
  simp only [termPartition, hconn]
  rfl

end Percolation.Network
