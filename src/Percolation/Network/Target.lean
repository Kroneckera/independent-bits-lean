/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.Operations
public import Percolation.Network.Relabel

/-!
# A new vertex joined to given vertices

Outline: `GUIDE.md` §5.6.

`G.withTarget t` is the network `G` with one more vertex, the *target* `none`, and a new edge from
the vertex `t a` to the target for every `a : L`.

* `Network.conn_withTarget_none_iff`: a vertex is joined to the target exactly when it is joined in
  `G` to a vertex with an open edge to the target.
* `Network.conn_withTarget_some_iff`: two vertices of `G` are joined exactly when they are joined in
  `G`, or both are joined to the target.
-/

@[expose] public section

open Finset

namespace Percolation

namespace Network

variable {V E L : Type*}

section Target

variable [DecidableEq V] (G : Network V E) (t : L → V)

/-- The network `G` with a new vertex `none` and an edge from `t a` to it for every `a`. -/
def withTarget : Network (Option V) (E ⊕ L) where
  members
    | .inl e => (G.members e).map Function.Embedding.some
    | .inr a => {some (t a), none}

variable {G t}

/-- The network with a target is a bond network. -/
theorem IsBond.withTarget (hG : G.IsBond) : (G.withTarget t).IsBond
  | .inl e => (card_map _).trans_le (hG e)
  | .inr _ => card_le_two

variable {ω : E ⊕ L → Bool} {u v : V}

private theorem conn_withTarget_of_conn (h : G.conn (ω ∘ .inl) u v) :
    (G.withTarget t).conn ω (some u) (some v) :=
  conn_of_hom some .inl (fun _ _ hv => mem_map_of_mem Function.Embedding.some hv) h

private theorem conn_target {a : L} (ha : ω (.inr a) = true) :
    (G.withTarget t).conn ω (some (t a)) none :=
  conn_of_mem_members ha (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))

/-- The cluster of `u` in `G` is not left if no vertex of it has an open edge to the target. -/
private theorem conn_of_conn_withTarget (hno : ¬∃ a, ω (.inr a) = true ∧ G.conn (ω ∘ .inl) u (t a))
    {w : Option V} (h : (G.withTarget t).conn ω (some u) w) :
    ∃ v, w = some v ∧ G.conn (ω ∘ .inl) u v := by
  refine (G.withTarget t).mem_of_conn (W := {w | ∃ v, w = some v ∧ G.conn (ω ∘ .inl) u v})
    (fun e he x hx hxW y hy => ?_) h ⟨u, rfl, (G.conn _).refl' u⟩
  obtain ⟨v, rfl, hv⟩ := hxW
  rcases e with e | a
  · obtain ⟨v', hv', hvv⟩ := mem_map.1 (show some v ∈ (G.members e).map _ from hx)
    obtain ⟨y', hy', rfl⟩ := mem_map.1 (show y ∈ (G.members e).map _ from hy)
    obtain rfl : v' = v := Option.some.inj hvv
    exact ⟨y', rfl, (G.conn _).trans' hv (conn_of_mem_members he hv' hy')⟩
  · have hx : some v ∈ ({some (t a), none} : Finset (Option V)) := hx
    rcases mem_insert.1 hx with h' | h'
    · exact absurd ⟨a, he, Option.some.inj h' ▸ hv⟩ hno
    · exact absurd (mem_singleton.1 h') (Option.some_ne_none v)

/-- A vertex is joined to the target exactly when it is joined to a vertex with an open edge to the
target. -/
theorem conn_withTarget_none_iff : (G.withTarget t).conn ω (some u) none ↔
    ∃ a, ω (.inr a) = true ∧ G.conn (ω ∘ .inl) u (t a) := by
  constructor
  · intro h
    by_contra hno
    obtain ⟨v, hv, -⟩ := conn_of_conn_withTarget hno h
    exact (Option.some_ne_none v) hv.symm
  · rintro ⟨a, ha, h⟩
    exact ((G.withTarget t).conn ω).trans' (conn_withTarget_of_conn h) (conn_target ha)

/-- Two vertices of `G` are joined exactly when they are joined in `G`, or both of them are joined
to the target. -/
theorem conn_withTarget_some_iff : (G.withTarget t).conn ω (some u) (some v) ↔
    G.conn (ω ∘ .inl) u v ∨ (∃ a, ω (.inr a) = true ∧ G.conn (ω ∘ .inl) u (t a)) ∧
      ∃ a, ω (.inr a) = true ∧ G.conn (ω ∘ .inl) v (t a) := by
  constructor
  · intro h
    by_cases hu : ∃ a, ω (.inr a) = true ∧ G.conn (ω ∘ .inl) u (t a)
    · by_cases hv : ∃ a, ω (.inr a) = true ∧ G.conn (ω ∘ .inl) v (t a)
      · exact .inr ⟨hu, hv⟩
      · obtain ⟨w, hw, h'⟩ := conn_of_conn_withTarget hv (((G.withTarget t).conn ω).symm' h)
        obtain rfl := Option.some.inj hw
        exact .inl ((G.conn _).symm' h')
    · obtain ⟨w, hw, h'⟩ := conn_of_conn_withTarget hu h
      obtain rfl := Option.some.inj hw
      exact .inl h'
  · rintro (h | ⟨hu, hv⟩)
    · exact conn_withTarget_of_conn h
    · exact ((G.withTarget t).conn ω).trans' (conn_withTarget_none_iff.2 hu)
        (((G.withTarget t).conn ω).symm' (conn_withTarget_none_iff.2 hv))

end Target

end Network

end Percolation
