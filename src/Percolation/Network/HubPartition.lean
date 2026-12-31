/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.Basic

/-!
# Networks with at most one hidden member per hyperedge

Outline: `GUIDE.md` §10.4.

* `Network.termPartition_eq_sup_iSup_block`: if every hyperedge of a network on `T ⊕ A` has at most
  one hidden member, the terminal partition is the join of the blocks of the terminals attached
  to each hidden vertex by an open hyperedge, and of the terminal members of the open hyperedges.
  The proof labels each vertex by the class of the terminals attached to it (`Setoid.ker`).
-/

@[expose] public section

namespace Percolation

namespace Network

variable {T A E : Type*}

/-- **The partition of a hub network.** If every hyperedge has at most one hidden member, the
terminal partition is the join of the blocks of the terminals attached to a hidden vertex by an
open hyperedge, and of the blocks of the terminal members of the open hyperedges. -/
theorem termPartition_eq_sup_iSup_block (G : Network (T ⊕ A) E)
    (hG : ∀ e, ((G.members e).filter fun v => v.isRight).card ≤ 1) (ω : E → Bool) :
    G.termPartition Sum.inl ω =
      (⨆ a, Setoid.block {i | ∃ e, ω e = true ∧ Sum.inl i ∈ G.members e ∧
        Sum.inr a ∈ G.members e}) ⊔
      ⨆ (e) (_ : ω e = true), Setoid.block {i | Sum.inl i ∈ G.members e} := by
  set S := (⨆ a, Setoid.block {i | ∃ e, ω e = true ∧ Sum.inl i ∈ G.members e ∧
    Sum.inr a ∈ G.members e}) ⊔ ⨆ (e) (_ : ω e = true), Setoid.block {i | Sum.inl i ∈ G.members e}
      with hS
  have hSa : ∀ a, Setoid.block {i | ∃ e, ω e = true ∧ Sum.inl i ∈ G.members e ∧
      Sum.inr a ∈ G.members e} ≤ S := fun a => by
    rw [hS]; exact le_sup_of_le_left (le_iSup_of_le a le_rfl)
  have hSe : ∀ e, ω e = true → Setoid.block {i | Sum.inl i ∈ G.members e} ≤ S :=
    fun e he => by
    rw [hS]; exact le_sup_of_le_right (le_iSup₂_of_le e he le_rfl)
  -- the attachment relation of a vertex of `T ⊕ A` to a terminal
  let Att : T ⊕ A → T → Prop := Sum.elim (fun k i => i = k) fun a i =>
    ∃ e, ω e = true ∧ Sum.inl i ∈ G.members e ∧ Sum.inr a ∈ G.members e
  have hAtt : ∀ (y : T ⊕ A) (j k : T), Att y j → Att y k → S j k := by
    rintro (m | a) j k hj hk
    · have e1 : j = m := hj
      have e2 : k = m := hk
      rw [e1, e2]
    · exact hSa a (Setoid.block_rel.2 (Or.inr ⟨hj, hk⟩))
  -- `F v` is the `S`-class of the terminals attached to `v`
  have hF (v : T ⊕ A) (i : T) (hi : Att v i) : {j | ∃ k, Att v k ∧ S k j} = {j | S i j} :=
    Set.ext fun j => ⟨fun ⟨k, hk, hkj⟩ => S.trans' (hAtt v i k hi hk) hkj, fun h => ⟨i, hi, h⟩⟩
  have hle : G.conn ω ≤ Setoid.ker fun v => {j | ∃ k, Att v k ∧ S k j} := by
    rw [conn_eq_iSup]
    refine iSup₂_le fun e he => Setoid.block_le_iff.2 fun u hu w hw => ?_
    change {j | ∃ k, Att u k ∧ S k j} = {j | ∃ k, Att w k ∧ S k j}
    by_cases ha : ∃ a, Sum.inr a ∈ G.members e
    · obtain ⟨a, ha⟩ := ha
      have key : ∀ v ∈ G.members e,
          {j | ∃ k, Att v k ∧ S k j} = {j | ∃ k, Att (Sum.inr a) k ∧ S k j} := by
        rintro (i | b) hv
        · rw [hF (Sum.inl i) i rfl, hF (Sum.inr a) i ⟨e, he, hv, ha⟩]
        · rw [Sum.inr_injective (Finset.card_le_one.1 (hG e) _ (Finset.mem_filter.2 ⟨hv, rfl⟩) _
            (Finset.mem_filter.2 ⟨ha, rfl⟩))]
      rw [key u hu, key w hw]
    · simp only [not_exists] at ha
      obtain ⟨i, rfl⟩ : ∃ i, u = Sum.inl i := by
        rcases u with i | b
        exacts [⟨i, rfl⟩, absurd hu (ha b)]
      obtain ⟨j, rfl⟩ : ∃ j, w = Sum.inl j := by
        rcases w with j | b
        exacts [⟨j, rfl⟩, absurd hw (ha b)]
      have hij : S i j := hSe e he (Setoid.block_rel.2 (Or.inr ⟨hu, hw⟩))
      rw [hF (Sum.inl i) i rfl, hF (Sum.inl j) j rfl]
      exact Set.ext fun k => ⟨S.trans' (S.symm' hij), S.trans' hij⟩
  refine le_antisymm (fun x y hxy => ?_) ?_
  · have h : {j | S x j} = {j | S y j} := by
      rw [← hF (Sum.inl x) x rfl, ← hF (Sum.inl y) y rfl]
      exact hle ((Network.termPartition_apply G).1 hxy)
    exact (Set.ext_iff.1 h y).2 (S.refl' y)
  · rw [hS]
    refine sup_le (iSup_le fun a => Setoid.block_le_iff.2 fun x hx y hy => ?_)
      (iSup_le fun e => iSup_le fun he => Setoid.block_le_iff.2 fun x hx y hy => ?_)
    · obtain ⟨e₁, h₁, hx₁, ha₁⟩ := hx
      obtain ⟨e₂, h₂, hy₂, ha₂⟩ := hy
      rw [Network.termPartition_apply]
      have c1 : G.conn ω (Sum.inl x) (Sum.inr a) :=
        Relation.EqvGen.rel _ _ ⟨e₁, h₁, hx₁, ha₁⟩
      have c2 : G.conn ω (Sum.inl y) (Sum.inr a) :=
        Relation.EqvGen.rel _ _ ⟨e₂, h₂, hy₂, ha₂⟩
      exact (G.conn ω).trans' c1 ((G.conn ω).symm' c2)
    · rw [Network.termPartition_apply]
      exact Relation.EqvGen.rel _ _ ⟨e, he, hx, hy⟩

end Network

end Percolation
