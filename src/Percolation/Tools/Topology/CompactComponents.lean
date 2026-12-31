/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Separation.Regular

/-!
# Separating connected components of compact sets

Outline: `GUIDE.md` §10.9. Two facts about compact sets used to show that a point lies in the
connected component of one of finitely many given points (coordinate faces of the law spaces).

* `IsCompact.exists_isOpen_of_disjoint_connectedComponentIn`: in a Hausdorff space, a compact set
  `F` is covered by two disjoint open sets, one containing a point `x ∈ F` and the other a finite
  subset of `F` disjoint from the connected component of `x` in `F`. In a compact Hausdorff space
  the component of a point is the intersection of its clopen neighbourhoods.
* `IsCompact.exists_gt_forall_lt_imp_mem`: if every point of a compact set `K` with `g ≤ a` lies
  in an open set `W`, for a function `g` continuous on `K`, then so does every point with `g < b`,
  for some `b > a`.
-/

@[expose] public section

open Set

variable {X : Type*} [TopologicalSpace X]

/-- In a Hausdorff space, a compact set `F` is covered by two disjoint open sets, one containing a
point `x ∈ F` and the other containing a finite subset `D` of `F` disjoint from the connected
component of `x` in `F`. -/
theorem IsCompact.exists_isOpen_of_disjoint_connectedComponentIn [T2Space X] {F : Set X}
    (hF : IsCompact F) {x : X} (hx : x ∈ F) {D : Set X} (hD : D.Finite) (hDF : D ⊆ F)
    (h : Disjoint D (connectedComponentIn F x)) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ F ⊆ U ∪ V ∧ x ∈ U ∧ D ⊆ V := by
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF
  -- for each point of `D` a clopen set of `F` contains `x` and misses it
  have hy (y : F) (hyD : y.val ∈ D) : ∃ s : Set F, IsClopen s ∧ ⟨x, hx⟩ ∈ s ∧ y ∉ s := by
    have hyC : y ∉ connectedComponent (⟨x, hx⟩ : F) := fun hc =>
      h.ne_of_mem hyD (connectedComponentIn_eq_image hx ▸ mem_image_of_mem _ hc) rfl
    rw [connectedComponent_eq_iInter_isClopen, mem_iInter] at hyC
    push Not at hyC
    obtain ⟨⟨s, hs, hxs⟩, hys⟩ := hyC
    exact ⟨s, hs, hxs, hys⟩
  choose! S hS using hy
  set T := ⋂ y ∈ (Subtype.val ⁻¹' D : Set F), S y
  have hT : IsClopen T :=
    (hD.preimage Subtype.val_injective.injOn).isClopen_biInter fun y hy => (hS y hy).1
  obtain ⟨U, V, hU, hV, hTU, hTV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (hT.isClosed.isCompact.image continuous_subtypeVal)
    (hT.isOpen.isClosed_compl.isCompact.image continuous_subtypeVal)
    ((disjoint_image_iff Subtype.val_injective).2 disjoint_compl_right)
  refine ⟨U, V, hU, hV, hUV, fun z hz => ?_, hTU ⟨_, mem_iInter₂.2 fun y hy => (hS y hy).2.1, rfl⟩,
    fun d hd => hTV ⟨⟨d, hDF hd⟩, fun hdT => (hS _ hd).2.2 (mem_iInter₂.1 hdT _ hd), rfl⟩⟩
  by_cases hzT : (⟨z, hz⟩ : F) ∈ T
  exacts [Or.inl (hTU ⟨_, hzT, rfl⟩), Or.inr (hTV ⟨_, hzT, rfl⟩)]

/-- If a function `g` continuous on a compact set `K` exceeds `a` outside an open set `W`, then for
some `b > a` every point of `K` with `g < b` lies in `W`. -/
theorem IsCompact.exists_gt_forall_lt_imp_mem {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [ClosedIicTopology α] [NoMaxOrder α] {K W : Set X} (hK : IsCompact K) (hW : IsOpen W)
    {g : X → α} (hg : ContinuousOn g K) {a : α} (h : ∀ x ∈ K, g x ≤ a → x ∈ W) :
    ∃ b > a, ∀ x ∈ K, g x < b → x ∈ W := by
  obtain ⟨b, hab, hb⟩ := (hK.diff hW).exists_forall_le' (hg.mono sdiff_subset)
    fun x hx => lt_of_not_ge fun hle => hx.2 (h x hx.1 hle)
  exact ⟨b, hab, fun x hxK hgx => by_contra fun hxW => (hb x ⟨hxK, hxW⟩).not_gt hgx⟩
