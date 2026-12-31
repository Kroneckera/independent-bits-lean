/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Budget.Exploration

/-!
# Depth-first explorations

A depth-first exploration keeps the vertices that it has found in a list, the newest ones first. It
reads a hyperedge at the first vertex of the list that has an unread one, and the vertices that it
finds are put in front of the list. Which hyperedge at a given vertex comes first is told by a rule
(`Network.EdgeRule`), for instance by a fixed order of the hyperedges at each vertex.

* `Network.depthFirst`: the depth-first exploration from a list of vertices.
* `Network.nonempty_exploration`: every root set has an exploration.
* `Network.charge_depthFirst_append`: start from the list `D ++ ℓ`, and let the cluster of `D` meet
  neither `ℓ` nor `a`. Then the vertices of this cluster get the same charges as in the exploration
  from `D` alone, in which the vertices of `ℓ` are protected. For all hyperedges at the cluster of
  `D` are read before a hyperedge at `ℓ`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*}

/-- The number of nonempty hyperedges. -/
def numNonempty [Fintype E] (G : Network V E) : ℕ :=
  #{e | (G.members e).Nonempty}

/-- Unfolding of `Network.numNonempty`. -/
theorem numNonempty_def [Fintype E] (G : Network V E) :
    G.numNonempty = #{e | (G.members e).Nonempty} :=
  rfl

variable [DecidableEq E]

/-- Erasing a nonempty hyperedge lowers the number of nonempty hyperedges. -/
theorem numNonempty_erase_lt [Fintype E] (G : Network V E) {e : E} (he : (G.members e).Nonempty) :
    (G.erase e).numNonempty < G.numNonempty := by
  refine card_lt_card ⟨fun f hf => ?_, fun h => ?_⟩
  · rcases eq_or_ne f e with rfl | hfe
    · simp at hf
    · simpa [hfe] using hf
  · have : e ∈ ({e | (G.members e).Nonempty} : Finset E) := by simpa using he
    simpa using h this

/-- A rule that selects a hyperedge at a given vertex of a network, but never one that contains the
vertex `a`. -/
structure EdgeRule (E : Type*) {V : Type*} (a : V) where
  /-- The hyperedge at the vertex `x` that is read next. -/
  next : Network V E → V → Option E
  /-- The selected hyperedge contains `x` and does not contain `a`. -/
  mem_of_next_eq_some {G : Network V E} {x : V} {e : E} :
    next G x = some e → x ∈ G.members e ∧ a ∉ G.members e
  /-- If no hyperedge is selected, all hyperedges at `x` contain `a`. -/
  mem_of_next_eq_none {G : Network V E} {x : V} :
    next G x = none → ∀ e, x ∈ G.members e → a ∈ G.members e

/-- There is a rule. -/
instance (a : V) : Nonempty (EdgeRule E a) := by
  classical
  refine ⟨⟨fun G x => if h : ∃ e, x ∈ G.members e ∧ a ∉ G.members e then some h.choose else none,
    fun {G x e} h => ?_, fun {G x} h e hx => ?_⟩⟩
  · split_ifs at h with hex
    exact Option.some.inj h ▸ hex.choose_spec
  · split_ifs at h with hex
    by_contra ha
    exact hex ⟨e, hx, ha⟩

variable [DecidableEq V] {a : V}

namespace EdgeRule

variable (ρ : EdgeRule E a) {G : Network V E} {ℓ : List V}

/-- The hyperedge that a depth-first exploration reads next, when it has found the vertices of the
list `ℓ`. -/
def first (G : Network V E) (ℓ : List V) : Option E :=
  ℓ.findSome? (ρ.next G)

variable {ρ}

omit [DecidableEq E] in
/-- The hyperedge that is read next meets the list and does not contain `a`. -/
theorem of_first_eq_some {e : E} (h : ρ.first G ℓ = some e) :
    ¬Disjoint (G.members e) ℓ.toFinset ∧ a ∉ G.members e := by
  obtain ⟨x, hx, hxe⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨h1, h2⟩ := ρ.mem_of_next_eq_some hxe
  exact ⟨not_disjoint_iff.2 ⟨x, h1, List.mem_toFinset.2 hx⟩, h2⟩

omit [DecidableEq E] in
/-- If there is no next hyperedge, every hyperedge that meets the list contains `a`. -/
theorem of_first_eq_none (h : ρ.first G ℓ = none) (e : E)
    (he : ¬Disjoint (G.members e) ℓ.toFinset) : a ∈ G.members e := by
  obtain ⟨x, hxe, hx⟩ := not_disjoint_iff.1 he
  exact ρ.mem_of_next_eq_none (List.findSome?_eq_none_iff.1 h x (List.mem_toFinset.1 hx)) e hxe

omit [DecidableEq E] [DecidableEq V] in
/-- The first list comes first. -/
theorem first_append {D : List V} {e : E} (h : ρ.first G D = some e) :
    ρ.first G (D ++ ℓ) = some e := by
  rw [first, List.findSome?_append]
  rw [first] at h
  rw [h, Option.some_or]

end EdgeRule

/-- The members of the hyperedge `e` that are not in the list `ℓ`, put in front of `ℓ`. -/
noncomputable def pushMembers (G : Network V E) (e : E) (ℓ : List V) : List V :=
  (G.members e \ ℓ.toFinset).toList ++ ℓ

omit [DecidableEq E] in
/-- The new list consists of the old vertices and of the members of `e`. -/
theorem toFinset_pushMembers (G : Network V E) (e : E) (ℓ : List V) :
    (G.pushMembers e ℓ).toFinset = ℓ.toFinset ∪ G.members e := by
  rw [pushMembers, List.toFinset_append, toList_toFinset, sdiff_union_self_eq_union, union_comm]

omit [DecidableEq E] in
/-- The new members are put in front of the first list, if none of them is in the second one. -/
theorem pushMembers_append (G : Network V E) {e : E} (D : List V) {ℓ : List V}
    (h : Disjoint (G.members e) ℓ.toFinset) :
    G.pushMembers e (D ++ ℓ) = G.pushMembers e D ++ ℓ := by
  rw [pushMembers, pushMembers, List.append_assoc, List.toFinset_append, ← sdiff_sdiff_left,
    sdiff_eq_self_of_disjoint (h.mono_left sdiff_subset)]

/-- **The depth-first exploration** from the list `ℓ`, for the rule `ρ`. It reads the hyperedge that
`ρ` selects at the first vertex of the list for which there is one. If this hyperedge is open, its
new members are put in front of the list. -/
noncomputable def depthFirst [Fintype E] (ρ : EdgeRule E a) (G : Network V E) (ℓ : List V) :
    Exploration a G ℓ.toFinset :=
  match h : ρ.first G ℓ with
  | none => .stop fun e he => Or.inl (EdgeRule.of_first_eq_none h e he)
  | some e =>
    have : (G.erase e).numNonempty < G.numNonempty := G.numNonempty_erase_lt
      ((not_disjoint_iff_nonempty_inter.1 (EdgeRule.of_first_eq_some h).1).mono inter_subset_left)
    .read e (EdgeRule.of_first_eq_some h).1 (EdgeRule.of_first_eq_some h).2
      (G.toFinset_pushMembers e ℓ) (depthFirst ρ (G.erase e) ℓ)
      (depthFirst ρ (G.erase e) (G.pushMembers e ℓ))
termination_by G.numNonempty

/-- **Every root set has an exploration.** -/
theorem nonempty_exploration [Finite E] (a : V) (G : Network V E) (U : Finset V) :
    Nonempty (Exploration a G U) := by
  have := Fintype.ofFinite E
  obtain ⟨ρ⟩ : Nonempty (EdgeRule E a) := inferInstance
  have h := depthFirst ρ G U.toList
  rw [toList_toFinset] at h
  exact ⟨h⟩

variable [Fintype V] [Fintype E] (G : Network V E) (ρ : EdgeRule E a) (p : E → ℝ) (R : Finset V)

/-- When nothing is left to read, there are no charges. -/
theorem charge_depthFirst_of_none {ℓ : List V} (h : ρ.first G ℓ = none) (ω : E → Bool) (c : V) :
    (depthFirst ρ G ℓ).charge p R ω c = 0 := by
  rw [depthFirst]
  split
  · exact Exploration.charge_stop ..
  · simp_all

open Classical in
/-- **The recursion for the charges** of a depth-first exploration. -/
theorem charge_depthFirst_of_some {ℓ : List V} {e : E} (h : ρ.first G ℓ = some e) (ω : E → Bool)
    (c : V) : (depthFirst ρ G ℓ).charge p R ω c =
      if ω e = true then (depthFirst ρ (G.erase e) (G.pushMembers e ℓ)).charge p R ω c +
        (if c ∈ (G.erase e).cluster ω (ℓ.toFinset ∪ G.members e) ∧
          c ∉ (G.erase e).cluster ω ℓ.toFinset then
          (1 - p e) * G.edgeRisk p a (ℓ.toFinset ∪ R) e else 0)
      else (depthFirst ρ (G.erase e) ℓ).charge p R ω c := by
  rw [depthFirst]
  split
  · simp_all
  · rename_i f hf
    obtain rfl : e = f := Option.some.inj (h.symm.trans hf)
    rw [Exploration.charge_read]
    simp only [G.toFinset_pushMembers]

/-- **Depth first.** Let the cluster of `D` contain neither `a` nor a vertex of `ℓ`. Then its
vertices get the same charges in the depth-first exploration from `D ++ ℓ` as in the one from `D`,
in which `ℓ` is protected. -/
theorem charge_depthFirst_append (D ℓ : List V) {ω : E → Bool} (ha : a ∉ G.cluster ω D.toFinset)
    (hℓ : Disjoint (G.cluster ω D.toFinset) ℓ.toFinset) {c : V} (hc : c ∈ G.cluster ω D.toFinset) :
    (depthFirst ρ G (D ++ ℓ)).charge p R ω c =
      (depthFirst ρ G D).charge p (R ∪ ℓ.toFinset) ω c := by
  classical
  induction hn : G.numNonempty using Nat.strong_induction_on generalizing G D with
  | _ n ih =>
  subst hn
  cases h : ρ.first G D with
  | none =>
    have hcl : G.cluster ω D.toFinset ⊆ D.toFinset :=
      G.cluster_subset subset_rfl fun e he hd => absurd
        (G.members_subset_cluster he (fun hd' => hd (hd'.mono_right (G.subset_cluster ω _)))
          (EdgeRule.of_first_eq_none h e hd)) ha
    rw [G.charge_depthFirst_of_none ρ p _ h, Exploration.charge_eq_zero_of_mem]
    rw [List.toFinset_append]
    exact mem_union_left _ (hcl hc)
  | some e =>
    have hD := (EdgeRule.of_first_eq_some h).1
    have hlt : (G.erase e).numNonempty < G.numNonempty := G.numNonempty_erase_lt
      ((not_disjoint_iff_nonempty_inter.1 hD).mono inter_subset_left)
    rw [G.charge_depthFirst_of_some ρ p R (EdgeRule.first_append h),
      G.charge_depthFirst_of_some ρ p _ h]
    cases hω : ω e with
    | false =>
      have hcl := G.cluster_eq_erase_of_closed hω D.toFinset
      simp only [Bool.false_eq_true, ite_false]
      exact ih _ hlt (G.erase e) D (hcl ▸ ha) (hcl ▸ hℓ) (hcl ▸ hc) rfl
    | true =>
      have hcl := G.cluster_eq_erase_union hω hD
      have heC : G.members e ⊆ G.cluster ω D.toFinset :=
        G.members_subset_cluster hω fun hd => hD (hd.mono_right (G.subset_cluster ω _))
      have hcℓ : c ∉ (G.erase e).cluster ω ℓ.toFinset := fun hcl' =>
        disjoint_left.1 (G.disjoint_cluster_iff.2 (G.disjoint_cluster_comm.1 hℓ.symm)) hc
          (G.erase_cluster_subset e ω _ hcl')
      rw [hcl] at ha hℓ hc
      simp only [ite_true]
      rw [G.pushMembers_append D (hℓ.mono_left (hcl ▸ heC)),
        ih _ hlt (G.erase e) (G.pushMembers e D) (by rwa [toFinset_pushMembers])
          (by rwa [toFinset_pushMembers]) (by rwa [toFinset_pushMembers]) rfl]
      have e₁ : D.toFinset ∪ ℓ.toFinset ∪ G.members e = D.toFinset ∪ G.members e ∪ ℓ.toFinset :=
        union_right_comm ..
      have e₂ : D.toFinset ∪ ℓ.toFinset ∪ R = D.toFinset ∪ (R ∪ ℓ.toFinset) := by
        rw [union_assoc, union_comm R]
      have h₁ : ∀ W : Finset V, c ∈ (G.erase e).cluster ω (W ∪ ℓ.toFinset) ↔
          c ∈ (G.erase e).cluster ω W := fun W => by rw [mem_cluster_union, or_iff_left hcℓ]
      simp only [List.toFinset_append, e₁, e₂, h₁]

end Percolation.Network
