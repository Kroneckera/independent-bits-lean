/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Node
public import Percolation.Influence.HyperedgeClock.Clock.Survival
public import Percolation.Network.Countable
public import Percolation.Network.Deletion
public import Percolation.Network.FreshExterior

/-!
# Histories just before the first successful port

Explore the opposite terminal and every earlier port at once. Agreement on the explored
edges fixes their clusters, so only the exterior connection of the seed remains to be
checked. See `GUIDE.md` §11.6.
-/

@[expose] public section

open Finset Percolation.Influence.Clock

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [LinearOrder V] {G : Network V E} {a b t u : V}
  {j : PortLabel V E} {arm : Bool} {ω x : E → Bool}

open scoped Classical in
private noncomputable def roots (G : Network V E) (u : V) (arm : Bool)
    (j : PortLabel V E) : Finset V :=
  insert u ((G.members j.edge).filter fun v => linearLt v (PortLabel.port arm j))

private def Selected (G : Network V E) (t u : V) (arm : Bool) (j : PortLabel V E)
    (ω : E → Bool) : Prop :=
  ¬G.conn ω t u ∧ firstPortIn G (G.conn ω) j.edge t (PortLabel.port arm j) ∧
    firstPortIn G (G.conn ω) j.edge u (PortLabel.port (!arm) j)

private theorem selected_iff [DecidableEq E] (n : ℝ) :
    Selected G (if arm then b else a) (if arm then a else b) arm j ω ↔
      (hyperedgeModel G a b n).event j (G.conn ω) := by
  cases arm
  · exact Iff.rfl
  · exact and_congr (not_congr (G.conn ω).comm') and_comm

variable [Fintype V] [Fintype E]

private noncomputable def history (G : Network V E) (u : V) (arm : Bool)
    (j : PortLabel V E) (ω : E → Bool) : ArmState (PortLabel V E) V E :=
  let R := G.exploredEdges (roots G u arm j) ω
  ⟨j, R, R.filter (fun e => ω e = false), R.filter (fun e => ω e = true), PortLabel.port arm j⟩

/-- A possible history on this arm: the interior of some completion with the given label. -/
@[no_expose] def IsPretrial (G : Network V E) (a b : V) (arm : Bool)
    (γ : ArmState (PortLabel V E) V E) : Prop :=
  ∃ ω, Selected G (if arm then b else a) (if arm then a else b) arm γ.label ω ∧
    γ = history G (if arm then a else b) arm γ.label ω

private theorem interior_history : (history G u arm j ω).Interior x ↔
    ∀ e ∈ G.exploredEdges (roots G u arm j) ω, x e = ω e := by
  constructor
  · rintro ⟨hp, hn⟩ e he
    cases h : ω e
    · exact hn e (mem_filter.mpr ⟨he, h⟩)
    · exact hp e (mem_filter.mpr ⟨he, h⟩)
  · intro h
    exact ⟨fun e he => (h e (mem_filter.mp he).1).trans (mem_filter.mp he).2,
      fun e he => (h e (mem_filter.mp he).1).trans (mem_filter.mp he).2⟩

private theorem history_eq_of_interior (h : (history G u arm j ω).Interior x) :
    history G u arm j ω = history G u arm j x := by
  have he := interior_history.mp h
  have hr := G.isStoppingSet_exploredEdges (roots G u arm j) ω x fun e he' => (he e he').symm
  unfold history
  dsimp only
  rw [hr]
  congr 1 <;> exact filter_congr fun e he' => by rw [he e he']

omit [Fintype E] in
private theorem Selected.outside (h : Selected G t u arm j ω) :
    t ∉ G.cluster ω (roots G u arm j) ∧
      PortLabel.port arm j ∉ G.cluster ω (roots G u arm j) := by
  classical
  have ht : t ∉ G.cluster ω (roots G u arm j) := by
    intro hm
    obtain ⟨v, hv, hvt⟩ := Network.mem_cluster.mp hm
    rcases mem_insert.mp hv with rfl | he
    · exact h.1 ((G.conn ω).symm' hvt)
    · obtain ⟨hv', hlt⟩ := mem_filter.mp he
      exact (firstPortIn_iff.mp h.2.1).2.2 v hv' hvt hlt
  refine ⟨ht, fun hp => ht ?_⟩
  obtain ⟨v, hv, hvp⟩ := Network.mem_cluster.mp hp
  exact Network.mem_cluster.mpr ⟨v, hv, (G.conn ω).trans' hvp h.2.1.2.1⟩

private theorem Selected.edge_closed (h : Selected G t u arm j ω) :
    j.edge ∈ (history G u arm j ω).closed := by
  have hu : PortLabel.port (!arm) j ∈ G.cluster ω (roots G u arm j) :=
    Network.mem_cluster.mpr ⟨u, mem_insert_self .., (G.conn ω).symm' h.2.2.2.1⟩
  have he := not_disjoint_iff.mpr ⟨_, h.2.2.1, hu⟩
  refine mem_filter.mpr ⟨Network.mem_exploredEdges.mpr he, Bool.eq_false_iff.mpr fun ho => ?_⟩
  exact h.outside.2 (G.members_subset_cluster ho he h.2.1.1)

private theorem Selected.stable (h : Selected G t u arm j ω)
    (hi : (history G u arm j ω).Interior x) :
    t ∉ G.cluster x (roots G u arm j) ∧
    PortLabel.port arm j ∉ G.cluster x (roots G u arm j) ∧
    firstPortIn G (G.conn x) j.edge u (PortLabel.port (!arm) j) := by
  have hfix {U : Finset V} (hU : U ⊆ roots G u arm j) : G.cluster x U = G.cluster ω U :=
    Network.cluster_eq_of_forall_not_disjoint fun e he => interior_history.mp hi e
      (Network.mem_exploredEdges.mpr fun hd => he (hd.mono_right (G.cluster_mono_right ω hU)))
  rw [hfix Subset.rfl]
  have hu := hfix (U := {u}) (singleton_subset_iff.mpr (mem_insert_self ..))
  have iff' (v : V) : G.conn x v u ↔ G.conn ω v u := by
    rw [← Network.mem_cluster_singleton_comm, hu, Network.mem_cluster_singleton_comm]
  refine ⟨h.outside.1, h.outside.2, ?_⟩
  simpa only [firstPortIn, iff'] using h.2.2

omit [Fintype E] in
private theorem first_of_outside {p : V} (hp : PortLabel.port arm j ∈ G.members j.edge)
    (hout : p ∉ G.cluster x (roots G u arm j)) (hc : G.conn x (PortLabel.port arm j) p) :
    firstPortIn G (G.conn x) j.edge p (PortLabel.port arm j) := by
  classical
  refine firstPortIn_iff.mpr ⟨hp, hc, fun v hv hvp hlt => hout ?_⟩
  exact Network.mem_cluster.mpr ⟨v, mem_insert_of_mem (mem_filter.mpr ⟨hv, hlt⟩), hvp⟩

variable {γ δ : ArmState (PortLabel V E) V E}

private theorem IsPretrial.resolve (h : IsPretrial G a b arm γ) (hi : γ.Interior x) :
    γ = history G (if arm then a else b) arm γ.label x ∧
    firstPortIn G (G.conn x) γ.label.edge γ.seed γ.seed ∧
    firstPortIn G (G.conn x) γ.label.edge (if arm then a else b) (PortLabel.port (!arm) γ.label) ∧
    (G.conn x γ.seed (if arm then b else a) →
      Selected G (if arm then b else a) (if arm then a else b) arm γ.label x) := by
  obtain ⟨ω, hs, he⟩ := h
  rw [he] at hi
  obtain ⟨ht, hp, hu⟩ := hs.stable hi
  have hseed : γ.seed = PortLabel.port arm γ.label := congrArg ArmState.seed he
  rw [hseed]
  refine ⟨he.trans (history_eq_of_interior hi),
    first_of_outside hs.2.1.1 hp ((G.conn x).refl' _), hu, fun hc => ⟨?_, ?_, hu⟩⟩
  · exact fun htu => ht (Network.mem_cluster.mpr
      ⟨_, mem_insert_self .., (G.conn x).symm' htu⟩)
  · exact first_of_outside hs.2.1.1 ht hc

/-- Under a fixed interior word the seed is the first port of its own component. -/
theorem IsPretrial.firstPort (h : IsPretrial G a b arm γ) (hi : γ.Interior x) :
    firstPortIn G (G.conn x) γ.label.edge γ.seed γ.seed := (h.resolve hi).2.1

/-- Two simultaneous histories on the same edge cannot use different ports of one component. -/
theorem IsPretrial.eq_of_conn (h : IsPretrial G a b arm γ) (h' : IsPretrial G a b arm δ)
    (hi : γ.Interior x) (hi' : δ.Interior x) (he : γ.label.edge = δ.label.edge)
    (hc : G.conn x γ.seed δ.seed) : γ = δ := by
  obtain ⟨hγ, hp, hq, -⟩ := h.resolve hi
  obtain ⟨hδ, hp', hq', -⟩ := h'.resolve hi'
  rw [← he] at hp' hq'
  have hse := le_antisymm (hp.2.2 _ hp'.1 ((G.conn x).symm' hc)) (hp'.2.2 _ hp.1 hc)
  have hs : PortLabel.port arm γ.label = PortLabel.port arm δ.label :=
    (congrArg ArmState.seed hγ).symm.trans (hse.trans (congrArg ArmState.seed hδ))
  have ho := hq.unique hq'
  have hl : γ.label = δ.label := by
    change PortLabel.mk γ.label.edge γ.label.portA γ.label.portB =
      PortLabel.mk δ.label.edge δ.label.portA δ.label.portB
    rw [PortLabel.mk.injEq]
    cases arm
    · exact ⟨he, hs, ho⟩
    · exact ⟨he, ho, hs⟩
  exact hγ.trans (by rw [hl]; exact hδ.symm)

variable [DecidableEq E]

private theorem exterior_eq (G : Network V E) (U : Finset V) (ω x : E → Bool) :
    (fun e => if e ∈ G.exploredEdges U ω then false else x e) = G.avoid (G.cluster ω U) x := by
  funext e
  rw [Network.avoid_apply]
  by_cases h : Disjoint (G.members e) (G.cluster ω U) <;> simp [h]

private theorem Selected.success (h : Selected G t u arm j ω) :
    (history G u arm j ω).Success G ⊥ t ω := by
  rw [ArmState.success_iff, bot_sup_eq]
  change G.conn (fun e => if e ∈ G.exploredEdges (roots G u arm j) ω then false else ω e)
    (PortLabel.port arm j) t
  rw [exterior_eq, ← Network.mem_cluster_singleton_comm,
    G.cluster_avoid_cluster _ _ _ (disjoint_singleton_left.mpr h.outside.1)]
  exact Network.mem_cluster_singleton_comm.mpr h.2.1.2.1

omit [DecidableEq E] in
/-- A nontrivial trial has a fresh incident coordinate: a successful witness uses one. -/
theorem IsPretrial.exists_fresh (h : IsPretrial G a b arm γ)
    (hne : γ.seed ≠ (if arm then b else a)) : ∃ f ∉ γ.revealed, γ.seed ∈ G.members f := by
  classical
  obtain ⟨ω, hs, he⟩ := h
  have hsucc : γ.Success G ⊥ (if arm then b else a) ω := by rw [he]; exact hs.success
  rw [ArmState.success_iff, bot_sup_eq] at hsucc
  obtain ⟨f, hf, hm, -⟩ := Network.exists_mem_members_of_conn hsucc hne
  exact ⟨f, fun he' => by simp [he'] at hf, hm⟩

private theorem Selected.cut (h : Selected G t u arm j ω) (x y : E → Bool)
    (hx : ∀ e ∈ (history G u arm j ω).closed, x e = false) :
    (history G u arm j ω).Success G ⊥ t (x ⊔ y) ↔
      (history G u arm j ω).Success G (⊥ ⊔ G.conn x) t y := by
  let U := roots G u arm j
  let W := G.cluster ω U
  let z := x ⊔ G.avoid W y
  have hz (e : E) (he : z e = true) (hd : ¬Disjoint (G.members e) W) : G.members e ⊆ W := by
    apply G.members_subset_cluster _ hd
    by_contra hω
    have hx' := hx e (mem_filter.mpr
      ⟨Network.mem_exploredEdges.mpr hd, Bool.eq_false_iff.mpr hω⟩)
    simp [z, Network.avoid_apply, hx', hd] at he
  have heq : G.avoid W z = G.avoid W (x ⊔ y) := by
    funext e
    by_cases hd : Disjoint (G.members e) W <;> simp [z, Network.avoid_apply, hd]
  have hd := G.disjoint_cluster_of_forall hz (disjoint_singleton_left.mpr h.outside.1)
  rw [ArmState.success_iff, ArmState.success_iff, bot_sup_eq, bot_sup_eq, ← G.conn_sup]
  change G.conn (fun e => if e ∈ G.exploredEdges U ω then false else (x ⊔ y) e)
    (PortLabel.port arm j) t ↔ G.conn
      (x ⊔ fun e => if e ∈ G.exploredEdges U ω then false else y e) (PortLabel.port arm j) t
  rw [exterior_eq, exterior_eq, ← heq, ← Network.mem_cluster_singleton_comm,
    Network.cluster_avoid_eq_of_disjoint hd, Network.mem_cluster_singleton_comm]

/-- The initial history gives a cut compatible with every subsequent disclosure. -/
theorem IsPretrial.compatible (h : IsPretrial G a b arm γ) (n : ℝ) :
    γ.Compatible (hyperedgeModel G a b n) G ⊥ arm (if arm then b else a) := by
  obtain ⟨ω, hs, he⟩ := h
  rw [he]
  refine ⟨filter_subset _ _, filter_subset _ _, ?_, hs.edge_closed, rfl, hs.cut⟩
  exact disjoint_left.mpr fun _ hc ho => Bool.false_ne_true
    ((mem_filter.mp hc).2.symm.trans (mem_filter.mp ho).2)

/-- The label is exactly the union of the successful interiors on either arm. -/
theorem event_iff_exists_pretrial (n : ℝ) (arm : Bool) :
    (hyperedgeModel G a b n).event j (G.conn ω) ↔
      ∃ γ : ArmState (PortLabel V E) V E, γ.label = j ∧ IsPretrial G a b arm γ ∧ γ.Interior ω ∧
        γ.Success G ⊥ (if arm then b else a) ω := by
  rw [← selected_iff (arm := arm)]
  constructor
  · intro h
    exact ⟨history G (if arm then a else b) arm j ω, rfl, ⟨ω, h, rfl⟩,
      interior_history.mpr fun _ _ => rfl, h.success⟩
  · rintro ⟨γ, rfl, h, hi, hs⟩
    rw [ArmState.success_iff, bot_sup_eq] at hs
    apply (h.resolve hi).2.2.2
    exact G.conn_mono (fun e => by split <;> simp) hs

end Percolation.Influence.HyperedgeClock
