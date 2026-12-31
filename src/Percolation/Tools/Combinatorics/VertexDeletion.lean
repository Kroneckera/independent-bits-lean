/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Components met by the neighbours of a deleted vertex

See `GUIDE.md` §11.5 for the spanning forest argument in the intersection graph of open
hyperedges. In a simple graph, every component of `G - v` met by a neighbour of `v` also
contains a neighbour of `v` in any spanning forest. Summing the resulting degree bounds
counts each forest edge twice.
-/

@[expose] public section

namespace SimpleGraph

variable {W : Type*} {G F : SimpleGraph W} {v : W}

/-- The components of the graph with `v` deleted that contain a neighbour of `v` in `G`. -/
def adjComponents (G : SimpleGraph W) (v : W) : Set (G.induce {w | w ≠ v}).ConnectedComponent :=
  (G.induce {w | w ≠ v}).connectedComponentMk '' {w | G.Adj v w.val}

/-- The image of the neighbours under the component map of the induced graph. -/
theorem adjComponents_def (G : SimpleGraph W) (v : W) :
    G.adjComponents v = (G.induce {w | w ≠ v}).connectedComponentMk '' {w | G.Adj v w.val} := rfl

/-- A component is counted precisely when its support contains a neighbour of `v`. -/
theorem mem_adjComponents {C : (G.induce {w | w ≠ v}).ConnectedComponent} :
    C ∈ G.adjComponents v ↔ ∃ w : {w // w ≠ v}, G.Adj v w ∧ w ∈ C.supp := Iff.rfl

/-- A remaining vertex lies in one of the counted components exactly when it was reachable
from `v` before deletion. -/
@[simp] theorem connectedComponentMk_mem_adjComponents_iff {w : {w // w ≠ v}} :
    (G.induce {x | x ≠ v}).connectedComponentMk w ∈ G.adjComponents v ↔ G.Reachable v w := by
  simp only [mem_adjComponents, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  constructor
  · rintro ⟨u, hu, huw⟩
    exact hu.reachable.trans (huw.map (Embedding.induce _).toHom)
  · obtain ⟨w, hw⟩ := w
    intro h
    change G.Reachable v w at h
    obtain ⟨p, hp⟩ := h.exists_isPath
    cases p with
    | nil => exact (hw rfl).elim
    | cons hvu q =>
      have hq := ((Walk.cons_isPath_iff hvu q).mp hp).2
      exact ⟨⟨_, hvu.ne'⟩, hvu, (q.induce {x | x ≠ v} fun _ hx he => hq (he ▸ hx)).reachable⟩

/-- If a subgraph still connects `v` to all its original neighbours, its degree at `v` bounds
how many distinct components those neighbours meet after deletion. -/
theorem ncard_adjComponents_le_degree [Fintype (F.neighborSet v)] (hF : F ≤ G)
    (hr : ∀ w, G.Adj v w → F.Reachable v w) : (G.adjComponents v).ncard ≤ F.degree v := by
  let f (w : F.neighborSet v) := (G.induce {x | x ≠ v}).connectedComponentMk
    ⟨w, ((F.mem_neighborSet v w).mp w.property).ne'⟩
  have hsub : G.adjComponents v ⊆ Set.range f := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨u, hu, he⟩ := (connectedComponentMk_mem_adjComponents_iff (G := F) (w := w)).2
      (hr w hw)
    refine ⟨⟨u, hu⟩, ConnectedComponent.sound ?_⟩
    exact (ConnectedComponent.exact he).mono fun {_ _} h => hF h
  calc
    (G.adjComponents v).ncard ≤ (Set.range f).ncard := Set.ncard_le_ncard hsub
    _ ≤ (F.neighborSet v).ncard := Finite.card_range_le f
    _ = F.degree v := F.ncard_neighborSet v

variable [Fintype W] (G)

/-- Summed over all deleted vertices, the number of components hit by their neighbours is
at most twice the number of vertices minus twice the number of original components. -/
theorem sum_adj_components_le_two_mul_card_sub_card_connectedComponent :
    ∑ v, (G.adjComponents v).ncard ≤ 2 * (Nat.card W - Nat.card G.ConnectedComponent) := by
  classical
  obtain ⟨F, hF, ha, hr⟩ := G.exists_isAcyclic_reachable_eq_le
  have hc : F.ConnectedComponent = G.ConnectedComponent := congrArg Quot hr
  calc
    ∑ v, (G.adjComponents v).ncard ≤ ∑ v, F.degree v :=
      Finset.sum_le_sum fun _ _ => ncard_adjComponents_le_degree hF fun _ h => hr.symm ▸ h.reachable
    _ = 2 * F.edgeFinset.card := F.sum_degrees_eq_twice_card_edges
    _ = 2 * (Nat.card W - Nat.card G.ConnectedComponent) := by
      rw [F.edgeFinset_card, Set.fintypeCard_eq_ncard, ← hc,
        ← ha.ncard_edgeSet_add_card_connectedComponent, Nat.add_sub_cancel]

/-- Across all vertex deletions, the total number of components hit by neighbours is at most
twice the number of vertices. -/
theorem sum_adj_components_le_two_mul_card :
    ∑ v, (G.adjComponents v).ncard ≤ 2 * Nat.card W :=
  G.sum_adj_components_le_two_mul_card_sub_card_connectedComponent.trans
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

end SimpleGraph
