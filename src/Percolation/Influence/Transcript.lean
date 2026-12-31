/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.ProbeRule.Basic
public import Percolation.Network.Cluster

/-!
# Transcripts of explorations

Outline: `GUIDE.md` §11.2.

A *transcript* is a list of probed hyperedges with their answers.

* `probedEdges h` and `openEdges h` are the hyperedges that the transcript `h` probes and finds
  open.
* `Network.reached U h` is the set of the vertices reached from the roots `U`: the roots and the
  members of the open probes. `Network.reachedMass` is their mass with that of the open probes; for
  hyperedges of mass at least `1` it bounds the number of the open probes
  (`Network.card_openEdges_le_reachedMass`).
* A *stopping condition* is a property of the reached vertices and of the open probes: the mass
  reaches a level (`Network.massStop`), or a vertex is reached (`Network.targetStop`).
  `Network.IsMonotoneStop` says that it persists as both sets grow.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

/-! ### Transcripts -/

section Transcript

variable {E : Type*} [DecidableEq E]

/-- The hyperedges probed by a transcript. -/
def probedEdges (h : List (E × Bool)) : Finset E :=
  (h.map Prod.fst).toFinset

/-- The hyperedges found open by a transcript. -/
def openEdges (h : List (E × Bool)) : Finset E :=
  ((h.filter fun a => a.2).map Prod.fst).toFinset

/-- A hyperedge is probed when it appears in the transcript with some answer. -/
@[simp]
theorem mem_probedEdges {h : List (E × Bool)} {e : E} : e ∈ probedEdges h ↔ ∃ b, (e, b) ∈ h := by
  simp [probedEdges]

/-- A hyperedge is found open when it appears in the transcript with the answer `true`. -/
@[simp]
theorem mem_openEdges {h : List (E × Bool)} {e : E} : e ∈ openEdges h ↔ (e, true) ∈ h := by
  simp [openEdges]

/-- The empty transcript probes nothing. -/
@[simp]
theorem probedEdges_nil : probedEdges ([] : List (E × Bool)) = ∅ := rfl

/-- The empty transcript finds nothing open. -/
@[simp]
theorem openEdges_nil : openEdges ([] : List (E × Bool)) = ∅ := rfl

/-- Appending a probe. -/
@[simp]
theorem probedEdges_append_singleton (h : List (E × Bool)) (e : E) (b : Bool) :
    probedEdges (h ++ [(e, b)]) = insert e (probedEdges h) := by ext f; simp [probedEdges]

/-- Appending an open probe. -/
theorem openEdges_append_true (h : List (E × Bool)) (e : E) :
    openEdges (h ++ [(e, true)]) = insert e (openEdges h) := by ext f; simp [openEdges]

/-- Appending a closed probe. -/
theorem openEdges_append_false (h : List (E × Bool)) (e : E) :
    openEdges (h ++ [(e, false)]) = openEdges h := by ext f; simp [openEdges]

/-- The open probes of a run of a probe rule are counted by `openCount`. -/
theorem card_openEdges_history (r : ProbeRule E) (k : ℕ) (x : E → Bool) :
    #(openEdges (r.history k x)) = r.openCount k x := by
  have hsub : List.Sublist (((r.history k x).filter fun a => a.2).map Prod.fst)
      ((r.history k x).map Prod.fst) :=
    List.filter_sublist.map Prod.fst
  have hnd : (((r.history k x).filter fun a => a.2).map Prod.fst).Nodup :=
    List.Nodup.sublist hsub (r.nodup_map_fst_history k x)
  rw [openEdges, List.toFinset_card_of_nodup hnd, List.length_map,
    BernoulliCube.ProbeRule.openCount, List.countP_eq_length_filter]

end Transcript

namespace Network

/-! ### Stopping conditions -/

section Stop

variable {V E : Type*}

/-- Stop when the reached vertices and the open probes have mass at least `t`. -/
def massStop (w : V → ℝ) (ν : E → ℝ) (t : ℝ) (R : Finset V) (O : Finset E) : Prop :=
  t ≤ ∑ v ∈ R, w v + ∑ e ∈ O, ν e

/-- Stop when the vertex `ρ` is reached. -/
def targetStop (ρ : V) (R : Finset V) (_ : Finset E) : Prop :=
  ρ ∈ R

/-- A stopping condition is *monotone* when it persists as the reached vertices and the open probes
grow. -/
def IsMonotoneStop (stop : Finset V → Finset E → Prop) : Prop :=
  ∀ ⦃R R' : Finset V⦄ ⦃O O' : Finset E⦄, R ⊆ R' → O ⊆ O' → stop R O → stop R' O'

end Stop

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (G : Network V E)

/-! ### The reached set and its mass -/

/-- The vertices reached by a transcript from the roots `U`: the roots and the members of the
hyperedges found open. -/
def reached (U : Finset V) (h : List (E × Bool)) : Finset V :=
  U ∪ (openEdges h).biUnion G.members

/-- Unfolding of `Network.reached`. -/
theorem reached_def (U : Finset V) (h : List (E × Bool)) :
    G.reached U h = U ∪ (openEdges h).biUnion G.members :=
  rfl

/-- The reached set contains the roots. -/
theorem subset_reached (U : Finset V) (h : List (E × Bool)) : U ⊆ G.reached U h :=
  subset_union_left

/-- The members of an open probe are reached. -/
theorem members_subset_reached {U : Finset V} {h : List (E × Bool)} {e : E}
    (he : e ∈ openEdges h) : G.members e ⊆ G.reached U h :=
  (subset_biUnion_of_mem G.members he).trans subset_union_right

/-- The mass of the reached vertices and of the open probes. -/
def reachedMass (w : V → ℝ) (ν : E → ℝ) (U : Finset V) (h : List (E × Bool)) : ℝ :=
  ∑ v ∈ G.reached U h, w v + ∑ e ∈ openEdges h, ν e

/-- Unfolding of `Network.reachedMass`. -/
theorem reachedMass_def (w : V → ℝ) (ν : E → ℝ) (U : Finset V) (h : List (E × Bool)) :
    G.reachedMass w ν U h = ∑ v ∈ G.reached U h, w v + ∑ e ∈ openEdges h, ν e :=
  rfl

/-- **Every open probe adds mass at least one**: with `w ≥ 0` and `ν ≥ 1` the number of open probes
is at most the reached mass. -/
theorem card_openEdges_le_reachedMass {w : V → ℝ} {ν : E → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hν : ∀ e, 1 ≤ ν e) (U : Finset V) (h : List (E × Bool)) :
    (#(openEdges h) : ℝ) ≤ G.reachedMass w ν U h := by
  have hc : (#(openEdges h) : ℝ) ≤ ∑ e ∈ openEdges h, ν e := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_le_sum fun e _ => by rw [Nat.cast_one]; exact hν e
  have hv : 0 ≤ ∑ v ∈ G.reached U h, w v := Finset.sum_nonneg fun v _ => hw v
  rw [reachedMass_def]
  linarith

end Network

end Percolation
