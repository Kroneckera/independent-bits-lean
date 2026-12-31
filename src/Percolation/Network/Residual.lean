/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.Deletion
public import Percolation.Network.FreshExterior

/-!
# Residual networks

Outline: `GUIDE.md` §11.2 and §11.4.

Instead of closing hyperedges in a configuration one can empty them in the network: an empty
hyperedge keeps its label and its state, and joins nothing. A probability vector that is the same
on all labels then stays the same.

* `Network.restrict G P` empties the hyperedges without the property `P`. Its clusters at `ω` are
  those of `G` at the configuration that closes these hyperedges (`Network.conn_restrict`,
  `Network.cluster_restrict`, `Network.openCluster_restrict`).
* `Network.residual G W` empties the hyperedges that meet the set `W` of vertices; it is `G` at
  `ω - W` (`Network.conn_residual`). A function of the explored cluster `W` of `U` and of the
  residual network after the deletion of `W` may be integrated against a fresh configuration
  (`Network.bernExp_residual_fresh`).
* `Network.attach G σ x` adds the vertex `x` to every hyperedge selected by `σ`: in the cluster of
  `x` it collects the clusters of the open selected hyperedges.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} (G : Network V E)

/-! ### Closing a set of hyperedges -/

section Close

variable [DecidableEq E]

/-- The configuration that closes the hyperedges of `D`: the state of a hyperedge. -/
theorem piecewise_bot_apply (D : Finset E) (ω : E → Bool) (e : E) :
    D.piecewise ⊥ ω e = (ω e && decide (e ∉ D)) := by
  by_cases h : e ∈ D <;> simp [h]

/-- With the hyperedges of `D` closed, `e` is open when it is open in `ω` and not in `D`. -/
theorem piecewise_bot_eq_true {D : Finset E} {ω : E → Bool} {e : E} :
    D.piecewise ⊥ ω e = true ↔ ω e = true ∧ e ∉ D := by
  simp [piecewise_bot_apply]

/-- Closing the hyperedges of `D` is monotone in the configuration. -/
theorem piecewise_bot_mono (D : Finset E) {ω ω' : E → Bool} (h : ω ≤ ω') :
    D.piecewise ⊥ ω ≤ D.piecewise ⊥ ω' :=
  D.piecewise_le_piecewise le_rfl h

/-- Closing more hyperedges lowers the configuration. -/
theorem piecewise_bot_anti {D D' : Finset E} (h : D ⊆ D') (ω : E → Bool) :
    D'.piecewise ⊥ ω ≤ D.piecewise ⊥ ω := fun e => by
  rw [Bool.le_iff_imp, piecewise_bot_eq_true, piecewise_bot_eq_true]
  exact And.imp_right (mt (@h e))

/-- Closing the hyperedges of `{i}` closes `i`. -/
theorem piecewise_singleton_bot (ω : E → Bool) (i : E) :
    ({i} : Finset E).piecewise ⊥ ω = Function.update ω i false :=
  Finset.piecewise_singleton (⊥ : E → Bool) ω i

end Close

/-! ### Emptying hyperedges -/

section Restrict

/-- The network in which the hyperedges without the property `P` are empty. -/
def restrict (P : E → Prop) [DecidablePred P] : Network V E :=
  ⟨fun e => if P e then G.members e else ∅⟩

variable {P : E → Prop} [DecidablePred P]

/-- The members of a hyperedge of the restricted network. -/
theorem members_restrict (e : E) : (G.restrict P).members e = if P e then G.members e else ∅ :=
  rfl

variable {ω ω' : E → Bool}

/-- **Emptying hyperedges is closing them**: the clusters of `G.restrict P` at `ω` are those of `G`
at the configuration `ω'` that closes the hyperedges without `P`. -/
theorem conn_restrict (h : ∀ e, ω' e = (ω e && decide (P e))) :
    (G.restrict P).conn ω = G.conn ω' :=
  conn_congr fun x y => exists_congr fun e => by
    by_cases hP : P e <;> simp [members_restrict, h, hP]

variable [Fintype V]

/-- The clusters of the restricted network. -/
theorem cluster_restrict (h : ∀ e, ω' e = (ω e && decide (P e))) (U : Finset V) :
    (G.restrict P).cluster ω U = G.cluster ω' U :=
  cluster_congr (G.conn_restrict h) U

/-- The open hyperedges of a cluster of the restricted network. -/
theorem openCluster_restrict [DecidableEq V] [Fintype E]
    (h : ∀ e, ω' e = (ω e && decide (P e))) (U : Finset V) :
    (G.restrict P).openCluster ω U = G.openCluster ω' U := by
  ext e
  rw [mem_openCluster, mem_openCluster, G.cluster_restrict h]
  by_cases hP : P e <;> simp [members_restrict, h, hP]

end Restrict

/-! ### The residual network -/

section Residual

variable [DecidableEq V]

/-- The residual network after the deletion of `W`: the hyperedges that meet `W` are empty. -/
def residual (W : Finset V) : Network V E :=
  G.restrict fun e => Disjoint (G.members e) W

/-- The members of a hyperedge of the residual network. -/
theorem residual_members (W : Finset V) (e : E) :
    (G.residual W).members e = if Disjoint (G.members e) W then G.members e else ∅ :=
  rfl

/-- **The residual network has the clusters of the deleted configuration.** -/
theorem conn_residual (W : Finset V) (ω : E → Bool) :
    (G.residual W).conn ω = G.conn (G.avoid W ω) :=
  G.conn_restrict (G.avoid_apply W ω)

variable [Fintype V]

/-- The clusters of the residual network. -/
theorem cluster_residual (W : Finset V) (ω : E → Bool) (U : Finset V) :
    (G.residual W).cluster ω U = G.cluster (G.avoid W ω) U :=
  G.cluster_restrict (G.avoid_apply W ω) U

variable [Fintype E]

/-- **The residual network is fresh**: a function of the cluster `W` of `U` and of the
configuration of the residual network `G.residual W` may be integrated against a fresh
configuration. -/
theorem bernExp_residual_fresh [DecidableEq E] (p : E → ℝ) (U : Finset V)
    (H : Finset V → (E → Bool) → ℝ) (hH : ∀ W ω, H W (G.avoid W ω) = H W ω) :
    bernExp p (fun ω => H (G.cluster ω U) ω) =
      bernExp p (fun ω => bernExp p (H (G.cluster ω U))) := by
  simpa only [avoid_empty, one_mul, hH] using G.bernExp_cluster_fresh p ∅ U (fun _ => 1) H

end Residual

/-! ### Attaching hyperedges to a vertex -/

section Attach

variable [DecidableEq V]

/-- The network `G` in which the vertex `x` joins every hyperedge selected by `σ`. -/
def attach (σ : E → Bool) (x : V) : Network V E :=
  ⟨fun e => if σ e then insert x (G.members e) else G.members e⟩

/-- The members of a hyperedge of `G.attach σ x`. -/
theorem attach_members (σ : E → Bool) (x : V) (e : E) :
    (G.attach σ x).members e = if σ e then insert x (G.members e) else G.members e :=
  rfl

/-- Attaching a vertex only adds members. -/
theorem members_subset_attach (σ : E → Bool) (x : V) (e : E) :
    G.members e ⊆ (G.attach σ x).members e := by
  rw [attach_members]
  split_ifs
  exacts [subset_insert _ _, subset_rfl]

/-- A hyperedge that is not selected keeps its members. -/
theorem attach_members_of_eq_false {σ : E → Bool} {e : E} (h : σ e = false) (x : V) :
    (G.attach σ x).members e = G.members e := by
  simp [attach_members, h]

/-- A selected hyperedge contains `x`. -/
theorem mem_attach_members_of_eq_true {σ : E → Bool} {e : E} (h : σ e = true) (x : V) :
    x ∈ (G.attach σ x).members e := by
  simp [attach_members, h]

end Attach

end Percolation.Network
