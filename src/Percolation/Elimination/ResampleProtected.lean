/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Elimination.Resample
public import Percolation.Network.Stage

/-!
# Tossing again at one cluster while another one is protected

Let `ω` and `η` be independent configurations of a finite network with the same product law, and let
`a` and `c` be vertices. The configuration `ζ` has the states of `η` on the hyperedges that meet the
cluster of `a` in `ω` and avoid the cluster of `c` in `ω`, and the states of `ω` elsewhere.

* `Network.cluster_resampleProtected`: the cluster of `c` in `ζ` is the cluster of `c` in `ω`.
* `Network.bernExp_resampleProtected`: `ζ` has the law of `ω`.

Without a protected cluster this is `Network.bernExp_resample_law` in
`Percolation.Elimination.Resample`, and there the new configuration is moreover independent of the
cluster of `a`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [DecidableEq V] [Fintype V] (G : Network V E)

/-- The configuration `ω` with the hyperedges that meet the cluster of `a` and avoid the cluster of
`c` replaced by those of `η`. -/
noncomputable def resampleProtected (a c : V) (ω η : E → Bool) (e : E) : Bool :=
  if ¬Disjoint (G.members e) (G.cluster ω {a}) ∧ Disjoint (G.members e) (G.cluster ω {c}) then η e
  else ω e

/-- Unfolding of `Network.resampleProtected`. -/
theorem resampleProtected_apply (a c : V) (ω η : E → Bool) (e : E) :
    G.resampleProtected a c ω η e = if ¬Disjoint (G.members e) (G.cluster ω {a}) ∧
      Disjoint (G.members e) (G.cluster ω {c}) then η e else ω e :=
  rfl

/-- A hyperedge that meets the protected cluster keeps its state. -/
theorem resampleProtected_of_not_disjoint {a c : V} {ω : E → Bool} (η : E → Bool) {e : E}
    (he : ¬Disjoint (G.members e) (G.cluster ω {c})) : G.resampleProtected a c ω η e = ω e :=
  ite_eq_right fun h => he h.2

/-- **The protected cluster does not change.** -/
theorem cluster_resampleProtected (a c : V) (ω η : E → Bool) :
    G.cluster (G.resampleProtected a c ω η) {c} = G.cluster ω {c} :=
  cluster_eq_of_forall_not_disjoint fun _ he => G.resampleProtected_of_not_disjoint η he

variable [Fintype E] [DecidableEq E]

/-- **The new configuration has the original law.** -/
theorem bernExp_resampleProtected (p : E → ℝ) (a c : V) (g : (E → Bool) → ℝ) :
    (bernExp p fun ω => bernExp p fun η => g (G.resampleProtected a c ω η)) = bernExp p g := by
  -- explore the cluster of `c`, then that of `a`, and exchange the states read in the second step
  have hstage : ∀ D : Colouring E, (G.stage [(c, true), (a, true)] {2} D).1 =
      G.resampleProtected a c D.1 D.2 := by
    intro D
    funext e
    have hcl : G.edgeClass [(c, true), (a, true)] D e = 2 ↔
        ¬Disjoint (G.members e) (G.cluster D.1 {a}) ∧
          Disjoint (G.members e) (G.cluster D.1 {c}) := by
      rw [G.edgeClass_eq_succ_iff (j := 1)]
      simp only [explore_pair, colour_true]
      by_cases ha : a ∈ G.cluster D.1 {c}
      · -- the two clusters agree, and no hyperedge is exchanged
        have hac : G.cluster D.1 {a} = G.cluster D.1 {c} :=
          G.cluster_singleton_eq ha
        simp [ha, hac]
      · simp [ha, G.cluster_avoid_cluster {a} {c} D.1 (disjoint_singleton_left.2 ha)]
    rw [stage_fst_apply, resampleProtected_apply]
    simp only [mem_singleton, hcl]
  have h := G.sum_pairWeight_comp_stage p [(c, true), (a, true)] {2} fun D => g D.1
  simp only [hstage, sum_pairWeight_fst] at h
  rw [← h, Fintype.sum_prod_type, bernExp]
  refine sum_congr rfl fun ω _ => ?_
  rw [bernExp, mul_sum]
  exact sum_congr rfl fun η _ => (mul_assoc ..).symm

end Percolation.Network
