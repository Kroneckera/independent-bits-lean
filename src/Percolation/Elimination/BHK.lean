/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Elimination.Transfer
public import Percolation.Elimination.TwoSet

/-!
# The correlation inequalities of van den Berg, Häggström and Kahn

Outline: `GUIDE.md` §5.2.

This file proves Theorems 1.1 and 1.4 of `BHK06` (J. van den Berg, O. Häggström, J. Kahn, *Some
conditional correlation inequalities for percolation and related processes*) for every finite
hyperedge network, every bias vector in `[0, 1]^E`, and sets of roots in place of single roots.
`BHK06` Theorem 1.3, for functions of the vertex set of the cluster, is
`Network.rootedWeight_mul_le`. No statement contains a division, so events of probability zero need
no separate treatment.

* `Network.openCluster_twoSet_le`: Theorem 1.1, the inequality for a cluster that avoids two sets,
  for functions of the set of open hyperedges of the cluster; `Network.openCluster_twoRootSet_le` is
  the inequality for two root sets. In the network `G.subdivide` every hyperedge has a private
  vertex, so the open hyperedges of a cluster are vertices of the subdivided cluster, and
  `Network.rootedWeight_mul_rootedWeight_le` applies.
* `Network.openCluster_avoid_mono`: a cluster that is conditioned to avoid a set grows when its root
  set grows and the avoided set shrinks.
* `Network.repulsion`: the negative correlation of two separated clusters, for monotone functions,
  of any sign, of the vertex sets of the clusters. Given `C_A`, the mean of a monotone function of
  `C_B` is an antitone function of `C_A`, and `C_A` is positively associated given `A ≁ B`.
* `Network.bernProb_disjoint_cluster_inter_le`: the same for two increasing events.
* `Network.openCluster_repulsion`: Theorem 1.4, the negative correlation of two separated clusters
  for monotone functions of their sets of open hyperedges, from `Network.repulsion` in
  `G.subdivide`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E)

/-! ### Two forbidden sets -/

omit [DecidableEq V] [DecidableEq E] in
/-- Subdivision does not change whether two sets of old vertices are joined. -/
theorem disjoint_cluster_subdivide {ω : E → Bool} {U W : Finset V} :
    Disjoint (U.disjSum ∅) (G.subdivide.cluster ω (W.disjSum ∅)) ↔
      Disjoint U (G.cluster ω W) := by
  classical
  rw [cluster_subdivide]
  simp only [Finset.disjoint_left, inl_mem_disjSum, Sum.forall, inr_mem_disjSum, notMem_empty,
    false_imp_iff, implies_true, and_true]

/-- A weight in the subdivided network, for a function of the private vertices, is the mean of the
same function of the open hyperedges of the cluster. -/
theorem rootedWeight_subdivide_toRight (p : E → ℝ) (U W : Finset V) (h : Finset E → ℝ) :
    G.subdivide.rootedWeight p (U.disjSum ∅) (W.disjSum ∅) (fun S => h S.toRight) =
      bernExp p fun ω => if Disjoint U (G.cluster ω W) then h (G.openCluster ω U) else 0 := by
  simp only [rootedWeight_apply, disjoint_cluster_subdivide]
  simp only [cluster_subdivide, toRight_disjSum]

/-- **The inequality for two root sets and open clusters**, for nonnegative monotone functions of
the sets of open hyperedges of the clusters of the root sets `U₁` and `U₂`. -/
theorem openCluster_twoRootSet_le {p : E → ℝ} (hp : IsBias p) (U₁ U₂ X Y : Finset V)
    {f g : Finset E → ℝ} (hf : Monotone f) (hg : Monotone g) (hf0 : ∀ S, 0 ≤ f S)
    (hg0 : ∀ S, 0 ≤ g S) :
    (bernExp p fun ω => if Disjoint U₁ (G.cluster ω X) then f (G.openCluster ω U₁) else 0) *
        (bernExp p fun ω => if Disjoint U₂ (G.cluster ω Y) then g (G.openCluster ω U₂) else 0) ≤
      (bernExp p fun ω => if Disjoint (U₁ ∪ U₂) (G.cluster ω (X ∩ Y)) then
        f (G.openCluster ω U₁) * g (G.openCluster ω U₂) else 0) *
          G.avoidProb p (U₁ ∩ U₂) (X ∪ Y) := by
  have h := G.subdivide.rootedWeight_mul_rootedWeight_le hp (U₁.disjSum ∅) (U₂.disjSum ∅)
    (X.disjSum ∅) (Y.disjSum ∅) (hf.comp toRight_monotone) (hg.comp toRight_monotone)
    (fun _ => hf0 _) (fun _ => hg0 _)
  have hinter : ∀ X Y : Finset V, X.disjSum (∅ : Finset E) ∩ Y.disjSum ∅ = (X ∩ Y).disjSum ∅ :=
    fun X Y => by ext (v | e) <;> simp
  have hunion : ∀ X Y : Finset V, X.disjSum (∅ : Finset E) ∪ Y.disjSum ∅ = (X ∪ Y).disjSum ∅ :=
    fun X Y => by ext (v | e) <;> simp
  simp only [hinter, hunion, avoidProb_apply, disjoint_cluster_subdivide,
    rootedWeight_subdivide_toRight, Function.comp_def] at h
  simpa only [avoidProb_apply, cluster_subdivide, toRight_disjSum] using h

/-- **The two-set inequality for open clusters** (`BHK06`, Theorem 1.1), for nonnegative monotone
functions of the set of open hyperedges of the cluster of a root set `U`. -/
theorem openCluster_twoSet_le {p : E → ℝ} (hp : IsBias p) (U X Y : Finset V) {f g : Finset E → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hf0 : ∀ S, 0 ≤ f S) (hg0 : ∀ S, 0 ≤ g S) :
    (bernExp p fun ω => if Disjoint U (G.cluster ω X) then f (G.openCluster ω U) else 0) *
        (bernExp p fun ω => if Disjoint U (G.cluster ω Y) then g (G.openCluster ω U) else 0) ≤
      (bernExp p fun ω => if Disjoint U (G.cluster ω (X ∩ Y)) then
        f (G.openCluster ω U) * g (G.openCluster ω U) else 0) * G.avoidProb p U (X ∪ Y) := by
  simpa only [union_self, inter_self] using
    G.openCluster_twoRootSet_le hp U U X Y hf hg hf0 hg0

/-- **A separated cluster grows with its roots.** Let `g` be a nonnegative increasing function of
the open hyperedges of the cluster of `U`. Its conditional mean given `U ≁ X` does not decrease
when `U` grows to `U'` and `X` shrinks to `X'` in the condition. -/
theorem openCluster_avoid_mono {p : E → ℝ} (hp : IsBias p) {U U' X X' : Finset V} (hU : U ⊆ U')
    (hX : X' ⊆ X) {g : Finset E → ℝ} (hg : Monotone g) (hg0 : ∀ F, 0 ≤ g F) :
    (bernExp p fun ω => if Disjoint U (G.cluster ω X) then g (G.openCluster ω U) else 0) *
        G.avoidProb p U' X' ≤
      G.avoidProb p U X *
        bernExp p fun ω => if Disjoint U' (G.cluster ω X') then g (G.openCluster ω U) else 0 := by
  have h := G.openCluster_twoRootSet_le hp U U' X X' hg (monotone_const (c := (1 : ℝ))) hg0
    fun _ => zero_le_one
  simp only [mul_one, ← avoidProb_apply, union_eq_right.2 hU, inter_eq_left.2 hU,
    inter_eq_right.2 hX, union_eq_left.2 hX] at h
  exact h.trans_eq (mul_comm _ _)

/-! ### Two separated clusters -/

/-- **Repulsion of two separated clusters**, for vertex sets. Given `A ≁ B`, monotone
functions of the vertex sets of the clusters of `A` and of `B` are negatively correlated. The
functions may have any sign. -/
theorem repulsion {p : E → ℝ} (hp : IsBias p) (A B : Finset V) {f g : Finset V → ℝ}
    (hf : Monotone f) (hg : Monotone g) :
    G.avoidProb p A B * (bernExp p fun ω => if Disjoint A (G.cluster ω B) then
        f (G.cluster ω A) * g (G.cluster ω B) else 0) ≤
      G.rootedWeight p A B f * G.rootedWeight p B A g := by
  -- given `C_A`, replace `g(C_B)` by its mean
  have key := G.bernExp_mul_eq_rootedWeight_response p B A g f
  simp only [G.disjoint_cluster_comm (U := B), mul_comm (g _), mul_comm (G.response p B g _)] at key
  -- this mean is antitone in `C_A`, so its negative is positively correlated with `f(C_A)`
  have h := G.rootedWeight_mul_le hp A B hf (g := fun S => -1 * G.response p B g S)
    fun _ _ hS => mul_le_mul_of_nonpos_left (G.response_antitone hp B hg hS) neg_one_lt_zero.le
  simp only [mul_left_comm _ (-1 : ℝ), rootedWeight_const_mul] at h
  rw [key, ← G.rootedWeight_response_swap p B A g]
  linarith

/-- **Repulsion of two separated clusters, for events.** If `𝒜` and `ℬ` are increasing families of
vertex sets, then given `A ≁ B` the events `C_A ∈ 𝒜` and `C_B ∈ ℬ` are negatively correlated. -/
theorem bernProb_disjoint_cluster_inter_le {p : E → ℝ} (hp : IsBias p) (A B : Finset V)
    {𝒜 ℬ : Set (Finset V)} (h𝒜 : IsUpperSet 𝒜) (hℬ : IsUpperSet ℬ) :
    G.avoidProb p A B * bernProb p
        {ω | Disjoint A (G.cluster ω B) ∧ G.cluster ω A ∈ 𝒜 ∧ G.cluster ω B ∈ ℬ} ≤
      bernProb p {ω | Disjoint A (G.cluster ω B) ∧ G.cluster ω A ∈ 𝒜} *
        bernProb p {ω | Disjoint B (G.cluster ω A) ∧ G.cluster ω B ∈ ℬ} := by
  classical
  have h := G.repulsion hp A B h𝒜.monotone_indicator_one hℬ.monotone_indicator_one
  rw [rootedWeight_indicator_one, rootedWeight_indicator_one] at h
  refine le_of_eq_of_le (congrArg _ ?_) h
  rw [bernProb_def]
  refine bernExp_congr p fun ω => ?_
  by_cases h𝒜ω : G.cluster ω A ∈ 𝒜 <;> simp [Set.indicator_apply, h𝒜ω, ite_and]

/-- **Repulsion of two separated open clusters** (`BHK06`, Theorem 1.4). Given `A ≁ B`, monotone
functions of the sets of open hyperedges of the clusters of `A` and of `B` are negatively
correlated. The functions may have any sign. -/
theorem openCluster_repulsion {p : E → ℝ} (hp : IsBias p) (A B : Finset V) {f g : Finset E → ℝ}
    (hf : Monotone f) (hg : Monotone g) :
    G.avoidProb p A B * (bernExp p fun ω => if Disjoint A (G.cluster ω B) then
        f (G.openCluster ω A) * g (G.openCluster ω B) else 0) ≤
      (bernExp p fun ω => if Disjoint A (G.cluster ω B) then f (G.openCluster ω A) else 0) *
        bernExp p fun ω => if Disjoint A (G.cluster ω B) then g (G.openCluster ω B) else 0 := by
  have h := G.subdivide.repulsion hp (A.disjSum ∅) (B.disjSum ∅) (hf.comp toRight_monotone)
    (hg.comp toRight_monotone)
  simp only [avoidProb_apply, disjoint_cluster_subdivide, rootedWeight_subdivide_toRight,
    Function.comp_def, G.disjoint_cluster_comm (U := B)] at h
  simpa only [avoidProb_apply, cluster_subdivide, toRight_disjSum] using h

end Percolation.Network
