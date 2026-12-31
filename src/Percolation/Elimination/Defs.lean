/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Percolation.Elimination.Extremes
public import Percolation.Network.Cluster

/-!
# Weights of clusters that avoid a set

Outline: `GUIDE.md` §4.1.

Let the hyperedges of a network be open independently with probabilities `p`, and write `C_U` for
the open cluster of a root set `U`. This file defines the quantities of the monotone elimination
theory and gives their basic properties.

* `Network.rootedWeight G p U B F` is `E[F(C_U); U ≁ B]`, the mean of a function of the cluster of
  `U` on the event that `U` is not joined to `B`.
* `Network.avoidProb G p U B` is `P(U ≁ B)`, and `Network.meetProb G p B u z` is
  `P(u ∼ z, u ≁ B)`.
* `Network.level G p B F u` is the conditional mean of `F(C_u)` given `u ≁ B`, and `0` when this
  event has probability zero.
* `Network.response G p U g W` is `E[g(K_U(ω - W))]`, the mean of `g` after the hyperedges at `W`
  have been deleted.
* `Network.avoidCov G p U B F H` is `Cov_ν(F(C_U), H(C_U))` under the law `ν` conditioned on
  `U ≁ B`, and `Network.avoidCondCov G p U B F H` is `E_ν[Cov_ν(F(C_U), H(C_U) | C_B)]`, built from
  `Network.clusterWeight G p U B W F = E[F(C_U); C_B = W]`.
* `Network.avoidKernel G p U B` is the kernel on vertex sets, written as a matrix, that explores the
  cluster of `B` off `S` and then the cluster of `U` off the result. `Network.rootedLaw G p U B` is
  the law of `C_U` on `U ≁ B`.

The extreme values `relayMin` and `clusterMax` that enter the theorems are defined in
`Percolation.Elimination.Extremes`.

The weights are linear in `F`. For `IsBias p` they are monotone in `F`, and they all vanish when
`P(U ≁ B) = 0` (`Network.rootedWeight_eq_zero`). The main identity is `Network.rootedWeight_split`,
which splits the event `u ≁ B` by whether `u` is joined to one more vertex `z`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

variable {V E : Type*}

namespace Network

variable [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E)

omit [Fintype E] [DecidableEq E] in
/-- The indicator of the event that `U` is not joined to `W` is an antitone function of the
configuration. -/
theorem antitone_avoid (U W : Finset V) :
    Antitone fun ω : E → Bool => if Disjoint U (G.cluster ω W) then (1 : ℝ) else 0 :=
  (Monotone.ite_one_zero (α := (E → Bool)ᵒᵈ)
    (P := fun ω => Disjoint U (G.cluster (OrderDual.ofDual ω) W))
    fun _ _ h hd => hd.mono_right (G.cluster_mono h W)).dual_left

/-! ### Weights of a cluster that avoids a set -/

/-- `E[F(C_U); U ≁ B]`: the mean of a function of the cluster of the root set `U` on the event
that `U` is not joined to `B`. -/
noncomputable def rootedWeight (p : E → ℝ) (U B : Finset V) (F : Finset V → ℝ) : ℝ :=
  bernExp p fun ω => if Disjoint U (G.cluster ω B) then F (G.cluster ω U) else 0

/-- Unfolding of `Network.rootedWeight`. -/
theorem rootedWeight_apply (p : E → ℝ) (U B : Finset V) (F : Finset V → ℝ) :
    G.rootedWeight p U B F =
      bernExp p fun ω => if Disjoint U (G.cluster ω B) then F (G.cluster ω U) else 0 :=
  rfl

/-- `P(U ≁ B)`: the probability that the root set `U` is not joined to `B`. -/
noncomputable def avoidProb (p : E → ℝ) (U B : Finset V) : ℝ :=
  G.rootedWeight p U B fun _ => 1

/-- `P(U ≁ B)` as the mean of an indicator. -/
theorem avoidProb_apply (p : E → ℝ) (U B : Finset V) :
    G.avoidProb p U B = bernExp p fun ω => if Disjoint U (G.cluster ω B) then 1 else 0 :=
  rfl

/-- `P(u ∼ z, u ≁ B)`: the probability that `u` is joined to `z` and not to `B`. -/
noncomputable def meetProb (p : E → ℝ) (B : Finset V) (u z : V) : ℝ :=
  G.rootedWeight p {u} B fun S => if z ∈ S then 1 else 0

/-- Unfolding of `Network.meetProb`. -/
theorem meetProb_apply (p : E → ℝ) (B : Finset V) (u z : V) :
    G.meetProb p B u z = G.rootedWeight p {u} B fun S => if z ∈ S then 1 else 0 :=
  rfl

section Linear

variable (p : E → ℝ) (U B : Finset V)

/-- The weight is additive in the function of the cluster. -/
theorem rootedWeight_add (F F' : Finset V → ℝ) :
    G.rootedWeight p U B (fun S => F S + F' S) =
      G.rootedWeight p U B F + G.rootedWeight p U B F' := by
  simp only [rootedWeight, ← bernExp_add]
  exact bernExp_congr p fun ω => by split_ifs <;> simp

/-- The weight commutes with subtraction. -/
theorem rootedWeight_sub (F F' : Finset V → ℝ) :
    G.rootedWeight p U B (fun S => F S - F' S) =
      G.rootedWeight p U B F - G.rootedWeight p U B F' := by
  simp only [rootedWeight, ← bernExp_sub]
  exact bernExp_congr p fun ω => by split_ifs <;> simp

/-- A constant factor may be taken out of the weight. -/
theorem rootedWeight_const_mul (c : ℝ) (F : Finset V → ℝ) :
    G.rootedWeight p U B (fun S => c * F S) = c * G.rootedWeight p U B F := by
  simp only [rootedWeight, ← bernExp_const_mul, mul_ite, mul_zero]

/-- The weight of a constant is the constant times `P(U ≁ B)`. -/
theorem rootedWeight_const (c : ℝ) :
    G.rootedWeight p U B (fun _ => c) = c * G.avoidProb p U B := by
  rw [avoidProb, ← rootedWeight_const_mul]
  simp only [mul_one]

/-- The weight of a finite sum is the sum of the weights. -/
theorem rootedWeight_finset_sum {κ : Type*} (s : Finset κ)
    (F : κ → Finset V → ℝ) :
    G.rootedWeight p U B (fun S => ∑ i ∈ s, F i S) = ∑ i ∈ s, G.rootedWeight p U B (F i) := by
  simp only [rootedWeight_apply]
  rw [← bernExp_finset_sum]
  refine bernExp_congr p fun ω => ?_
  split_ifs with hd
  · rfl
  · simp

end Linear

section Order

variable {p : E → ℝ} (hp : IsBias p)

include hp

/-- The weight is monotone in the function of the cluster. -/
theorem rootedWeight_mono (U B : Finset V) {F F' : Finset V → ℝ} (h : F ≤ F') :
    G.rootedWeight p U B F ≤ G.rootedWeight p U B F' :=
  bernExp_mono hp fun ω => by
    split_ifs
    exacts [h _, le_rfl]

/-- The weight of a nonnegative function is nonnegative. -/
theorem rootedWeight_nonneg (U B : Finset V) {F : Finset V → ℝ} (h : ∀ S, 0 ≤ F S) :
    0 ≤ G.rootedWeight p U B F :=
  bernExp_nonneg hp fun ω => by
    split_ifs
    exacts [h _, le_rfl]

/-- The weight of a nonnegative function decreases as the forbidden set grows. -/
theorem rootedWeight_anti_right (U : Finset V) {W W' : Finset V}
    (h : W ⊆ W') {F : Finset V → ℝ} (hF : ∀ S, 0 ≤ F S) :
    G.rootedWeight p U W' F ≤ G.rootedWeight p U W F :=
  bernExp_mono hp fun ω => by
    by_cases hd : Disjoint U (G.cluster ω W')
    · rw [ite_eq_left hd, ite_eq_left (hd.mono_right (G.cluster_mono_right ω h))]
    · rw [ite_eq_right hd]
      split_ifs
      exacts [hF _, le_rfl]

/-- `P(U ≁ B)` is nonnegative. -/
theorem avoidProb_nonneg (U B : Finset V) : 0 ≤ G.avoidProb p U B :=
  G.rootedWeight_nonneg hp U B fun _ => zero_le_one

/-- `P(U ≁ B)` is at most one. -/
theorem avoidProb_le_one (U B : Finset V) : G.avoidProb p U B ≤ 1 := by
  rw [← bernExp_const p 1]
  exact bernExp_mono hp fun ω => by split_ifs <;> simp

/-- Larger sets are separated with a smaller probability. -/
theorem avoidProb_anti {U U' X X' : Finset V} (hU : U ⊆ U') (hX : X ⊆ X') :
    G.avoidProb p U' X' ≤ G.avoidProb p U X := by
  rw [avoidProb_apply, avoidProb_apply]
  refine bernExp_mono hp fun ω => ?_
  have himp : Disjoint U' (G.cluster ω X') → Disjoint U (G.cluster ω X) := fun hd =>
    (hd.mono_left hU).mono_right (G.cluster_mono_right ω hX)
  split_ifs <;> simp_all

/-- `P(u ∼ z, u ≁ B)` is nonnegative. -/
theorem meetProb_nonneg (B : Finset V) (u z : V) : 0 ≤ G.meetProb p B u z :=
  G.rootedWeight_nonneg hp _ B fun S => by split_ifs <;> simp

/-- When `U ≁ B` has probability zero, every weight on this event vanishes. -/
theorem rootedWeight_eq_zero {U B : Finset V} (h : G.avoidProb p U B = 0) (F : Finset V → ℝ) :
    G.rootedWeight p U B F = 0 :=
  bernExp_eq_zero_of_bernExp_eq_zero hp (fun ω => by split_ifs <;> simp) h fun ω hω => by
    rw [ite_eq_right_iff] at hω ⊢
    exact fun hU => absurd (hω hU) one_ne_zero

end Order

/-- On `U ≁ B` only the values of `F` on sets disjoint from `B` matter. -/
theorem rootedWeight_congr (p : E → ℝ) (U : Finset V) {B : Finset V} {F F' : Finset V → ℝ}
    (h : ∀ S, Disjoint S B → F S = F' S) : G.rootedWeight p U B F = G.rootedWeight p U B F' := by
  unfold rootedWeight
  refine bernExp_congr p fun ω => ?_
  split_ifs with hd
  · exact h _ (Disjoint.mono_right (G.subset_cluster ω B) (G.disjoint_cluster_iff.2 hd))
  · rfl

/-- A vertex of `B` does not avoid `B`. -/
theorem avoidProb_eq_zero_of_mem (p : E → ℝ) {B : Finset V} {u : V} (hu : u ∈ B) :
    G.avoidProb p {u} B = 0 :=
  (bernExp_congr p fun ω => ite_eq_right fun hd =>
    disjoint_singleton_left.1 hd (G.subset_cluster ω B hu)).trans (bernExp_const p 0)

/-! ### Weights of events -/

/-- The weight of the event that the cluster of `U` meets `A`, with a constant factor `r`. -/
theorem rootedWeight_ite_disjoint (p : E → ℝ) (U B A : Finset V) (r : ℝ) :
    G.rootedWeight p U B (fun S => if Disjoint A S then 0 else r) =
      r * bernProb p {ω | ¬Disjoint A (G.cluster ω U) ∧ Disjoint U (G.cluster ω B)} := by
  rw [← bernExp_indicator_const, rootedWeight_apply]
  refine bernExp_congr p fun ω => ?_
  by_cases h1 : Disjoint U (G.cluster ω B) <;> by_cases h2 : Disjoint A (G.cluster ω U) <;>
    simp [Set.indicator, h1, h2]

/-- The weight of the indicator of a family `𝒜` of vertex sets is the probability that `U` is not
joined to `B` and that the cluster of `U` belongs to `𝒜`. -/
theorem rootedWeight_indicator_one (p : E → ℝ) (U B : Finset V) (𝒜 : Set (Finset V)) :
    G.rootedWeight p U B (𝒜.indicator 1) =
      bernProb p {ω | Disjoint U (G.cluster ω B) ∧ G.cluster ω U ∈ 𝒜} := by
  classical
  simp only [← bernExp_ite_one, rootedWeight_apply, Set.indicator_apply, ite_and, Pi.one_apply]

/-! ### Exchange and splitting -/

/-- `P(U ≁ B)` is symmetric in the two sets. -/
theorem avoidProb_comm (p : E → ℝ) (U B : Finset V) : G.avoidProb p U B = G.avoidProb p B U := by
  simp only [avoidProb_apply, G.disjoint_cluster_comm (U := U)]

/-- Every root set avoids the empty set. -/
@[simp]
theorem avoidProb_empty_right (p : E → ℝ) (U : Finset V) : G.avoidProb p U ∅ = 1 := by
  simp [avoidProb_apply, bernExp_const]

/-- **Splitting by one vertex.** On `u ≁ B`, either `u` is joined to `z` and the two clusters
agree, or `u` avoids `z` as well. -/
theorem rootedWeight_split (p : E → ℝ) (B : Finset V) (z u : V) (F : Finset V → ℝ) :
    G.rootedWeight p {u} B F = G.rootedWeight p {z} B (fun S => F S * if u ∈ S then 1 else 0) +
      G.rootedWeight p {u} ({z} ∪ B) F := by
  simp only [rootedWeight, ← bernExp_add]
  refine bernExp_congr p fun ω => ?_
  simp only [disjoint_singleton_left, mem_cluster_union]
  by_cases huz : u ∈ G.cluster ω {z}
  · have hcl := G.cluster_singleton_eq huz
    have hB : u ∈ G.cluster ω B ↔ z ∈ G.cluster ω B := by
      rw [← not_iff_not, ← disjoint_singleton_left, ← disjoint_singleton_left,
        G.disjoint_cluster_comm, hcl, G.disjoint_cluster_comm]
    simp only [huz, hcl, hB, true_or, not_true_eq_false, ite_true, ite_false, mul_one, add_zero]
  · simp only [huz, false_or, ite_false, mul_zero, ite_self, zero_add]

/-- `P(u ∼ z, u ≁ B)` is symmetric in the two vertices. -/
theorem meetProb_comm (p : E → ℝ) (B : Finset V) (u z : V) :
    G.meetProb p B u z = G.meetProb p B z u := by
  have hz : ∀ ω : E → Bool, z ∈ G.cluster ω {z} := fun ω =>
    G.subset_cluster ω {z} (mem_singleton_self z)
  have h0 : G.rootedWeight p {u} ({z} ∪ B) (fun S => if z ∈ S then 1 else 0) = 0 := by
    refine (bernExp_congr p fun ω => ?_).trans (bernExp_const p 0)
    simp only [disjoint_singleton_left, mem_cluster_union, G.mem_cluster_comm (x := z)]
    by_cases hu : u ∈ G.cluster ω {z} <;>
      simp only [hu, true_or, not_true_eq_false, ite_false, ite_self]
  rw [meetProb, G.rootedWeight_split p B z u, h0, add_zero]
  exact bernExp_congr p fun ω => by simp only [hz, ite_true, one_mul]

/-- `P(u ≁ B)` splits by whether `u` is joined to `z`. -/
theorem avoidProb_eq_meetProb_add (p : E → ℝ) (B : Finset V) (u z : V) :
    G.avoidProb p {u} B = G.meetProb p B u z + G.avoidProb p {u} ({z} ∪ B) := by
  rw [avoidProb, G.rootedWeight_split p B z u, meetProb_comm]
  simp only [one_mul, meetProb, avoidProb]

/-! ### Conditional means -/

/-- The conditional mean of `F(C_u)` given `u ≁ B`, with the value `0` when `P(u ≁ B) = 0`. -/
noncomputable def level (p : E → ℝ) (B : Finset V) (F : Finset V → ℝ) (u : V) : ℝ :=
  G.rootedWeight p {u} B F / G.avoidProb p {u} B

/-- Unfolding of `Network.level`. -/
theorem level_apply (p : E → ℝ) (B : Finset V) (F : Finset V → ℝ) (u : V) :
    G.level p B F u = G.rootedWeight p {u} B F / G.avoidProb p {u} B :=
  rfl

/-- The conditional mean of a nonnegative function is nonnegative. -/
theorem level_nonneg {p : E → ℝ} (hp : IsBias p) (B : Finset V) {F : Finset V → ℝ}
    (hF : ∀ S, 0 ≤ F S) (u : V) : 0 ≤ G.level p B F u :=
  div_nonneg (G.rootedWeight_nonneg hp _ B hF) (G.avoidProb_nonneg hp _ B)

/-- The conditional mean times `P(u ≁ B)` is the weight, also when `P(u ≁ B) = 0`. -/
theorem level_mul_avoidProb {p : E → ℝ} (hp : IsBias p) (B : Finset V) (F : Finset V → ℝ)
    (u : V) : G.level p B F u * G.avoidProb p {u} B = G.rootedWeight p {u} B F :=
  div_mul_cancel_of_imp fun h => G.rootedWeight_eq_zero hp h F

/-! ### Response to a deletion -/

/-- `E[g(K_U(ω - W))]`: the mean of a function of the cluster of `U` after the hyperedges at `W`
have been deleted. -/
noncomputable def response (p : E → ℝ) (U : Finset V) (g : Finset V → ℝ) (W : Finset V) : ℝ :=
  bernExp p fun ω => g (G.cluster (G.avoid W ω) U)

/-- Unfolding of `Network.response`. -/
theorem response_apply (p : E → ℝ) (U : Finset V) (g : Finset V → ℝ) (W : Finset V) :
    G.response p U g W = bernExp p fun ω => g (G.cluster (G.avoid W ω) U) :=
  rfl

/-- The response of an increasing function decreases as more hyperedges are deleted. -/
theorem response_antitone {p : E → ℝ} (hp : IsBias p) (U : Finset V) {g : Finset V → ℝ}
    (hg : Monotone g) : Antitone (G.response p U g) := fun _ _ h =>
  bernExp_mono hp fun ω => hg (G.cluster_avoid_anti h ω U)

/-! ### The double exploration kernel -/

/-- The double exploration kernel, as a matrix: from `S`, explore the cluster `W` of `B` in `ω - S`,
and move to the cluster of `U` in `ω - W`. Both steps use the same configuration `ω`. -/
noncomputable def avoidKernel (p : E → ℝ) (U B : Finset V) : Matrix (Finset V) (Finset V) ℝ :=
  .of fun S S' => bernExp p fun ω =>
    if G.cluster (G.avoid (G.cluster (G.avoid S ω) B) ω) U = S' then 1 else 0

/-- Unfolding of `Network.avoidKernel`. -/
theorem avoidKernel_apply (p : E → ℝ) (U B S S' : Finset V) :
    G.avoidKernel p U B S S' = bernExp p fun ω =>
      if G.cluster (G.avoid (G.cluster (G.avoid S ω) B) ω) U = S' then 1 else 0 :=
  rfl

/-- `P(C_U = S, U ≁ B)`: the law of the cluster of `U` on the event that `U` is not joined to
`B`. -/
noncomputable def rootedLaw (p : E → ℝ) (U B S : Finset V) : ℝ :=
  bernExp p fun ω => if G.cluster ω U = S then (if Disjoint U (G.cluster ω B) then 1 else 0) else 0

/-- Unfolding of `Network.rootedLaw`. -/
theorem rootedLaw_apply (p : E → ℝ) (U B S : Finset V) :
    G.rootedLaw p U B S = bernExp p fun ω =>
      if G.cluster ω U = S then (if Disjoint U (G.cluster ω B) then 1 else 0) else 0 :=
  rfl

/-! ### Covariances under the law conditioned on `U ≁ B` -/

/-- `E[F(C_U); C_B = W]`: the mean of a function of the cluster of `U` on the event that the
cluster of `B` is `W`. -/
noncomputable def clusterWeight (p : E → ℝ) (U B W : Finset V) (F : Finset V → ℝ) : ℝ :=
  bernExp p fun ω => if G.cluster ω B = W then F (G.cluster ω U) else 0

/-- Unfolding of `Network.clusterWeight`. -/
theorem clusterWeight_apply (p : E → ℝ) (U B W : Finset V) (F : Finset V → ℝ) :
    G.clusterWeight p U B W F =
      bernExp p fun ω => if G.cluster ω B = W then F (G.cluster ω U) else 0 :=
  rfl

/-- `Cov_ν(F(C_U), H(C_U))`: the covariance of two functions of the cluster of the root set `U`
under the law `ν` conditioned on `U ≁ B`. It is `0` when `P(U ≁ B) = 0`. -/
noncomputable def avoidCov (p : E → ℝ) (U B : Finset V) (F H : Finset V → ℝ) : ℝ :=
  G.rootedWeight p U B (fun S => F S * H S) / G.avoidProb p U B -
    G.rootedWeight p U B F / G.avoidProb p U B * (G.rootedWeight p U B H / G.avoidProb p U B)

/-- Unfolding of `Network.avoidCov`. -/
theorem avoidCov_apply (p : E → ℝ) (U B : Finset V) (F H : Finset V → ℝ) :
    G.avoidCov p U B F H =
      G.rootedWeight p U B (fun S => F S * H S) / G.avoidProb p U B -
        G.rootedWeight p U B F / G.avoidProb p U B * (G.rootedWeight p U B H / G.avoidProb p U B) :=
  rfl

/-- The conditional covariance is symmetric. -/
theorem avoidCov_comm (p : E → ℝ) (U B : Finset V) (F H : Finset V → ℝ) :
    G.avoidCov p U B F H = G.avoidCov p U B H F := by
  simp only [avoidCov_apply, mul_comm (F _), mul_comm (G.rootedWeight p U B F / _)]

/-- `E_ν[Cov_ν(F(C_U), H(C_U) | C_B)]`: the mean, under the law `ν` conditioned on `U ≁ B`, of the
conditional covariance of `F(C_U)` and `H(C_U)` given the cluster `C_B` of `B`. It is the sum, over
the values `W` of `C_B` with `U ≁ W`, of `ν(C_B = W) = P(C_B = W) / P(U ≁ B)` times the covariance
under `ν(· | C_B = W)`; values of probability zero contribute `0`, and so does everything when
`P(U ≁ B) = 0`. -/
noncomputable def avoidCondCov (p : E → ℝ) (U B : Finset V) (F H : Finset V → ℝ) : ℝ :=
  ∑ W with Disjoint U W, G.clusterWeight p U B W (fun _ => 1) / G.avoidProb p U B *
    (G.clusterWeight p U B W (fun S => F S * H S) / G.clusterWeight p U B W (fun _ => 1) -
      G.clusterWeight p U B W F / G.clusterWeight p U B W (fun _ => 1) *
        (G.clusterWeight p U B W H / G.clusterWeight p U B W (fun _ => 1)))

/-- Unfolding of `Network.avoidCondCov`. -/
theorem avoidCondCov_apply (p : E → ℝ) (U B : Finset V) (F H : Finset V → ℝ) :
    G.avoidCondCov p U B F H =
      ∑ W with Disjoint U W, G.clusterWeight p U B W (fun _ => 1) / G.avoidProb p U B *
        (G.clusterWeight p U B W (fun S => F S * H S) / G.clusterWeight p U B W (fun _ => 1) -
          G.clusterWeight p U B W F / G.clusterWeight p U B W (fun _ => 1) *
            (G.clusterWeight p U B W H / G.clusterWeight p U B W (fun _ => 1))) :=
  rfl

/-- The mean conditional covariance is symmetric. -/
theorem avoidCondCov_comm (p : E → ℝ) (U B : Finset V) (F H : Finset V → ℝ) :
    G.avoidCondCov p U B F H = G.avoidCondCov p U B H F := by
  simp only [avoidCondCov_apply, mul_comm (F _), mul_comm (G.clusterWeight p U B _ F / _)]

end Network

end Percolation
