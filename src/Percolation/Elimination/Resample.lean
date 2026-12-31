/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.Deletion
public import Percolation.Network.FreshExterior

/-!
# Resampling an explored cluster

Outline: `GUIDE.md` §4.7.

Let `ω` and `η` be independent configurations with the product law `p`. Explore the cluster of a
root set `U` in `ω` and replace the hyperedges read by the exploration by those of `η`. The
cluster is determined by the hyperedges that were read, and the new configuration is independent of
it and has the law of `ω`. This is the cluster swap of two independent configurations, the basic
step of the two-copy arguments for three terminals and for the rank of hyperedges.

* `BernoulliCube.bernExp_mul_piecewise_stoppingSet` (in the cube library): the same statement for
  any stopping set on a Bernoulli product.
* `Network.resample G S U ω η`: the configuration `ω` with the hyperedges read by the exploration
  of the cluster of `U` in `ω - S` replaced by those of `η`.
* `Network.bernExp_resample_cluster`: the resampled configuration is independent of the cluster
  of `U`; `Network.bernExp_resample_law`: it has the law of `ω`.
* `Network.bernExp_resample`: the version off the cluster `W = K_B(ω)` of a second root set. Given
  `W`, the cluster of `U` in `ω - W` and the resampled configuration off `W` are independent and
  have the laws that they have for a fresh configuration; `Network.bernExp_resample_avoid`: jointly
  with `W`, the resampled configuration off `W` has the law of `ω` off `W`.

The identities hold for every real vector `p`.
-/

@[expose] public section

open Finset

namespace Percolation.Network

open BernoulliCube

variable {V E : Type*} [DecidableEq V] (G : Network V E)

/-- After the deletion of `S`, only the states of the hyperedges without members in `S` matter. -/
theorem avoid_piecewise_avoid [DecidableEq E] (S : Finset V) (J : Finset E) (η ω : E → Bool) :
    G.avoid S (J.piecewise η (G.avoid S ω)) = G.avoid S (J.piecewise η ω) := by
  funext e
  by_cases he : e ∈ J <;> simp [avoid, he]

variable [Fintype V]

variable [Fintype E]

/-- The hyperedges explored off `S` depend only on `ω - S`. -/
@[simp]
theorem avoidExploredEdges_avoid (S U : Finset V) (ω : E → Bool) :
    G.avoidExploredEdges S U (G.avoid S ω) = G.avoidExploredEdges S U ω := by
  simp [avoidExploredEdges]

/-- Resampling outside the hyperedges explored off `S` does not change the cluster of `U` in
`ω - S`. -/
theorem cluster_avoid_piecewise_avoidExploredEdges [DecidableEq E] (S U : Finset V)
    (ω ω' : E → Bool) :
    G.cluster (G.avoid S ((G.avoidExploredEdges S U ω).piecewise ω ω')) U =
      G.cluster (G.avoid S ω) U := by
  have h := G.dependsOn_cluster_avoid_eq S U (G.cluster (G.avoid S ω) U)
    (x := (G.avoidExploredEdges S U ω).piecewise ω ω') (y := ω) fun e he => by
      rw [← coe_avoidExploredEdges] at he
      exact piecewise_eq_of_mem _ _ _ he
  exact cast h.symm rfl

/-- The configuration resampled off `S`, after the deletion of `S`, depends only on `ω - S`. -/
theorem avoid_piecewise_avoidExploredEdges_avoid [DecidableEq E] (S U : Finset V)
    (η ω : E → Bool) :
    G.avoid S ((G.avoidExploredEdges S U (G.avoid S ω)).piecewise η (G.avoid S ω)) =
      G.avoid S ((G.avoidExploredEdges S U ω).piecewise η ω) := by
  rw [avoidExploredEdges_avoid, avoid_piecewise_avoid]

/-! ### Resampling the cluster of a root set -/

variable [DecidableEq E]

/-- The configuration `ω` in which the hyperedges read by the exploration of the cluster of `U` in
`ω - S` are replaced by those of `η`. -/
noncomputable def resample (S U : Finset V) (ω η : E → Bool) : E → Bool :=
  (G.avoidExploredEdges S U ω).piecewise η ω

/-- Unfolding of `Network.resample`. -/
theorem resample_def (S U : Finset V) (ω η : E → Bool) :
    G.resample S U ω η = (G.avoidExploredEdges S U ω).piecewise η ω :=
  rfl

/-- The resampled configuration takes the explored hyperedges from `η` and the others from `ω`. -/
theorem resample_apply (S U : Finset V) (ω η : E → Bool) (e : E) :
    G.resample S U ω η e = if e ∈ G.avoidExploredEdges S U ω then η e else ω e :=
  rfl

variable {G} in
/-- A hyperedge that misses the cluster of `U` keeps its state when this cluster is resampled. -/
theorem resample_empty_apply_of_disjoint {U : Finset V} {ω η : E → Bool} {e : E}
    (he : Disjoint (G.members e) (G.cluster ω U)) : G.resample ∅ U ω η e = ω e := by
  simp [resample_apply, mem_avoidExploredEdges, he]

variable {G} in
/-- If `U ≁ S` in `ω`, then off the cluster `C_S(ω)` the resampling of the cluster of `U` off
`C_S(ω)` is the resampling of the cluster of `U`. -/
theorem resample_cluster_apply {S U : Finset V} {ω η : E → Bool}
    (hU : Disjoint U (G.cluster ω S)) {e : E} (he : Disjoint (G.members e) (G.cluster ω S)) :
    G.resample (G.cluster ω S) U ω η e = G.resample ∅ U ω η e := by
  simp only [resample_apply, mem_avoidExploredEdges, avoid_empty, disjoint_empty_right,
    true_and, he, G.cluster_avoid_cluster U S ω hU]

/-- Resampling off the cluster `C_S(ω)` does not change it. -/
theorem cluster_resample_cluster (S U : Finset V) (ω η : E → Bool) :
    G.cluster (G.resample (G.cluster ω S) U ω η) S = G.cluster ω S := by
  have h := G.dependsOn_cluster_avoid_eq ∅ S (G.cluster ω S)
    (x := G.resample (G.cluster ω S) U ω η) (y := ω) fun e he => by
      rw [resample_apply]
      split_ifs with hmem
      · exact absurd (mem_avoidExploredEdges.1 hmem).1 (mem_readSet.1 he).2
      · rfl
  simp only [avoid_empty] at h
  exact of_eq_true h

/-- **Resampling a cluster.** Replace the hyperedges that meet the cluster of `U` by those of an
independent copy `η`. The new configuration is independent of the cluster of `U`. -/
theorem bernExp_resample_cluster (p : E → ℝ) (U : Finset V) (f : Finset V → ℝ)
    (g : (E → Bool) → ℝ) :
    (bernExp p fun ω => bernExp p fun η => f (G.cluster ω U) * g (G.resample ∅ U ω η)) =
      (bernExp p fun ω => f (G.cluster ω U)) * bernExp p g := by
  refine bernExp_mul_piecewise_stoppingSet p (G.isStoppingSet_exploredEdges U) (fun x y => ?_) g
  have h := G.cluster_avoid_piecewise_avoidExploredEdges ∅ U x y
  simp only [avoid_empty] at h
  exact congrArg f h

/-- **The resampled configuration has the original law.** -/
theorem bernExp_resample_law (p : E → ℝ) (U : Finset V) (g : (E → Bool) → ℝ) :
    (bernExp p fun ω => bernExp p fun η => g (G.resample ∅ U ω η)) = bernExp p g := by
  simpa [bernExp_const] using G.bernExp_resample_cluster p U (fun _ => 1) g

/-- **Resampling the cluster of `U` off the cluster of `B`.** Let `W = C_B(ω)`, and let `ζ` be `ω`
with the hyperedges at the cluster of `U` in `ω - W` replaced by those of an independent copy `η`
(this is `G.resample W U ω η`).
Given `W`, the cluster of `U` in `ω - W` and the configuration `ζ - W` are independent and have the
laws that they have for a fresh configuration. For `B = ∅` this is the independence of `C_U(ω)` and
`ζ` (`Network.bernExp_resample_cluster`). -/
theorem bernExp_resample (p : E → ℝ) (B U : Finset V) (φ : Finset V → ℝ)
    (f : Finset V → Finset V → ℝ) (g : Finset V → (E → Bool) → ℝ) :
    (bernExp p fun ω => bernExp p fun η =>
      let W := G.cluster ω B
      φ W * (f W (G.cluster (G.avoid W ω) U) *
        g W (G.avoid W ((G.avoidExploredEdges W U ω).piecewise η ω)))) =
      bernExp p fun ω =>
        let W := G.cluster ω B
        φ W * ((bernExp p fun ω' => f W (G.cluster (G.avoid W ω') U)) *
          bernExp p fun ω' => g W (G.avoid W ω')) := by
  -- the inner mean `H W x`, which depends only on `W` and on `x - W`
  obtain ⟨H, hH⟩ : ∃ H : Finset V → (E → Bool) → ℝ, ∀ W x, H W x = bernExp p fun η =>
      f W (G.cluster (G.avoid W x) U) *
        g W (G.avoid W ((G.avoidExploredEdges W U x).piecewise η x)) :=
    ⟨_, fun _ _ => rfl⟩
  have hHa : ∀ W x, H W (G.avoid W x) = H W x := fun W x => by
    rw [hH, hH]
    refine bernExp_congr p fun η => ?_
    rw [avoid_avoid, avoid_piecewise_avoidExploredEdges_avoid]
  -- given `W`, the resampling is that of a stopping set in `ω - W`
  have key : ∀ W, (bernExp p fun ω' => H W ω') =
      (bernExp p fun ω' => f W (G.cluster (G.avoid W ω') U)) *
        bernExp p fun ω' => g W (G.avoid W ω') := fun W => by
    simp only [hH]
    exact bernExp_mul_piecewise_stoppingSet p (G.isStoppingSet_avoidExploredEdges W U)
      (F := fun x => f W (G.cluster (G.avoid W x) U))
      (fun x y => by rw [G.cluster_avoid_piecewise_avoidExploredEdges]) fun z => g W (G.avoid W z)
  have h := G.bernExp_cluster_fresh p ∅ B φ H
  simp only [avoid_empty, hHa] at h
  refine (bernExp_congr p fun ω => ?_).trans (h.trans (bernExp_congr p fun ω => ?_))
  · rw [hH, ← bernExp_const_mul]
  · rw [key]

/-- **The configuration resampled off `W = C_B(ω)`** has, off `W`, the law of `ω` off `W`, also
jointly with `W`. -/
theorem bernExp_resample_avoid (p : E → ℝ) (B U : Finset V) (φ : Finset V → ℝ)
    (g : Finset V → (E → Bool) → ℝ) :
    (bernExp p fun ω => bernExp p fun η => φ (G.cluster ω B) *
      g (G.cluster ω B) (G.avoid (G.cluster ω B) (G.resample (G.cluster ω B) U ω η))) =
      bernExp p fun ω => φ (G.cluster ω B) * g (G.cluster ω B) (G.avoid (G.cluster ω B) ω) := by
  have h := G.bernExp_resample p B U φ (fun _ _ => 1) g
  have h' := G.bernExp_cluster_fresh p ∅ B φ g
  simp only [avoid_empty, bernExp_const, one_mul] at h h'
  exact h.trans h'.symm

end Percolation.Network
