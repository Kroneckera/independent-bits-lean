/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Elimination.Transfer

/-!
# The external weight of a rooted covariance

Outline: `GUIDE.md` §4.3.

Let the hyperedges of a finite network `G` be open independently with probabilities `p`, let `U`
and `B` be finite sets of vertices, and let `f` be a monotone function of vertex sets. This file
writes the conditional covariance of `f(C_U)` and `1[u ∈ C_U]` given `U ≁ B` as a weight of the
cluster of `u` itself, on the event that `u` avoids both `U` and `B`.

* `Network.externalWeight G p U B h` is the function
  `S ↦ E[h(K_U(ω - W)) - h(K_U(ω - S)); U ≁ B in ω - S]`, where `W = K_B(ω - S)`. For monotone `h`
  it is nonnegative (`Network.externalWeight_nonneg`) and monotone (`Network.externalWeight_mono`).
* `Network.rootedWeight_externalWeight`: the part of the potential `h(C_U) - response p U h (C_B)`
  on `u ∈ C_U` is the weight of `externalWeight p U B h` for the cluster of `u` avoiding `U ∪ B`.
* `Network.exists_external`: with the potential `h` of `Network.exists_potential`, one nonnegative
  monotone weight `Ψ` represents the covariance simultaneously for all vertices `u`.
* `Network.exists_two_roots`: the case `U = {c}`, `B = {d}`, `f = 1[a ∈ ·]`, for every `IsBias p`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

namespace Network

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E)

/-! ### The external weight -/

/-- The external weight of `S`: with `W = K_B(ω - S)`, the mean of `h(K_U(ω - W)) - h(K_U(ω - S))`
on the event that `U` is not joined to `B` in `ω - S`. It is the mean gain of `h` when the
hyperedges at `S` are restored and those at `W` are deleted. -/
noncomputable def externalWeight (p : E → ℝ) (U B : Finset V) (h : Finset V → ℝ)
    (S : Finset V) : ℝ :=
  bernExp p fun ω => if Disjoint U (G.cluster (G.avoid S ω) B) then
    h (G.cluster (G.avoid (G.cluster (G.avoid S ω) B) ω) U) - h (G.cluster (G.avoid S ω) U) else 0

/-- Unfolding of `Network.externalWeight`. -/
theorem externalWeight_apply (p : E → ℝ) (U B : Finset V) (h : Finset V → ℝ) (S : Finset V) :
    G.externalWeight p U B h S = bernExp p fun ω =>
      if Disjoint U (G.cluster (G.avoid S ω) B) then
        h (G.cluster (G.avoid (G.cluster (G.avoid S ω) B) ω) U) -
          h (G.cluster (G.avoid S ω) U) else 0 :=
  rfl

/-- The external weight of a monotone function is nonnegative. -/
theorem externalWeight_nonneg {p : E → ℝ} (hp : IsBias p) (U B : Finset V) {h : Finset V → ℝ}
    (hh : Monotone h) (S : Finset V) : 0 ≤ G.externalWeight p U B h S :=
  bernExp_nonneg hp fun ω => by
    split_ifs with hd
    · exact sub_nonneg.2 (hh (G.cluster_avoid_subset_restore S U B ω hd))
    · exact le_rfl

/-- The external weight of a monotone function is monotone. -/
theorem externalWeight_mono {p : E → ℝ} (hp : IsBias p) (U B : Finset V) {h : Finset V → ℝ}
    (hh : Monotone h) : Monotone (G.externalWeight p U B h) := fun S S' hS =>
  bernExp_mono hp fun ω => by
    have hW := G.cluster_avoid_anti hS ω B
    by_cases hd : Disjoint U (G.cluster (G.avoid S ω) B)
    · simp only [hd, hd.mono_right hW, ite_true]
      exact sub_le_sub (hh (G.cluster_avoid_anti hW ω U)) (hh (G.cluster_avoid_anti hS ω U))
    · simp only [hd, ite_false]
      split_ifs with hd'
      · exact sub_nonneg.2 (hh (G.cluster_avoid_subset_restore S' U B ω hd'))
      · exact le_rfl

/-- In the external weight, the cluster of `U` off `W = K_B(ω - S)` may be explored in a fresh
configuration. The weight is then the mean of a function of `ω - S` alone. -/
theorem externalWeight_eq_response (p : E → ℝ) (U B : Finset V) (h : Finset V → ℝ)
    (S : Finset V) :
    G.externalWeight p U B h S = bernExp p fun ω =>
      if Disjoint U (G.cluster (G.avoid S ω) B) then
        G.response p U h (G.cluster (G.avoid S ω) B) - h (G.cluster (G.avoid S ω) U) else 0 := by
  have hfresh := G.bernExp_cluster_fresh p S B (fun W => if Disjoint U W then 1 else 0)
    fun _ ω => h (G.cluster ω U)
  simp only [ite_mul, zero_mul, one_mul] at hfresh
  have hsub : ∀ F : (E → Bool) → ℝ, (bernExp p fun ω =>
      if Disjoint U (G.cluster (G.avoid S ω) B) then F ω - h (G.cluster (G.avoid S ω) U) else 0) =
        (bernExp p fun ω => if Disjoint U (G.cluster (G.avoid S ω) B) then F ω else 0) -
          bernExp p fun ω => if Disjoint U (G.cluster (G.avoid S ω) B) then
            h (G.cluster (G.avoid S ω) U) else 0 := fun F => by
    rw [← bernExp_sub]
    exact bernExp_congr p fun ω => by split_ifs <;> simp only [sub_zero]
  simp only [externalWeight_apply, response_apply, hsub, hfresh]

/-- On `u ≁ U ∪ B`, the external weight of the cluster of `u` integrates to the mean of
`response p U h (C_B) - h(C_U)` on `U ≁ B`. -/
private theorem rootedWeight_externalWeight_eq_bernExp (p : E → ℝ) (U B : Finset V) (u : V)
    (h : Finset V → ℝ) :
    G.rootedWeight p {u} (U ∪ B) (G.externalWeight p U B h) = bernExp p fun ω =>
      if Disjoint {u} (G.cluster ω (U ∪ B)) then
        (if Disjoint U (G.cluster ω B) then
          G.response p U h (G.cluster ω B) - h (G.cluster ω U) else 0) else 0 := by
  have hfresh := G.rootedWeight_mul_fresh p {u} (U ∪ B) (fun _ => 1) fun _ ω =>
    if Disjoint U (G.cluster ω B) then G.response p U h (G.cluster ω B) - h (G.cluster ω U) else 0
  simp only [one_mul, ← externalWeight_eq_response] at hfresh
  refine hfresh.trans (bernExp_congr p fun ω => ?_)
  by_cases hu : Disjoint {u} (G.cluster ω (U ∪ B))
  · have hu' := G.disjoint_cluster_comm.1 hu
    rw [G.cluster_avoid_cluster U {u} ω (hu'.mono_left subset_union_left),
      G.cluster_avoid_cluster B {u} ω (hu'.mono_left subset_union_right)]
  · simp only [hu, ite_false]

/-- **The potential seen from a third vertex.** The mean of `h(C_U) - response p U h (C_B)` on
`U ≁ B` and `u ∈ C_U` is the weight of `externalWeight p U B h` for the cluster of `u` on the event
that `u` avoids `U ∪ B`. -/
theorem rootedWeight_externalWeight (p : E → ℝ) (U B : Finset V) (u : V) (h : Finset V → ℝ) :
    (bernExp p fun ω => if Disjoint U (G.cluster ω B) then
      (h (G.cluster ω U) - G.response p U h (G.cluster ω B)) *
        (if u ∈ G.cluster ω U then 1 else 0) else 0) =
      G.rootedWeight p {u} (U ∪ B) (G.externalWeight p U B h) := by
  -- the potential has mean zero against the indicator of `u ∉ C_B`
  have hzero := G.bernExp_two_clusters_response p U B (fun W => if u ∈ W then 0 else 1) h
  rw [← sub_eq_zero, ← bernExp_sub] at hzero
  rw [rootedWeight_externalWeight_eq_bernExp, ← sub_eq_zero, ← bernExp_sub]
  refine (bernExp_congr p fun ω => ?_).trans hzero
  simp only [disjoint_singleton_left, mem_cluster_union]
  by_cases hU : Disjoint U (G.cluster ω B)
  · by_cases huU : u ∈ G.cluster ω U
    · have huB : u ∉ G.cluster ω B := Finset.disjoint_left.1 (G.disjoint_cluster_iff.2 hU) huU
      simp only [hU, huU, huB, true_or, not_true_eq_false, ite_true, ite_false, mul_one, one_mul,
        sub_zero]
    · by_cases huB : u ∈ G.cluster ω B <;> simp [hU, huU, huB]
  · simp only [hU, ite_false, ite_self, sub_self]

/-! ### Representation of rooted covariances -/

/-- **External representation of rooted covariance.** When `P(U ≁ B) > 0` and `f` is monotone, one
nonnegative monotone weight `Ψ` expresses the conditional covariance of `f(C_U)` and `1[u ∈ C_U]`
given `U ≁ B`, simultaneously for every vertex `u`, as the weight of `Ψ(C_u)` on the event that `u`
avoids `U ∪ B`. -/
theorem exists_external {p : E → ℝ} (hp : IsBias p) {U B : Finset V}
    (hq : 0 < G.avoidProb p U B) {f : Finset V → ℝ} (hf : Monotone f) :
    ∃ Ψ : Finset V → ℝ, Monotone Ψ ∧ (∀ S, 0 ≤ Ψ S) ∧ ∀ u : V,
      G.avoidProb p U B * G.rootedWeight p U B (fun S => f S * if u ∈ S then 1 else 0) -
          G.rootedWeight p U B f * G.rootedWeight p U B (fun S => if u ∈ S then 1 else 0) =
        G.avoidProb p U B * G.rootedWeight p {u} (U ∪ B) Ψ := by
  obtain ⟨h, hh, hJ⟩ := G.exists_potential hp hq hf
  exact ⟨G.externalWeight p U B h, G.externalWeight_mono hp U B hh,
    G.externalWeight_nonneg hp U B hh, fun u => by rw [hJ, rootedWeight_externalWeight]⟩

/-- **Two separated roots.** For all vertices `a, c, d`, one nonnegative monotone weight `Ψ`
expresses the conditional covariance of `a ∼ c` and `b ∼ c` given `c ≁ d`, simultaneously for every
vertex `b`, as the weight of `Ψ(C_b)` on the event that `b` avoids `{c, d}`. -/
theorem exists_two_roots {p : E → ℝ} (hp : IsBias p) (a c d : V) :
    ∃ Ψ : Finset V → ℝ, Monotone Ψ ∧ (∀ S, 0 ≤ Ψ S) ∧ ∀ b : V,
      G.avoidProb p {c} {d} * G.rootedWeight p {c} {d}
          (fun S => (if a ∈ S then 1 else 0) * if b ∈ S then 1 else 0) -
        G.meetProb p {d} c a * G.meetProb p {d} c b =
      G.avoidProb p {c} {d} * G.rootedWeight p {b} {c, d} Ψ := by
  rcases (G.avoidProb_nonneg hp {c} {d}).eq_or_lt with hq | hq
  · refine ⟨0, monotone_const, fun _ => le_rfl, fun b => ?_⟩
    simp only [meetProb_apply, G.rootedWeight_eq_zero hp hq.symm, ← hq, zero_mul, sub_zero]
  · exact G.exists_external hp hq (monotone_ite_mem a)

end Network

end Percolation
