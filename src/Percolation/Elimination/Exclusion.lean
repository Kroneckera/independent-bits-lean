/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Elimination.External

/-!
# Exclusion of a vertex

Outline: `GUIDE.md` §4.4.

Let the hyperedges of a finite network `G` be open independently with probabilities `p`. For a
monotone function `F` of vertex sets, `G.rootedWeight p {u} B F` is `E[F(C_u); u ≁ B]`. This file
adds one more vertex `z` to the set `B` that is avoided, for all roots `u` at once.

* `Network.exists_exclusion`: there is a monotone `F' ≥ F` such that, for every vertex `u`,
  `E[F(C_u); u ≁ B]` is `level p B F z * P(u ∼ z, u ≁ B)` plus `E[F'(C_u); u ≁ {z} ∪ B]`.
* `Network.exists_exclusion_pos` and `Network.exists_exclusion_pos_all`: since `F ≤ F'`, the new
  weight is positive on all nonempty sets, or on all sets, when `F` is.

The proof splits `u ≁ B` by whether `u` is joined to `z` (`Network.rootedWeight_split`). The part
with `u ∼ z` is a weight of the cluster of `z`. It differs from `level p B F z * P(u ∼ z, u ≁ B)`
by a covariance, and `Network.exists_external` moves this covariance to the cluster of `u`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E)

/-- **Monotone vertex exclusion**, for every `IsBias p` and every signed monotone `F`. Excluding `z`
splits the weight of the cluster of `u` avoiding `B` into `level p B F z * P(u ∼ z, u ≁ B)` and the
weight of a monotone `F' ≥ F` for the cluster of `u` avoiding `{z} ∪ B`. The function `F'` does not
depend on `u`. -/
theorem exists_exclusion {p : E → ℝ} (hp : IsBias p) (B : Finset V) (z : V)
    {F : Finset V → ℝ} (hF : Monotone F) :
    ∃ F' : Finset V → ℝ, Monotone F' ∧ F ≤ F' ∧ ∀ u : V,
      G.rootedWeight p {u} B F =
        G.level p B F z * G.meetProb p B u z + G.rootedWeight p {u} ({z} ∪ B) F' := by
  rcases (G.avoidProb_nonneg hp {z} B).eq_or_lt with hq | hq
  · refine ⟨F, hF, le_rfl, fun u => ?_⟩
    rw [G.rootedWeight_split p B z u F, G.meetProb_comm, meetProb_apply,
      G.rootedWeight_eq_zero hp hq.symm, G.rootedWeight_eq_zero hp hq.symm, mul_zero]
  · obtain ⟨Ψ, hΨ, hΨ0, h⟩ := G.exists_external hp hq hF
    refine ⟨fun S => F S + Ψ S, hF.add hΨ, fun S => le_add_of_nonneg_right (hΨ0 S), fun u => ?_⟩
    have hcov : G.rootedWeight p {z} B (fun S => F S * if u ∈ S then 1 else 0) =
        G.level p B F z * G.meetProb p B z u + G.rootedWeight p {u} ({z} ∪ B) Ψ := by
      refine mul_left_cancel₀ hq.ne' ?_
      rw [mul_add, ← h u, ← G.level_mul_avoidProb hp B F z, meetProb_apply]
      ring
    rw [G.rootedWeight_split p B z u F, rootedWeight_add, G.meetProb_comm, hcov]
    ring

/-- **Vertex exclusion for positive component weights.** If `F` is positive on nonempty sets, the
weight `F'` after the exclusion of `z` is positive on nonempty sets. -/
theorem exists_exclusion_pos {p : E → ℝ} (hp : IsBias p) (B : Finset V) (z : V)
    {F : Finset V → ℝ} (hF : Monotone F) (hF0 : ∀ S, S.Nonempty → 0 < F S) :
    ∃ F' : Finset V → ℝ, Monotone F' ∧ F ≤ F' ∧ (∀ S, S.Nonempty → 0 < F' S) ∧ ∀ u : V,
      G.rootedWeight p {u} B F =
        G.level p B F z * G.meetProb p B u z + G.rootedWeight p {u} ({z} ∪ B) F' := by
  obtain ⟨F', hF', hFF', h⟩ := G.exists_exclusion hp B z hF
  exact ⟨F', hF', hFF', fun S hS => (hF0 S hS).trans_le (hFF' S), h⟩

/-- **Vertex exclusion for positive weights.** If `F` is positive on all sets, the empty set
included, the weight `F'` after the exclusion of `z` is positive on all sets. -/
theorem exists_exclusion_pos_all {p : E → ℝ} (hp : IsBias p) (B : Finset V) (z : V)
    {F : Finset V → ℝ} (hF : Monotone F) (hF0 : ∀ S, 0 < F S) :
    ∃ F' : Finset V → ℝ, Monotone F' ∧ F ≤ F' ∧ (∀ S, 0 < F' S) ∧ ∀ u : V,
      G.rootedWeight p {u} B F =
        G.level p B F z * G.meetProb p B u z + G.rootedWeight p {u} ({z} ∪ B) F' := by
  obtain ⟨F', hF', hFF', h⟩ := G.exists_exclusion hp B z hF
  exact ⟨F', hF', hFF', fun S => (hF0 S).trans_le (hFF' S), h⟩

end Percolation.Network
