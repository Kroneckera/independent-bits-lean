/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Elimination.Exclusion

/-!
# The maximum-weight normal form

Outline: `GUIDE.md` §4.5.

Let the hyperedges of a finite network `G` be open independently with probabilities `p`, and let
`F` be a nonnegative monotone function of vertex sets. Excluding the vertices outside `B` one after
another, in the order of decreasing `level p B F`, replaces `F` by the largest value on the cluster
of a function `w` of single vertices.

* `Network.exists_normalForm`: there are weights `0 ≤ w v ≤ level p B F v` such that, for every
  vertex `u`, `E[F(C_u); u ≁ B]` is the mean of `max_{v ∈ C_u} w v` on `u ≁ B`.
* `Network.exists_chain_normalForm`: `E[F(C_u); u ≁ B]` is a combination, with positive
  coefficients, of the probabilities `P(u ∼ A i, u ≁ B)` along a strict chain of nonempty sets
  `A i` disjoint from `B`. The chain and the coefficients do not depend on `u`; they come from the
  layer cake `exists_strictMono_clusterMax_eq_sum`.
* `Network.exists_two_roots_full`: both forms of the conditional covariance of `a ∼ c` and `b ∼ c`
  given `c ≁ d`, the external weight and its normal form.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

namespace Network

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E)

/-! ### Raising one weight -/

/-- Raising the weight of `z` to a bound `r` of the weights outside `B` adds
`r * P(u ∼ z, u ≁ B)` to the mean of the largest weight on `u ≁ {z} ∪ B`. -/
theorem rootedWeight_clusterMax_update (p : E → ℝ) (B : Finset V) (z u : V) {w : V → ℝ} {r : ℝ}
    (hr : ∀ v ∉ B, w v ≤ r) :
    G.rootedWeight p {u} B (clusterMax (Function.update w z r)) =
      r * G.meetProb p B u z + G.rootedWeight p {u} ({z} ∪ B) (clusterMax w) := by
  rw [G.rootedWeight_split p B z u, G.meetProb_comm, meetProb_apply, ← rootedWeight_const_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine bernExp_congr p fun ω => ?_
    by_cases hd : Disjoint {z} (G.cluster ω B)
    · have hz : z ∈ G.cluster ω {z} := G.subset_cluster ω {z} (mem_singleton_self z)
      have hB : ∀ v ∈ G.cluster ω {z}, v ∉ B := fun v hv hvB =>
        Finset.disjoint_left.1 (G.disjoint_cluster_iff.2 hd) hv (G.subset_cluster ω B hvB)
      have hmax : clusterMax (Function.update w z r) (G.cluster ω {z}) = r := by
        rw [clusterMax_eq_of_forall_le hz fun v hv => ?_, Function.update_self]
        rw [Function.update_self, Function.update_apply]
        split_ifs
        exacts [le_rfl, hr v (hB v hv)]
      simp only [hmax]
    · simp only [hd, ite_false]
  · refine G.rootedWeight_congr p {u} fun S hS => clusterMax_congr fun v hv => ?_
    refine Function.update_of_ne ?_ _ _
    rintro rfl
    exact Finset.disjoint_left.1 hS hv (mem_union_left _ (mem_singleton_self v))

/-! ### Normal forms -/

/-- **Maximum-weight normal form.** For every nonnegative monotone `F` there are vertex weights
`0 ≤ w v ≤ level p B F v` such that, for every vertex `u`, the weight of `F(C_u)` on `u ≁ B` is the
weight of the largest value of `w` on `C_u`. -/
theorem exists_normalForm {p : E → ℝ} (hp : IsBias p) (B : Finset V) {F : Finset V → ℝ}
    (hF : Monotone F) (hF0 : ∀ S, 0 ≤ F S) :
    ∃ w : V → ℝ, (∀ v, 0 ≤ w v) ∧ (∀ v, w v ≤ G.level p B F v) ∧
      ∀ u : V, G.rootedWeight p {u} B F = G.rootedWeight p {u} B (clusterMax w) := by
  induction hn : #Bᶜ using Nat.strong_induction_on generalizing B F with
  | _ n ih =>
  rcases (Bᶜ).eq_empty_or_nonempty with hB | hB
  · -- every vertex lies in `B`
    refine ⟨fun _ => 0, fun _ => le_rfl, G.level_nonneg hp B hF0, fun u => ?_⟩
    have hu := G.avoidProb_eq_zero_of_mem p ((compl_eq_empty_iff B).1 hB ▸ mem_univ u)
    rw [G.rootedWeight_eq_zero hp hu, G.rootedWeight_eq_zero hp hu]
  -- exclude a vertex `z` of the largest level
  obtain ⟨z, hzB, hz⟩ := exists_max_image Bᶜ (G.level p B F) hB
  obtain ⟨F', hF', hFF', hex⟩ := G.exists_exclusion hp B z hF
  have hcard : #({z} ∪ B)ᶜ < n := hn ▸ card_lt_card (compl_ssubset_compl.2
    ⟨subset_union_right, fun h => mem_compl.1 hzB (h (mem_union_left _ (mem_singleton_self z)))⟩)
  obtain ⟨w, hw0, hwl, hw⟩ := ih _ hcard ({z} ∪ B) hF' (fun S => (hF0 S).trans (hFF' S)) rfl
  -- the levels do not grow
  have hlevel : ∀ v, G.level p ({z} ∪ B) F' v ≤ G.level p B F v := fun v => by
    rcases (G.avoidProb_nonneg hp {v} ({z} ∪ B)).eq_or_lt with h0 | h0
    · rw [level_apply, ← h0, div_zero]
      exact G.level_nonneg hp B hF0 v
    · have hvB : v ∈ Bᶜ := mem_compl.2 fun h =>
        h0.ne' (G.avoidProb_eq_zero_of_mem p (mem_union_right _ h))
      have hsum := hex v
      rw [← G.level_mul_avoidProb hp, G.avoidProb_eq_meetProb_add p B v z, mul_add] at hsum
      rw [level_apply, div_le_iff₀ h0]
      linarith [mul_le_mul_of_nonneg_right (hz v hvB) (G.meetProb_nonneg hp B v z)]
  have hwl' : ∀ v, w v ≤ G.level p B F v := fun v => (hwl v).trans (hlevel v)
  refine ⟨Function.update w z (G.level p B F z),
    (Function.forall_update_iff w fun _ r => 0 ≤ r).2
      ⟨G.level_nonneg hp B hF0 z, fun v _ => hw0 v⟩,
    update_le_iff.2 ⟨le_rfl, fun v _ => hwl' v⟩, fun u => ?_⟩
  rw [hex u, hw u, rootedWeight_clusterMax_update]
  exact fun v hv => (hwl' v).trans (hz v (mem_compl.2 hv))

/-- **Nested-chain conical normal form.** For every nonnegative monotone `F`, the weight of `F(C_u)`
on `u ≁ B` is, simultaneously for all vertices `u`, a combination with positive coefficients of the
probabilities `P(u ∼ A i, u ≁ B)` along a strict chain of nonempty sets `A i` disjoint from `B`. -/
theorem exists_chain_normalForm {p : E → ℝ} (hp : IsBias p) (B : Finset V) {F : Finset V → ℝ}
    (hF : Monotone F) (hF0 : ∀ S, 0 ≤ F S) :
    ∃ (k : ℕ) (t : Fin k → ℝ) (A : Fin k → Finset V),
      (∀ i, 0 < t i) ∧ StrictMono A ∧ (∀ i, (A i).Nonempty) ∧
      (∀ i, Disjoint (A i) B) ∧ ∀ u : V, G.rootedWeight p {u} B F =
        ∑ i, t i * bernProb p
          {ω | ¬Disjoint (A i) (G.cluster ω {u}) ∧ Disjoint {u} (G.cluster ω B)} := by
  obtain ⟨w, hw0, -, hw⟩ := G.exists_normalForm hp B hF hF0
  -- the weights on `B` do not matter
  obtain ⟨k, t, A, ht, hA, hne, hpos, hsum⟩ :=
    exists_strictMono_clusterMax_eq_sum (w := fun v => if v ∈ B then 0 else w v) fun v => by
      split_ifs
      exacts [le_rfl, hw0 v]
  refine ⟨k, t, A, ht, hA, hne, fun i => Finset.disjoint_left.2 fun v hv hvB =>
    (hpos i v hv).ne' (ite_eq_left hvB), fun u => ?_⟩
  have hcongr : ∀ S, Disjoint S B →
      clusterMax w S = ∑ i, if Disjoint (A i) S then 0 else t i := fun S hS => by
    rw [← hsum S]
    exact clusterMax_congr fun v hv => (ite_eq_right (Finset.disjoint_left.1 hS hv)).symm
  rw [hw u, G.rootedWeight_congr p {u} hcongr, rootedWeight_finset_sum]
  exact sum_congr rfl fun i _ => G.rootedWeight_ite_disjoint p {u} B (A i) (t i)

/-! ### Two separated roots -/

/-- **Two separated roots, with the normal form.** For all vertices `a, c, d`, the conditional
covariance of `a ∼ c` and `b ∼ c` given `c ≁ d` is represented, simultaneously for every vertex `b`,
by a nonnegative monotone weight `Ψ` of the cluster of `b` avoiding `{c, d}`, and this weight has a
maximum-weight normal form. -/
theorem exists_two_roots_full {p : E → ℝ} (hp : IsBias p) (a c d : V) :
    ∃ (Ψ : Finset V → ℝ) (w : V → ℝ),
      Monotone Ψ ∧ (∀ S, 0 ≤ Ψ S) ∧ (∀ v, 0 ≤ w v) ∧ ∀ b : V,
        G.avoidProb p {c} {d} * G.rootedWeight p {c} {d}
            (fun S => (if a ∈ S then 1 else 0) * if b ∈ S then 1 else 0) -
          G.meetProb p {d} c a * G.meetProb p {d} c b =
        G.avoidProb p {c} {d} * G.rootedWeight p {b} {c, d} Ψ ∧
        G.rootedWeight p {b} {c, d} Ψ = G.rootedWeight p {b} {c, d} (clusterMax w) := by
  obtain ⟨Ψ, hΨ, hΨ0, hcov⟩ := G.exists_two_roots hp a c d
  obtain ⟨w, hw0, -, hw⟩ := G.exists_normalForm hp {c, d} hΨ hΨ0
  exact ⟨Ψ, w, hΨ, hΨ0, hw0, fun b => ⟨hcov b, hw b⟩⟩

end Network

end Percolation
