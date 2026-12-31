/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Elimination.NormalForm
public import Percolation.Elimination.Surplus
public import Percolation.Elimination.Transfer

/-!
# The gluing inequality before Harris' inequality, and tests by connection probabilities

Source: *Monotone Functions of Independent Bits*, the chapter on gluing.

* `Network.avoidKernel_mulVec_eq_add`, `Network.avoidKernel_mulVec_sub_le`: one step of the double
  exploration jumps with probability `q = P(U ≁ B)` to a fresh sample of the law of the cluster of
  `U` given `U ≁ B`, wherever it was, so it contracts oscillations by the factor `1 - q`.
* `Network.bernExp_cluster_relay_le`: **the stronger form of the gluing inequality.** Let `F` be an
  increasing function of the cluster, `A` a set of relays, and let `a ∈ A` have the least mean
  `E F(C_a)`. Then `E[F(C_x); x ∼ A] ≥ E[F(C_a); x ∼ A]` for every vertex `x`.
* `Network.bernProb_relay_le`: hence `P(x ∼ A, x ∼ y) ≥ P(x ∼ A, a ∼ y) ≥ P(x ∼ A) P(a ∼ y)`, if
  `a` is the relay with the least `P(a ∼ y)`.
* `Network.forall_monotone_sum_nonneg_iff`: a linear inequality between the means of `F(C_u)` holds
  for all increasing `F ≥ 0` if and only if it holds for the connection probabilities `P(u ∼ A)`.
-/

@[expose] public section

open BernoulliCube Finset Matrix

namespace Percolation.Network

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E)

/-! ### Forgetting -/

/-- **Forgetting.** One step of the double exploration from `S`: with probability `P(U ≁ B)` it
moves to the cluster of `U` in a configuration with `U ≁ B`, whatever `S` is. -/
theorem avoidKernel_mulVec_eq_add (p : E → ℝ) (U B : Finset V) (g : Finset V → ℝ) (S : Finset V) :
    (G.avoidKernel p U B *ᵥ g) S = G.rootedWeight p U B g +
      bernExp p fun ω => if Disjoint U (G.cluster ω B) then 0 else
        g (G.cluster (G.avoid (G.cluster (G.avoid S ω) B) ω) U) := by
  rw [avoidKernel_mulVec_apply, rootedWeight_apply, ← bernExp_add]
  refine bernExp_congr p fun ω => ?_
  split_ifs with hd
  · rw [G.cluster_avoid_cluster_avoid S hd, add_zero]
  · rw [zero_add]

/-- **One step of the double exploration contracts oscillations** by the factor `1 - P(U ≁ B)`. -/
theorem avoidKernel_mulVec_sub_le {p : E → ℝ} (hp : IsBias p) (U B : Finset V)
    {g : Finset V → ℝ} {c : ℝ} (hg : ∀ S S', g S - g S' ≤ c) (S S' : Finset V) :
    (G.avoidKernel p U B *ᵥ g) S - (G.avoidKernel p U B *ᵥ g) S' ≤
      (1 - G.avoidProb p U B) * c := by
  rw [avoidKernel_mulVec_eq_add, avoidKernel_mulVec_eq_add, add_sub_add_left_eq_sub, ← bernExp_sub]
  have h : (1 - G.avoidProb p U B) * c =
      bernExp p fun ω => if Disjoint U (G.cluster ω B) then 0 else c := by
    rw [avoidProb_apply, sub_mul, one_mul, ← bernExp_const p c, mul_comm _ (bernExp p _),
      bernExp_const, ← bernExp_const_mul, ← bernExp_const p c, ← bernExp_sub, bernExp_const]
    exact bernExp_congr p fun ω => by split_ifs <;> simp
  rw [h]
  refine bernExp_mono hp fun ω => ?_
  split_ifs
  exacts [(sub_zero _).le, hg _ _]

/-! ### The comparison before Harris -/

/-- **The stronger form of the gluing inequality.** Let `F` be an increasing function of vertex sets
and let `a` be a relay in `A` with the least mean `E F(C_a)`. Then
`E[F(C_a); x ∼ A] ≤ E[F(C_x); x ∼ A]` for every vertex `x`. -/
theorem bernExp_cluster_relay_le {p : E → ℝ} (hp : IsBias p) {F : Finset V → ℝ} (hF : Monotone F)
    {A : Finset V} {a : V} (ha : a ∈ A)
    (hmin : ∀ b ∈ A, bernExp p (fun ω => F (G.cluster ω {a})) ≤
      bernExp p fun ω => F (G.cluster ω {b})) (x : V) :
    bernExp p (fun ω => if Disjoint A (G.cluster ω {x}) then 0 else F (G.cluster ω {a})) ≤
      bernExp p fun ω => if Disjoint A (G.cluster ω {x}) then 0 else F (G.cluster ω {x}) := by
  -- an increasing function of `C_x` that represents `F(C_x) - F(C_a)` on `x ≁ a`
  set H : Finset V → ℝ := fun S => F S - G.response p {a} F S with hH
  have hHmono : Monotone H := fun S S' h =>
    sub_le_sub (hF h) (G.response_antitone hp {a} hF h)
  -- on `v ≁ a` the mean of `H(C_v)` is that of `F(C_v) - F(C_a)`
  have hlevel (v : V) : G.rootedWeight p {v} {a} H =
      bernExp p (fun ω => F (G.cluster ω {v})) - bernExp p fun ω => F (G.cluster ω {a}) := by
    rw [hH, rootedWeight_sub, rootedWeight_response_swap, rootedWeight_apply, rootedWeight_apply,
      ← bernExp_sub, ← bernExp_sub]
    refine bernExp_congr p fun ω => ?_
    have hc : Disjoint {a} (G.cluster ω {v}) ↔ Disjoint {v} (G.cluster ω {a}) :=
      G.disjoint_cluster_comm
    simp only [hc]
    split_ifs with hd
    · rfl
    · rw [disjoint_singleton_left, not_not] at hd
      rw [G.cluster_singleton_eq hd, sub_self, sub_self]
  have hsur := G.surplus_le hp (A.erase a) {a} hHmono (c := fun _ => 0) (fun b hb => by
    rw [zero_mul, hlevel]
    exact sub_nonneg.2 (hmin b (mem_of_mem_erase hb))) x
  have hrelay : relayMin (A.erase a) (fun _ => 0) = fun _ : Finset V => (0 : ℝ) :=
    funext fun S => by rw [relayMin_const]; split_ifs <;> rfl
  rw [hrelay, rootedWeight_const, zero_mul, add_zero, union_comm, ← insert_eq,
    insert_erase ha] at hsur
  -- the function `F(C_a)` on the event `x ≁ a`, `x ∼ A`
  have hresp := G.bernExp_two_clusters_response p {a} {x}
    (fun S => if Disjoint A S then 0 else 1) F
  rw [← sub_nonneg] at hsur ⊢
  refine hsur.trans_eq ?_
  have h1 : bernExp p (fun ω => if Disjoint A (G.cluster ω {x}) then 0 else F (G.cluster ω {x})) -
      bernExp p (fun ω => if Disjoint A (G.cluster ω {x}) then 0 else F (G.cluster ω {a})) =
      bernExp p (fun ω => if Disjoint {a} (G.cluster ω {x}) then
        (if Disjoint A (G.cluster ω {x}) then 0 else 1) * F (G.cluster ω {x}) else 0) -
      bernExp p fun ω => if Disjoint {a} (G.cluster ω {x}) then
        (if Disjoint A (G.cluster ω {x}) then 0 else 1) * F (G.cluster ω {a}) else 0 := by
    rw [← bernExp_sub, ← bernExp_sub]
    refine bernExp_congr p fun ω => ?_
    by_cases hd : Disjoint {a} (G.cluster ω {x})
    · simp only [hd, ite_true]
      split_ifs <;> simp
    · rw [disjoint_singleton_left, not_not] at hd
      have hd' : ¬Disjoint {a} (G.cluster ω {x}) := by simpa using hd
      rw [G.cluster_singleton_eq hd, sub_self]
      simp only [hd', ite_false, sub_self]
  rw [h1, hresp, rootedWeight_apply, rootedWeight_apply, ← bernExp_sub, ← bernExp_sub]
  refine bernExp_congr p fun ω => ?_
  have hc (B : Finset V) : Disjoint {x} (G.cluster ω B) ↔ Disjoint B (G.cluster ω {x}) :=
    G.disjoint_cluster_comm
  simp only [hc]
  by_cases hd : Disjoint {a} (G.cluster ω {x})
  · by_cases hA : Disjoint A (G.cluster ω {x})
    · simp only [hd, hA, ite_true, zero_mul, sub_self]
    · simp only [hd, hA, ite_true, ite_false, one_mul, sub_zero, hH]
  · have hA : ¬Disjoint A (G.cluster ω {x}) := fun h =>
      hd (h.mono_left (singleton_subset_iff.2 ha))
    simp only [hd, hA, ite_false, sub_self]

omit [DecidableEq V] [Fintype V] in
/-- **The worst relay.** Let `a` be a relay in `A` with the least probability to be joined to `y`.
Then `P(x ∼ A) P(a ∼ y) ≤ P(x ∼ A, a ∼ y) ≤ P(x ∼ A, x ∼ y)`. The second inequality compares the
connections of `x` and of `a` on the same event; the first one is Harris' inequality. -/
theorem bernProb_relay_le [Finite V] {p : E → ℝ} (hp : IsBias p) {A : Finset V} {a y : V}
    (ha : a ∈ A) (hmin : ∀ b ∈ A, bernProb p {ω | G.conn ω a y} ≤ bernProb p {ω | G.conn ω b y})
    (x : V) :
    bernProb p {ω | ∃ b ∈ A, G.conn ω x b} * bernProb p {ω | G.conn ω a y} ≤
        bernProb p {ω | (∃ b ∈ A, G.conn ω x b) ∧ G.conn ω a y} ∧
      bernProb p {ω | (∃ b ∈ A, G.conn ω x b) ∧ G.conn ω a y} ≤
        bernProb p {ω | (∃ b ∈ A, G.conn ω x b) ∧ G.conn ω x y} := by
  classical
  have := Fintype.ofFinite V
  constructor
  · have hup : IsUpperSet {ω | ∃ b ∈ A, G.conn ω x b} :=
      fun ω ω' h ⟨b, hb, hω⟩ => ⟨b, hb, G.conn_mono h hω⟩
    have h := bernCov_nonneg hp hup.monotone_indicator_one
      (G.isUpperSet_setOf_conn a y).monotone_indicator_one
    rw [bernCov_indicator_one] at h
    exact sub_nonneg.1 h
  · have hset (u : V) : bernExp p (fun ω => if y ∈ G.cluster ω {u} then (1 : ℝ) else 0) =
        bernProb p {ω | G.conn ω u y} := by
      rw [bernExp_ite_one]
      simp only [mem_cluster_singleton]
    have h := G.bernExp_cluster_relay_le hp (monotone_ite_mem y) ha (fun b hb => by
      rw [hset, hset]
      exact hmin b hb) x
    have hset' (u : V) : bernExp p (fun ω => if Disjoint A (G.cluster ω {x}) then 0 else
        if y ∈ G.cluster ω {u} then (1 : ℝ) else 0) =
        bernProb p {ω | (∃ b ∈ A, G.conn ω x b) ∧ G.conn ω u y} := by
      rw [← bernExp_ite_one]
      refine bernExp_congr p fun ω => ?_
      have hA : ¬Disjoint A (G.cluster ω {x}) ↔ ∃ b ∈ A, G.conn ω x b := by
        simp [not_disjoint_iff]
      by_cases h1 : Disjoint A (G.cluster ω {x})
      · rw [ite_eq_left h1, ite_eq_right fun h => hA.2 h.1 h1]
      · simp only [h1, ite_false, mem_cluster_singleton, hA.1 h1, true_and]
    rwa [hset', hset'] at h

/-! ### Tests by connection probabilities -/

omit [DecidableEq V] in
open Classical in
/-- **Connection probabilities are enough.** For real numbers `c u` the inequality
`∑ᵤ c u E F(C_u) ≥ 0` holds for all increasing functions `F ≥ 0` of vertex sets if and only if
`∑ᵤ c u P(u ∼ A) ≥ 0` for all sets `A` of vertices. -/
theorem forall_monotone_sum_nonneg_iff {p : E → ℝ} (hp : IsBias p) (c : V → ℝ) :
    (∀ F : Finset V → ℝ, Monotone F → (∀ S, 0 ≤ F S) →
        0 ≤ ∑ u, c u * bernExp p fun ω => F (G.cluster ω {u})) ↔
      ∀ A : Finset V, 0 ≤ ∑ u, c u * bernProb p {ω | ¬Disjoint A (G.cluster ω {u})} := by
  constructor
  · intro h A
    have := h (fun S => if ¬Disjoint A S then 1 else 0) (fun S S' hS => by
      dsimp only
      split_ifs with h1 h2 h2 <;>
        first | exact absurd (h2.mono_right hS) h1 | norm_num) fun S => by split_ifs <;> norm_num
    refine this.trans_eq (sum_congr rfl fun u _ => ?_)
    rw [← bernExp_ite_one]
  · intro h F hF hF0
    obtain ⟨k, t, A, ht, -, -, -, H⟩ := G.exists_chain_normalForm hp ∅ hF hF0
    have h1 : ∀ u, bernExp p (fun ω => F (G.cluster ω {u})) =
        ∑ i, t i * bernProb p {ω | ¬Disjoint (A i) (G.cluster ω {u})} := fun u => by
      have := H u
      simpa [rootedWeight_apply, cluster_empty] using this
    simp only [h1, mul_sum]
    rw [sum_comm]
    refine sum_nonneg fun i _ => ?_
    have := mul_nonneg (ht i).le (h (A i))
    rw [mul_sum] at this
    exact this.trans_eq (sum_congr rfl fun u _ => by ring)

end Percolation.Network
