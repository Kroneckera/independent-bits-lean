/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Budget.Bound
public import Percolation.ThreePoint.Budget.PivotalPrice

/-!
# The exponential inequality for covariances

Let `a` and `b` be different vertices of a finite bond network without surely open edges, and let
`u = P(a ≁ b)` and `q = 1 - u`. For a vertex `i` let `δ i = P(b ∼ i, a ≁ b)`, let `v i` be the
covariance of the events `a ∼ b` and `a ∼ i`, and let `ρ i` be the contact rate of `i`: the edges
between `a` and `i` are all closed with probability `exp (-ρ i)`. Then
`∑ i, ρ i * δ i * exp ((v i / δ i - q) / 2) ≤ u * log (1 / u)`
(`Network.sum_contactRate_mul_exp_le`).

The proof uses one depth-first exploration of the cluster of `b` for all vertices `i` at once. By
`Network.rootSetCov_le_charge` the number `v i / δ i - q` is at most the conditional mean of the
charge of `i`, given that `b ∼ i` and `a ≁ b`. By Jensen's inequality for the exponential function
the left side is at most the mean payoff of the exploration, which `Network.payoff_le_budget`
bounds by the budget `u * log (1 / u)`.
-/

@[expose] public section

open BernoulliCube Finset Real

namespace Percolation.Network

variable {V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E] (G : Network V E)

/-- **One vertex.** The covariance `v` of `a ∼ b` and `a ∼ i` is paid for by the charge of `i`, and
Jensen's inequality moves the exponential function inside the mean. -/
private theorem mul_exp_le_bernExp (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) {a b : V}
    (hab : a ≠ b) (i : V) (t : Exploration a G {b}) :
    bernProb p {ω | G.conn ω b i ∧ ¬G.conn ω a b} *
        exp ((bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω a i}.indicator 1) /
          bernProb p {ω | G.conn ω b i ∧ ¬G.conn ω a b} - bernProb p {ω | G.conn ω a b}) / 2) ≤
      bernExp p ({ω | a ∉ G.cluster ω {b} ∧ i ∈ G.cluster ω {b}}.indicator fun ω =>
        exp (t.charge p ∅ ω i / 2)) := by
  classical
  have hset : {ω | G.conn ω b i ∧ ¬G.conn ω a b} =
      {ω | a ∉ G.cluster ω {b} ∧ i ∈ G.cluster ω {b}} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, mem_cluster_singleton_comm, mem_cluster_singleton,
      and_comm]
  rw [G.bernCov_conn_eq a b i, ← rootSetCov_def, hset]
  set D := {ω | a ∉ G.cluster ω {b} ∧ i ∈ G.cluster ω {b}} with hD
  rcases (bernProb_nonneg hp D).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    exact bernExp_nonneg hp fun ω => Set.indicator_nonneg (fun _ _ => (exp_pos _).le) ω
  have hcov : G.rootSetCov p a i {b} ≤ bernExp p fun ω => D.indicator 1 ω * t.charge p ∅ ω i := by
    refine (rootSetCov_le_charge hG hp i (by simpa using hab) t).trans_eq
      (bernExp_congr p fun ω => ?_)
    simp [hD, Set.indicator_apply, -mem_cluster]
  have hJ := convexOn_exp.mul_map_bernExp_div_le hp (w := D.indicator 1)
    (f := fun ω => t.charge p ∅ ω i / 2)
    (fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω) hpos fun _ => Set.mem_univ _
  rw [← bernProb_def] at hJ
  refine le_trans ?_ (hJ.trans_eq (bernExp_congr p fun ω => ?_))
  · refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hpos.le
    have h2 : (bernExp p fun ω => D.indicator 1 ω * (t.charge p ∅ ω i / 2)) =
        (bernExp p fun ω => D.indicator 1 ω * t.charge p ∅ ω i) / 2 := by
      rw [div_eq_inv_mul, ← bernExp_const_mul]
      exact bernExp_congr p fun ω => by ring
    rw [h2, div_right_comm, add_div, mul_div_cancel_right₀ _ hpos.ne', add_sub_cancel_left]
    gcongr
  · by_cases hω : ω ∈ D <;> simp [hω]

/-- **The exponential inequality for covariances.** Let `a ≠ b` be vertices of a bond network
without surely open edges, and `u = P(a ≁ b)`. For a vertex `i` let `δ = P(b ∼ i, a ≁ b)`, and let
`v` be the covariance of `a ∼ b` and `a ∼ i`. Then the sum of the numbers
`contactRate i * (δ * exp ((v / δ - P(a ∼ b)) / 2))` over all vertices `i` is at most
`u * log (1 / u)`. A vertex with `δ = 0` contributes `0`. -/
theorem sum_contactRate_mul_exp_le (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p)
    (hp₁ : ∀ e, p e < 1) {a b : V} (hab : a ≠ b) :
    ∑ i, G.contactRate p a i * (bernProb p {ω | G.conn ω b i ∧ ¬G.conn ω a b} *
        exp ((bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω a i}.indicator 1) /
          bernProb p {ω | G.conn ω b i ∧ ¬G.conn ω a b} - bernProb p {ω | G.conn ω a b}) / 2)) ≤
      negMulLog (bernProb p {ω | ¬G.conn ω a b}) := by
  classical
  obtain ⟨ρ⟩ : Nonempty (EdgeRule E a) := inferInstance
  have hb : ([b] : List V).toFinset = {b} := by simp
  -- the depth-first exploration from `[b]` as an exploration of the cluster of `{b}`
  obtain ⟨t, ht⟩ : ∃ t : Exploration a G {b}, ∀ ω i,
      t.charge p ∅ ω i = (depthFirst ρ G [b]).charge p ∅ ω i := by
    have key : ∀ U, U = {b} → ∀ t' : Exploration a G U, ∃ t : Exploration a G {b}, ∀ ω i,
        t.charge p ∅ ω i = t'.charge p ∅ ω i := by
      rintro _ rfl t'
      exact ⟨t', fun _ _ => rfl⟩
    exact key _ hb _
  have hbud := payoff_le_budget (ρ := ρ) p hG hp hp₁ [b] ∅ ∅
    fun _ h => absurd h (Set.notMem_empty _)
  have hA : G.apart a ([b] : List V).toFinset ∅ ∅ = {ω | a ∉ G.cluster ω {b}} := by
    ext ω
    rw [mem_apart, hb, cluster_empty]
    simp
  have hu : {ω | a ∉ G.cluster ω {b}} = {ω | ¬G.conn ω a b} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, mem_cluster_singleton_comm]
  have hW : G.budget p a ([b] : List V).toFinset ∅ ∅ =
      negMulLog (bernProb p {ω | ¬G.conn ω a b}) := by
    rw [budget_def, hA]
    simp only [cluster_empty, missProb_def, avoid_empty, hb, hu]
    rw [bernExp_indicator_const, negMulLog]
    ring
  rw [hW] at hbud
  refine le_trans ?_ hbud
  calc _ ≤ ∑ i, G.contactRate p a i *
        bernExp p ({ω | a ∉ G.cluster ω {b} ∧ i ∈ G.cluster ω {b}}.indicator fun ω =>
          exp (t.charge p ∅ ω i / 2)) := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (G.mul_exp_le_bernExp hG hp hab i t)
          (G.contactRate_nonneg hp hp₁ a i)
    _ = _ := by
        simp only [← bernExp_const_mul]
        rw [← bernExp_finset_sum]
        refine bernExp_congr p fun ω => ?_
        rw [hA]
        by_cases ha : a ∈ G.cluster ω {b}
        · rw [Set.indicator_of_notMem (s := {ω | a ∉ G.cluster ω {b}}) (not_not.2 ha)]
          refine sum_eq_zero fun i _ => ?_
          rw [Set.indicator_of_notMem fun h : a ∉ G.cluster ω {b} ∧ _ => h.1 ha, mul_zero]
        · rw [Set.indicator_of_mem (s := {ω | a ∉ G.cluster ω {b}}) ha, payoff_def]
          refine (sum_subset (subset_univ (G.cluster ω ([b] : List V).toFinset))
            fun i _ hi => ?_).symm.trans (sum_congr rfl fun i hi => ?_)
          · rw [hb] at hi
            rw [Set.indicator_of_notMem fun h : _ ∧ i ∈ G.cluster ω {b} => hi h.2, mul_zero]
          · rw [hb] at hi
            rw [Set.indicator_of_mem (s := {ω | a ∉ G.cluster ω {b} ∧ i ∈ G.cluster ω {b}})
              ⟨ha, hi⟩, ht]

end Percolation.Network
