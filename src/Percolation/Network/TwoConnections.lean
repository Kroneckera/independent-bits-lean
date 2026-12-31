/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import BernoulliCube.Reimer
public import Percolation.Network.Cluster

/-!
# Two connections

In hyperedge percolation on a finite network the open clusters grow with the configuration, so
Harris' inequality applies to every monotone function of a cluster, and the inequality of van den
Berg and Kesten to connections without a common hyperedge.

* `Network.bernCov_cluster_nonneg`: monotone functions of the clusters of two root sets are
  positively correlated.
* `Network.bernProb_disjoint_chains_le`: the probability that there are two disjoint sets of open
  hyperedges, one that joins `a` to `b` and one that joins `c` to `d`, is at most
  `P(a ∼ b) * P(c ∼ d)`.

For finitely many connections in a countable network see `Percolation.Network.Countable`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [Fintype E] [DecidableEq E] (G : Network V E)

/-- **Clusters are positively correlated.** Monotone functions of the clusters of two root sets have
a nonnegative covariance. -/
theorem bernCov_cluster_nonneg [Fintype V] {p : E → ℝ} (hp : IsBias p) (U W : Finset V)
    {F H : Finset V → ℝ} (hF : Monotone F) (hH : Monotone H) :
    0 ≤ bernCov p (fun ω => F (G.cluster ω U)) fun ω => H (G.cluster ω W) :=
  bernCov_nonneg hp (G.monotone_cluster_comp hF U) (G.monotone_cluster_comp hH W)

/-- **Two connections without a common hyperedge.** The probability that there are two disjoint sets
of open hyperedges, one that joins `a` to `b` and one that joins `c` to `d`, is at most the product
of the probabilities of the two connections. -/
theorem bernProb_disjoint_chains_le {p : E → ℝ} (hp : IsBias p) (a b c d : V) :
    bernProb p {ω | ∃ K L : Finset E, Disjoint K L ∧ (∀ e ∈ K ∪ L, ω e = true) ∧
        G.conn (fun e => decide (e ∈ K)) a b ∧ G.conn (fun e => decide (e ∈ L)) c d} ≤
      bernProb p {ω | G.conn ω a b} * bernProb p {ω | G.conn ω c d} := by
  refine (bernProb_mono hp ?_).trans (bernProb_box_le_mul hp _ _)
  rintro ω ⟨K, L, hKL, hω, hK, hL⟩
  have key : ∀ {M : Finset E} {x y : V}, M ⊆ K ∪ L → G.conn (fun e => decide (e ∈ M)) x y →
      Certifies {ω | G.conn ω x y} M ω := fun hM hxy ω' hω' =>
    G.conn_mono (fun e => Bool.le_iff_imp.2 fun he =>
      (hω' e (of_decide_eq_true he)).trans (hω e (hM (of_decide_eq_true he)))) hxy
  exact ⟨K, L, hKL, key subset_union_left hK, key subset_union_right hL⟩

end Percolation.Network
