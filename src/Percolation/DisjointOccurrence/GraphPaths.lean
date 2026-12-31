/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Percolation.DisjointOccurrence.OpenConnections
public import Percolation.Network.OfSimpleGraph

/-!
# Edge-disjoint open paths in simple graphs

Outline: `GUIDE.md` §6.3.

A simple graph `H` is the bond network `edgeNetwork H` of its edges.

* `mem_boxPow_conn_edgeSet_iff`: two vertices are joined `k` times disjointly in this network
  exactly when there are `k` pairwise edge-disjoint open paths between them in `H`.
* `edgeDisjointPaths_logConcave`: the probability of `k` pairwise edge-disjoint open paths between
  two vertices of `H` is log-concave in `k`, for countably many independent edges.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory SimpleGraph

namespace Percolation

variable {V : Type*} {H : SimpleGraph V} {s t : V}

/-- **Disjoint connections are edge-disjoint paths**: in the bond network of a simple graph, two
vertices are joined `k` times disjointly exactly when there are `k` pairwise edge-disjoint open
paths between them. -/
theorem mem_boxPow_conn_edgeSet_iff [DecidableEq V] {ω : H.edgeSet → Bool} {k : ℕ} :
    ω ∈ boxPow {ω | (edgeNetwork H).conn ω s t} k ↔
      ∃ P : Fin k → H.Path s t,
        (∀ j, ∀ e : H.edgeSet, e.val ∈ (P j).val.edges → ω e = true) ∧
          Pairwise fun i j => (P i).val.edges.Disjoint (P j).val.edges := by
  classical
  rw [Network.mem_boxPow_conn_iff]
  constructor
  · rintro ⟨K, hK, h⟩
    have hP : ∀ j, ∃ P : H.Path s t, ∀ e ∈ P.val.edges, ∃ h : e ∈ H.edgeSet, ⟨e, h⟩ ∈ K j := by
      intro j
      obtain ⟨p, hp⟩ := ((edgeNetwork H).conn_iff_reachable.1 (h j).2).exists_isPath
      have hpK : ∀ e ∈ p.edges, ∃ h : e ∈ H.edgeSet, ⟨e, h⟩ ∈ K j := fun e he => by
        simpa using mem_edgeSet_openGraph_edgeNetwork.1 (p.edges_subset_edgeSet he)
      have hpH : ∀ e ∈ p.edges, e ∈ H.edgeSet := fun e he => (hpK e he).1
      refine ⟨⟨p.transfer H hpH, hp.transfer hpH⟩, fun e he => hpK e ?_⟩
      rwa [Walk.edges_transfer] at he
    choose P hP using hP
    refine ⟨P, fun j e he => (h j).1 e (hP j e he).2, fun i j hij e hi hj => ?_⟩
    exact Finset.disjoint_left.1 (hK hij) (hP i e hi).2 (hP j e hj).2
  · rintro ⟨P, hP, hd⟩
    refine ⟨fun j => (P j).val.edges.toFinset.subtype (· ∈ H.edgeSet), fun i j hij => ?_,
      fun j => ⟨fun e he => hP j e (List.mem_toFinset.1 (mem_subtype.1 he)), ?_⟩⟩
    · exact Finset.disjoint_left.2 fun e hi hj =>
        hd hij (List.mem_toFinset.1 (mem_subtype.1 hi)) (List.mem_toFinset.1 (mem_subtype.1 hj))
    · refine (Network.conn_iff_reachable _).2 ⟨(P j).val.transfer _ fun e he => ?_⟩
      exact mem_edgeSet_openGraph_edgeNetwork.2
        ⟨(P j).val.edges_subset_edgeSet he, by simpa using he⟩

/-- **Gladkov's Conjecture 1.4 for a simple graph** with countably many edges, in terms of paths:
the probability of `k` pairwise edge-disjoint open paths from `s` to `t` is log-concave in `k`. -/
theorem edgeDisjointPaths_logConcave (H : SimpleGraph V) [Countable H.edgeSet]
    (p : H.edgeSet → unitInterval) (s t : V) (k : ℕ) :
    let f : ℕ → ℝ := fun k => (Measure.infinitePi fun e => Ber(true, false, p e)).real
      {ω | ∃ P : Fin k → H.Path s t, (∀ j, ∀ e : H.edgeSet, e.val ∈ (P j).val.edges → ω e = true) ∧
        Pairwise fun i j => (P i).val.edges.Disjoint (P j).val.edges}
    f k * f (k + 2) ≤ f (k + 1) ^ 2 := by
  classical
  intro f
  have hf : ∀ k, f k = (edgeNetwork H).disjointPathProb p s t k := fun k => by
    rw [Network.disjointPathProb_def]
    exact congrArg (Measure.real _) (Set.ext fun ω => mem_boxPow_conn_edgeSet_iff.symm)
  simpa only [hf] using (edgeNetwork H).disjointPathProb_logConcave p s t k

end Percolation
