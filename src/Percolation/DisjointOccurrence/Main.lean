/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.BoxCounterexamples
public import BernoulliCube.LoomisWhitney
public import BernoulliCube.LoomisWhitneySharp
public import BernoulliCube.Reimer
public import Percolation.DisjointOccurrence.EvenClusters
public import Percolation.DisjointOccurrence.OpenConnections
public import Percolation.DisjointOccurrence.Statements
public import Percolation.Tools.Matroid.MatroidRank

/-!
# Proofs of the statements on disjoint occurrence

Outline: `GUIDE.md` §6.7.

Assembles the proofs of every proposition in `Percolation.DisjointOccurrence.Statements`, with names
and types matching `PercolationChallenge.lean` and `comparator.json`.
-/

@[expose] public section

open BernoulliCube

namespace Percolation

/-! ### Reimer's inequality and matroid rank -/

/-- Reimer's inequality for families of events on countable products of finite spaces, and its
cardinality form with a shift. -/
theorem reimer : Reimer :=
  ⟨infinitePi_boxAll_le_prod, ncard_box_le_ncard_inter_xor⟩

/-- The rank of independent random elements of a matroid has a log-concave tail. -/
theorem rankTailLogConcave : RankTailLogConcave :=
  fun M _ _ _ _ _ _ μ _ X k => eRk_tail_mul_tail_le_sq μ M X k

/-! ### Disjoint open paths and even clusters -/

/-- Gladkov's Conjecture 1.4 for networks with countably many hyperedges and for directed
multigraphs. -/
theorem gladkovConjecture : GladkovConjecture :=
  ⟨fun G p s t k =>
      ⟨G.disjointPathProb_logConcave p s t k, G.disjointPathProb_rootMonotone p s t k⟩,
    fun tail head p s t k =>
      ⟨directedPaths_logConcave tail head p s t k, directedPaths_rootMonotone tail head p s t k⟩⟩

/-- All clusters are even exactly when the terminals are paired by disjoint connections, and the
probability of this event is at most the hafnian of the connection probabilities. -/
theorem evenClustersHafnian : EvenClustersHafnian :=
  ⟨fun _ hG T => Network.setOf_even_inter_cluster_eq_iUnion_boxAll hG T,
    fun _ hG _ hp T => Network.bernProb_even_inter_cluster_le_sum_prod hG hp T⟩

/-! ### The Loomis–Whitney inequality, and what fails for general increasing events -/

/-- The sharp Loomis–Whitney inequality for disjoint occurrences of one increasing event, with the
best constant `k! / (k + 1) ^ k`. -/
theorem boxPowLoomisWhitney : BoxPowLoomisWhitney :=
  ⟨fun hl _ => pow_mul_openWeight_boxPow_succ_pow_le hl, exists_lt_openWeight_boxPow⟩

/-- Root monotonicity fails at every step `k ≥ 2` and every bias. -/
theorem boxPowRootMonotoneFails : BoxPowRootMonotoneFails :=
  fun hk _ hp C => exists_mul_bernProb_const_boxPow_pow_lt hk hp C

end Percolation
