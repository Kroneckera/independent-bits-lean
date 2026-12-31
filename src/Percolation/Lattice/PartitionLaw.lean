/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Basic
public import Percolation.Law.Probability

/-!
# The law of the partition of marked sites of `ℤ^d`

Finitely many sites `x t` of the lattice `ℤ^d` are marked; some of them may coincide. In every
configuration the open clusters divide the labels `t` into blocks. `Lattice.partitionLaw p x` is the
law of this random partition: the list of its *partition probabilities*, one number for every
partition of the labels.

Every probability that speaks only about connections between marked sites is a sum of partition
probabilities (`Lattice.lawProb_partitionLaw`), for example the two-point function
(`Lattice.connProb_partitionLaw`).
-/

@[expose] public section

open MeasureTheory
open scoped Percolation.Partitions

namespace Percolation.Lattice

variable {d : ℕ} {T : Type*}

/-- The law of the partition of the labels `T` by the open clusters of `ℤ^d`, for the marked sites
`x t` and the bias `p`: the probability of the partition `π`. -/
noncomputable def partitionLaw (p : unitInterval) (x : T → Site d) (π : Setoid T) : ℝ :=
  (law d p).real {ω | (network d).termPartition x ω = π}

/-- Unfolding of `Lattice.partitionLaw`. -/
theorem partitionLaw_apply (p : unitInterval) (x : T → Site d) (π : Setoid T) :
    partitionLaw p x π = (law d p).real {ω | (network d).termPartition x ω = π} :=
  rfl

variable [Finite T]

/-- The event that the marked sites have a given partition is measurable. -/
theorem measurableSet_termPartition_eq (x : T → Site d) (π : Setoid T) :
    MeasurableSet {ω | (network d).termPartition x ω = π} := by
  have h : {ω | (network d).termPartition x ω = π} =
      ⋂ s : T, ⋂ t : T, {ω | (network d).conn ω (x s) (x t) ↔ π s t} := by
    ext ω
    simp [Setoid.ext_iff]
  rw [h]
  exact .iInter fun s => .iInter fun t =>
    ((network d).measurableSet_setOf_conn (x s) (x t)).iff (.const _)

/-- **A probability that speaks only about connections between marked sites is a sum of partition
probabilities.** -/
theorem lawProb_partitionLaw (p : unitInterval) (x : T → Site d) (A : Set (Setoid T)) :
    lawProb (partitionLaw p x) A = (law d p).real {ω | (network d).termPartition x ω ∈ A} := by
  classical
  have h : {ω | (network d).termPartition x ω ∈ A} =
      ⋃ π ∈ Finset.univ.filter (· ∈ A), {ω | (network d).termPartition x ω = π} := by
    ext ω
    simp
  have hdisj : Set.PairwiseDisjoint (Finset.univ.filter (· ∈ A) : Finset (Setoid T))
      fun π => {ω | (network d).termPartition x ω = π} := fun π _ π' _ hne =>
    Set.disjoint_left.2 fun ω (h₁ : _ = π) (h₂ : _ = π') => hne (h₁.symm.trans h₂)
  rw [h, measureReal_biUnion_finset hdisj fun π _ => measurableSet_termPartition_eq x π,
    lawProb_def, Finset.sum_filter]
  exact Finset.sum_congr rfl fun π _ => Set.indicator_apply _ _ _

/-- The two-point function in terms of the partition probabilities. -/
theorem connProb_partitionLaw (p : unitInterval) (x : T → Site d) (s t : T) :
    connProb (partitionLaw p x) s t = twoPoint p (x s) (x t) := by
  rw [connProb_def, lawProb_partitionLaw]
  rfl

end Percolation.Lattice
