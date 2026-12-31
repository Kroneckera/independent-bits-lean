/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.MeasureTheory.Measure.Real

/-!
# Bonferroni's inequality

* `MeasureTheory.sum_measureReal_sub_le_measureReal_biUnion`: the measure of a finite union is at
  least the sum of the measures minus the sum over the pairs of the measures of the intersections.
  The other direction, the union bound, is `MeasureTheory.measureReal_biUnion_finset_le`.
-/

public section

namespace MeasureTheory

/-- **Bonferroni's inequality**: the measure of a finite union is at least the sum of the measures
minus the sum over the pairs of the measures of the intersections. -/
theorem sum_measureReal_sub_le_measureReal_biUnion {α ι : Type*} [MeasurableSpace α]
    [LinearOrder ι] (μ : Measure α) [IsFiniteMeasure μ] (s : Finset ι) {A : ι → Set α}
    (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    ∑ i ∈ s, μ.real (A i) - ∑ i ∈ s, ∑ j ∈ s with j < i, μ.real (A j ∩ A i) ≤
      μ.real (⋃ i ∈ s, A i) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have ha' : a ∉ s := fun h => (ha a h).false
    -- the pairs that contain `a`
    have h₁ : ∑ j ∈ insert a s with j < a, μ.real (A j ∩ A a) = ∑ j ∈ s, μ.real (A j ∩ A a) := by
      rw [Finset.filter_insert, ite_eq_right (lt_irrefl a), Finset.filter_true_of_mem ha]
    have h₂ : ∀ i ∈ s, ∑ j ∈ insert a s with j < i, μ.real (A j ∩ A i) =
        ∑ j ∈ s with j < i, μ.real (A j ∩ A i) := fun i hi => by
      rw [Finset.filter_insert, ite_eq_right (ha i hi).not_gt]
    have h₃ : μ.real (A a ∩ ⋃ i ∈ s, A i) ≤ ∑ j ∈ s, μ.real (A j ∩ A a) := by
      rw [Set.inter_comm, Set.iUnion₂_inter]
      exact measureReal_biUnion_finset_le _ _
    have h₄ := measureReal_union_add_inter (μ := μ) (s := A a)
      (s.measurableSet_biUnion fun i hi => hA i (Finset.mem_insert_of_mem hi))
      (measure_ne_top _ _) (measure_ne_top _ _)
    have h₅ := ih fun i hi => hA i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha', Finset.sum_insert ha', h₁, Finset.sum_congr rfl h₂,
      Finset.set_biUnion_insert]
    linarith

end MeasureTheory
