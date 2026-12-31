/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.CountableIndependence
public import Mathlib.Data.Finset.Update

/-!
# Local modification of events

See `GUIDE.md`, section 21.

Let `F` be a finite set of bits of an infinite family of independent bits. If every configuration of
an event `A` can be changed on `F` into a configuration of an event `B`, then `B` is not much less
probable than `A`: the probabilities compare with the factor `∏ i ∈ F, min (p i) (1 - p i)`, the
least probability of a word on `F`. In percolation this is the principle of finite energy.

* `sum_bernWeight_mul_bernMeasure`: the decomposition of the probability of an event according to
  the word on `F`.
* `prod_min_mul_bernMeasure_le`: **local modification**; `pow_min_mul_bernMeasure_le` for one common
  bias.
-/

@[expose] public section

open Function MeasureTheory

namespace BernoulliCube

variable {ι : Type*}

/-- **Decomposition according to the word on a finite set `F`**: the bits in `F` have the word `y`
with the probability `bernWeight p y`, independently of the event that the configuration with the
word `y` on `F` belongs to `B`. -/
theorem sum_bernWeight_mul_bernMeasure [DecidableEq ι] (p : ι → unitInterval) (F : Finset ι)
    {B : Set (ι → Bool)} (hB : MeasurableSet B) :
    ∑ y : F → Bool, bernWeight (fun i : F => (p i : ℝ)) y *
      (bernMeasure p).real {ω | updateFinset ω F y ∈ B} = (bernMeasure p).real B := by
  have hr : Measurable (F.restrict : (ι → Bool) → F → Bool) := Finset.measurable_restrict F
  have hF : ∀ y : F → Bool, MeasurableSet (F.restrict ⁻¹' {y} : Set (ι → Bool)) := fun y =>
    hr (measurableSet_singleton y)
  have hy : ∀ y : F → Bool, bernWeight (fun i : F => (p i : ℝ)) y *
      (bernMeasure p).real {ω | updateFinset ω F y ∈ B} =
        (bernMeasure p).real (F.restrict ⁻¹' {y} ∩ B) := fun y => by
    have hm : MeasurableSet {ω | updateFinset ω F y ∈ B} := measurable_updateFinset_left hB
    rw [← bernProb_singleton, ← bernMeasure_real_restrict_preimage,
      ← bernMeasure_inter_eq_mul_of_dependsOn p (hF y) hm (S := F) (T := Set.univ \ F) ?_ ?_
        Set.disjoint_sdiff_right]
    · refine congrArg _ (Set.ext fun ω => and_congr_right fun h => ?_)
      rw [Set.mem_ofPred_eq, ← Set.mem_singleton_iff.1 h, updateFinset_restrict]
    · exact fun ω ω' h => by simp only [Set.mem_preimage, Finset.dependsOn_restrict F h]
    · exact (dependsOn_univ (· ∈ B)).updateFinset y
  simp only [hy]
  have hd : Pairwise (Disjoint on fun y : F → Bool => (F.restrict ⁻¹' {y} ∩ B : Set (ι → Bool))) :=
    fun y y' h => Set.disjoint_left.2 fun ω h₁ h₂ => h (h₁.1.symm.trans h₂.1)
  rw [← measureReal_iUnion_fintype hd fun y => (hF y).inter hB]
  exact congrArg _ (Set.ext fun ω => by simp)

/-- **Local modification.** Let `F` be a finite set of bits. If every configuration of `A` can be
changed on `F` into a configuration of `B`, then the probability of `B` is at least the probability
of `A` times the least probability of a word on `F`. -/
theorem prod_min_mul_bernMeasure_le (p : ι → unitInterval) (F : Finset ι) {A B : Set (ι → Bool)}
    (hB : MeasurableSet B) (h : ∀ ω ∈ A, ∃ ω' ∈ B, ∀ i ∉ F, ω' i = ω i) :
    (∏ i ∈ F, min (p i : ℝ) (1 - p i)) * (bernMeasure p).real A ≤ (bernMeasure p).real B := by
  classical
  have hA : A ⊆ ⋃ y : F → Bool, {ω | updateFinset ω F y ∈ B} := fun ω hω => by
    obtain ⟨ω', hω', hF⟩ := h ω hω
    refine Set.mem_iUnion.2 ⟨F.restrict ω', ?_⟩
    have h' : updateFinset ω F (F.restrict ω') = ω' := funext fun i => by
      by_cases hi : i ∈ F <;> simp [updateFinset, hi, hF]
    rwa [Set.mem_ofPred_eq, h']
  have hp : ∀ i, 0 ≤ min (p i : ℝ) (1 - p i) := fun i =>
    le_min (unitInterval.nonneg _) (unitInterval.one_sub_nonneg _)
  have hm : 0 ≤ ∏ i ∈ F, min (p i : ℝ) (1 - p i) := Finset.prod_nonneg fun i _ => hp i
  rw [← sum_bernWeight_mul_bernMeasure p F hB]
  refine (mul_le_mul_of_nonneg_left ((measureReal_mono hA).trans
    (measureReal_iUnion_fintype_le _)) hm).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
  rw [← Finset.prod_coe_sort, bernWeight]
  refine Finset.prod_le_prod₀ (fun i _ => hp i) fun i _ => ?_
  split_ifs
  exacts [min_le_left _ _, min_le_right _ _]

/-- **Local modification** for one common bias `p`. If every configuration of `A` can be changed on
the finite set `F` into a configuration of `B`, then
`min p (1 - p) ^ |F| * P(A) ≤ P(B)`. -/
theorem pow_min_mul_bernMeasure_le (p : unitInterval) (F : Finset ι) {A B : Set (ι → Bool)}
    (hB : MeasurableSet B) (h : ∀ ω ∈ A, ∃ ω' ∈ B, ∀ i ∉ F, ω' i = ω i) :
    min (p : ℝ) (1 - p) ^ F.card * (bernMeasure fun _ : ι => p).real A ≤
      (bernMeasure fun _ : ι => p).real B := by
  simpa using prod_min_mul_bernMeasure_le (fun _ => p) F hB h

end BernoulliCube
