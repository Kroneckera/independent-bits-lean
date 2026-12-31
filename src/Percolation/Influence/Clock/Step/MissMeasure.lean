/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Screen

/-!
# Measurability of a randomized threshold test

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {E : Type*} {ν : Measure ℝ} [IsProbabilityMeasure ν] {P : Pass E}

/-- Measurability on a section of the multiplier. -/
theorem measurableSet_pass_section
    (hm : MeasurableSet {x : (ℝ × Placement E) × ℝ | P x.1.1 x.2 x.1.2.word}) (l : ℝ) :
    MeasurableSet {x : ℝ × Placement E | P l x.1 x.2.word} :=
  hm.preimage (Measurable.prodMk (measurable_const.prodMk measurable_snd) measurable_fst)

/-- Joint measurability of the averaged miss probability. -/
theorem measurable_missProb (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hm : MeasurableSet {x : (ℝ × Placement E) × ℝ | P x.1.1 x.2 x.1.2.word}) :
    Measurable fun x : ℝ × Placement E => missProb ν P x.1 x.2.word := by
  classical
  have hf : StronglyMeasurable fun z : (ℝ × Placement E) × ℝ =>
      (if P z.1.1 z.2 z.1.2.word then (0 : ℝ) else 1) :=
    (Measurable.ite hm measurable_const measurable_const).stronglyMeasurable
  exact (hf.integral_prod_right' (ν := ν)).measurable

/-- If the joint speed is the average of the two successful tests, the two individual
miss probabilities cover the lost speed. -/
theorem one_sub_le_missProb_add {Q : Pass E} {l : ℝ} {w : List (E × ℝ)} {v : ℝ}
    (hP : MeasurableSet {ξ | P l ξ w}) (hQ : MeasurableSet {ξ | Q l ξ w})
    (h : (open scoped Classical in (∫ ξ, if P l ξ w ∧ Q l ξ w then (1 : ℝ) else 0 ∂ν)) ≤ v) :
    1 - v ≤ missProb ν P l w + missProb ν Q l w := by
  classical
  unfold missProb
  have hPQ : MeasurableSet {ξ | P l ξ w ∧ Q l ξ w} := hP.inter hQ
  have hg : Integrable (fun ξ => if P l ξ w ∧ Q l ξ w then (1 : ℝ) else 0) ν :=
    Integrable.of_bound (Measurable.ite hPQ measurable_const measurable_const).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ξ => by split_ifs <;> norm_num)
  have hf1 : Integrable (fun ξ => if P l ξ w then (0 : ℝ) else 1) ν :=
    Integrable.of_bound (Measurable.ite hP measurable_const measurable_const).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ξ => by split_ifs <;> norm_num)
  have hf2 : Integrable (fun ξ => if Q l ξ w then (0 : ℝ) else 1) ν :=
    Integrable.of_bound (Measurable.ite hQ measurable_const measurable_const).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ξ => by split_ifs <;> norm_num)
  have hpt : ∀ ξ, (1 : ℝ) - (if P l ξ w ∧ Q l ξ w then (1 : ℝ) else 0) ≤
      (if P l ξ w then (0 : ℝ) else 1) + (if Q l ξ w then (0 : ℝ) else 1) := by
    intro ξ
    by_cases hp : P l ξ w <;> by_cases hq : Q l ξ w <;> simp [hp, hq]
  have hmono : ∫ ξ, ((1 : ℝ) - (if P l ξ w ∧ Q l ξ w then (1 : ℝ) else 0)) ∂ν ≤
      ∫ ξ, ((if P l ξ w then (0 : ℝ) else 1) + (if Q l ξ w then (0 : ℝ) else 1)) ∂ν :=
    integral_mono ((integrable_const (1 : ℝ)).sub hg) (hf1.add hf2) hpt
  rw [integral_sub (integrable_const (1 : ℝ)) hg, integral_add hf1 hf2] at hmono
  simp only [integral_const, probReal_univ, one_smul] at hmono
  linarith

end Percolation.Influence.Clock
