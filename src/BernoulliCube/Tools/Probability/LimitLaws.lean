/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Limits of laws on a compact space

Random points of a compact metrizable space, for instance of `S × [0, 1] ^ m` with a finite set `S`,
have a subsequence whose laws converge: the means of every continuous function converge to its mean
under one law (`exists_subseq_tendsto_integral`). In Mathlib the space of probability measures on
such a space is compact and metrizable.

Source: *Monotone Functions of Independent Bits*, the chapter on the question when positive
correlation is enough.
-/

@[expose] public section

open Filter MeasureTheory Topology

namespace BernoulliCube

/-- **Limits of laws.** Let `ξ n` be random points of a compact metrizable space, each on its own
probability space. There are a subsequence and a law `μ` such that along the subsequence the mean of
`H (ξ n)` tends to the mean of `H` under `μ`, for every continuous function `H`. -/
theorem exists_subseq_tendsto_integral {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {ξ : ∀ n, Ω n → X} (hξ : ∀ n, AEMeasurable (ξ n) (P n)) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure X), StrictMono φ ∧ ∀ H : X → ℝ, Continuous H →
      Tendsto (fun n => ∫ ω, H (ξ (φ n) ω) ∂P (φ n)) atTop (𝓝 (∫ y, H y ∂(μ : Measure X))) := by
  let ν : ℕ → ProbabilityMeasure X := fun n =>
    ⟨(P n).map (ξ n), (Measure.isProbabilityMeasure_map_iff (hξ n)).2 inferInstance⟩
  obtain ⟨μ, φ, hφ, hμ⟩ := SeqCompactSpace.tendsto_subseq ν
  refine ⟨φ, μ, hφ, fun H hH => ?_⟩
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ
    (BoundedContinuousFunction.mkOfCompact ⟨H, hH⟩)
  refine h.congr fun n => ?_
  exact integral_map (hξ (φ n)) hH.aestronglyMeasurable

end BernoulliCube
