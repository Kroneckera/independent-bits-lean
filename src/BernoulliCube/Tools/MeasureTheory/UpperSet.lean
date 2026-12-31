/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Order.LowerUpperTopology

/-!
# Outer approximation of increasing sets

Mathlib-only tool. In a space with a closed order the lower closure of a compact set is closed
(`IsCompact.isClosed_lowerClosure`). So for a finite regular measure an increasing measurable set is
approximated from outside by open increasing sets (`IsUpperSet.exists_isOpen_measure_sdiff_lt`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

/-- In a space with a closed order the lower closure of a compact set is closed. -/
theorem IsCompact.isClosed_lowerClosure {α : Type*} [TopologicalSpace α] [Preorder α]
    [OrderClosedTopology α] {K : Set α} (hK : IsCompact K) :
    IsClosed (lowerClosure K : Set α) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h : (lowerClosure K : Set α) = Prod.fst '' {q : α × K | q.1 ≤ q.2} := by
    ext x
    simp
  rw [h]
  exact isClosedMap_fst_of_compactSpace _
    (isClosed_le continuous_fst (continuous_subtypeVal.comp continuous_snd))

/-- For a finite regular measure on a space with a closed order, an increasing measurable set is
approximated from outside by open increasing sets. -/
theorem IsUpperSet.exists_isOpen_measure_sdiff_lt {α : Type*} [TopologicalSpace α]
    [PartialOrder α] [OrderClosedTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop] {A : Set α}
    (hA : IsUpperSet A) (hm : MeasurableSet A) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ U, A ⊆ U ∧ IsOpen U ∧ IsUpperSet U ∧ μ (U \ A) < ε := by
  obtain ⟨K, hKA, hK, hlt⟩ := hm.compl.exists_isCompact_sdiff_lt (measure_ne_top μ _) hε
  refine ⟨(lowerClosure K : Set α)ᶜ, ?_, hK.isClosed_lowerClosure.isOpen_compl,
    (lowerClosure K).lower.compl, (measure_mono ?_).trans_lt hlt⟩
  · exact Set.subset_compl_comm.1 (lowerClosure_min hKA hA.compl)
  · exact fun x hx => ⟨hx.2, fun h => hx.1 (subset_lowerClosure h)⟩
