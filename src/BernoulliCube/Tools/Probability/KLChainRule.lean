/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
public import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-!
# The chain rule for the relative entropy, with a mean over the first coordinate

Mathlib-only tool.

Mathlib proves the chain rule in the form
`klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η)`. If the first space is countable or
the σ-algebra of the second one is countably generated, the last term is the mean under `μ` of the
relative entropies of the conditional laws (`klDiv_compProd_right_eq_lintegral`), so
`klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + ∫⁻ x, klDiv (κ x) (η x) ∂μ`
(`klDiv_compProd_eq_add_lintegral`). On a finite first space the mean is a sum
(`klDiv_compProd_eq_add_sum`). All terms may be infinite.
-/

@[expose] public section

open InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BernoulliCube

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace.CountableOrCountablyGenerated α β] {μ ν : Measure α} {κ η : Kernel α β}
  [IsFiniteMeasure μ] [IsMarkovKernel κ] [IsMarkovKernel η]

/-- For a common law `μ` of the first coordinate, the relative entropy of two laws of a pair is the
mean of the relative entropies of the conditional laws of the second coordinate. -/
theorem klDiv_compProd_right_eq_lintegral :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
  by_cases h : ∀ᵐ x ∂μ, κ x ≪ η x
  · have hmeas : Measurable fun p : α × β => ENNReal.ofReal (klFun (κ.rnDeriv η p.1 p.2).toReal) :=
      (measurable_klFun.comp (Kernel.measurable_rnDeriv κ η).ennreal_toReal).ennreal_ofReal
    calc klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η)
        = ∫⁻ p, ENNReal.ofReal (klFun ((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) p).toReal) ∂(μ ⊗ₘ η) :=
          klDiv_eq_lintegral_klFun_of_ac (Measure.absolutelyContinuous_compProd_right_iff.2 h)
      _ = ∫⁻ p, ENNReal.ofReal (klFun (κ.rnDeriv η p.1 p.2).toReal) ∂(μ ⊗ₘ η) :=
          lintegral_congr_ae <| by
            filter_upwards [rnDeriv_measure_compProd_right μ κ η] with p hp
            rw [hp]
      _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (klFun (κ.rnDeriv η x y).toReal) ∂(η x) ∂μ :=
          Measure.lintegral_compProd hmeas
      _ = ∫⁻ x, klDiv (κ x) (η x) ∂μ := lintegral_congr_ae <| by
          filter_upwards [h] with x hx
          rw [klDiv_eq_lintegral_klFun_of_ac hx]
          refine lintegral_congr_ae ?_
          filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := x)] with y hy
          rw [hy]
  · -- both sides are infinite
    rw [klDiv_of_not_ac fun hac => h (Measure.absolutelyContinuous_compProd_right_iff.1 hac)]
    have hs : MeasurableSet {x | ¬κ x ≪ η x} :=
      (Kernel.measurableSet_absolutelyContinuous κ η).compl
    refine (top_le_iff.1 ?_).symm
    calc ∞ = ∞ * μ {x | ¬κ x ≪ η x} := (ENNReal.top_mul fun h0 => h (ae_iff.2 h0)).symm
      _ = ∫⁻ _ in {x | ¬κ x ≪ η x}, ∞ ∂μ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in {x | ¬κ x ≪ η x}, klDiv (κ x) (η x) ∂μ :=
          setLIntegral_mono' hs fun x hx => (klDiv_of_not_ac hx).ge
      _ ≤ ∫⁻ x, klDiv (κ x) (η x) ∂μ := setLIntegral_le_lintegral _ _

variable [IsFiniteMeasure ν]

/-- **Chain rule for the relative entropy**: for two laws of a pair, it is the relative entropy of
the laws of the first coordinate plus the mean of the relative entropies of the conditional laws of
the second coordinate. -/
theorem klDiv_compProd_eq_add_lintegral :
    klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
  rw [klDiv_compProd_eq_add, klDiv_compProd_right_eq_lintegral]

/-- **Chain rule for the relative entropy** of the laws of a pair whose first member has finitely
many values. -/
theorem klDiv_compProd_eq_add_sum [Fintype α] [MeasurableSingletonClass α] :
    klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + ∑ x, μ {x} * klDiv (κ x) (η x) := by
  rw [klDiv_compProd_eq_add_lintegral, lintegral_fintype]
  simp only [mul_comm]

end BernoulliCube
