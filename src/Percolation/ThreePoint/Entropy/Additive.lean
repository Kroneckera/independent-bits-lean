/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Entropy.Constant

/-!
# The entropy envelope is nearly additive

Let `Γ(δ)` be the largest quotient of the root covariance and the defect among the laws of the
closed law space of bond percolation on three terminals that have the defect `δ`; this is
`entropyEnvelope δ / δ`. Then `Γ(δ₁ δ₂) ≥ Γ(δ₁) + Γ(δ₂) - 1` for `0 < δ₁, δ₂ ≤ 1`
(`Percolation.entropyEnvelope_div_add_le`): in a series composition the defects are multiplied, and
the quotients are added up to an error of at most one.

* `Percolation.lawSeries_mem_bondClosure`: series compositions stay in the closed law space.
* `Percolation.exists_rootCov_eq_entropyEnvelope`: the maximum in the definition of the envelope is
  attained.
-/

@[expose] public section

open Real

namespace Percolation

/-- A series composition of laws in the closed law space stays there. -/
theorem lawSeries_mem_bondClosure {μ ν : Setoid (Fin 3) → ℝ} (hμ : μ ∈ bondClosure (Fin 3))
    (hν : ν ∈ bondClosure (Fin 3)) : lawSeries μ ν ∈ bondClosure (Fin 3) :=
  lawComap_mem_bondClosure _
    (lawJoin_mem_bondClosure (lawMap_mem_bondClosure _ hμ) (lawMap_mem_bondClosure _ hν))

/-- **The envelope is attained**: for `0 ≤ δ ≤ 1` some law in the closed law space has the defect
`δ` and the largest root covariance. -/
theorem exists_rootCov_eq_entropyEnvelope {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    ∃ μ ∈ bondClosure (Fin 3), μ (alone 0) = δ ∧ rootCov μ 0 1 2 = entropyEnvelope δ := by
  have hK : IsCompact {μ | μ ∈ bondClosure (Fin 3) ∧ μ (alone 0) = δ} :=
    (isCompact_bondClosure _).inter_right (isClosed_eq (continuous_apply _) continuous_const)
  have hne : {μ | μ ∈ bondClosure (Fin 3) ∧ μ (alone 0) = δ}.Nonempty :=
    ⟨twoEdgeLaw δ 0, subset_closure (twoEdgeLaw_mem_bondLaws ⟨hδ₀, hδ₁⟩ ⟨le_rfl, zero_le_one⟩), by
      rw [twoEdgeLaw_alone_zero, sub_zero, mul_one]⟩
  obtain ⟨μ, hμ, hmax⟩ := (hK.image (continuous_rootCov 0 1 2)).sSup_mem (hne.image _)
  exact ⟨μ, hμ.1, hμ.2, hmax⟩

/-- **Nearly additive.** Let `Γ(δ) = entropyEnvelope δ / δ` be the largest quotient of root
covariance and defect for the defect `δ`. Then `Γ(δ₁) + Γ(δ₂) - 1 ≤ Γ(δ₁ δ₂)`. -/
theorem entropyEnvelope_div_add_le {δ₁ δ₂ : ℝ} (h₁ : δ₁ ∈ Set.Ioc 0 1) (h₂ : δ₂ ∈ Set.Ioc 0 1) :
    entropyEnvelope δ₁ / δ₁ + entropyEnvelope δ₂ / δ₂ - 1 ≤
      entropyEnvelope (δ₁ * δ₂) / (δ₁ * δ₂) := by
  obtain ⟨μ, hμ, hμδ, hμv⟩ := exists_rootCov_eq_entropyEnvelope h₁.1.le h₁.2
  obtain ⟨ν, hν, hνδ, hνv⟩ := exists_rootCov_eq_entropyEnvelope h₂.1.le h₂.2
  have hμ1 := sum_eq_one_of_mem_bondClosure hμ
  have hν1 := sum_eq_one_of_mem_bondClosure hν
  have h := rootCov_le_entropyEnvelope (lawSeries_mem_bondClosure hμ hν)
  rw [lawSeries_alone_zero, rootCov_lawSeries hμ1 hν1, hμδ, hνδ, hμv, hνv] at h
  have hq := connProb_mem_Icc_of_mem_bondClosure hμ 0 2
  have hp := connProb_mem_Icc_of_mem_bondClosure hν 0 1
  have hqp : connProb μ 0 2 * connProb ν 0 1 ≤ 1 := (mul_le_of_le_one_left hp.1 hq.2).trans hp.2
  have hδ := mul_pos h₁.1 h₂.1
  rw [le_div_iff₀ hδ]
  have e : (entropyEnvelope δ₁ / δ₁ + entropyEnvelope δ₂ / δ₂ - 1) * (δ₁ * δ₂) =
      entropyEnvelope δ₁ * δ₂ + entropyEnvelope δ₂ * δ₁ - δ₁ * δ₂ := by
    have := h₁.1.ne'
    have := h₂.1.ne'
    field_simp
  rw [e]
  have := mul_le_mul_of_nonneg_right hqp hδ.le
  linarith

end Percolation
