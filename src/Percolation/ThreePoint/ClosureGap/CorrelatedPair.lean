/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.ClosureGap.ExtremeMasses

/-!
# Two edges at a common vertex can be correlated almost for free

* `exists_seq_correlated_pair`: for `0 < Q < 1` there are positive numbers `v j` and `δ j` with
  `v j → 0` and `δ j / v j → 0` such that, for all `α, β ∈ (0, Q)`, some bond network with the
  terminals `0, 1, 2` joins the root `0` to `1` with probability `α`, to `2` with probability `β`,
  to both with probability `α β + α β v j`, and joins `1` to `2` without the root with probability
  `α β δ j`.

The network is the covariance gadget (`covarianceGadget`) with a pendant edge at each of the two
terminals `1` and `2`. The numbers `v j` and `δ j` do not depend on `α` and `β`.
-/

@[expose] public section

open Filter Topology
open scoped Percolation.Partitions

namespace Percolation

/-- **Two edges can be correlated almost for free.** For `0 < Q < 1` there are `v j, δ j > 0` with
`v j → 0` and `δ j / v j → 0` such that for all `j` and all `α, β ∈ (0, Q)` some law `γ` of a bond
network on three terminals has `P(0 ∼ 1) = α`, `P(0 ∼ 2) = β`,
`P(0 ∼ 1, 0 ∼ 2) = α β + α β v j`, and `P(1 ∼ 2 ≁ 0) = α β δ j`. -/
theorem exists_seq_correlated_pair {Q : ℝ} (hQ0 : 0 < Q) (hQ : Q < 1) :
    ∃ v δ : ℕ → ℝ, (∀ j, 0 < v j) ∧ (∀ j, 0 < δ j) ∧ Tendsto v atTop (𝓝 0) ∧
      Tendsto (fun j => δ j / v j) atTop (𝓝 0) ∧
        ∀ j, ∀ α ∈ Set.Ioo 0 Q, ∀ β ∈ Set.Ioo 0 Q, ∃ γ ∈ bondLaws (Fin 3),
          connProb γ 0 1 = α ∧ connProb γ 0 2 = β ∧ γ ⊤ = α * β + α * β * v j ∧
            γ (alone 0) = α * β * δ j := by
  have hj : ∀ j : ℕ, (0 : ℝ) < j + 1 := fun j => by positivity
  choose γ hγ hp hq hδ hv hv' using fun j : ℕ => covarianceGadget hQ (hj j)
  set P : ℕ → ℝ := fun j => connProb (γ j) 0 1 * connProb (γ j) 0 2 with hP
  have hP2 : ∀ j, Q ^ 2 ≤ P j := fun j => by
    rw [sq]
    exact mul_le_mul (hp j) (hq j) hQ0.le (hQ0.le.trans (hp j))
  have hP0 : ∀ j, 0 < P j := fun j => (pow_pos hQ0 2).trans_le (hP2 j)
  have hv0 : ∀ j, 0 < rootCov (γ j) 0 1 2 := fun j => (mul_pos (hj j) (hδ j)).trans_le (hv j)
  have hone : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun j => rootCov (γ j) 0 1 2 / P j, fun j => γ j (alone 0) / P j,
    fun j => div_pos (hv0 j) (hP0 j), fun j => div_pos (hδ j) (hP0 j), ?_, ?_, ?_⟩
  · have h : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1) / Q ^ 2) atTop (𝓝 0) := by
      simpa using hone.div_const (Q ^ 2)
    refine squeeze_zero (fun j => (div_pos (hv0 j) (hP0 j)).le) (fun j => ?_) h
    exact div_le_div₀ (one_div_pos.2 (hj j)).le (hv' j) (pow_pos hQ0 2) (hP2 j)
  · refine squeeze_zero (fun j => (div_pos (div_pos (hδ j) (hP0 j))
      (div_pos (hv0 j) (hP0 j))).le) (fun j => ?_) hone
    rw [div_div_div_cancel_right₀ (hP0 j).ne', div_le_div_iff₀ (hv0 j) (hj j), one_mul, mul_comm]
    exact hv j
  · intro j α hα β hβ
    obtain ⟨γ', hγ', -, e1, e2, e3, e4⟩ := exists_lawThin_gadget (hγ j) hα.1.le
      (hα.2.le.trans (hp j)) hβ.1.le (hβ.2.le.trans (hq j))
    have hfac : ∀ x, α / connProb (γ j) 0 1 * (β / connProb (γ j) 0 2) * x = α * β * (x / P j) :=
      fun x => by rw [div_mul_div_comm, div_mul_eq_mul_div, mul_div_assoc]
    have h := rootCov_def γ' 0 1 2
    rw [e1, e2, e3, hfac, eq_sub_iff_add_eq'] at h
    exact ⟨γ', hγ', e1, e2, h.symm, e4.trans (hfac _)⟩

end Percolation
