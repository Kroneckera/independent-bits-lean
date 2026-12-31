/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Topology.Order.IntermediateValue
public import Percolation.Undecidability.Enumeration.PairViolation
public import Percolation.Undecidability.Pair.Bond.FanSlice

/-!
# A logarithmic boundary on a fixed slice of pair matrices

The path of calibrated fans meets every sufficiently small positive horizontal coordinate.
The upper estimate is attained as an inequality by an actual finite network. The lower estimate
holds throughout the closure, so the same bounds on the infimum hold for every intermediate set.
See `GUIDE.md` §10, pair probabilities of bond laws.
-/

@[expose] public section

open Set
open scoped Percolation.Partitions

namespace Percolation.BondPair

/-- The slice has three fixed root readings, two equal residuals `x` and excess `y`
between the two exterior terminals. -/
def onPairSlice (x y : ℝ) (P : Fin 4 × Fin 4 → ℝ) : Prop :=
  P (1, 0) = 7 / 16 ∧ P (2, 0) = 1 / 4 ∧ P (3, 0) = 1 / 4 ∧
  P (2, 1) - P (1, 0) * P (2, 0) = x ∧ P (3, 1) - P (1, 0) * P (3, 0) = x ∧
  P (2, 3) = 1 / 16 + y

/-- Slice membership in the two-anchor coordinates of a law. -/
@[simp] theorem onPairSlice_connMatrix_iff {x y : ℝ} {μ : Setoid (Fin 4) → ℝ} :
    onPairSlice x y (connMatrix μ) ↔
      connProb μ 1 0 = 7 / 16 ∧ connProb μ 2 0 = 1 / 4 ∧ connProb μ 3 0 = 1 / 4 ∧
      twoAnchorX μ 1 0 2 = x ∧ twoAnchorX μ 1 0 3 = x ∧ twoAnchorY μ 0 2 3 = y := by
  simp only [onPairSlice, connMatrix_apply, twoAnchorX_def, twoAnchorY_def]
  refine and_congr_right fun _ => and_congr_right fun h₂ => and_congr_right fun h₃ => ?_
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [h₂, h₃, sub_eq_iff_eq_add', show (1 / 4 : ℝ) * (1 / 4) = 1 / 16 by ring]

/-- The entropy lower bound holds at every positive abscissa of the closed slice. -/
theorem pairSlice_lower {x y : ℝ} (hx : 0 < x) {P : Fin 4 × Fin 4 → ℝ}
    (hP : P ∈ closure (bondPairLaws (Fin 4))) (hs : onPairSlice x y P) :
    (1 / 12 : ℝ) * x ^ 2 / (1 + Real.log (1 / x)) ≤ y := by
  rw [closure_bondPairLaws] at hP
  obtain ⟨μ, hμ, rfl⟩ := hP
  obtain ⟨ht, -, -, h₂, h₃, hy⟩ := onPairSlice_connMatrix_iff.mp hs
  have he := twoAnchor_entropy_bound hμ (j := 3) (h₂.symm ▸ hx : 0 < twoAnchorX μ 1 0 2)
  rw [h₂, h₃, hy, ht] at he
  have hx₁ : x ≤ 1 := h₂ ▸ (twoAnchorX_mem_Icc hμ 1 0 2).2
  have hy₀ : 0 ≤ y := hy ▸ twoAnchorY_nonneg (bondClosure_subset_closure_finiteImageLaws _ hμ) 0 2 3
  have hl := Real.log_nonneg ((one_le_div hx).mpr hx₁)
  rw [div_le_iff₀ (by positivity)]
  linarith only [he, hy₀, mul_nonneg hy₀ hl]

private theorem exists_on_fan_path {x : ℝ} (hx : 0 < x)
    (hx' : x < twoAnchorX (fanSliceLaw 0 0) 1 0 2) :
    ∃ L : ℕ, ∃ u ∈ Icc (0 : ℝ) 1, twoAnchorX (fanSliceLaw L u) 1 0 2 = x := by
  obtain ⟨n, hn⟩ := (tendsto_fanSliceLaw_x.eventually (gt_mem_nhds hx)).exists
  change twoAnchorX (fanSliceLaw n 0) 1 0 2 < x at hn
  induction n with
  | zero => exact (hn.asymm hx').elim
  | succ n ih =>
    rcases lt_or_ge (twoAnchorX (fanSliceLaw n 0) 1 0 2) x with h | h
    · exact ih h
    · rw [← fanSliceLaw_one_eq_next_zero] at hn
      exact ⟨n, intermediate_value_Icc' zero_le_one (continuousOn_fanSliceLaw_x n) ⟨hn.le, h⟩⟩

/-- Every positive abscissa below the initial fan reading has a finite-network witness
satisfying the upper estimate. -/
theorem exists_onPairSlice_le {x : ℝ} (hx : 0 < x)
    (hx' : x < twoAnchorX (fanSliceLaw 0 0) 1 0 2) :
    ∃ y : ℝ, (∃ P ∈ bondPairLaws (Fin 4), onPairSlice x y P) ∧
      y ≤ 200 * x ^ 2 / (1 + Real.log (1 / x)) := by
  obtain ⟨L, u, hu, rfl⟩ := exists_on_fan_path hx hx'
  obtain ⟨hμ, ht, h₂, h₃, he, -, -, hy⟩ := fanSliceLaw_spec L hu
  exact ⟨_, ⟨_, ⟨_, hμ, rfl⟩, onPairSlice_connMatrix_iff.mpr ⟨ht, h₂, h₃, rfl, he.symm, rfl⟩⟩, hy⟩

/-- **Logarithmic slice boundary.** For small positive `x`, the vertical infimum lies between
`1 / 12` and `200` times `x² / (1 + log (1 / x))`. The same neighborhood works for all sets
between the finite bond matrices and their closure. -/
theorem pairSlice_inf_bounds :
    ∃ x₀ : ℝ, 0 < x₀ ∧
      ∀ X : Set (Fin 4 × Fin 4 → ℝ),
        bondPairLaws (Fin 4) ⊆ X → X ⊆ closure (bondPairLaws (Fin 4)) →
        ∀ x ∈ Ioo (0 : ℝ) x₀,
          let S := {y : ℝ | ∃ P ∈ X, onPairSlice x y P}
          S.Nonempty ∧ BddBelow S ∧
          (1 / 12 : ℝ) * x ^ 2 / (1 + Real.log (1 / x)) ≤ sInf S ∧
          sInf S ≤ 200 * x ^ 2 / (1 + Real.log (1 / x)) := by
  refine ⟨_, fanSliceLaw_x_pos 0 (u := 0) ⟨le_rfl, zero_le_one⟩, ?_⟩
  intro X h₁ h₂ x hx S
  obtain ⟨y, ⟨P, hP, hs⟩, hy⟩ := exists_onPairSlice_le hx.1 hx.2
  have hmem : y ∈ S := ⟨P, h₁ hP, hs⟩
  have hl : (1 / 12 : ℝ) * x ^ 2 / (1 + Real.log (1 / x)) ∈ lowerBounds S := by
    rintro z ⟨Q, hQ, hslice⟩
    exact pairSlice_lower hx.1 (h₂ hQ) hslice
  have hb : BddBelow S := ⟨_, hl⟩
  exact ⟨⟨y, hmem⟩, hb, le_csInf ⟨y, hmem⟩ hl, (csInf_le hb hmem).trans hy⟩

end Percolation.BondPair
