/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.EarlyLoss

/-!
# Pointwise disintegration of the clock loss

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {L V E : Type*} [Fintype L] [DecidableEq L] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {G : Network V E} {a b : V} {M : Model L V E}
  {nd : ClockNode M G a b} {t : Timing} {U : L → Speed E} {H : Selection t M nd.state U}

omit [DecidableEq V]

/-- The density of a label disintegrates into unnormalized joint success indicators. -/
theorem ClockNode.labelTest_eq_sum_joint (nd : ClockNode M G a b) (z : Bool) (j : L)
    (w : List (E × ℝ)) (hw : ∀ q ∈ w, 0 < nd.state.rate q.1) :
    nd.labelTest j w = ∑ γ : ArmState L V E with γ.label = j,
      ENNReal.ofReal (nd.armDensity z γ) * γ.jointTest G nd.state.eqv (if z then b else a) w := by
  classical
  have hsupp : ∀ e, nd.state.rate e = 0 → wordOccupied w e = false := by
    intro e he
    by_contra h
    obtain ⟨p, hp, hpe⟩ : ∃ p ∈ w, p.1 = e := by
      simpa [wordOccupied] using h
    have hpos := hw p hp
    rw [hpe, he] at hpos
    exact lt_irrefl _ hpos
  rw [ClockNode.labelTest_apply, nd.armWeight_coupling z j (wordOccupied w) hsupp,
    ENNReal.ofReal_sum_of_nonneg fun γ _ => by
      split_ifs <;> first | exact nd.armDensity_nonneg z γ | exact le_rfl]
  refine sum_congr rfl fun γ _ => ?_
  by_cases h : γ.Interior (wordOccupied w) ∧ γ.Success G nd.state.eqv
      (if z then b else a) (wordOccupied w)
  · simp [ArmState.jointTest, h]
  · simp [ArmState.jointTest, h]

/-- Weighting the disintegration by a label-dependent loss and summing over labels. -/
theorem ClockNode.sum_labelTest_mul (nd : ClockNode M G a b) (z : Bool) (w : List (E × ℝ))
    (hw : ∀ q ∈ w, 0 < nd.state.rate q.1) (g : L → ℝ≥0∞) :
    ∑ j, nd.labelTest j w * g j = ∑ γ : ArmState L V E, ENNReal.ofReal (nd.armDensity z γ) *
      (γ.jointTest G nd.state.eqv (if z then b else a) w * g γ.label) := by
  calc ∑ j, nd.labelTest j w * g j
      = ∑ j, ∑ γ : ArmState L V E with γ.label = j,
          ENNReal.ofReal (nd.armDensity z γ) *
            (γ.jointTest G nd.state.eqv (if z then b else a) w * g γ.label) := by
        refine sum_congr rfl fun j _ => ?_
        rw [nd.labelTest_eq_sum_joint z j w hw, sum_mul]
        refine sum_congr rfl fun γ hγ => ?_
        rw [(mem_filter.mp hγ).2, mul_assoc]
    _ = ∑ γ : ArmState L V E, ENNReal.ofReal (nd.armDensity z γ) *
          (γ.jointTest G nd.state.eqv (if z then b else a) w * g γ.label) :=
        Finset.sum_fiberwise _ _ _

/-- Pointwise integration of the two-arm union bound on the full word. -/
theorem ClockNode.cover_label_loss (nd : ClockNode M G a b) (w : List (E × ℝ))
    (f : L → ℝ) (g : Bool → L → ℝ)
    (h : ∀ j, M.labelEvent G nd.state j (wordOccupied w) → f j ≤ g true j + g false j)
    (v : L → ℝ≥0∞) :
    ∑ j, nd.labelTest j w * (v j * ENNReal.ofReal (f j)) ≤
      (∑ j, nd.labelTest j w * (v j * ENNReal.ofReal (g true j))) +
        ∑ j, nd.labelTest j w * (v j * ENNReal.ofReal (g false j)) := by
  have hterm : ∀ j, nd.labelTest j w * (v j * ENNReal.ofReal (f j)) ≤
      nd.labelTest j w * (v j * ENNReal.ofReal (g true j)) +
        nd.labelTest j w * (v j * ENNReal.ofReal (g false j)) := by
    intro j
    by_cases hz : nd.labelTest j w = 0
    · simp only [hz, zero_mul, zero_add, le_refl]
    · have hfj := h j ((nd.labelTest_ne_zero_iff j w).mp hz).2
      have hle : ENNReal.ofReal (f j) ≤ ENNReal.ofReal (g true j) + ENNReal.ofReal (g false j) :=
        (ENNReal.ofReal_le_ofReal hfj).trans ENNReal.ofReal_add_le
      calc nd.labelTest j w * (v j * ENNReal.ofReal (f j))
          ≤ nd.labelTest j w *
              (v j * (ENNReal.ofReal (g true j) + ENNReal.ofReal (g false j))) := by
            gcongr
        _ = nd.labelTest j w * (v j * ENNReal.ofReal (g true j)) +
              nd.labelTest j w * (v j * ENNReal.ofReal (g false j)) := by ring
  have hsum := sum_le_sum (s := univ) fun j _ => hterm j
  rw [sum_add_distrib] at hsum
  exact hsum

end Percolation.Influence.Clock
