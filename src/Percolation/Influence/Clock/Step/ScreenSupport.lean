/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Shift
public import Percolation.Influence.Clock.Step.MissMeasure
public import Percolation.Influence.Clock.Step.ScreenAverage

/-!
# Passage of the hidden seed and survival transfer

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {L V E : Type*} [Fintype L] [DecidableEq L] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {G : Network V E} {a b : V} {M : Model L V E}
  {nd : ClockNode M G a b} {t : Timing} {U : L → Speed E} {H : Selection t M nd.state U}
variable {p : DelayParameters} {h θ τ : ℝ} {all : Bool}
  {miss : Bool → L → ℝ → List (E × ℝ) → ℝ}
  {z : Bool} {γ : ArmState L V E}

omit [DecidableEq V]

omit [Fintype L] [DecidableEq L] [Fintype V] [Fintype E] in
/-- A nonzero joint test forces the interior and the exterior success. -/
private theorem jointTest_success_of_ne_zero (c : ArmState L V E) (G : Network V E)
    (π : Setoid V) (tgt : V) (w : List (E × ℝ)) (hw : c.jointTest G π tgt w ≠ 0) :
    c.Interior (wordOccupied w) ∧ c.Success G π tgt (wordOccupied w) := by
  by_contra hn
  apply hw
  unfold ArmState.jointTest
  simp only [hn, ↓reduceIte]

/-- Nonzero survival implies success of the underlying event. -/
theorem ClockNode.success_of_alive (nd : ClockNode M G a b) (z : Bool) (γ : ArmState L V E)
    (t : Timing) (U : L → Speed E) (h b₀ l : ℝ) (w : List (E × ℝ))
    (ha : (nd.armTest t U h z γ).alive b₀ l w ≠ 0) :
    γ.Success G nd.state.eqv (if z then b else a) (wordOccupied w) := by
  have hj : (nd.armTest t U h z γ).event w ≠ 0 := fun h0 => ha (by
    simp only [ArmTest.alive, h0, zero_mul])
  exact (jointTest_success_of_ne_zero γ G nd.state.eqv (if z then b else a) w hj).2

/-- All joint tests have mass at most one on each completed word. -/
theorem ClockNode.armTest_event_le (nd : ClockNode M G a b) (t : Timing) (U : L → Speed E)
    (h : ℝ) (z : Bool) (γ : ArmState L V E) (w : List (E × ℝ)) :
    (nd.armTest t U h z γ).event w ≤ 1 := by
  change γ.jointTest G nd.state.eqv (if z then b else a) w ≤ 1
  unfold ArmState.jointTest
  by_cases hc : γ.Interior (wordOccupied w) ∧
    γ.Success G nd.state.eqv (if z then b else a) (wordOccupied w)
  · simp only [hc, and_self, ↓reduceIte, le_refl]
  · simp only [hc, ↓reduceIte, zero_le]

/-- The clock is regular on every supported successful history. -/
theorem Selected.regular_of_arm (sel : Selected nd H) (hγ : 0 < nd.armDensity z γ) (h : ℝ)
    (w : List (E × ℝ)) (hw : ∀ r ∈ w, r.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < nd.state.rate r.1)
    (hA : (nd.armTest t U h z γ).event w ≠ 0) :
    RegularSpeed t (U γ.label) w := by
  have hs := jointTest_success_of_ne_zero γ G nd.state.eqv (if z then b else a) w hA
  have hω : ∀ e, nd.state.rate e = 0 → wordOccupied w e = false := by
    intro e he
    rw [wordOccupied, decide_eq_false_iff_not]
    rintro ⟨r, hr, rfl⟩
    exact (hw r hr).2.ne' he
  obtain ⟨he, hd⟩ := nd.label_of_arm_success hγ hω hs
  have hne : nd.labelTest γ.label w ≠ 0 := (nd.labelTest_ne_zero_iff γ.label w).mpr ⟨hd, he⟩
  exact sel.regularSpeed_of_labelTest_ne_zero γ.label hw hne

end Percolation.Influence.Clock
