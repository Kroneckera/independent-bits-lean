/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.ExteriorSearch

/-!
# Interior law conditional on an exterior scan

At every nonnegative wait sequence the interior has its original probability, both at
unit intensity and after restoring a thinned scan. In the latter case superposition adds
the high residual and low original rates, whose sum on revealed names is the original
rate. No conditioning on a positive-probability history is required. See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Percolation.Influence.Clock.ArmState

variable {V E L : Type*} [DecidableEq E] (γ : ArmState L V E)

private theorem test_occupied (F : (E → Bool) → ℝ≥0∞) :
    Search.Test (fun w => F (wordOccupied w)) where
  perm _ _ h := congrArg F (wordOccupied_perm h)
  meas _ _ := by simp only [wordOccupied_ofFn]; exact measurable_const

/-- An interior requirement gives a symmetric, measurable completion test. -/
theorem test_interiorTest : Search.Test γ.interiorTest := by
  classical
  exact test_occupied (fun x => if γ.Interior x then 1 else 0)

/-- Joint success gives a symmetric, measurable completion test. -/
theorem test_jointTest (G : Network V E) (π : Setoid V) (tgt : V) :
    Search.Test (γ.jointTest G π tgt) := by
  classical
  exact test_occupied (fun x => if γ.Interior x ∧ γ.Success G π tgt x then 1 else 0)

variable [Fintype E] (G : Network V E) (state : ClockState V E) (all : Bool) (k : ℕ)
  (hr : ∀ e, 0 ≤ state.rate e) (hc : γ.closed ⊆ γ.revealed) (ho : γ.mustOpen ⊆ γ.revealed)

include hc ho in
/-- The original interior probability is obtained with any nonnegative rates that agree on
revealed coordinates. -/
theorem poissonLIntegral_interiorTest {q : E → ℝ} (hq : ∀ e, 0 ≤ q e)
    (heq : ∀ e ∈ γ.revealed, q e = state.rate e) :
    poissonLIntegral q γ.interiorTest = ENNReal.ofReal (γ.interiorProb state) := by
  classical
  let A := {x | γ.Interior x}
  have ht : γ.interiorTest = fun w => ENNReal.ofReal (A.indicator 1 (wordOccupied w)) := by
    funext w
    simp only [interiorTest, A, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,
      apply_ite ENNReal.ofReal, ENNReal.ofReal_one, ENNReal.ofReal_zero]
  rw [ht, poissonLIntegral_occupied_eq_bernExp hq (Ψ := A.indicator 1)
    (Set.indicator_nonneg fun _ _ => zero_le_one), interiorProb, bernProb_def]
  refine congrArg ENNReal.ofReal (bernExp_congr_bias
    (dependsOn_indicator_one (X := A) (γ.dependsOn_interior hc ho)) ?_)
  intro e he
  rw [rateBias_apply, rateBias_apply, heq e he]

variable [Fintype V] [DecidableEq V]

include hc ho in
/-- A realized prefix of the exterior scan does not enter the interior test. -/
theorem interiorTest_run_append (W M : ℕ → ℝ) (w : List (E × ℝ)) :
    γ.interiorTest (((γ.search G state all).run k W M).1 ++ w) = γ.interiorTest w := by
  have hx : γ.Interior (wordOccupied (((γ.search G state all).run k W M).1 ++ w)) =
      γ.Interior (wordOccupied w) := by
    apply γ.dependsOn_interior hc ho
    intro e he
    have hz : wordOccupied ((γ.search G state all).run k W M).1 e = false := by
      rw [wordOccupied, decide_eq_false_iff_not]
      rintro ⟨p, hp, rfl⟩
      exact γ.run_notMem_revealed G state all k W M p hp he
    simp only [wordOccupied_append, hz, Bool.false_or]
  classical
  exact congrArg (fun P : Prop => if P then (1 : ℝ≥0∞) else 0) hx

include hc ho hr

/-- At unit intensity the interior kernel is constant on all nonnegative wait sequences. -/
theorem kernel_interiorTest {W : ℕ → ℝ} (hW : ∀ i, 0 ≤ W i) :
    (γ.search G state all).kernel 1 k γ.interiorTest W =
      ENNReal.ofReal (γ.interiorProb state) := by
  let s := γ.search G state all
  refine Eq.trans (lintegral_congr (g := fun _ => ENNReal.ofReal (γ.interiorProb state))
    fun M => ?_) (by simp)
  have hq := scanPrefix_r_rem_bounds s.network s.partition s.chooseNext s.allAtoms s.fuel k
    s.rate s.initial s.done W M hr hW
  simp only [one_mul, γ.interiorTest_run_append G state all k hc ho W M]
  exact γ.poissonLIntegral_interiorTest state hc ho (fun e => (hq e).1)
    (fun _ he => γ.run_rem_eq G state all k W M he)

/-- Superposing the low word restores the original interior kernel for every nonnegative
wait sequence. This pointwise identity also holds at the endpoints of the thinning range. -/
theorem kernel_restore_interiorTest {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    {W : ℕ → ℝ} (hW : ∀ i, 0 ≤ W i) :
    let s := γ.search G state all
    s.kernel (1 - u) k (s.restore u γ.interiorTest) W = ENNReal.ofReal (γ.interiorProb state) := by
  intro s
  refine Eq.trans (lintegral_congr (g := fun _ => ENNReal.ofReal (γ.interiorProb state))
    fun M => ?_) (by simp)
  have hq := scanPrefix_r_rem_bounds s.network s.partition s.chooseNext s.allAtoms s.fuel k
    s.rate s.initial s.done W M hr hW
  have ha (e) : 0 ≤ (1 - u) * (s.run k W M).2.1 e :=
    mul_nonneg (sub_nonneg.mpr hu') (hq e).1
  have hb (e) : 0 ≤ u * s.rate e := mul_nonneg hu (hr e)
  have hs := poissonLIntegral_superpose ha hb γ.test_interiorTest.perm γ.test_interiorTest.meas
  refine Eq.trans ?_ (hs.symm.trans (γ.poissonLIntegral_interiorTest state hc ho
    (fun e => add_nonneg (ha e) (hb e)) ?_))
  · dsimp only [Search.restore]
    refine congrArg (poissonLIntegral _) (funext fun w => ?_)
    refine congrArg (poissonLIntegral _) (funext fun z => ?_)
    rw [← γ.interiorTest_run_append G state all k hc ho W M (w ++ z), ← List.append_assoc]
    classical
    refine congrArg (fun x => if γ.Interior x then (1 : ℝ≥0∞) else 0) ?_
    simp only [s, wordOccupied_append, wordOccupied_map_snd (fun _ t => u + (1 - u) * t),
      wordOccupied_map_snd (fun _ t => u * t)]
  · intro e he
    dsimp only [s]
    rw [γ.run_rem_eq G state all k W M he, search_rate, ← add_mul, sub_add_cancel, one_mul]

/-- The interior kernel under the unit-rate wait law. -/
theorem kernel_interiorTest_ae :
    ∀ᵐ W ∂expSeqLaw 1, (γ.search G state all).kernel 1 k γ.interiorTest W =
      ENNReal.ofReal (γ.interiorProb state) :=
  (ae_expSeqLaw_pos one_pos).mono fun _ hW =>
    γ.kernel_interiorTest G state all k hr hc ho (fun i => (hW i).le)

/-- The restored interior kernel under the slowed wait law. -/
theorem kernel_restore_interiorTest_ae {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    let s := γ.search G state all
    ∀ᵐ W ∂expSeqLaw (1 - u), s.kernel (1 - u) k (s.restore u γ.interiorTest) W =
      ENNReal.ofReal (γ.interiorProb state) :=
  (ae_expSeqLaw_pos (sub_pos.mpr hu')).mono fun _ hW =>
    γ.kernel_restore_interiorTest G state all k hr hc ho hu hu'.le (fun i => (hW i).le)

end Percolation.Influence.Clock.ArmState
