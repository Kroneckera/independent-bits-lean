/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.ArmEstimate
public import Percolation.Influence.Clock.Step.ObservedMeasurable

/-!
# Averaging completed histories over the duration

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

variable (sel : Selected nd H) (h : ℝ) (all z : Bool)

/-- The selected test of an arm is measurable on the completed placement, as a function of
the tick and the placement. -/
private theorem measurable_armSelected (γ : ArmState L V E)
    (hU : ∀ j, Measurable fun q : ℝ × Placement E => U j q.2.word q.1) :
    Measurable fun x : Sample E => (nd.armTest t U h z γ).selected x.1 x.2.word := by
  have he : Measurable fun p : Placement E => (nd.armTest t U h z γ).event p.word :=
    (γ.test_jointTest G nd.state.eqv (if z then b else a)).measurable
  exact (nd.armTest t U h z γ).measurable_selected he (hU γ.label)

/-- A hidden history's selected duration on the full completion, before averaging offsets. -/
theorem ClockNode.elapsed_eq (nd : ClockNode M G a b) (t : Timing) (U : L → Speed E)
    (hU : ∀ j, Measurable fun q : ℝ × Placement E => U j q.2.word q.1)
    (γ : ArmState L V E) :
    let A := nd.armTest t U h z γ
    let s := γ.search G nd.state all
    (∫⁻ b₀, A.elapsed s b₀ ∂t.offset) =
      ∫⁻ x : Sample E, ENNReal.ofReal x.1.2.1 * A.selected x.1 x.2.word
        ∂t.base.prod (placementLaw nd.state.rate) := by
  dsimp only
  have := isProbabilityMeasure_placementLaw nd.rate_nonneg
  have hf : Measurable fun x : Sample E =>
      ENNReal.ofReal x.1.2.1 * (nd.armTest t U h z γ).selected x.1 x.2.word :=
    measurable_fst.snd.fst.ennreal_ofReal.mul (measurable_armSelected h z γ hU)
  have hint : ∀ b₀ : ℝ, (nd.armTest t U h z γ).elapsed (γ.search G nd.state all) b₀ =
      ∫⁻ d, ∫⁻ p, ENNReal.ofReal d.1 * (nd.armTest t U h z γ).selected (b₀, d) p.word
        ∂placementLaw nd.state.rate ∂durationBase t.cut := by
    intro b₀
    rw [ArmTest.elapsed]
    refine lintegral_congr fun d => ?_
    rw [← lintegral_placementLaw_word, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rfl
  rw [Timing.base, lintegral_prod _ hf.aemeasurable,
    lintegral_prod _ hf.lintegral_prod_right'.aemeasurable]
  exact lintegral_congr fun b₀ => hint b₀

include H in
/-- Completing a history before calculating its duration gives the posterior duration. -/
theorem Selection.elapsed_history (γ : ArmState L V E) :
    let A := nd.armTest t U h z γ
    let s := γ.search G nd.state all
    ENNReal.ofReal (nd.armDensity z γ) * (∫⁻ b₀, A.elapsed s b₀ ∂t.offset) =
      ∫⁻ x, ENNReal.ofReal (nd.historyMass (observe t M nd.state U x) z γ * x.1.2.1)
        ∂t.law nd.state.rate := by
  dsimp only
  classical
  have hn : ∀ᵐ y ∂t.base, 0 ≤ y.2.1 :=
    (Measure.quasiMeasurePreserving_snd.ae (ae_durationBase t.cut)).mono fun y hy =>
      (hy y.1).duration_nonneg H.cut
  have hF : Measurable fun x : Sample E =>
      nd.historyMass (observe t M nd.state U x) z γ * x.1.2.1 :=
    (H.measurable_historyMass z γ).mul measurable_fst.snd.fst
  have hG : Measurable fun x : Sample E => ENNReal.ofReal (nd.armDensity z γ) *
      (ENNReal.ofReal x.1.2.1 * (nd.armTest t U h z γ).selected x.1 x.2.word) :=
    measurable_const.mul (measurable_fst.snd.fst.ennreal_ofReal.mul
      (measurable_armSelected h z γ H.measurable))
  have hpt : ∀ w : List (E × ℝ),
      ENNReal.ofReal (Set.indicator {ω | γ.Interior ω ∧
          γ.Success G nd.state.eqv (if z then b else a) ω}
        (fun _ => nd.armDensity z γ) (wordOccupied w)) =
        ENNReal.ofReal (nd.armDensity z γ) *
          γ.jointTest G nd.state.eqv (if z then b else a) w := by
    intro w
    simp only [ArmState.jointTest, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> simp_all
  have key := Timing.lintegral_law_of_completion H.alpha nd.rate_nonneg hF hG (by
    filter_upwards [H.historyMass_completion z γ, hn] with y hc hy
    calc _ = (∫⁻ p, ENNReal.ofReal (refDensity t.alpha y *
          nd.historyMass (observe t M nd.state U (y, p)) z γ) ∂placementLaw nd.state.rate) *
          ENNReal.ofReal y.2.1 := by
          simp only [← mul_assoc (refDensity t.alpha y), ENNReal.ofReal_mul' hy,
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      _ = _ := by
          rw [hc, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun p => ?_
          rw [hpt p.word]
          simp only [ArmTest.selected, ClockNode.armTest, ArmState.test]
          ring)
  rw [ClockNode.elapsed_eq h all z nd t U H.measurable γ,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, key]

include sel in
/-- The elapsed-time bill of either arm coincides with the selected duration. -/
theorem Selected.elapsedBill_eq (honset : nd.IntegrableOnset t U)
    (vol loss : Sample E → ℝ) (cost : Sample E → L → ℝ) :
    nd.elapsedBill t U h all z = ENNReal.ofReal
      ((experiment t M nd.state U vol loss cost).duration nd) := by
  rw [ClockNode.elapsedBill, experiment_duration]
  calc ∑ γ : ArmState L V E, ENNReal.ofReal (nd.armDensity z γ) *
        ∫⁻ b₀, (nd.armTest t U h z γ).elapsed (γ.search G nd.state all) b₀ ∂t.offset
      = ∑ γ : ArmState L V E, ∫⁻ x, ENNReal.ofReal
          (nd.historyMass (observe t M nd.state U x) z γ * x.1.2.1) ∂t.law nd.state.rate :=
        sum_congr rfl fun γ _ => H.elapsed_history h all z γ
    _ = ∫⁻ x, ∑ γ : ArmState L V E, ENNReal.ofReal
          (nd.historyMass (observe t M nd.state U x) z γ * x.1.2.1) ∂t.law nd.state.rate :=
        (lintegral_finsetSum _ fun γ _ =>
          ((H.measurable_historyMass z γ).mul measurable_fst.snd.fst).ennreal_ofReal).symm
    _ = ∫⁻ x, ENNReal.ofReal (nd.mass (observe t M nd.state U x) * x.1.2.1)
          ∂t.law nd.state.rate := by
        refine lintegral_congr_ae ?_
        filter_upwards [sel.admissible, t.ae_law nd.rate_nonneg] with x hx hy
        rw [← ENNReal.ofReal_sum_of_nonneg fun γ _ =>
            mul_nonneg (hx.historyMass_nonneg z γ) (hy.1.duration_nonneg H.cut),
          ← sum_mul, hx.historyMass_sum z]
    _ = ENNReal.ofReal (∫ x, nd.mass (observe t M nd.state U x) * x.1.2.1
          ∂t.law nd.state.rate) := by
        refine (ofReal_integral_eq_lintegral_ofReal
          (sel.integrable_mass_mul_duration honset) ?_).symm
        filter_upwards [sel.admissible, t.ae_law nd.rate_nonneg] with x hx hy
        exact mul_nonneg hx.mass_nonneg (hy.1.duration_nonneg H.cut)

end Percolation.Influence.Clock
