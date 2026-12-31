/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.ScoreIntegral

/-!
# Bounds for the observed positive score

Nonnegative waits bound the score by the square root of the endpoint budget. When the
conditional interior probability is constant, the compensated exponential moment on the
observed scan is at most six times that probability. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace Percolation.Influence.Clock

/-- The score of nonnegative waits is bounded by the square root of the current budget. -/
theorem score_le_sqrt (h l : ℝ) {W : ℕ → ℝ} (hW : ∀ i, 0 ≤ W i) :
    score h l W ≤ √(threshIdx h l) :=
  max_le (waitScore_le_sqrt _ hW) (sqrt_nonneg _)

/-- The endpoint budget controls the whole integral, including for a zero duration. -/
theorem scoreIntegral_le (h : ℝ) {x : Tick} (hx : x.1 ≤ x.age) {W : ℕ → ℝ}
    (hW : ∀ i, 0 ≤ W i) : scoreIntegral h x W ≤ x.2.1 * √(threshIdx h x.age) := by
  calc
    _ ≤ ∫ _ in Ioo x.1 x.age, √(threshIdx h x.age) := by
      refine setIntegral_mono_on (integrableOn_score h x.1 x.age W) (integrable_const _)
        measurableSet_Ioo fun l hl => ?_
      exact (score_le_sqrt h l hW).trans
        (sqrt_le_sqrt (Nat.cast_le.mpr (threshIdx_mono hl.2.le)))
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, volume_real_Ioo_of_le hx, Tick.age, add_sub_cancel_left]

/-- The endpoint bound holds almost surely for exponential waits of any positive rate. -/
theorem scoreIntegral_le_ae {v : ℝ} (hv : 0 < v) (h : ℝ) {x : Tick} (hx : x.1 ≤ x.age) :
    ∀ᵐ W ∂expSeqLaw v, scoreIntegral h x W ≤ x.2.1 * √(threshIdx h x.age) :=
  (ae_expSeqLaw_pos hv).mono fun _ hW => scoreIntegral_le h hx fun i => (hW i).le

/-- The compensated score has exponential moment at most six, at rates in `(0, 1]`. -/
theorem lintegral_exp_scoreIntegral_le_six {u h : ℝ} {x : Tick} (hu : 0 ≤ u) (hu' : u < 1)
    (hh : 0 < h) (hx : x.1 ≤ x.age) (hk : 6 * 10 ^ 6 ≤ threshIdx h x.1) :
    ∫⁻ W, ENNReal.ofReal (exp (scoreIntegral h x W - 1052 / 1000 * x.2.1))
      ∂expSeqLaw (1 - u) ≤ ENNReal.ofReal 6 := by
  have hm := ENNReal.ofReal_le_ofReal (expSeqLaw_scaled_exp_integral_le_six hu hu' hh hx hk)
  rw [ofReal_integral_eq_lintegral_ofReal
    (integrable_scaled_exp_integral_waitScore hu hu' hh hx hk)
    (ae_of_all _ fun _ => (exp_pos _).le)] at hm
  have hd : x.age - x.1 = x.2.1 := add_sub_cancel_left _ _
  simp_rw [intervalIntegral.integral_of_le hx, integral_Ioc_eq_integral_Ioo, hd] at hm
  exact hm

/-- With constant conditional interior mass, the observed exponential moment costs at most
six times that mass. The scan budget need not coincide with the endpoint budget. -/
theorem Search.mean_restore_interiorTest_exp_scoreIntegral_le {L V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (s : Search V E)
    {γ : ArmState L V E} {state : ClockState V E} {u h : ℝ} {k : ℕ} {x : Tick}
    (hu : 0 ≤ u) (hu' : u < 1) (hh : 0 < h) (hx : x.1 ≤ x.age)
    (hk : 6 * 10 ^ 6 ≤ threshIdx h x.1)
    (hK : ∀ᵐ W ∂expSeqLaw (1 - u),
      s.kernel (1 - u) k (s.restore u γ.interiorTest) W = ENNReal.ofReal (γ.interiorProb state)) :
    s.mean (1 - u) k (s.restore u γ.interiorTest)
      (fun W => ENNReal.ofReal (exp (scoreIntegral h x W - 1052 / 1000 * x.2.1))) ≤
    ENNReal.ofReal (6 * γ.interiorProb state) := by
  unfold Search.mean
  rw [lintegral_congr_ae (hK.mono fun W hW => congrArg
    (ENNReal.ofReal (exp (scoreIntegral h x W - 1052 / 1000 * x.2.1)) * ·) hW),
    lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_of_nonneg_right (lintegral_exp_scoreIntegral_le_six hu hu' hh hx hk) zero_le

end Percolation.Influence.Clock
