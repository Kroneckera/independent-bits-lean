/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.DelayData

/-!
# Accumulating scores at a fixed observation age

The score at each earlier age depends only on the corresponding wait prefix. Extending
all these prefixes to the endpoint budget makes their completion kernel common, so that
Tonelli's theorem integrates an affine payment on a single scan. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Percolation.Influence.Clock

section Measurability

variable {α : Type*} [MeasurableSpace α] {h l : α → ℝ} {W : α → ℕ → ℝ} {x : α → Tick}

/-- The threshold coefficient, physical age and wait sequence may vary jointly. -/
@[fun_prop] theorem measurable_score (hh : Measurable h) (hl : Measurable l) (hW : Measurable W) :
    Measurable fun a => score (h a) (l a) (W a) := by
  have hk : Measurable fun a => threshIdx (h a) (l a) :=
    ((hh.pow_const 2).mul (measurable_const.mul hl).exp).nat_ceil
  have hm : Measurable fun p : (ℕ → ℝ) × ℕ => waitScore p.2 p.1 :=
    measurable_from_prod_countable_left measurable_waitScore
  exact (hm.comp (hW.prodMk hk)).max measurable_const

/-- The accumulated score is jointly measurable, including at zero or reversed durations. -/
@[fun_prop] theorem measurable_scoreIntegral (hh : Measurable h) (hx : Measurable x)
    (hW : Measurable W) : Measurable fun a => scoreIntegral (h a) (x a) (W a) := by
  have hs : MeasurableSet {p : α × ℝ | (x p.1).1 < p.2 ∧ p.2 < (x p.1).age} :=
    (measurableSet_lt (hx.fst.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd ((Tick.measurable_age.comp hx).comp measurable_fst))
  have hm := measurable_score (hh.comp measurable_fst) measurable_snd (hW.comp measurable_fst)
  simp only [scoreIntegral, ← integral_indicator measurableSet_Ioo]
  exact ((hm.indicator hs).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

end Measurability

/-- A score reads only waits strictly before the current threshold index. -/
theorem score_eq_of_prefix {h l : ℝ} {W W' : ℕ → ℝ}
    (he : ∀ i < threshIdx h l, W i = W' i) : score h l W = score h l W' := by
  have hs : waitSum (threshIdx h l) W = waitSum (threshIdx h l) W' :=
    Finset.sum_congr rfl fun i hi => he i (Finset.mem_range.mp hi)
  rw [score, score, waitScore_apply, waitScore_apply, hs]

/-- Only finitely many threshold levels occur on a bounded interval, even for signed waits. -/
theorem integrableOn_score (h b L : ℝ) (W : ℕ → ℝ) :
    IntegrableOn (fun l => score h l W) (Ioo b L) := by
  obtain ⟨C, hC⟩ := ((finite_Iic (threshIdx h L)).image
    (fun k => ‖max (waitScore k W) 0‖)).bddAbove
  refine (integrable_const C).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
  exact hC ⟨threshIdx h l, threshIdx_mono hl.2.le, rfl⟩

/-- Accumulating positive scores never produces a negative payment. -/
theorem scoreIntegral_nonneg (h : ℝ) (x : Tick) (W : ℕ → ℝ) : 0 ≤ scoreIntegral h x W :=
  integral_nonneg fun l => score_nonneg h l W

/-- An affine payment integrates to the time charge plus the accumulated score charge. -/
theorem lintegral_affine_score {x : Tick} (hx : x.1 ≤ x.age) (h : ℝ) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (W : ℕ → ℝ) :
    (∫⁻ l in Ioo x.1 x.age, ENNReal.ofReal (p + q * score h l W)) =
      ENNReal.ofReal (p * x.2.1 + q * scoreIntegral h x W) := by
  have hi := (integrableOn_score h x.1 x.age W).const_mul q
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun l => p + q * score h l W)
    ((integrable_const p).add hi) (ae_of_all _ fun l =>
      add_nonneg hp (mul_nonneg hq (score_nonneg h l W))),
    integral_add (integrable_const p) hi, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioo_of_le hx, integral_const_mul, Tick.age, add_sub_cancel_left,
    mul_comm _ p]
  rfl

namespace Search

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (s : Search V E) {F : List (E × ℝ) → ℝ≥0∞}

/-- Affine score payments for all earlier ages can be evaluated on the endpoint scan.
The completion test need not be bounded. -/
theorem lintegral_mean_affine_score {v : ℝ} (hv : 0 < v) (hr : ∀ i, 0 ≤ s.rate i)
    (hF : Test F) {x : Tick} (hx : x.1 ≤ x.age) (h : ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (∫⁻ l in Ioo x.1 x.age, s.mean v (threshIdx h l) F
      (fun W => ENNReal.ofReal (p + q * score h l W))) =
    s.mean v (threshIdx h x.age) F
      (fun W => ENNReal.ofReal (p * x.2.1 + q * scoreIntegral h x W)) := by
  let K := threshIdx h x.age
  let f (l : ℝ) (W : ℕ → ℝ) := ENNReal.ofReal (p + q * score h l W)
  have hf : Measurable (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
  have hm := s.measurable_kernel v K hF.meas
  have := isProbabilityMeasure_expSeqLaw hv
  calc
    _ = ∫⁻ l in Ioo x.1 x.age, s.mean v K F (f l) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun l hl => ?_
      refine s.mean_eq_of_le hv hr (threshIdx_mono hl.2.le) hF hf.of_uncurry_left ?_
      intro W W' he
      rw [score_eq_of_prefix he]
    _ = ∫⁻ W, (∫⁻ l in Ioo x.1 x.age, f l W * s.kernel v K F W) ∂expSeqLaw v :=
      lintegral_lintegral_swap (hf.mul (hm.comp measurable_snd)).aemeasurable
    _ = _ := by
      refine lintegral_congr fun W => ?_
      rw [lintegral_mul_const _ hf.of_uncurry_right, lintegral_affine_score hx h hp hq W]

/-- At the observation age, a single restoration accounts for the whole affine score. -/
theorem lintegral_mean_restore_affine_score (hr : ∀ i, 0 ≤ s.rate i) (hF : Test F)
    {x : Tick} (ha : 0 < x.age) (hx : x.1 ≤ x.age) (h : ℝ) {p q : ℝ} (hp : 0 ≤ p)
    (hq : 0 ≤ q) :
    let u := Real.exp (-x.age)
    (∫⁻ l in Ioo x.1 x.age, s.mean (1 - u) (threshIdx h l) (s.restore u F)
      (fun W => ENNReal.ofReal (p + q * score h l W))) =
    s.mean (1 - u) (threshIdx h x.age) (s.restore u F)
      (fun W => ENNReal.ofReal (p * x.2.1 + q * scoreIntegral h x W)) :=
  s.lintegral_mean_affine_score (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)))
    hr (hF.restore s _) hx h hp hq

end Search

end Percolation.Influence.Clock
