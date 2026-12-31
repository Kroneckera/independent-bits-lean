/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Later
public import Percolation.Influence.Clock.Step.ScoreIntegral

/-!
# Paying for an early age with later observations

First integrate the retiming credit on the original completion. At each later endpoint,
promotion transfers the price to the observed scan. Only rejected scores retain the full
two-unit charge. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Percolation.Influence.Clock.ArmTest

variable {V E : Type*} {A : ArmTest E} {p : DelayParameters} {b l : ℝ}

private noncomputable def price (A : ArmTest E) (p : DelayParameters) (b l : ℝ) (d : ℝ × Bool)
    (W : ℕ → ℝ) : ℝ≥0∞ :=
  if l ≤ b + d.1 then
    ENNReal.ofReal (retimingTest (p.linear * score A.threshold l W) p.quadratic (b + d.1 - l)) *
      p.fee A.threshold l W
  else 0

private theorem measurable_price : Measurable (Function.uncurry (price A p b l)) := by
  refine Measurable.ite (measurableSet_le measurable_const
    (measurable_const.add measurable_fst.fst)) ?_ measurable_const
  unfold retimingTest DelayParameters.fee
  fun_prop

private theorem price_ne_top (d : ℝ × Bool) (W : ℕ → ℝ) : price A p b l d W ≠ ⊤ := by
  unfold price DelayParameters.fee
  split
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

private noncomputable def retained (p : DelayParameters) [DecidablePred p.accepted]
    (x : ℝ) : ℝ≥0∞ := if p.accepted x then ENNReal.ofReal (p.penalty x) else 0

private theorem retained_ne_top [DecidablePred p.accepted] (x : ℝ) : retained p x ≠ ⊤ := by
  unfold retained
  split
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

-- The event need not be bounded, so pull it through the integral by measurability of
-- the endpoint density, not by finiteness of the event weight.
private theorem credit_mul_fee_le (h : A.Regular b) (x : ℝ) (w : List (E × ℝ))
    (hcredit : ENNReal.ofReal (survival A.timing A.speed w b l * p.credit x) ≤
      ∫⁻ d : ℝ × Bool, if l ≤ b + d.1 then
        ENNReal.ofReal (endpointWeight A.timing A.speed (b, d) w *
          retimingTest (p.linear * x) p.quadratic (b + d.1 - l)) else 0
        ∂durationBase A.timing.cut) (W : ℕ → ℝ) (hx : x = score A.threshold l W) :
    ENNReal.ofReal (p.credit x) * p.fee A.threshold l W * A.alive b l w ≤
      ∫⁻ d, price A p b l d W * A.selected (b, d) w ∂durationBase A.timing.cut := by
  have hm : Measurable fun d : ℝ × Bool => endpointWeight A.timing A.speed (b, d) w := by
    simpa only [Function.comp_def, id_eq, Placement.word_ofWord] using
      (measurable_endpointWeight_of_measurable_speed A.timing h.measurable).comp
        (((measurable_const (a := b)).prodMk (measurable_id (α := ℝ × Bool))).prodMk
          (measurable_const (a := Placement.ofWord w)))
  have ht : Measurable fun d : ℝ × Bool =>
      retimingTest (p.linear * x) p.quadratic (b + d.1 - l) := by unfold retimingTest; fun_prop
  have hi : Measurable fun d : ℝ × Bool => if l ≤ b + d.1 then
      ENNReal.ofReal (endpointWeight A.timing A.speed (b, d) w *
        retimingTest (p.linear * x) p.quadratic (b + d.1 - l)) else 0 :=
    Measurable.ite (measurableSet_le measurable_const (measurable_const.add measurable_fst))
      (hm.mul ht).ennreal_ofReal measurable_const
  calc
    _ = (p.fee A.threshold l W * A.event w) *
        ENNReal.ofReal (survival A.timing A.speed w b l * p.credit x) := by
      rw [alive, ENNReal.ofReal_mul (show 0 ≤ survival A.timing A.speed w b l from
        (Real.exp_pos _).le)]
      ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left hcredit bot_le
    _ = _ := by
      rw [← lintegral_const_mul _ hi]
      refine lintegral_congr fun d => ?_
      by_cases hd : l ≤ b + d.1
      · simp only [price, selected, hd, ↓reduceIte, hx, ENNReal.ofReal_mul'
          (retimingTest_pos _ _ _).le]
        ac_rfl
      · simp only [price, hd, ↓reduceIte, mul_zero, zero_mul]

section Comparison

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {s : Search V E}

-- At a fixed endpoint the likelihood is that of the earlier prefix. Only the restored
-- scan is extended to the endpoint budget.
private theorem price_le_observed (h : A.Regular b) (hr : ∀ e, 0 ≤ s.rate e)
    (hprom : A.Promotable s p b) (hv : p.Valid A b) (hl : A.timing.active b l)
    {d : ℝ × Bool} (hd : InWindow A.timing.cut (b, d)) :
    s.mean 1 (threshIdx A.threshold l) (A.selected (b, d)) (price A p b l d) ≤
      ENNReal.ofReal (Real.exp (p.shift / A.timing.budget)) *
        (if l ≤ b + d.1 then A.observed s (b, d) (p.fee A.threshold l) else 0) := by
  by_cases hy : l ≤ b + d.1
  · rw [ite_eq_left hy]
    have hu := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ((h.start.trans hl.1).trans_le hy))
    have hF := h.test_selected (b, d)
    have hf : Measurable (p.fee A.threshold l) := by unfold DelayParameters.fee; fun_prop
    have hdep : ∀ W W' : ℕ → ℝ, (∀ i < threshIdx A.threshold l, W i = W' i) →
        p.fee A.threshold l W = p.fee A.threshold l W' := by
      intro W W' he
      rw [DelayParameters.fee, DelayParameters.fee, score_eq_of_prefix he]
    have ht := s.mean_restore_transfer (Real.exp_pos _).le hu hr _ hF hF hf
      (fun _ => ENNReal.ofReal_ne_top) hdep ENNReal.ofReal_ne_top (hprom l hl d hd hy)
    rw [s.mean_eq_of_le (sub_pos.mpr hu) hr (threshIdx_mono hy) (hF.restore s _) hf hdep] at ht
    refine le_trans ?_ ht
    refine lintegral_mono fun W => mul_le_mul_of_nonneg_right ?_ bot_le
    rw [price, ite_eq_left hy]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hv.prefix_fee l hl _ hy W)) bot_le
  · simp only [Search.mean, price, hy, ↓reduceIte, zero_mul, lintegral_zero, mul_zero, le_refl]

variable [DecidablePred p.accepted]

omit [Fintype E] [DecidableEq E] in
private theorem retained_le_price (h : A.Regular b) {r : E → ℝ} (hcr : A.Credited p r b)
    (hv : p.Valid A b) (hn : ∀ x, 0 ≤ x → 0 ≤ p.penalty x) (hl : A.timing.active b l)
    (he : p.early A.timing b l) (W : ℕ → ℝ) (w : List (E × ℝ))
    (hw : ∀ z ∈ w, z.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < r z.1) :
    ENNReal.ofReal (Real.exp (p.shift / A.timing.budget)) * retained p (score A.threshold l W) *
      A.alive b l w ≤ ∫⁻ d, price A p b l d W * A.selected (b, d) w ∂durationBase A.timing.cut := by
  let x := score A.threshold l W
  have hx := score_nonneg A.threshold l W
  by_cases ha : p.accepted x
  · by_cases hz : A.event w = 0
    · rw [alive, hz, zero_mul, mul_zero]
      exact bot_le
    have hfee : 0 ≤ p.intercept + p.slope * x :=
      add_nonneg hv.nonneg.1 (mul_nonneg hv.nonneg.2.1 hx)
    refine le_trans ?_ (credit_mul_fee_le h x w (hcr l hl he x hx ha w hw hz) W rfl)
    refine mul_le_mul_of_nonneg_right ?_ bot_le
    rw [retained, ite_eq_left ha, mul_comm, ← ENNReal.ofReal_mul (hn x hx), DelayParameters.fee,
      ← ENNReal.ofReal_mul' hfee]
    exact ENNReal.ofReal_le_ofReal (hv.affine x hx ha)
  · rw [retained, ite_eq_right ha, mul_zero, zero_mul]
    exact bot_le

private theorem retained_le_later (h : A.Regular b) (hr : ∀ e, 0 ≤ s.rate e)
    (hprom : A.Promotable s p b) (hcr : A.Credited p s.rate b) (hv : p.Valid A b)
    (hn : ∀ x, 0 ≤ x → 0 ≤ p.penalty x) (hl : A.timing.active b l) (he : p.early A.timing b l) :
    s.mean 1 (threshIdx A.threshold l) (A.alive b l) (fun W => retained p (score A.threshold l W)) ≤
      A.later s p b l := by
  let C := ENNReal.ofReal (Real.exp (p.shift / A.timing.budget))
  have hc : C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hF : Measurable fun z : (ℝ × Bool) × Placement E => A.selected (b, z.1) z.2.word :=
    (A.measurable_selected h.test.measurable h.measurable).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have ht := s.mean_le_lintegral_mean (μ := durationBase A.timing.cut) one_pos hr
    (threshIdx A.threshold l) (h.test_alive b l) (F := fun d => A.selected (b, d)) hF
    (f := fun W => C * retained p (score A.threshold l W)) (g := price A p b l)
    (fun _ => ENNReal.mul_ne_top hc (retained_ne_top _)) measurable_price price_ne_top
    (retained_le_price h hcr hv hn hl he)
  apply (ENNReal.mul_le_mul_iff_right (show C ≠ 0 from
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') hc).mp
  refine le_trans ?_ (le_trans ht ?_)
  · unfold Search.mean
    rw [← lintegral_const_mul' C _ hc]
    simp only [mul_assoc, le_refl]
  · rw [later, ← lintegral_const_mul' C _ hc]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_durationBase A.timing.cut] with d hd
    exact price_le_observed h hr hprom hv hl (hd b)

/-- At an early active age the doubled one-sided loss is paid by the later observed
fees, with a two-unit allowance for each rejected score on a surviving word. -/
theorem paid_le_later {miss : ℝ → List (E × ℝ) → ℝ} (h : A.Regular b) (hr : ∀ e, 0 ≤ s.rate e)
    (hprom : A.Promotable s p b) (hcr : A.Credited p s.rate b) (hv : p.Valid A b)
    (hm : Measurable p.penalty) (hn : ∀ x, 0 ≤ x → 0 ≤ p.penalty x)
    (ha : MeasurableSet {x | p.accepted x}) (hl : A.timing.active b l) (he : p.early A.timing b l)
    (hp : A.Paid s p miss b l) :
    2 * A.missed s.rate miss b l ≤ A.later s p b l +
      2 * s.mean 1 (threshIdx A.threshold l) (A.alive b l)
        (fun W => if p.accepted (score A.threshold l W) then 0 else 1) := by
  have hmret : Measurable (retained p) := Measurable.ite ha hm.ennreal_ofReal measurable_const
  have hscore : Measurable (score A.threshold l) := by fun_prop
  have hK : Measurable fun W => retained p (score A.threshold l W) *
      s.kernel 1 (threshIdx A.threshold l) (A.alive b l) W :=
    (hmret.comp hscore).mul (s.measurable_kernel 1 _ (h.test_alive b l).meas)
  refine le_trans hp (le_trans ?_ (add_le_add_left
    (retained_le_later h hr hprom hcr hv hn hl he) _))
  unfold Search.mean
  rw [← lintegral_const_mul' 2 _ (by finiteness),
    ← lintegral_add_left hK]
  refine lintegral_mono fun W => ?_
  by_cases hx : p.accepted (score A.threshold l W)
  · simp only [retained, hx, ↓reduceIte, zero_mul, mul_zero, add_zero, le_refl]
  · simp only [retained, hx, ↓reduceIte, zero_mul, zero_add, one_mul]
    refine mul_le_mul_of_nonneg_right ?_ bot_le
    simpa using ENNReal.ofReal_le_ofReal (hv.upper _ (score_nonneg A.threshold l W))

end Comparison
end Percolation.Influence.Clock.ArmTest
