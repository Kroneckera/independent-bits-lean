/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.WordLoss
public import Percolation.Influence.Clock.Step.ArmSurprise
public import Percolation.Influence.Clock.Step.TailAge
public import Percolation.Influence.Clock.Step.SpeedStable

/-!
# Payment for one arm on the early interval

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

open Classical in
/-- The cost of omitted large scores is zero or bounded by the length of the interval
multiplied by the conditional tail estimate. -/
theorem Selection.integral_rejected (H : Selection t M nd.state U) (hγ : 0 < nd.armDensity z γ)
    (ht : TailBound t p τ) (all : Bool) {b₀ : ℝ} (hk : 6 * 10 ^ 6 ≤ threshIdx h b₀) :
    let q := γ.successProb G nd.state (if z then b else a)
    let A := nd.armTest t U h z γ
    let s := γ.search G nd.state all
    (∫⁻ l in {l | t.active b₀ l ∧ p.early t b₀ l}, s.mean 1 (threshIdx h l) (A.alive b₀ l)
        (fun W => if p.accepted (score h l W) then 0 else 1)) ≤
      ENNReal.ofReal (τ * (γ.interiorProb nd.state * q) * (-Real.log q + Real.log 2)) := by
  intro q A s
  cases ht with
  | full hall =>
    have hz : ∀ l, s.mean 1 (threshIdx h l) (A.alive b₀ l)
        (fun W => if p.accepted (score h l W) then 0 else 1) = 0 := by
      intro l
      simp [Search.mean, hall]
    simp only [hz, lintegral_zero, zero_mul, ENNReal.ofReal_zero, le_refl]
  | @censored Hc Rc hH hR hall =>
    have hq0 : 0 ≤ q := bernProb_nonneg (isBias_rateBias nd.rate_nonneg) _
    have hq1 : q ≤ 1 := bernProb_le_one (isBias_rateBias nd.rate_nonneg) _
    have hm : 0 ≤ γ.interiorProb nd.state := bernProb_nonneg (isBias_rateBias nd.rate_nonneg) _
    have hL : 0 ≤ -Real.log q + Real.log 2 := by
      have h1 := Real.log_nonpos hq0 hq1
      have h2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      linarith
    have hnn : 0 ≤ 2 * (γ.interiorProb nd.state * q) * (-Real.log q + Real.log 2) / Rc ^ 2 :=
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two (mul_nonneg hm hq0)) hL) (sq_nonneg _)
    have hS : MeasurableSet {l | t.active b₀ l ∧ p.early t b₀ l} :=
      (t.measurableSet_active b₀).inter (p.measurableSet_early t b₀)
    have hpt : ∀ l ∈ {l | t.active b₀ l ∧ p.early t b₀ l},
        s.mean 1 (threshIdx h l) (A.alive b₀ l)
          (fun W => if p.accepted (score h l W) then 0 else 1) ≤
        ENNReal.ofReal
          (2 * (γ.interiorProb nd.state * q) * (-Real.log q + Real.log 2) / Rc ^ 2) := by
      intro l hl
      have h1 : 1 ≤ threshIdx h l :=
        le_trans (by norm_num) (hk.trans (threshIdx_mono (le_of_lt hl.1.1)))
      exact H.mean_rejected_le hγ all hR hall b₀ l h1
    have hvol : volume {l | t.active b₀ l ∧ p.early t b₀ l} ≤ ENNReal.ofReal Hc := by
      calc volume {l | t.active b₀ l ∧ p.early t b₀ l}
          ≤ volume (Set.Ioo b₀ (b₀ + Hc)) := measure_mono fun l hl => ⟨hl.1.1, hl.1.2 Hc hH⟩
        _ = ENNReal.ofReal Hc := by rw [Real.volume_Ioo, add_sub_cancel_left]
    calc ∫⁻ l in {l | t.active b₀ l ∧ p.early t b₀ l}, s.mean 1 (threshIdx h l) (A.alive b₀ l)
          (fun W => if p.accepted (score h l W) then 0 else 1)
        ≤ ∫⁻ _ in {l | t.active b₀ l ∧ p.early t b₀ l},
            ENNReal.ofReal (2 * (γ.interiorProb nd.state * q) * (-Real.log q + Real.log 2) /
              Rc ^ 2) := setLIntegral_mono' hS hpt
      _ = ENNReal.ofReal (2 * (γ.interiorProb nd.state * q) * (-Real.log q + Real.log 2) /
            Rc ^ 2) * volume {l | t.active b₀ l ∧ p.early t b₀ l} := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (2 * (γ.interiorProb nd.state * q) * (-Real.log q + Real.log 2) /
            Rc ^ 2) * ENNReal.ofReal Hc := mul_le_mul_of_nonneg_left hvol zero_le
      _ = ENNReal.ofReal (2 * Hc / Rc ^ 2 * (γ.interiorProb nd.state * q) *
            (-Real.log q + Real.log 2)) := by
          rw [← ENNReal.ofReal_mul hnn]
          congr 1
          ring

/-- Joint measurability in the two ages gives measurability of later payments. -/
theorem ArmTest.measurable_later {A : ArmTest E} {b₀ : ℝ} (ha : A.Regular b₀)
    (s : Search V E) (p : DelayParameters) : Measurable (A.later s p b₀) := by
  have hf : Measurable fun z : ℝ × (ℝ × Bool) =>
      A.observed s (b₀, z.2) (p.fee A.threshold z.1) := by
    refine A.measurable_observed ha.test.measurable ha.measurable s
      (x := fun z : ℝ × (ℝ × Bool) => (b₀, z.2)) (f := fun z => p.fee A.threshold z.1)
      (measurable_const.prodMk measurable_snd) ?_
    unfold Function.uncurry DelayParameters.fee
    fun_prop
  have hs : MeasurableSet {z : ℝ × (ℝ × Bool) | z.1 ≤ b₀ + z.2.1} :=
    measurableSet_le measurable_fst (measurable_const.add (measurable_fst.comp measurable_snd))
  have hg : Measurable fun z : ℝ × (ℝ × Bool) =>
      if z.1 ≤ b₀ + z.2.1 then A.observed s (b₀, z.2) (p.fee A.threshold z.1) else 0 :=
    Measurable.ite hs hf measurable_const
  exact hg.lintegral_prod_right' (ν := durationBase A.timing.cut)

/-- A history pays for both the early loss and its discarded tail. -/
theorem Selection.early_miss_le (H : Selection t M nd.state U)
    (ctrl : DelayControl nd t U h all p miss θ) (ht : TailBound t p τ) :
    ∀ᵐ b₀ ∂t.offset, ∀ z γ, 0 < nd.armDensity z γ →
      let q := γ.successProb G nd.state (if z then b else a)
      let A := nd.armTest t U h z γ
      let s := γ.search G nd.state all
      2 * (∫⁻ l in {l | t.active b₀ l ∧ p.early t b₀ l},
        A.missed nd.state.rate (miss z γ.label) b₀ l) ≤
        ENNReal.ofReal p.intercept * A.elapsed s b₀ +
        ENNReal.ofReal p.slope * A.observedScore s b₀ +
        2 * ENNReal.ofReal (τ * (γ.interiorProb nd.state * q) * (-Real.log q + Real.log 2)) := by
  classical
  filter_upwards [ctrl.price, ctrl.start, H.start] with b₀ hprice hstart hpos z γ hγ
  intro q A s
  obtain ⟨hprom, hv, hcr, hpaid⟩ : A.Promotable s p b₀ ∧ p.Valid A b₀ ∧
      A.Credited p s.rate b₀ ∧ ∀ l, t.active b₀ l → A.Paid s p (miss z γ.label) b₀ l :=
    hprice z γ hγ
  have hr : ∀ e, 0 ≤ s.rate e := fun e => nd.rate_nonneg e
  have hrate : s.rate = nd.state.rate := rfl
  rw [← hrate]
  have hR : A.Regular b₀ := H.regular_armTest z γ ctrl.pos hpos
  have hS : MeasurableSet {l | t.active b₀ l ∧ p.early t b₀ l} :=
    (t.measurableSet_active b₀).inter (p.measurableSet_early t b₀)
  have hlater : Measurable (A.later s p b₀) := ArmTest.measurable_later hR s p
  have hpt : ∀ l ∈ {l | t.active b₀ l ∧ p.early t b₀ l},
      2 * A.missed s.rate (miss z γ.label) b₀ l ≤ A.later s p b₀ l +
        2 * s.mean 1 (threshIdx A.threshold l) (A.alive b₀ l)
          (fun W => if p.accepted (score A.threshold l W) then 0 else 1) := by
    intro l hl
    have hA : A.timing.active b₀ l := hl.1
    have hE : p.early A.timing b₀ l := hl.2
    have hP : A.Paid s p (miss z γ.label) b₀ l := hpaid l hl.1
    exact ArmTest.paid_le_later hR hr hprom hcr hv ctrl.meas ctrl.posPenalty ctrl.accept hA hE hP
  have hsub : {l | t.active b₀ l ∧ p.early t b₀ l} ⊆ {l | t.active b₀ l} := fun l hl => hl.1
  have hL : ∫⁻ l in {l | t.active b₀ l ∧ p.early t b₀ l}, A.later s p b₀ l ≤
      ENNReal.ofReal p.intercept * A.elapsed s b₀ + ENNReal.ofReal p.slope * A.observedScore s b₀ :=
    le_trans (lintegral_mono_set hsub)
      (ArmTest.lintegral_later hR hr hv.nonneg.1 hv.nonneg.2.1 H.cut).le
  have hrej := H.integral_rejected hγ ht all hstart
  have e1 : 2 * ∫⁻ l in {l | t.active b₀ l ∧ p.early t b₀ l}, A.missed s.rate (miss z γ.label) b₀ l
      = ∫⁻ l in {l | t.active b₀ l ∧ p.early t b₀ l}, 2 * A.missed s.rate (miss z γ.label) b₀ l :=
    (lintegral_const_mul' 2 _ (by finiteness)).symm
  rw [e1]
  refine le_trans (setLIntegral_mono' hS hpt) ?_
  rw [lintegral_add_left hlater, lintegral_const_mul' 2 _ (by finiteness)]
  exact add_le_add hL (mul_le_mul_of_nonneg_left hrej zero_le)

end Percolation.Influence.Clock
