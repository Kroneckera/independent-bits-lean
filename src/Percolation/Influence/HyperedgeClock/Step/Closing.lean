/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Closing
public import Percolation.Influence.Clock.Step.Endpoint
public import Percolation.Influence.HyperedgeClock.Arms.InitialNode
public import Percolation.Influence.Clock.Step.Normalization
public import Percolation.Influence.HyperedgeClock.Ordinary.StepBill
public import Percolation.Influence.HyperedgeClock.Step.CensoredMiss
public import Percolation.Influence.Clock.Step.CostBound
public import Percolation.Influence.Clock.Step.PassComparison
public import Percolation.Influence.Clock.Step.Delay

/-!
# Closing the hyperedge clock by induction on the total rate

Use the square-root bound when the remaining rate is small or the surprise is large.
In every other case both censoring errors are uniformly small and the one-step estimate
propagates an affine bound in the surprise. The initial node works for arbitrary finite
hyperedge networks. See `GUIDE.md` §11.6.
-/

@[expose] public section

section

open BernoulliCube MeasureTheory ProbabilityTheory Real Percolation.Influence.Clock

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E]
  {G : Network V E} {a b : V} {n : ℝ}

/-- One-step estimates above the stopping threshold of the hyperedge clock. -/
structure StepBounds (nd : ClockNode (hyperedgeModel G a b n) G a b)
    (P : Experiment (PortLabel V E) E (Sample E)) : Prop where
  /-- Observation and history laws. -/
  normalized : P.Normalized nd
  /-- Ordinary volume and log-cost estimates, including the censored loss of qualification. -/
  payments : P.Payments nd nd.state.totalRate (318 / 1000) 0 22
    (-4378 / 10000 + 1511 / 1000000 * P.duration nd +
      (stepCutoff n + 32) * (4 * n ^ (-4 : ℤ) * √(2 * nd.hbar) + 4 * n ^ (-8 : ℤ)))
  /-- The delay bound retains the full error from the finite cutoff. -/
  delay : P.duration nd ≤ 380 + (365 / 10000 + 9 / 10000) * P.duration nd +
    915 / 10000 * ((1052 / 1000 + 1 / 380) * P.duration nd +
      (nd.hbar - P.remaining nd) + log 8) + 4 * stepCutoff n * (2 * nd.hbar + 2 * log 2) / n ^ 4
  /-- Every residual rate budget shrinks, with no separate stopping charge. -/
  outgoing : ∀ᵐ x ∂P.law, P.volume x = (nd.residual (P.obs x)).totalRate ∧ P.loss x = 0 ∧
    P.volume x ≤ exp (-12) * nd.state.totalRate

-- The weights of public potential and mean surprise, respectively.
local notation "ρ" => (744 / 1000000 : ℝ)
local notation "β" => (240 / 1000000 : ℝ)

private theorem cutoff_nonneg (hn : 10 ^ 5 ≤ n) : 0 ≤ stepCutoff n :=
  mul_nonneg (by norm_num) (log_nonneg (le_trans (by norm_num : (1 : ℝ) ≤ 10 ^ 5) hn))

private theorem small_tail {A B : ℝ} (hn : 10 ^ 5 ≤ n) (ha : 0 ≤ A)
    (hA : A ≤ 4000 * n) (hB : B ≤ 6 * n) : 4 * A * B / n ^ 4 ≤ 1 / 10000 := by
  have hn₀ : 0 < n := lt_of_lt_of_le (by norm_num) hn
  calc
    _ ≤ 4 * A * (6 * n) / n ^ 4 := by gcongr
    _ ≤ 4 * (4000 * n) * (6 * n) / n ^ 4 := by gcongr
    _ = 96000 / n ^ 2 := by field_simp; ring
    _ ≤ 96000 / ((10 : ℝ) ^ 5) ^ 2 := by gcongr
    _ ≤ _ := by norm_num

private theorem censoring_errors {H : ℝ} (hn : 10 ^ 5 ≤ n) (hh : H ≤ 2 * n) :
    (stepCutoff n + 32) * (4 * n ^ (-4 : ℤ) * √(2 * H) + 4 * n ^ (-8 : ℤ)) ≤ 1 / 10000 ∧
      4 * stepCutoff n * (2 * H + 2 * log 2) / n ^ 4 ≤ 1 / 10000 := by
  have hn₁ : 1 ≤ n := le_trans (by norm_num) hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have hc := cutoff_nonneg hn
  have hu : stepCutoff n + 32 ≤ 4000 * n := by
    rw [stepCutoff_def]
    linarith only [log_le_sub_one_of_pos hn₀, hn₁]
  have hs : √(2 * H) ≤ n := by
    rw [sqrt_le_left hn₀.le, sq]
    exact (show 2 * H ≤ 4 * n by linarith only [hh]).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hn]) hn₀.le)
  constructor
  · rw [zpow_neg, zpow_ofNat, zpow_neg, zpow_ofNat]
    have hi : 1 / n ^ 4 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ hn₁)
    have hb : √(2 * H) + 1 / n ^ 4 ≤ 6 * n := by linarith only [hi, hs, hn₁]
    refine le_trans (le_of_eq ?_) (small_tail hn (by positivity) hu hb)
    ring
  · exact small_tail hn hc (by linarith only [hu]) (by linarith only [hh, hn₁, log_two_lt_d9])

private theorem duration_le {D J T : ℝ} (hj : 0 ≤ J) (ht : T ≤ 1 / 10000)
    (hd : D ≤ 380 + (365 / 10000 + 9 / 10000) * D +
      915 / 10000 * ((1052 / 1000 + 1 / 380) * D + J + log 8) + T) :
    D ≤ 440 + 106 / 1000 * J := by
  have he : log 8 ≤ 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow, Nat.cast_ofNat]
    linarith only [log_two_lt_d9]
  linarith only [hd, ht, hj, he]

private theorem step_drift {F V A H R D B : ℝ} (hr : R ≤ H) (hb : B ≤ 1 / 10000)
    (hd : D ≤ 440 + 106 / 1000 * (H - R)) :
    let K := -4378 / 10000 + 1511 / 1000000 * D + B
    ρ * (F - 22 - D - K - 0 / 2) + (V - K - log (318 / 1000) / 2) ≤ A + β * R →
      ρ * F + V ≤ A + β * H := by
  have hg : log (318 / 1000) ≤ -(1144 / 1000 : ℝ) := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 318 / 1000 * 3)
    rw [log_mul (by norm_num) (by norm_num)] at h
    linarith only [h, log_three_gt_d9]
  dsimp only
  intro h
  linarith only [h, hg, hr, hb, hd]

private theorem rate_bound (nd : ClockNode (hyperedgeModel G a b n) G a b) :
    0 < nd.state.totalRate ∧
      (hyperedgeModel G a b n).potF G nd.state nd.post ≤ log nd.state.totalRate / 2 := by
  apply nd.potF_le_half_log
  rw [sum_intensity_eq_rateDeriv]
  exact rateDeriv_le_half_sqrt_totalRate nd.rate_nonneg (Set.indicator_one_nonneg _)
    (Set.indicator_le_self' fun _ _ => zero_le_one)

private theorem rate_descent {Z W : ℝ} (hn : 10 ^ 5 ≤ n) (hz : stopThreshold n ≤ Z)
    (hw : 0 < W) (h : W ≤ exp (-12) * Z) : ⌈W⌉₊ < ⌈Z⌉₊ ∧ log W ≤ log Z := by
  have h₂ : 2 ≤ Z := by
    refine le_trans ?_ hz
    unfold stopThreshold
    exact le_trans (by linarith only [cutoff_nonneg hn]) (add_one_le_exp _)
  have he : exp (-12) ≤ 1 / 2 :=
    (exp_le_exp.mpr (by norm_num : (-12 : ℝ) ≤ -1)).trans exp_neg_one_lt_half.le
  have hle := h.trans (mul_le_mul_of_nonneg_right he (zero_le_two.trans h₂))
  exact ⟨Nat.lt_ceil.mpr ((Nat.ceil_lt_add_one hw.le).trans_le (by linarith only [hle, h₂])),
    log_le_log hw (by linarith only [hle, h₂])⟩

private theorem rate_induction (hn : 10 ^ 5 ≤ n)
    {P : ClockNode (hyperedgeModel G a b n) G a b → Experiment (PortLabel V E) E (Sample E)}
    (step : ∀ nd, stopThreshold n ≤ nd.state.totalRate → StepBounds nd (P nd))
    (nd : ClockNode (hyperedgeModel G a b n) G a b) (hl : log nd.state.totalRate ≤ n) :
    let F := (hyperedgeModel G a b n).potF G nd.state nd.post
    ρ * F + (F - log nd.state.totalRate / 2) ≤ ρ * (stepCutoff n + 82) + β * nd.hbar := by
  induction nd using (measure fun m : ClockNode (hyperedgeModel G a b n) G a b =>
      ⌈m.state.totalRate⌉₊).wf.induction with
  | h nd ih =>
    obtain ⟨hz, hf⟩ := rate_bound nd
    rcases lt_or_ge nd.state.totalRate (stopThreshold n) with hs | hs
    · have ht := log_le_log hz hs.le
      rw [stopThreshold, log_exp] at ht
      dsimp only
      linarith only [hf, ht, nd.hbar_nonneg]
    rcases le_or_gt (2 * n) nd.hbar with hh | hh
    · dsimp only
      linarith only [hf, hl, hh, hn, cutoff_nonneg hn]
    have h := step nd hs
    obtain ⟨hb, ht⟩ := censoring_errors hn hh.le
    have hd := duration_le (sub_nonneg.mpr h.normalized.remaining_le) ht h.delay
    refine step_drift h.normalized.remaining_le hb hd ?_
    refine h.normalized.propagate h.payments hz (by norm_num) (by norm_num) (by norm_num) ?_
    filter_upwards [h.outgoing] with x hx ha hm
    obtain ⟨hv, hloss, hshrink⟩ := hx
    rw [hv] at hshrink
    simp only [hloss, sub_zero, hv]
    have hdec := rate_descent hn hs (rate_bound (ha.node hm)).1 hshrink
    exact ih (ha.node hm) hdec.1 (hdec.2.trans hl)

private theorem initial_estimate {F L H : ℝ} (hn : 10 ^ 5 ≤ n) (hl : L ≤ n)
    (hh : H ≤ log 3 + n - F) (h : ρ * F + (F - L / 2) ≤ ρ * (stepCutoff n + 82) + β * H) :
    F ≤ 60 - 2 + n * (49975 / 100000) := by
  have hlog : log n ≤ n / 10 ^ 7 + 21 := by
    have hn₀ : 0 < n := lt_of_lt_of_le (by norm_num) hn
    have ht := log_le_sub_one_of_pos (div_pos hn₀ (by norm_num : (0 : ℝ) < 10 ^ 7))
    rw [log_div hn₀.ne' (by norm_num), log_pow, Nat.cast_ofNat, log_ten_eq] at ht
    linarith only [ht, log_two_lt_d9, log_five_lt_d9]
  rw [stepCutoff_def] at h
  linarith only [hn, hh, log_three_lt_d9, hlog, h, hl]

/-- The step estimates at scale `log (card E)` give the fair influence bound on an arbitrary
finite hyperedge network. No step estimate is needed below the large-size regime. -/
theorem sum_influence_le_of_stepBounds
    {P : ClockNode (hyperedgeModel G a b (log (Fintype.card E))) G a b →
      Experiment (PortLabel V E) E (Sample E)}
    (step : 10 ^ 5 ≤ log (Fintype.card E) → ∀ nd,
      stopThreshold (log (Fintype.card E)) ≤ nd.state.totalRate → StepBounds nd (P nd)) :
    ∑ e, influence (fun _ => 1 / 2) ({ω | G.conn ω a b}.indicator 1) e ≤
      exp 60 * (Fintype.card E : ℝ) ^ (49975 / 100000 : ℝ) := by
  apply sum_influence_le_of_log_rateDeriv_le
  intro hm I hI
  let n := log (Fintype.card E)
  obtain ⟨nd, hs, hf, hh⟩ := exists_initial_clockNode_of_network G a b n hI
  obtain ⟨hz, hb⟩ := rate_bound nd
  have hl : log nd.state.totalRate ≤ n := by
    apply log_le_log hz
    rw [hs, ClockState.totalRate_def]
    exact sum_log_two_le_card E
  rcases lt_or_ge n (10 ^ 5) with hn | hn
  · rw [hf] at hb
    change log I ≤ 60 - 2 + n * (49975 / 100000)
    linarith only [hb, hl, hn]
  have h := rate_induction hn (step hn) nd hl
  dsimp only at h
  rw [hf] at h
  have hm₀ : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr hm
  rw [log_div (by positivity) hI.ne', log_mul (by norm_num) hm₀.ne'] at hh
  exact initial_estimate hn hl hh h

end Percolation.Influence.HyperedgeClock

end

/-! ### Ordinary payments and volume estimates -/

section

open Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open Real (exp log sqrt)

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E]
  {G : Network V E} {a b : V} {n : ℝ} (nd : ClockNode (hyperedgeModel G a b n) G a b)

private theorem step_normalized (hn : 10 ^ 5 ≤ n) : (step nd).Normalized nd :=
  (selected nd hn).normalized (outgoingVolume nd) loss (cost nd)

private theorem ae_age_mem (hn : 10 ^ 5 ≤ n) :
    ∀ᵐ x ∂(step nd).law, x.1.age ∈ Set.Icc 12 (stepCutoff n + 32) := by
  have hb := Timing.ae_law_start (t := timing n) (r := nd.state.rate)
    (P := fun z => z ∈ Set.Ioo 12 32) (ae_offsetLaw 12 32)
  filter_upwards [hb, (timing n).ae_law nd.rate_nonneg] with x hx hw
  have hv : x.1.2.1 ≤ stepCutoff n := by
    rcases hw.1 with h | h
    · exact h.1.2.le
    · exact h.1.le
  exact ⟨hx.1.le.trans (le_add_of_nonneg_right (hw.1.duration_nonneg (selection nd hn).cut)),
    (add_le_add hx.2.le hv).trans_eq (add_comm ..)⟩

/-- Volume is nonnegative and is positive on the support of the starred density. -/
theorem step_vol (hn : 10 ^ 5 ≤ n) :
    ∀ᵐ x ∂(step nd).law, 0 ≤ (step nd).volume x ∧
      (0 < nd.mass ((step nd).obs x) → 0 < (step nd).volume x) :=
  (step_normalized nd hn).valid.mono fun x hx => ⟨step_volume_nonneg nd x, step_volume_pos nd hx⟩

/-- The likelihood comparison holds simultaneously on all positive-mass designations. -/
theorem ae_step_cost_le (hn : 10 ^ 5 ≤ n) :
    ∀ᵐ x ∂(step nd).law, ∀ j, 0 < nd.labelMass ((step nd).obs x) j →
      log (((step nd).obs x).factor j / ((step nd).obs x).exposure.keep
        ((hyperedgeModel G a b n).edge j)) ≤ (step nd).age x + (step nd).cost x j :=
  (step_normalized nd hn).valid.mono fun _ hx => step_cost_le nd hx

/-- The outgoing volume equals the residual rate and contracts without a stopping loss. -/
theorem step_outgoing (hn : 10 ^ 5 ≤ n) :
    ∀ᵐ x ∂(step nd).law, (step nd).volume x = (nd.residual ((step nd).obs x)).totalRate ∧
      (step nd).loss x = 0 ∧ (step nd).volume x ≤ exp (-12) * nd.state.totalRate := by
  filter_upwards [ae_age_mem nd hn] with x hx
  have hm : 0 ≤ nd.state.totalRate := sum_nonneg fun e _ => nd.rate_nonneg e
  exact ⟨step_volume nd x, step_loss nd x,
    (step_volume_le nd ((by norm_num : (0 : ℝ) ≤ 12).trans hx.1)).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hx.1)) hm)⟩

/-- The exponential stopping payment is integrable. -/
theorem integrable_step_loss (hn : 10 ^ 5 ≤ n) :
    Integrable (fun x => exp (2 * (step nd).loss x)) (step nd).law := by
  have := (step_normalized nd hn).prob
  simp only [step_loss]
  exact integrable_const _

/-- No allowance is needed beyond the unit stopping payment. -/
theorem integral_step_loss_le (hn : 10 ^ 5 ≤ n) :
    (∫ x, exp (2 * (step nd).loss x) ∂(step nd).law) ≤ 1 + 0 := by
  have := (step_normalized nd hn).prob
  simp only [step_loss, mul_zero, Real.exp_zero, integral_const, probReal_univ, one_smul, add_zero,
    le_refl]

/-! ### Disintegration and the ordinary volume payment -/

private theorem integrate_placements {f : Sample E → ℝ} (hf : Integrable f (step nd).law) :
    let μ := tickLaw (offsetLaw 12 32) hAlpha (some (stepCutoff n))
    let g := fun x : Tick => markedPoissonExp nd.state.rate fun m π _ u => f (x, ⟨m, π, u⟩)
    Integrable g μ ∧ (∫ x, f x ∂(step nd).law) = ∫ x, g x ∂μ := by
  intro μ g
  have := isProbabilityMeasure_placementLaw nd.rate_nonneg
  change Integrable f (μ.prod (placementLaw nd.state.rate)) at hf
  have he : (fun x => ∫ p, f (x, p) ∂placementLaw nd.state.rate) =ᵐ[μ] g :=
    hf.prod_right_ae.mono fun _ hx => integral_placementLaw nd.rate_nonneg hx
  exact ⟨hf.integral_prod_left.congr he, (integral_prod f hf).trans (integral_congr_ae he)⟩

private theorem step_bill (x : Sample E) :
    exp (2 * (step nd).age x) * (step nd).volume x / nd.state.totalRate =
      placementBill G a b nd.state n x.1.age x.1.2.2 x.2.2.1 x.2.2.2 := by
  rw [step_volume, step_residual]
  rfl

/-- The capped age bounds the rescaled volume payment on the reference sample space. -/
theorem integrable_step_volume (hn : 10 ^ 5 ≤ n) (hM : stopThreshold n ≤ nd.state.totalRate) :
    Integrable (fun x => exp (2 * (step nd).age x) * (step nd).volume x / nd.state.totalRate)
      (step nd).law := by
  have := (step_normalized nd hn).prob
  have ha : Measurable (step nd).age := Tick.measurable_age.comp measurable_fst
  have hm := (stopThreshold_pos n).trans_le hM
  refine Integrable.of_mem_Icc 0 (exp (stepCutoff n + 32))
    ((((ha.const_mul 2).exp.mul (measurable_step_volume nd)).div_const _).aemeasurable) ?_
  filter_upwards [ae_age_mem nd hn] with x hx
  rw [step_bill]
  exact ⟨placementBill_nonneg G a b nd.state nd.rate_nonneg hm _ _ _ _ _,
    (placementBill_le_exp G a b nd.state nd.rate_nonneg hm n
      ((by norm_num : (0 : ℝ) ≤ 12).trans hx.1) _ _ _).trans (Real.exp_le_exp.mpr hx.2)⟩

/-- After the offset and censoring atom are averaged, the rescaled ordinary bill is at
most `0.318` above the stopping threshold. -/
theorem integral_step_volume_le (hn : 10 ^ 5 ≤ n) (hM : stopThreshold n ≤ nd.state.totalRate) :
    (∫ x, exp (2 * (step nd).age x) * (step nd).volume x / nd.state.totalRate
      ∂(step nd).law) ≤ 318 / 1000 := by
  obtain ⟨hi, he⟩ := integrate_placements nd (integrable_step_volume nd hn hM)
  rw [he, integral_tickLaw_some hAlpha_pos hi, integral_offsetLaw,
    show (32 : ℝ) - 12 = 20 by norm_num]
  simp only [step_bill, Tick.age]
  exact ordinary_step_bill_le G a b nd.state nd.rate_nonneg hn hM

/-! ### The penalty for failing the censored qualification test -/

open scoped Classical in
/-- An unqualified designation pays the observation age once more at censoring. -/
noncomputable def extra (x : Sample E) (j : PortLabel V E) : ℝ :=
  if x.1.2.2 then
    if wordIsQualified G nd.state.eqv a b x.2.word (exp (-x.1.age))
      (stepThresh n x.1.age true) j.edge then 0 else x.1.age
  else 0

/-- No designation pays an extra age at an uncensored tick. -/
@[simp] theorem extra_false (z v : ℝ) (p : Placement E) (j : PortLabel V E) :
    extra nd ((z, v, false), p) j = 0 := rfl

open scoped Classical in
/-- At the atom, the extra age uses the indexed qualification test of the ordinary step. -/
theorem extra_true (z v : ℝ) {m : ℕ} (π : Fin m → E) (u : Fin m → ℝ) (j : PortLabel V E) :
    extra nd ((z, v, true), ⟨m, π, u⟩) j =
      if isQualified G nd.state.eqv a b π u (exp (-(z + v))) (stepThresh n (z + v) true) j.edge
      then 0 else z + v := by
  simp only [extra, ite_true, Placement.word_mk, wordIsQualified_ofFn, Tick.age]

/-- Separate the extra age from the common clock charge. -/
theorem step_cost_eq_add_extra (x : Sample E) (j : PortLabel V E) :
    (step nd).cost x j = (timing n).alpha * x.1.2.1 -
      spent (speed G a b nd.state.eqv j) x.2.word x.1.1 x.1.age / (timing n).budget -
      (if x.1.2.2 then 0 else log ((timing n).alpha * (timing n).budget)) + extra nd x j := rfl

/-- The extra charge is measurable in the tick and the placement. -/
theorem measurable_extra (j : PortLabel V E) : Measurable fun x => extra nd x j := by
  have ha : Measurable fun x : Sample E => x.1.age := Tick.measurable_age.comp measurable_fst
  have hs := measurable_spent_of_measurable_speed (measurable_speed G a b nd.state.eqv j)
    measurable_snd measurable_fst.fst ha
  have hc : MeasurableSet {x : Sample E | x.1.2.2 = true} :=
    measurable_fst.snd.snd (measurableSet_singleton true)
  have hm : Measurable fun x : Sample E => (timing n).alpha * x.1.2.1 -
      spent (speed G a b nd.state.eqv j) x.2.word x.1.1 x.1.age / (timing n).budget -
      (if x.1.2.2 then 0 else log ((timing n).alpha * (timing n).budget)) :=
    ((measurable_const.mul measurable_fst.snd.fst).sub (hs.div_const _)).sub
      (Measurable.ite hc measurable_const measurable_const)
  have h := ((measurable_pi_apply j).comp (measurable_step_cost nd)).sub hm
  simpa only [Pi.sub_def, Function.comp_def, step_cost_eq_add_extra, add_sub_cancel_left] using h

/-- On the reference support every extra charge lies between zero and the latest age. -/
theorem ae_extra_mem (hn : 10 ^ 5 ≤ n) :
    ∀ᵐ x ∂(step nd).law, ∀ j, extra nd x j ∈ Set.Icc 0 (stepCutoff n + 32) := by
  filter_upwards [ae_age_mem nd hn] with x hx j
  have h := (by norm_num : (0 : ℝ) ≤ 12).trans hx.1
  have hz : (0 : ℝ) ∈ Set.Icc 0 (stepCutoff n + 32) := ⟨le_rfl, h.trans hx.2⟩
  unfold extra
  split_ifs <;> first | exact hz | exact ⟨h, hx.2⟩

/-- A bounded extra charge is integrable with each label's observation mass. -/
theorem integrable_labelMass_mul_extra (hn : 10 ^ 5 ≤ n) (j : PortLabel V E) :
    Integrable (fun x => nd.labelMass ((step nd).obs x) j * extra nd x j) (step nd).law := by
  refine ((step_normalized nd hn).intLabel j).mul_bdd (c := stepCutoff n + 32)
    (measurable_extra nd j).aestronglyMeasurable ?_
  filter_upwards [ae_extra_mem nd hn] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (hx j).1]
  exact (hx j).2

private theorem weighted_atom_le (hn : 10 ^ 5 ≤ n) {z : ℝ} (hz : z ∈ Set.Ioo 12 32) :
    exp (-hAlpha * stepCutoff n) * (markedPoissonExp nd.state.rate fun m π _ u =>
      let x : Sample E := ((z, stepCutoff n, true), ⟨m, π, u⟩)
      ∑ j, nd.labelMass ((step nd).obs x) j * extra nd x j) ≤
    (stepCutoff n + 32) * (4 * n ^ (-4 : ℤ) * sqrt (2 * nd.hbar) + 4 * n ^ (-8 : ℤ)) := by
  rw [← markedPoissonExp_const_mul]
  refine le_trans (le_of_eq ?_) (censAtom_le nd hn hz)
  apply congrArg (markedPoissonExp nd.state.rate)
  funext m π _ u
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [ClockNode.labelMass, step_factor, step_residual, clockWeight_true, refDensity_true,
    extra_true, Tick.age]
  rw [mul_div_assoc', div_mul_eq_mul_div, div_mul_eq_mul_div,
    mul_div_cancel₀ _ (Real.exp_pos _).ne']

/-- Integrated censored miss penalty under the selected law. The ordinary tail probability
cancels the reference denominator of each censored label mass. -/
theorem integral_extra_le (hn : 10 ^ 5 ≤ n) :
    (∫ x, ∑ j, nd.labelMass ((step nd).obs x) j * extra nd x j ∂(step nd).law) ≤
      (stepCutoff n + 32) * (4 * n ^ (-4 : ℤ) * sqrt (2 * nd.hbar) + 4 * n ^ (-8 : ℤ)) := by
  have hi := integrable_finsetSum univ fun j _ => integrable_labelMass_mul_extra nd hn j
  obtain ⟨hg, he⟩ := integrate_placements nd hi
  have hw := (integrable_tickLaw_iff hAlpha_pos).mp hg
  have : IsProbabilityMeasure (offsetLaw 12 32) := (selection nd hn).prob
  let B := (stepCutoff n + 32) * (4 * n ^ (-4 : ℤ) * sqrt (2 * nd.hbar) + 4 * n ^ (-8 : ℤ))
  rw [he, integral_tickLaw hAlpha_pos hg]
  refine (integral_mono_ae hw.integral_prod_left (integrable_const B) ?_).trans_eq ?_
  · filter_upwards [ae_offsetLaw 12 32, hw.prod_right_ae] with z hz hzi
    rw [integral_durationBase_some hzi]
    simp only [extra_false, mul_zero, sum_const_zero, markedPoissonExp_const, integral_zero,
      zero_add, refDensity_true]
    exact weighted_atom_le nd hn hz
  · rw [integral_const, probReal_univ, one_smul]

end Percolation.Influence.HyperedgeClock

end

/-! ### The capped log-density charge -/

section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E]
  {G : Network V E} {a b : V} {n : ℝ} (nd : ClockNode (hyperedgeModel G a b n) G a b)

/-- Bounds on `log (100 / 57)`, the reciprocal of the mass `hAlpha * hW = 57 / 100`. -/
private theorem log_hundred_div_fifty_seven_bounds :
    56 / 100 ≤ Real.log (100 / 57) ∧ Real.log (100 / 57) ≤ 5622 / 10000 := by
  have hx0 : (0 : ℝ) ≤ 43 / 157 := by norm_num
  have hx1 : (43 / 157 : ℝ) < 1 := by norm_num
  have hr : (1 + 43 / 157 : ℝ) / (1 - 43 / 157) = 100 / 57 := by norm_num
  have hl := Real.sum_range_le_log_div hx0 hx1 5
  have hu := Real.log_div_le_sum_range_add hx0 hx1 5
  rw [hr] at hl hu
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hl hu
  norm_num at hl hu
  constructor <;> linarith

/-- The logarithm of the mass `hAlpha * hW` is minus the logarithm of `100 / 57`. -/
private theorem log_hAlpha_mul_hW : Real.log (hAlpha * hW) = -Real.log (100 / 57) := by
  rw [show hAlpha * hW = (100 / 57 : ℝ)⁻¹ by norm_num [hAlpha, hW], Real.log_inv]

/-- The operational correction at an uncensored observation. -/
private theorem entropy_allowance :
    -1 - Real.log (hAlpha * hW) ≤ -4378 / 10000 ∧ 1 + Real.log (hAlpha * hW) ≤ 44 / 100 := by
  rw [log_hAlpha_mul_hW]
  obtain ⟨h1, h2⟩ := log_hundred_div_fifty_seven_bounds
  constructor <;> linarith

/-- The capped cutoff `3600 log n` is at least `40000` once `n ≥ 10 ^ 5`. -/
private theorem stepCutoff_ge_forty_thousand (hn : 10 ^ 5 ≤ n) : 40000 ≤ stepCutoff n := by
  have hpos : (0 : ℝ) < 10 ^ 5 := by norm_num
  have hlog5 : Real.log ((10 : ℝ) ^ 5) ≤ Real.log n := Real.log_le_log hpos hn
  rw [Real.log_pow] at hlog5
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have h10 : Real.log 10 = Real.log 8 + Real.log (5 / 4) := by
    rw [← Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (by norm_num : (5 / 4 : ℝ) ≠ 0)]
    norm_num
  have hq : 1 - (5 / 4 : ℝ)⁻¹ ≤ Real.log (5 / 4) :=
    Real.one_sub_inv_le_log_of_pos (by norm_num)
  norm_num at hq hlog5
  unfold stepCutoff
  linarith

/-- The time contribution absorbs the remaining mass at the cap. -/
private theorem censor_allowance {D C : ℝ} (hn : 10 ^ 5 ≤ n) (hc : 0 ≤ C)
    (h : C * stepCutoff n ≤ D) :
    -1 - Real.log (hAlpha * hW) + hAlpha * D + (1 + Real.log (hAlpha * hW)) * C ≤
      -4378 / 10000 + 1511 / 1000000 * D := by
  obtain ⟨hE1, hE2⟩ := entropy_allowance
  have hK : 40000 * C ≤ D :=
    calc 40000 * C ≤ stepCutoff n * C :=
          mul_le_mul_of_nonneg_right (stepCutoff_ge_forty_thousand hn) hc
      _ = C * stepCutoff n := mul_comm _ _
      _ ≤ D := h
  have hP : (1 + Real.log (hAlpha * hW)) * C ≤ 44 / 100 * C :=
    mul_le_mul_of_nonneg_right hE2 hc
  have hAD : hAlpha * D = 15 / 10000 * D := by norm_num [hAlpha]
  linarith

/-- The uniform starting offset has mean twenty-two. -/
private theorem start_moment (n : ℝ) : Integrable (fun r => r) (timing n).offset ∧
    (∫ r, r ∂(timing n).offset) = 22 := by
  have h : (timing n).offset = offsetLaw 12 32 := rfl
  rw [h]
  exact ⟨integrable_id_offsetLaw 12 32, by
    rw [integral_id_offsetLaw (by norm_num)]
    norm_num⟩

/-- The censored law satisfies the public log-density and volume estimates. -/
theorem step_payments (hn : 10 ^ 5 ≤ n) (hM : stopThreshold n ≤ nd.state.totalRate) :
    (step nd).Payments nd nd.state.totalRate (318 / 1000) 0 22
      (-4378 / 10000 + 1511 / 1000000 * (step nd).duration nd +
        (stepCutoff n + 32) * (4 * n ^ (-4 : ℤ) * √(2 * nd.hbar) + 4 * n ^ (-8 : ℤ))) := by
  have sel := selected nd hn
  have hi : nd.IntegrableOnset (timing n) (speed G a b nd.state.eqv) :=
    nd.integrableOnset_of_cut (H := stepCutoff n) rfl
  have hh := sel.integral_mass_mul_age (outgoingVolume nd) loss (cost nd) (start_moment n).1 hi
  rw [(start_moment n).2] at hh
  obtain ⟨ic, hcost⟩ := sel.cost_bound (outgoingVolume nd) loss (cost nd) (extra := extra nd)
    hi (ae_of_all _ (step_cost_eq_add_extra nd)) (integrable_labelMass_mul_extra nd hn)
    (integral_extra_le nd hn)
  have hc := sel.censorProb_mul_le_duration (outgoingVolume nd) loss (cost nd)
    (H := stepCutoff n) rfl
  have h0 := (sel.normalized (outgoingVolume nd) loss (cost nd)).censorProb_mem_Icc.1
  exact ⟨step_vol nd hn, ae_step_cost_le nd hn, ic,
    sel.integrable_mass_mul_age _ _ _ (start_moment n).1 hi, integrable_step_volume nd hn hM,
    integrable_step_loss nd hn, integral_step_loss_le nd hn, integral_step_volume_le nd hn hM,
    hh.le, hcost.trans (add_le_add (censor_allowance hn h0 hc) le_rfl)⟩

end Percolation.Influence.HyperedgeClock

end

/-! ### A two-port comparison of the hyperedge clock -/

section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E]
  {G : Network V E} {a b : V} {n : ℝ} (nd : ClockNode (hyperedgeModel G a b n) G a b)

variable {z : Bool} {γ : ArmState (PortLabel V E) V E}

/-- The screen at a fixed age compares promotion by the random threshold multiplier. -/
theorem arm_screen (hn : 10 ^ 5 ≤ n) {b₀ : ℝ} (hb : 12 ≤ b₀) (hγ : 0 < nd.armDensity z γ)
    {l : ℝ} (hl : (timing n).active b₀ l) :
    let A := nd.armTest (timing n) (speed G a b nd.state.eqv) hThresh z γ
    let s := γ.search G nd.state true
    A.Screen s (prices n) (offsetLaw 1 (5 / 4)) (portTest G a b nd.state.eqv z γ.label) b₀ l := by
  intro A s
  have hb' : b₀ < l := hl.1
  have hr := multiplier_range (a := 1) (b := 5 / 4) zero_le_one le_rfl
    (show (10 : ℝ) ≤ l by linarith)
  exact
    { prob := isProbabilityMeasure_offsetLaw (by norm_num : (1 : ℝ) < 5 / 4)
      measurable := measurableSet_pass_section
        (measurableSet_portTest G a b nd.state.eqv z γ.label) l
      perm := fun ξ w v h => portTest_perm G a b nd.state.eqv z γ.label l ξ w v h
      bound := fun w => nd.armTest_event_le (timing n) (speed G a b nd.state.eqv) hThresh z γ w
      range := hr
      penalty := fun x _ => discount_mean n x
      discount_le := by
        filter_upwards [ae_offsetLaw 1 (5 / 4)] with ξ hξ x hx
        exact discount_bound (by change 0 < hW; norm_num [hW]) (by norm_num [prices])
          (by norm_num [prices, hAParam]) (by norm_num [prices, hC1Param])
          (by linarith [hξ.1]) x hx
      prefix_le := by
        filter_upwards [ae_offsetLaw 1 (5 / 4)] with ξ hξ W
        exact prices_le_prefixLikelihood n (by linarith) ⟨by linarith [hξ.1], hξ.2.le⟩ W
      pass := by
        filter_upwards [hr] with ξ hξ
        exact (selection nd hn).screen_pass hγ hThresh true (by norm_num [prices])
          (speed_stable G a b nd.state.eqv γ.label)
          (portTest G a b nd.state.eqv z γ.label) hb'.le hξ.1
          (fun W N hW hN lo rem => portTest_promoted nd hγ hξ.2 W N hW hN lo rem) }

/-- The screen payment is bounded by the affine observed score on each supported history. -/
theorem arm_price (hn : 10 ^ 5 ≤ n) {b₀ : ℝ} (hb : 12 ≤ b₀) (hγ : 0 < nd.armDensity z γ) :
    let A := nd.armTest (timing n) (speed G a b nd.state.eqv) hThresh z γ
    let s := γ.search G nd.state true
    A.Promotable s (prices n) b₀ ∧ (prices n).Valid A b₀ ∧ A.Credited (prices n) s.rate b₀ ∧
      ∀ l, (timing n).active b₀ l →
        A.Paid s (prices n) (miss G a b nd.state.eqv z γ.label) b₀ l := by
  intro A s
  have hsel := selection nd hn
  have hc : 0 ≤ (prices n).shift := by norm_num [prices]
  have hs := speed_stable G a b nd.state.eqv γ.label
  have hpos : 0 < hThresh := by norm_num [hThresh]
  have hb0 : 0 < b₀ := by linarith
  refine ⟨hsel.promotable hγ true hThresh hc hs b₀, prices_valid rfl rfl hb, ?_, ?_⟩
  · exact prices_credited hn rfl fun w hw hA =>
      (selected nd hn).regular_of_arm hγ hThresh w (fun r hr => hw r hr) hA
  · intro l hl
    exact ArmTest.Screen.paid (arm_screen nd hn hb hγ hl) (hsel.regular_armTest z γ hpos hb0)
      nd.rate_nonneg (measurable_prices_penalty n)

/-- The first and second arms cover the entire loss of speed. -/
theorem delay_control (hn : 10 ^ 5 ≤ n) :
    DelayControl nd (timing n) (speed G a b nd.state.eqv) hThresh true (prices n)
      (miss G a b nd.state.eqv) (9 / 10000) := by
  have hae : ∀ᵐ b₀ ∂(timing n).offset, b₀ ∈ Set.Ioo (12 : ℝ) 32 := ae_offsetLaw 12 32
  have : IsProbabilityMeasure (offsetLaw 1 (5 / 4 : ℝ)) :=
    isProbabilityMeasure_offsetLaw (by norm_num)
  refine
    { pos := by norm_num [hThresh]
      start := by
        filter_upwards [hae] with b₀ hb
        exact le_trans (by norm_num) (hThresh_start hb.1.le)
      theta := by norm_num
      tail := by
        intro H hH
        have hHc : stepCutoff n = H := Option.some.inj hH
        have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
        rw [← hHc, stepCutoff_def]
        change 3 * Real.log n ≤ 9 / 10000 * (3600 * Real.log n)
        linarith
      meas := measurable_prices_penalty n
      posPenalty := fun x hx => prices_penalty_nonneg n hx
      accept := measurableSet_prices_accepted n
      measMiss := fun z j =>
        measurable_missProb (offsetLaw 1 (5 / 4)) (measurableSet_portTest G a b nd.state.eqv z j)
      cover := ae_of_all _ fun _ j w _ _ l _ => cover_misses G a b nd.state.eqv j w l
      price := by
        filter_upwards [hae] with b₀ hb z γ hγ
        exact arm_price nd hn hb.1.le hγ }

end Percolation.Influence.HyperedgeClock

end

/-! ### The censored clock step -/

section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E]
  {G : Network V E} {a b : V} {n : ℝ} (nd : ClockNode (hyperedgeModel G a b n) G a b)

/-- The large-score cutoff gives the explicit error coefficient. -/
private theorem accepted_tail (hn : 10 ^ 5 ≤ n) :
    TailBound (timing n) (prices n) (2 * stepCutoff n / (n ^ 2) ^ 2) := by
  have hn0 : 0 < n := by linarith
  exact TailBound.censored (H := stepCutoff n) (R := n ^ 2) rfl (pow_pos hn0 2)
    (fun x hx => hx)

/-- Enlarge the operational estimate to the stated finite-window allowance. -/
private theorem delay_allowance {D J S : ℝ} (hn : 10 ^ 5 ≤ n) (hs : 0 ≤ S)
    (hd : D ≤ 380 + (365 / 10000 + 9 / 10000) * D +
      915 / 10000 * ((1052 / 1000 + 1 / 380) * D + J + Real.log 6) +
      2 * (2 * stepCutoff n / (n ^ 2) ^ 2) * (S + Real.log 2)) :
    D ≤ 380 + (365 / 10000 + 9 / 10000) * D +
      915 / 10000 * ((1052 / 1000 + 1 / 380) * D + J + Real.log 8) +
      4 * stepCutoff n * (2 * S + 2 * Real.log 2) / n ^ 4 := by
  have hlog : Real.log 6 ≤ Real.log 8 := Real.log_le_log (by norm_num) (by norm_num)
  have hL2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hH : 0 ≤ stepCutoff n := by
    unfold stepCutoff
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hmono : 915 / 10000 * ((1052 / 1000 + 1 / 380) * D + J + Real.log 6) ≤
      915 / 10000 * ((1052 / 1000 + 1 / 380) * D + J + Real.log 8) :=
    mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
  have hextra : 2 * (2 * stepCutoff n / (n ^ 2) ^ 2) * (S + Real.log 2) ≤
      4 * stepCutoff n * (2 * S + 2 * Real.log 2) / n ^ 4 := by
    rw [show (n ^ 2) ^ 2 = n ^ 4 by ring]
    have key : 0 ≤ stepCutoff n * (S + Real.log 2) / n ^ 4 :=
      div_nonneg (mul_nonneg hH (add_nonneg hs hL2)) (by positivity)
    have e1 : 2 * (2 * stepCutoff n / n ^ 4) * (S + Real.log 2) =
        4 * (stepCutoff n * (S + Real.log 2) / n ^ 4) := by ring
    have e2 : 4 * stepCutoff n * (2 * S + 2 * Real.log 2) / n ^ 4 =
        8 * (stepCutoff n * (S + Real.log 2) / n ^ 4) := by ring
    rw [e1, e2]
    linarith
  linarith

/-- The common one-step comparison applies at every nonstopping hyperedge node. -/
theorem stepBounds (hn : 10 ^ 5 ≤ n) (hM : stopThreshold n ≤ nd.state.totalRate) :
    StepBounds nd (step nd) := by
  have sel := selected nd hn
  have hi : nd.IntegrableOnset (timing n) (speed G a b nd.state.eqv) :=
    nd.integrableOnset_of_cut (H := stepCutoff n) rfl
  have hd := sel.arm_delay hi (delay_control nd hn) (accepted_tail hn)
    (by norm_num [prices]) (by norm_num [prices]) (outgoingVolume nd) loss (cost nd)
  exact ⟨sel.normalized (outgoingVolume nd) loss (cost nd), step_payments nd hn hM,
    delay_allowance hn nd.hbar_nonneg hd, step_outgoing nd hn⟩

omit [Fintype V] in
/-- The all-fair bound for arbitrary finite hyperedges. -/
theorem sum_influence_le_of_fair [Finite V] (G : Network V E) (a b : V) :
    ∑ e, influence (fun _ => 1 / 2) ({ω | G.conn ω a b}.indicator 1) e ≤
      Real.exp 60 * (Fintype.card E : ℝ) ^ (49975 / 100000 : ℝ) := by
  classical
  let := Fintype.ofFinite V
  exact sum_influence_le_of_stepBounds (P := step) fun hn m hM => stepBounds m hn hM

end Percolation.Influence.HyperedgeClock

end
