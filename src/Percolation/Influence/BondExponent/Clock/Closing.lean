/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.Clock.InitialNode
public import Percolation.Influence.BondExponent.Scalar.Lyapunov
public import Percolation.Influence.Clock.Step.Closing
public import Percolation.Influence.Clock.Step.Endpoint
public import Percolation.Influence.BondExponent.RankBill.OrdinaryBill
public import Percolation.Influence.Clock.Step.Integration
public import Percolation.Influence.Clock.Step.TickIntegral
public import Percolation.Influence.Clock.Step.CostBound
public import Percolation.Influence.Clock.Step.PassComparison
public import Percolation.Influence.Clock.Step.Delay

/-!
# Closing the bond clock by induction on the number of classes

A short observation either stops at small expected rank or strictly reduces the number of
classes. At a long observation the squared derivative and the loss pay both potentials
without recursion. The induction uses only the one-step estimates. See `GUIDE.md` §11.6.
-/

@[expose] public section

section

open BernoulliCube MeasureTheory ProbabilityTheory Real Percolation.Influence.Clock

namespace Percolation.Influence.BondExponent

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Network V E} {a b : V}

/-- Estimates required of one experiment above the rank threshold. The two alternatives
in `outgoing` describe continuation by rank and stopping with the derivative, respectively. -/
structure StepBounds (nd : ClockNode (bondModel G a b) G a b)
    (P : Experiment (PortLabel V E) E (Sample E)) : Prop where
  /-- Observation and history laws. -/
  normalized : P.Normalized nd
  /-- Ordinary rank and loss payments, and the cost of the starred observation. -/
  payments : P.Payments nd (expOpenRank G nd.state.eqv nd.state.rate) bC0 (1 / 1000) bL0
    (-1 - log (bAlpha * bW) + bAlpha * P.duration nd)
  /-- The operational delay is paid by the decrease of mean surprise. -/
  delay : P.duration nd ≤ bW + 315 / 10000 * P.duration nd +
    1017 / 10000 * ((1052 / 1000 + 1 / bW) * P.duration nd +
      (nd.hbar - P.remaining nd) + log 6)
  /-- The short-step decrease is needed only when the child is itself above threshold. -/
  outgoing : ∀ᵐ x ∂P.law,
    let s := nd.residual (P.obs x)
    let Z := expOpenRank G s.eqv s.rate
    let I := rateDeriv s.rate ({ω | (s.eqv ⊔ G.conn ω) a b}.indicator 1)
    (P.volume x = Z ∧ P.loss x = 0 ∧
      (bZStar ≤ Z → Nat.card (Quotient s.eqv) < Nat.card (Quotient nd.state.eqv))) ∨
      (P.volume x = I ^ 2 ∧ P.loss x = max (log I) 0)

private theorem rank_bound (hG : G.IsBond) (nd : ClockNode (bondModel G a b) G a b) :
    let Z := expOpenRank G nd.state.eqv nd.state.rate
    0 < Z ∧ (bondModel G a b).potF G nd.state nd.post ≤ log Z / 2 := by
  apply nd.potF_le_half_log
  rw [sum_intensity_eq_rateDeriv hG]
  exact rateDeriv_le_half_sqrt_expOpenRank hG _ nd.rate_nonneg _ _

private theorem small_rank (hG : G.IsBond) (nd : ClockNode (bondModel G a b) G a b)
    (hs : expOpenRank G nd.state.eqv nd.state.rate ≤ bZStar) :
    let F := (bondModel G a b).potF G nd.state nd.post
    bondLyapCF * F + (F - log (expOpenRank G nd.state.eqv nd.state.rate) / 2) ≤
      bondLyapCF * 20000 + bondLyapCH * nd.hbar := by
  obtain ⟨hz, hf⟩ := rank_bound hG nd
  have hl := log_le_log hz hs
  rw [bZStar, log_exp] at hl
  dsimp only [bondLyapCF, bondLyapCH]
  linarith only [hf, hl, nd.hbar_nonneg]

private theorem derivative_stop {F I H : ℝ} (hF : F ≤ log I) (hH : 0 ≤ H) :
    bondLyapCF * (F - max (log I) 0) + (F - log (I ^ 2) / 2) ≤
      bondLyapCF * 20000 + bondLyapCH * H := by
  rw [log_pow, Nat.cast_ofNat, bondLyapCF, bondLyapCH]
  linarith only [hF, hH, le_max_left (log I) 0]

private theorem step_drift {F V D H R : ℝ} (hr : R ≤ H)
    (hd : D ≤ bW + 315 / 10000 * D +
      1017 / 10000 * ((1052 / 1000 + 1 / bW) * D + (H - R) + log 6)) :
    let K := -1 - log (bAlpha * bW) + bAlpha * D
    bondLyapPsi F V H ≤
      bondLyapPsi (F - bL0 - D - K - 1 / 1000 / 2) (V - K - log bC0 / 2) R := by
  intro K
  apply bond_lyapPsi_step_algebra (sub_nonneg.mpr hr) _ _ rfl hd
  · unfold K bL0; linarith only
  · unfold K; exact le_of_eq (by ring)

variable {P : ClockNode (bondModel G a b) G a b → Experiment (PortLabel V E) E (Sample E)}

private theorem rank_induction (hG : G.IsBond)
    (step : ∀ nd, bZStar ≤ expOpenRank G nd.state.eqv nd.state.rate → StepBounds nd (P nd))
    (nd : ClockNode (bondModel G a b) G a b) :
    let F := (bondModel G a b).potF G nd.state nd.post
    bondLyapCF * F + (F - log (expOpenRank G nd.state.eqv nd.state.rate) / 2) ≤
      bondLyapCF * 20000 + bondLyapCH * nd.hbar := by
  induction nd using (measure fun m : ClockNode (bondModel G a b) G a b =>
      Nat.card (Quotient m.state.eqv)).wf.induction with
  | h nd ih =>
    rcases lt_or_ge (expOpenRank G nd.state.eqv nd.state.rate) bZStar with hs | hs
    · exact small_rank hG nd hs.le
    have h := step nd hs
    have hc : 0 ≤ bondLyapCF := by unfold bondLyapCF; positivity
    have hb : 0 ≤ bondLyapCH := by unfold bondLyapCH; positivity
    refine sub_le_iff_le_add.mp ((step_drift h.normalized.remaining_le h.delay).trans
      (sub_le_iff_le_add.mpr ?_))
    refine h.normalized.propagate h.payments (rank_bound hG nd).1
      (by unfold bC0; positivity) hc hb ?_
    filter_upwards [h.outgoing] with x hx ha hm
    let m := ha.node hm
    rcases hx with ⟨hv, hl, hdec⟩ | ⟨hv, hl⟩
    · simp only [hl, sub_zero, hv]
      rcases lt_or_ge (expOpenRank G m.state.eqv m.state.rate) bZStar with hm' | hm'
      · exact small_rank hG m hm'.le
      exact ih m (hdec hm')
    · rw [hv, hl]
      have hf := m.potF_le_log_sum
      rw [sum_intensity_eq_rateDeriv hG] at hf
      exact derivative_stop hf m.hbar_nonneg

/-- The bond step estimates imply the power bound for a network of entirely fair bonds. -/
theorem sum_influence_le_of_stepBounds (hG : G.IsBond)
    (step : ∀ nd, bZStar ≤ expOpenRank G nd.state.eqv nd.state.rate → StepBounds nd (P nd)) :
    ∑ e, influence (fun _ => 1 / 2) ({ω | G.conn ω a b}.indicator 1) e ≤
      exp 58 * (Fintype.card E : ℝ) ^ (499 / 1000 : ℝ) := by
  apply sum_influence_le_of_log_rateDeriv_le
  intro hm I hI
  obtain ⟨nd, hs, hf, hh⟩ := exists_initial_bondNode hG a b hm hI
  have hz := (rank_bound hG nd).1
  have hl := expOpenRank_le_totalRate hG nd.state.eqv nd.rate_nonneg
  have hsum : (∑ e, nd.state.rate e) ≤ (Fintype.card E : ℝ) := by
    rw [hs]; exact sum_log_two_le_card E
  have hψ := rank_induction hG step nd
  dsimp only at hψ
  rw [hf] at hψ
  refine (bond_lyapPsi_closing (by exact_mod_cast hm) hz (hl.trans hsum) hh ?_).trans_eq ?_
  · rw [bondLyapPsi_apply, one_div, inv_mul_eq_div]
    exact sub_le_iff_le_add.mpr hψ
  · ring

end Percolation.Influence.BondExponent

end

/-! ### Ordinary payments and volume estimates -/

section

open BernoulliCube MeasureTheory ProbabilityTheory Set Percolation.Influence.Clock
open Real (exp exp_pos exp_zero log)
open scoped ENNReal

namespace Percolation.Influence.BondExponent

universe u v

variable {V : Type u} {E : Type v} [Fintype E]

/-- Pass from a nonnegative sample payment to its ordinary age integral. The placement
bound may depend on the age; only the mean against the age density must be integrable. -/
private theorem ordinary_payment {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (f : ℝ → Placement E → ℝ)
    (hm : Measurable fun x : Sample E => f x.1.age x.2) (hn : ∀ L p, 0 ≤ f L p)
    (hb : ∀ L, 0 ≤ L → ∃ C, ∀ p, f L p ≤ C)
    (hi : IntegrableOn (fun L => bDens L * markedPoissonExp r (fun m π _ u => f L ⟨m, π, u⟩))
      (Ioi bL0)) :
    Integrable (fun x : Sample E => f x.1.age x.2) (timing.law r) ∧
      (∫ x, f x.1.age x.2 ∂timing.law r) =
        ∫ L in Ioi bL0, bDens L * markedPoissonExp r (fun m π _ u => f L ⟨m, π, u⟩) := by
  have := isProbabilityMeasure_placementLaw hr
  let g := fun L => bDens L * markedPoissonExp r (fun m π _ u => f L ⟨m, π, u⟩)
  have hg (L) : 0 ≤ g L := mul_nonneg (bDens_nonneg L)
    (markedPoissonExp_nonneg hr fun _ _ _ _ => hn L _)
  have hf (d : ℝ) (hd : 0 < d) : Integrable (f (bL0 + d)) (placementLaw r) := by
    obtain ⟨C, hC⟩ := hb (bL0 + d) (add_nonneg (by unfold bL0; positivity) hd.le)
    refine integrable_placementLaw_of_bounded hr (C := C)
      (hm.comp (measurable_prodMk_left (x := (bL0, d, false)))) ?_
    exact ae_of_all _ fun p => (abs_of_nonneg (hn _ p)).trans_le (hC p)
  have hshift := ((measurePreserving_add_left volume bL0).restrict_preimage
    (measurableSet_Ioi (a := bL0))).lintegral_comp_emb (measurableEmbedding_addLeft bL0)
      (fun L => ENNReal.ofReal (g L))
  rw [preimage_const_add_Ioi, sub_self] at hshift
  have h : (∫⁻ x, ENNReal.ofReal (f x.1.age x.2) ∂timing.law r) =
      ENNReal.ofReal (∫ L in Ioi bL0, g L) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hg), ← hshift]
    change (∫⁻ x, ENNReal.ofReal (f x.1.age x.2)
      ∂(tickLaw (Measure.dirac bL0) bAlpha none).prod (placementLaw r)) = _
    rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable,
      lintegral_tickLaw_none hm.ennreal_ofReal.lintegral_prod_right', lintegral_dirac]
    refine setLIntegral_congr_fun measurableSet_Ioi fun d hd => ?_
    change ENNReal.ofReal (bAlpha * exp (-bAlpha * d)) *
      (∫⁻ p, ENNReal.ofReal (f (bL0 + d) p) ∂placementLaw r) = ENNReal.ofReal (g (bL0 + d))
    rw [← ofReal_integral_eq_lintegral_ofReal (hf d hd) (ae_of_all _ (hn _)),
      integral_placementLaw hr (hf d hd)]
    unfold g
    rw [ENNReal.ofReal_mul (bDens_nonneg _), bDens_apply, add_sub_cancel_left]
  have h₀ : 0 ≤ᵐ[timing.law r] fun x => f x.1.age x.2 := ae_of_all _ fun _ => hn _ _
  refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal h₀).mpr
    (h.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h₀ hm.aestronglyMeasurable, h,
    ENNReal.toReal_ofReal (integral_nonneg hg)]

variable [Fintype V] [DecidableEq V] [DecidableEq E] {G : Network V E} {a b : V}
  (nd : ClockNode (bondModel G a b) G a b)

/-- The outgoing volume is nonnegative and strictly positive on the selected support. -/
theorem ae_step_vol (hG : G.IsBond) :
    ∀ᵐ x ∂(step nd).law, 0 ≤ (step nd).volume x ∧
      (0 < nd.mass ((step nd).obs x) → 0 < (step nd).volume x) :=
  (selected nd hG).admissible.mono fun x hx =>
    ⟨step_volume_nonneg nd x, step_volume_pos nd hG hx⟩

/-- Almost surely every contributing label pays at most the age plus its extra cost. -/
theorem ae_step_cost_le :
    ∀ᵐ x ∂(step nd).law, ∀ j, 0 < nd.labelMass ((step nd).obs x) j →
      log (((step nd).obs x).factor j / ((step nd).obs x).exposure.keep
        ((bondModel G a b).edge j)) ≤ (step nd).age x + (step nd).cost x j := by
  filter_upwards [timing.ae_law nd.rate_nonneg] with x hx
  have hw : 0 < x.1.2.1 ∧ x.1.2.2 = false := hx.1
  exact step_cost_le nd hw.2

/-- The short continuation and the long stop give the two alternatives of the induction. -/
theorem ae_step_outgoing :
    ∀ᵐ x ∂(step nd).law,
      let s := nd.residual ((step nd).obs x)
      let Z := expOpenRank G s.eqv s.rate
      let I := rateDeriv s.rate ({ω | (s.eqv ⊔ G.conn ω) a b}.indicator 1)
      ((step nd).volume x = Z ∧ (step nd).loss x = 0 ∧
        (bZStar ≤ Z → Nat.card (Quotient s.eqv) < Nat.card (Quotient nd.state.eqv))) ∨
        ((step nd).volume x = I ^ 2 ∧ (step nd).loss x = max (log I) 0) :=
  ae_of_all _ (step_outgoing nd)

private theorem volume_payment :
    Integrable (fun x => exp (2 * (step nd).age x) * (step nd).volume x /
      expOpenRank G nd.state.eqv nd.state.rate) (step nd).law ∧
    (∫ x, exp (2 * (step nd).age x) * (step nd).volume x /
      expOpenRank G nd.state.eqv nd.state.rate ∂(step nd).law) =
    ∫ L in Ioi bL0, bDens L * markedPoissonExp nd.state.rate (fun _ π _ u =>
      exp (2 * L) * bondOutVol G nd.state.eqv nd.state.rate a b L π u /
        expOpenRank G nd.state.eqv nd.state.rate) := by
  let Z := expOpenRank G nd.state.eqv nd.state.rate
  have hZ : 0 ≤ Z := expOpenRank_nonneg G nd.state.eqv nd.rate_nonneg
  refine ordinary_payment nd.rate_nonneg (fun L p =>
    exp (2 * L) * bondOutVol G nd.state.eqv nd.state.rate a b L p.2.1 p.2.2 / Z)
    (((measurable_const.mul (Tick.measurable_age.comp measurable_fst)).exp.mul
      (measurable_step_volume nd)).div_const Z) (fun L p => div_nonneg
        (mul_nonneg (exp_pos _).le (bondOutVol_nonneg G nd.state.eqv a b p.2.1 p.2.2
          nd.rate_nonneg L)) hZ) ?_
    (integrableOn_bond_ordinary_bill G nd.state.eqv a b nd.rate_nonneg bL0)
  intro L hL
  refine ⟨exp (2 * L) * max (Fintype.card V : ℝ) ((∑ e, nd.state.rate e) ^ 2) / Z, fun p =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) hZ⟩
  rw [bondOutVol_def]
  split
  · refine le_max_of_le_left ?_
    have hr (e) : 0 ≤ (bondNextState G nd.state.eqv nd.state.rate a b L p.2.1 p.2.2).2 e :=
      mul_nonneg (bondFreezeTime_nonneg ..) (nd.rate_nonneg e)
    exact bernExp_le_of_bernWeight_ne_zero (isBias_rateBias hr) fun ω _ =>
      Nat.cast_le.mpr (openRank_le_card G _ ω)
  · exact le_max_of_le_right (pow_le_pow_left₀
      (bondChildDeriv_nonneg G nd.state.eqv a b p.2.1 p.2.2 nd.rate_nonneg L)
      (bondChildDeriv_le_sum G nd.state.eqv a b p.2.1 p.2.2 nd.rate_nonneg hL) 2)

private theorem loss_payment :
    Integrable (fun x => exp (2 * (step nd).loss x)) (step nd).law ∧
    (∫ x, exp (2 * (step nd).loss x) ∂(step nd).law) =
    ∫ L in Ioi bL0, bDens L * markedPoissonExp nd.state.rate (fun _ π _ u =>
      exp (if bondLongCutoff (expOpenRank G nd.state.eqv nd.state.rate) < L then
        2 * max (log (bondChildDeriv G nd.state.eqv nd.state.rate a b L π u)) 0 else 0)) := by
  let C := bondLongCutoff (expOpenRank G nd.state.eqv nd.state.rate)
  let f := fun L (p : Placement E) => exp (if C < L then
    2 * max (log (bondChildDeriv G nd.state.eqv nd.state.rate a b L p.2.1 p.2.2)) 0 else 0)
  have he : (fun x => exp (2 * (step nd).loss x)) = fun x : Sample E => f x.1.age x.2 := by
    funext x
    change exp (2 * loss nd x) = _
    rw [loss_apply, mul_ite, mul_zero]
  have hm : Measurable fun x : Sample E => f x.1.age x.2 := by
    rw [← he]
    exact (measurable_const.mul (measurable_step_loss nd)).exp
  rw [he]
  refine ordinary_payment nd.rate_nonneg f hm (fun _ _ => (exp_pos _).le) ?_
    (integrableOn_bond_long_moment G nd.state.eqv a b nd.rate_nonneg bL0)
  intro L hL
  refine ⟨1 + (∑ e, nd.state.rate e) ^ 2, fun p => ?_⟩
  unfold f
  split
  · have hI := bondChildDeriv_nonneg G nd.state.eqv a b p.2.1 p.2.2 nd.rate_nonneg L
    exact (exp_two_mul_max_log_le hI).trans (add_le_add_right (pow_le_pow_left₀ hI
      (bondChildDeriv_le_sum G nd.state.eqv a b p.2.1 p.2.2 nd.rate_nonneg hL) 2) _)
  · rw [exp_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- The normalized ordinary volume payment is integrable without a rank threshold. -/
theorem integrable_step_volume_payment :
    Integrable (fun x => exp (2 * (step nd).age x) * (step nd).volume x /
      expOpenRank G nd.state.eqv nd.state.rate) (step nd).law :=
  (volume_payment nd).1

/-- The exponential loss payment is integrable without a rank threshold. -/
theorem integrable_step_loss_payment :
    Integrable (fun x => exp (2 * (step nd).loss x)) (step nd).law :=
  (loss_payment nd).1

/-- The mean normalized volume is at most `bC0` at every continuing bond node. -/
theorem step_volume_le (hCross : CrossingRateSecondMomentZero.{u, v}) (hG : G.IsBond)
    (hZ : bZStar ≤ expOpenRank G nd.state.eqv nd.state.rate) :
    (∫ x, exp (2 * (step nd).age x) * (step nd).volume x /
      expOpenRank G nd.state.eqv nd.state.rate ∂(step nd).law) ≤ bC0 :=
  (volume_payment nd).2.trans_le
    (bond_ordinary_bill_le hCross hG nd.state.eqv a b nd.rate_nonneg hZ)

/-- The mean exponential loss exceeds one by at most one thousandth. -/
theorem step_loss_le (hCross : CrossingRateSecondMomentZero.{u, v}) (hG : G.IsBond)
    (hZ : bZStar ≤ expOpenRank G nd.state.eqv nd.state.rate) :
    (∫ x, exp (2 * (step nd).loss x) ∂(step nd).law) ≤ 1 + 1 / 1000 := by
  rw [(loss_payment nd).2]
  exact (bond_long_moment_le hCross hG nd.state.eqv a b nd.rate_nonneg hZ).trans (by norm_num)

end Percolation.Influence.BondExponent

end

/-! ### Uncensored age and cost identities -/

section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.BondExponent

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Network V E} {a b : V} (nd : ClockNode (bondModel G a b) G a b)

/-- The sum of negative log marks supplies a finite onset for each selected label. -/
theorem integrableOnset (hG : G.IsBond) :
    nd.IntegrableOnset timing (speed G a b nd.state.eqv) := by
  intro j _
  refine ⟨onset, integrable_onset nd.rate_nonneg, ?_⟩
  filter_upwards [ae_placementLaw_word nd.rate_nonneg] with p hp
  refine ⟨onset_nonneg p, fun hne => ?_⟩
  obtain ⟨-, hev⟩ := (nd.labelTest_ne_zero_iff j p.word).mp hne
  have hb : (0 : ℝ) ≤ bL0 := by norm_num [bL0]
  have hpos : ∀ q ∈ p.word, 0 < q.2 := fun q hq => (hp q hq).1.1
  change ∀ᵐ r ∂Measure.dirac bL0, ∀ l ≥ r + onset p, speed G a b nd.state.eqv j p.word l = 1
  rw [ae_dirac_eq, Filter.eventually_pure]
  intro l hl
  exact speed_eq_one_of_onset_le hG hpos hev (le_trans (le_add_of_nonneg_left hb) hl)

/-- Bond clock log charges equal the common formula with no terminal penalty. -/
private theorem cost_eq_on_support :
    ∀ᵐ x ∂timing.law nd.state.rate, ∀ j,
      cost nd x j = timing.alpha * x.1.2.1 -
        spent (speed G a b nd.state.eqv j) x.2.word x.1.1 x.1.age / timing.budget -
        (if x.1.2.2 then 0 else Real.log (timing.alpha * timing.budget)) + 0 := by
  filter_upwards [timing.ae_law nd.rate_nonneg] with x hx j
  have hw : InWindow none x.1 := hx.1
  have hf : x.1.2.2 = false := hw.2
  simp only [cost_apply, timing_def, hf, Bool.false_eq_true, ↓reduceIte, add_zero]

/-- The start is deterministic, and thus integrable with mean `bL0`. -/
private theorem start_moment :
    Integrable (fun r => r) timing.offset ∧ (∫ r, r ∂timing.offset) = bL0 := by
  change Integrable (fun r : ℝ => r) (Measure.dirac bL0) ∧ (∫ r, r ∂Measure.dirac bL0) = bL0
  have hfin : ‖bL0‖ₑ < ⊤ := by norm_num [bL0]
  exact ⟨integrable_dirac hfin, integral_dirac (fun r : ℝ => r) bL0⟩

/-- The uncensored reference experiment satisfies both ordinary payments and the cost bound. -/
theorem step_payments (hCross : CrossingRateSecondMomentZero.{u, v}) (hG : G.IsBond)
    (hZ : bZStar ≤ expOpenRank G nd.state.eqv nd.state.rate) :
    (step nd).Payments nd (expOpenRank G nd.state.eqv nd.state.rate) bC0 (1 / 1000) bL0
      (-1 - Real.log (bAlpha * bW) + bAlpha * (step nd).duration nd) := by
  have sel := selected nd hG
  have hi := integrableOnset nd hG
  have hh := sel.integral_mass_mul_age (outgoingVolume nd) (loss nd) (cost nd) start_moment.1 hi
  rw [start_moment.2] at hh
  have hc := experiment_censorProb_eq_zero (t := timing) nd (speed G a b nd.state.eqv)
    (outgoingVolume nd) (loss nd) (cost nd) rfl
  obtain ⟨ic, hcost⟩ := sel.cost_bound (outgoingVolume nd) (loss nd) (cost nd)
    (extra := fun _ _ => 0) hi (cost_eq_on_support nd)
    (fun _ => by simp) (B := 0) (by simp)
  rw [hc, mul_zero, add_zero, add_zero] at hcost
  exact ⟨ae_step_vol nd hG, ae_step_cost_le nd, ic,
    sel.integrable_mass_mul_age _ _ _ start_moment.1 hi, integrable_step_volume_payment nd,
    integrable_step_loss_payment nd, step_loss_le nd hCross hG hZ, step_volume_le nd hCross hG hZ,
    hh.le, hcost⟩

end Percolation.Influence.BondExponent

end

/-! ### A two-port comparison of the bond clock -/

section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.BondExponent

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Network V E} {a b : V} (nd : ClockNode (bondModel G a b) G a b)

variable {z : Bool} {γ : ArmState (PortLabel V E) V E}

/-- The screen at a fixed age compares promotion by the random threshold multiplier. -/
theorem arm_screen (hG : G.IsBond) (hγ : 0 < nd.armDensity z γ)
    {l : ℝ} (hl : timing.active bL0 l) :
    let A := nd.armTest timing (speed G a b nd.state.eqv) bThresh z γ
    let s := γ.search G nd.state false
    A.Screen s prices (offsetLaw 0 1) (portTest G a b nd.state.eqv z γ.label) bL0 l := by
  intro A s
  have hbl : bL0 ≤ l := hl.1.le
  have hl10 : (10 : ℝ) ≤ l := by
    have h := hl.1
    unfold bL0 at h
    linarith
  have hsel := selection nd hG
  have hs : SpeedStable (speed G a b nd.state.eqv γ.label) prices.shift :=
    speed_stable G a b nd.state.eqv γ.label
  have hc : (0 : ℝ) ≤ prices.shift := by norm_num [prices_def]
  have hrange := multiplier_range (le_refl (0 : ℝ)) (by norm_num : (1 : ℝ) ≤ 5 / 4) hl10
  refine
    { prob := isProbabilityMeasure_offsetLaw zero_lt_one
      measurable :=
        measurableSet_pass_section (measurableSet_portTest G a b nd.state.eqv z γ.label) l
      perm := fun ξ w w' hp => portTest_perm G a b nd.state.eqv z γ.label l ξ w w' hp
      bound := fun w => nd.armTest_event_le timing (speed G a b nd.state.eqv) bThresh z γ w
      range := hrange
      penalty := fun x _ => discount_mean x
      discount_le := (ae_offsetLaw 0 1).mono fun ξ hξ x hx => discount_le_one hξ.1.le x hx
      prefix_le := (ae_offsetLaw 0 1).mono fun ξ hξ W =>
        prices_prefixLikelihood hbl hξ.1.le hξ.2.le W
      pass := by
        filter_upwards [hrange] with ξ hr
        exact hsel.screen_pass hγ bThresh false hc hs (portTest G a b nd.state.eqv z γ.label)
          hbl hr.1 (fun W N hW hN lo rem => portTest_promoted nd hγ hr.2 W N hW hN lo rem) }

/-- The screen payment is bounded by the affine observed score on each supported history. -/
theorem arm_price (hG : G.IsBond) (hγ : 0 < nd.armDensity z γ) :
    let A := nd.armTest timing (speed G a b nd.state.eqv) bThresh z γ
    let s := γ.search G nd.state false
    A.Promotable s prices bL0 ∧ prices.Valid A bL0 ∧ A.Credited prices s.rate bL0 ∧
      ∀ l, timing.active bL0 l → A.Paid s prices (miss G a b nd.state.eqv z γ.label) bL0 l := by
  intro A s
  have hsel := selection nd hG
  have hs : SpeedStable (speed G a b nd.state.eqv γ.label) prices.shift :=
    speed_stable G a b nd.state.eqv γ.label
  have hc : (0 : ℝ) ≤ prices.shift := by norm_num [prices_def]
  refine ⟨hsel.promotable hγ false bThresh hc hs bL0, prices_valid rfl rfl,
    prices_credited rfl fun w hw hA => (selected nd hG).regular_of_arm hγ bThresh w hw hA,
    fun l hl => ?_⟩
  have hS := arm_screen nd hG hγ hl
  exact ArmTest.Screen.paid hS
    (hsel.regular_armTest z γ (by norm_num [bThresh]) (by norm_num [bL0]))
    (fun e => nd.rate_nonneg e) measurable_prices_penalty

/-- The first and second arms cover the entire loss of speed. -/
theorem delay_control (hG : G.IsBond) :
    DelayControl nd timing (speed G a b nd.state.eqv) bThresh false prices
      (miss G a b nd.state.eqv) 0 := by
  have hoff : timing.offset = Measure.dirac bL0 := rfl
  have hacc : {x | prices.accepted x} = Set.univ :=
    Set.ext fun x => ⟨fun _ => trivial, fun _ => prices_accepted x⟩
  refine
    { pos := by norm_num [bThresh]
      start := by
        rw [hoff, ae_dirac_eq, Filter.eventually_pure]
        exact le_trans (by norm_num) threshIdx_bL0
      theta := le_refl 0
      tail := fun H _ => by simp [prices_def]
      meas := measurable_prices_penalty
      posPenalty := fun x hx => prices_penalty_nonneg x hx
      accept := by
        rw [hacc]
        exact MeasurableSet.univ
      measMiss := fun z j => by
        have := isProbabilityMeasure_offsetLaw (zero_lt_one : (0 : ℝ) < 1)
        exact measurable_missProb (offsetLaw 0 1) (measurableSet_portTest G a b nd.state.eqv z j)
      cover := by
        rw [hoff, ae_dirac_eq, Filter.eventually_pure]
        intro j w _ hj l _
        exact cover_misses G a b nd.state.eqv hG j w hj l
      price := by
        rw [hoff, ae_dirac_eq, Filter.eventually_pure]
        intro z γ hγ
        exact arm_price nd hG hγ }

end Percolation.Influence.BondExponent

end

/-! ### The uncensored clock step -/

section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.BondExponent

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Network V E} {a b : V} (nd : ClockNode (bondModel G a b) G a b)

/-- All positive scores are admissible for the bond clock. -/
private theorem accepted_tail : TailBound timing prices 0 :=
  TailBound.full prices_accepted

/-- In the absence of censoring there is no terminal time or tail correction. -/
private theorem delay_allowance {D J S : ℝ}
    (hd : D ≤ timing.budget + (prices.intercept + 0) * D + prices.slope *
      ((1052 / 1000 + 1 / timing.budget) * D + J + Real.log 6) + 2 * 0 * (S + Real.log 2)) :
    D ≤ bW + 315 / 10000 * D + 1017 / 10000 * ((1052 / 1000 + 1 / bW) * D + J + Real.log 6) := by
  simp only [mul_zero, zero_mul, add_zero] at hd
  exact hd

/-- The bond node satisfies the one-step estimates whenever the rank exceeds the cutoff. -/
theorem stepBounds (hCross : CrossingRateSecondMomentZero.{u, v}) (hG : G.IsBond)
    (hZ : bZStar ≤ expOpenRank G nd.state.eqv nd.state.rate) : StepBounds nd (step nd) := by
  have sel := selected nd hG
  have hd := sel.arm_delay (integrableOnset nd hG) (delay_control nd hG) accepted_tail
    (by norm_num [prices]) (by norm_num [prices]) (outgoingVolume nd) (loss nd) (cost nd)
  exact ⟨sel.normalized (outgoingVolume nd) (loss nd) (cost nd), step_payments nd hCross hG hZ,
    delay_allowance hd, ae_step_outgoing nd⟩

omit [Fintype V] [DecidableEq V] in
/-- An all-fair bond estimate with a finite prefactor, before iterated substitution. -/
theorem sum_influence_le_of_fair [Finite V]
    (hCross : CrossingRateSecondMomentZero.{u, v})
    (hG : G.IsBond) (a b : V) :
    ∑ e, influence (fun _ => 1 / 2) ({ω | G.conn ω a b}.indicator 1) e ≤
      Real.exp 58 * (Fintype.card E : ℝ) ^ (499 / 1000 : ℝ) := by
  classical
  let := Fintype.ofFinite V
  exact sum_influence_le_of_stepBounds (P := step) hG fun m hZ => stepBounds m hCross hG hZ

end Percolation.Influence.BondExponent

end
