/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Ordinary.MarkElimination
public import Percolation.Influence.HyperedgeClock.Ordinary.ThresholdCharge

/-!
# The differential inequality for the ordinary bill

Differentiate the charge lost by thinning, with both charges evaluated at the moving
threshold. The density and its derivative are replaced by their upper envelopes only
after taking the positive part of the count correction. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open Percolation.Influence.Clock

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [Fintype E] [DecidableEq E]
variable (G : Network V E) (a b : V) (s : ClockState V E)

/-- Normalized full charge minus disclosed charge at the ordinary age threshold. -/
noncomputable def ordinaryChargeGap (L : ℝ) : ℝ :=
  chargeG G a b s 0 (hThresh ^ 2 * Real.exp (2 * L)) -
    chargeG G a b s (Real.exp (-L)) (hThresh ^ 2 * Real.exp (2 * L))

/-- The two intensities in the ordinary charge gap. -/
theorem ordinaryChargeGap_apply (L : ℝ) : ordinaryChargeGap G a b s L =
    chargeG G a b s 0 (hThresh ^ 2 * Real.exp (2 * L)) -
      chargeG G a b s (Real.exp (-L)) (hThresh ^ 2 * Real.exp (2 * L)) := rfl

private noncomputable def countCorrection (L : ℝ) : ℝ :=
  max (largeCountN G a b s (Real.exp (-L)) (hThresh ^ 2 * Real.exp (2 * L)) -
    largeCountN G a b s 0 (hThresh ^ 2 * Real.exp (2 * L)) + 1) 0

/-- Upper integrand after removing the derivative of the density-weighted charge gap. -/
noncomputable def ordinaryIBPBound (L : ℝ) : ℝ :=
  hDens L * ((5 / 100 : ℝ) / hThresh ^ 2 * ordinaryChargeGap G a b s L +
    2 / (s.totalRate * Real.exp (-2 * L)) *
      max (largeCountN G a b s (Real.exp (-L)) (hThresh ^ 2 * Real.exp (2 * L)) -
        largeCountN G a b s 0 (hThresh ^ 2 * Real.exp (2 * L)) + 1) 0)

/-- Expansion in terms of the charge gap and the two expected large-component counts. -/
theorem ordinaryIBPBound_apply (L : ℝ) : ordinaryIBPBound G a b s L =
    hDens L * ((5 / 100 : ℝ) / hThresh ^ 2 * ordinaryChargeGap G a b s L +
      2 / (s.totalRate * Real.exp (-2 * L)) *
        max (largeCountN G a b s (Real.exp (-L)) (hThresh ^ 2 * Real.exp (2 * L)) -
          largeCountN G a b s 0 (hThresh ^ 2 * Real.exp (2 * L)) + 1) 0) := rfl

private theorem thresh_sq_pos : 0 < hThresh ^ 2 := by norm_num [hThresh]

private theorem fraction_mem {L : ℝ} (hL : 12 ≤ L) : Real.exp (-L) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_trans (by norm_num) hL))⟩

/-- The full charge dominates the disclosed charge at every ordinary age. -/
theorem ordinaryChargeGap_nonneg (hs : ∀ e, 0 ≤ s.rate e) (hM : 0 < s.totalRate)
    {L : ℝ} (hL : 12 ≤ L) : 0 ≤ ordinaryChargeGap G a b s L :=
  sub_nonneg.mpr (antitoneOn_chargeG G a b s hs hM (by positivity)
    zero_le_one (fraction_mem hL).2 (fraction_mem hL).1)

/-- The gap extends continuously through all integer mass thresholds. -/
theorem continuousOn_ordinaryChargeGap (hs : ∀ e, 0 ≤ s.rate e) (B : ℝ) :
    ContinuousOn (ordinaryChargeGap G a b s) (Set.Icc 12 B) := by
  let S := fun L => hThresh ^ 2 * Real.exp (2 * L)
  have hS : Continuous S := by unfold S; fun_prop
  have h0 : 0 ≤ S B := by unfold S; positivity
  have hb : ∀ L ∈ Set.Icc 12 B, S L ∈ Set.Icc 0 (S B) := by
    intro L hL
    unfold S
    exact ⟨by positivity, mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL.2 (by norm_num))) (sq_nonneg _)⟩
  exact (continuousOn_chargeG G a b s hs h0 continuousOn_const hS.continuousOn
    (fun _ _ => ⟨le_rfl, zero_le_one⟩) hb).sub
    (continuousOn_chargeG G a b s hs h0 (t := fun L => Real.exp (-L)) (by fun_prop)
      hS.continuousOn (fun _ hL => fraction_mem hL.1) hb)

private theorem integrableOn_countCorrection (hs : ∀ e, 0 ≤ s.rate e) (B : ℝ) :
    IntegrableOn (countCorrection G a b s) (Set.Icc 12 B) := by
  have hm : Measurable (countCorrection G a b s) := by
    unfold countCorrection
    refine Measurable.max (Measurable.add (Measurable.sub ?_ ?_) measurable_const) measurable_const
    · exact measurable_largeCountN G a b s (by fun_prop) (by fun_prop)
    · exact measurable_largeCountN G a b s measurable_const (by fun_prop)
  refine Integrable.of_mem_Icc 0 (s.totalRate + 1) hm.aemeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
  have ht := largeCountN_bounds G a b s hs (fraction_mem hL.1) (hThresh ^ 2 * Real.exp (2 * L))
  have hf := largeCountN_bounds G a b s hs ⟨le_rfl, zero_le_one⟩ (hThresh ^ 2 * Real.exp (2 * L))
  exact ⟨le_max_right _ _, max_le (add_le_add_left ((sub_le_self _ hf.1).trans ht.2) _)
    (add_nonneg (ht.1.trans ht.2) zero_le_one)⟩

/-- Both terms of the upper integrand are integrable on each ordinary age interval. -/
theorem integrableOn_ordinaryIBPBound (hs : ∀ e, 0 ≤ s.rate e) (hM : 0 < s.totalRate)
    (B : ℝ) : IntegrableOn (ordinaryIBPBound G a b s) (Set.Icc 12 B) := by
  have hd : Continuous hDens := by unfold hDens; fun_prop
  have hw : Continuous (fun L : ℝ => 2 / (s.totalRate * Real.exp (-2 * L))) :=
    continuous_const.div (by fun_prop) fun _ => (mul_pos hM (Real.exp_pos _)).ne'
  exact IntegrableOn.continuousOn_mul hd.continuousOn
    (((continuousOn_const.mul (continuousOn_ordinaryChargeGap G a b s hs B)).integrableOn_Icc).add
      (IntegrableOn.continuousOn_mul hw.continuousOn
        (integrableOn_countCorrection G a b s hs B) isCompact_Icc)) isCompact_Icc

/-! ### Fixed-age inequality before multiplication by the density -/

private theorem threshold_deriv (L : ℝ) :
    HasDerivAt (fun x => hThresh ^ 2 * Real.exp (2 * x))
      (2 * (hThresh ^ 2 * Real.exp (2 * L))) L := by
  have h := (((hasDerivAt_id' L).const_mul 2).exp).const_mul (hThresh ^ 2)
  rwa [mul_one, ← mul_assoc, mul_comm _ (2 : ℝ)] at h

private theorem fraction_deriv (L : ℝ) :
    HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-L)) L := by
  simpa only [Pi.neg_apply, mul_neg, mul_one] using (hasDerivAt_id' L).neg.exp

private theorem insertion_bill_le {c M L d Q : ℝ}
    (h : 1 / M * (c * Real.exp (2 * L) * Q) ≤ d) :
    c * (Real.exp L / M * Q) ≤ d * Real.exp (-L) := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
  rw [two_mul, Real.exp_add, Real.exp_neg]
  field_simp

private theorem gap_deriv_le {M c L d d₀ p₀ p N₀ N F : ℝ} (hM : 0 < M) (hc : 0 < c)
    (hp₀ : p₀ ≤ 1) (hp : 0 ≤ p) (hF : c * F ≤ d * Real.exp (-L)) :
    (-d₀ * 0 + 1 / M * (2 * (c * Real.exp (2 * L)) * (p₀ - N₀)) -
      (-d * -Real.exp (-L) + 1 / M * (2 * (c * Real.exp (2 * L)) * (p - N)))) / c + F ≤
      2 / (M * Real.exp (-2 * L)) * max (N - N₀ + 1) 0 := by
  have h : p₀ - N₀ - (p - N) ≤ max (N - N₀ + 1) 0 :=
    le_trans (by linarith only [hp₀, hp]) (le_max_left _ _)
  rw [neg_mul (2 : ℝ), Real.exp_neg (2 * L), div_eq_mul_inv 2, mul_inv, inv_inv]
  have hu := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 / M * (2 * (c * Real.exp (2 * L))) by
    positivity)
  rw [← le_sub_iff_add_le, div_le_iff₀ hc]
  linear_combination hu + hF

private theorem exists_gap_deriv (hs : ∀ e, 0 ≤ s.rate e) (hM : 0 < s.totalRate)
    (n : ℝ) {L : ℝ} (hL : 0 < L) (hn : ∀ k : ℕ, hThresh ^ 2 * Real.exp (2 * L) ≠ k) :
    ∃ D : ℝ, HasDerivAt (fun x => ordinaryChargeGap G a b s x / hThresh ^ 2) D L ∧
      D + fixedAgeBill G a b s n L false ≤
        2 / (s.totalRate * Real.exp (-2 * L)) * countCorrection G a b s L := by
  have ht := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hL)
  have hp := mul_pos thresh_sq_pos (Real.exp_pos (2 * L))
  obtain ⟨d₀, hd₀, _⟩ := exists_chargeG_deriv G a b s hs hM zero_le_one hp.le
  obtain ⟨d, hd, _, hq⟩ := exists_chargeG_deriv G a b s hs hM ht.le hp.le
  obtain ⟨p₀, hp₀, hf⟩ := hasDerivAt_chargeG_curve G a b s hs (hasDerivAt_const L (0 : ℝ))
    (threshold_deriv L) zero_lt_one hp hn hd₀
  obtain ⟨p, hpt, hg⟩ := hasDerivAt_chargeG_curve G a b s hs (fraction_deriv L)
    (threshold_deriv L) ht hp hn hd
  refine ⟨_, (hf.sub hg).div_const _, ?_⟩
  rw [fixedAgeBill_false_markElim G a b s hs hM n hL]
  exact gap_deriv_le hM thresh_sq_pos hp₀.2 hpt.1 (insertion_bill_le hq)

/-- The weighted charge gap is a primitive whose derivative is bounded above by the
upper integrand less the actual bill density. Only integer thresholds are excluded. -/
theorem exists_weighted_gap_deriv (hs : ∀ e, 0 ≤ s.rate e) (hM : 0 < s.totalRate)
    {n L : ℝ} (hL : 12 ≤ L) (hn : ∀ k : ℕ, hThresh ^ 2 * Real.exp (2 * L) ≠ k)
    (hd : HasDerivAt (ordDensity n) (ordDensityDeriv n L) L)
    (hb : 0 ≤ ordDensity n L ∧ ordDensity n L ≤ hDens L ∧
      ordDensityDeriv n L ≤ (5 / 100 : ℝ) * hDens L) :
    ∃ d : ℝ, HasDerivAt (fun x => ordDensity n x * (ordinaryChargeGap G a b s x / hThresh ^ 2))
      d L ∧ d ≤ ordinaryIBPBound G a b s L - ordDensity n L * fixedAgeBill G a b s n L false := by
  obtain ⟨D, hD, hle⟩ := exists_gap_deriv G a b s hs hM n (lt_of_lt_of_le (by norm_num) hL) hn
  have hg := ordinaryChargeGap_nonneg G a b s hs hM hL
  refine ⟨_, hd.mul hD, le_sub_iff_add_le.mpr ?_⟩
  rw [ordinaryIBPBound, mul_add (hDens L), add_assoc, ← mul_add]
  refine add_le_add ?_ ((mul_le_mul_of_nonneg_left hle hb.1).trans
    (mul_le_mul_of_nonneg_right hb.2.1 ?_))
  · refine (mul_le_mul_of_nonneg_right hb.2.2 (div_nonneg hg (sq_nonneg _))).trans_eq ?_
    ring
  · exact mul_nonneg (by positivity) (le_max_right _ _)

end Percolation.Influence.HyperedgeClock
