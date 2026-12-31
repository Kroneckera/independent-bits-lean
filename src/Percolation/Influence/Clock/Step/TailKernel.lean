/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.TailEntropy
public import Percolation.Influence.Clock.Step.ScoreIntegral

/-!
# The rare part of a conditioned scan

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.Clock

namespace Search

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (s : Search V E)

/-- Restricting the completion event decreases the conditional kernel. -/
theorem kernel_mono (v : ℝ) (k : ℕ) {F G : List (E × ℝ) → ℝ≥0∞} (hle : ∀ w, F w ≤ G w)
    (W : ℕ → ℝ) : s.kernel v k F W ≤ s.kernel v k G W :=
  lintegral_mono fun _ => poissonLIntegral_mono fun _ => hle _

/-- A bounded unnormalized test of a subgaussian tail. -/
private theorem weighted_tail {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ≥0∞} (hf : Measurable f) {m p : ℝ}
    (hm : 0 ≤ m) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ᵐ x ∂μ, f x ≤ ENNReal.ofReal m)
    (he : (∫⁻ x, f x ∂μ) = ENNReal.ofReal (m * p)) {S : Set X} (hS : MeasurableSet S)
    {R : ℝ} (hR : 0 < R) (ht : μ.real S ≤ Real.exp (-(R ^ 2 / 2))) :
    (∫⁻ x in S, f x ∂μ) ≤ ENNReal.ofReal (2 * (m * p) * (-Real.log p + Real.log 2) / R ^ 2) := by
  rcases hm.eq_or_lt with hm0 | hmpos
  · have hle : (∫⁻ x in S, f x ∂μ) ≤ ∫⁻ x, f x ∂μ := setLIntegral_le_lintegral S f
    rw [he] at hle
    have h0 : ENNReal.ofReal (m * p) = 0 := by rw [← hm0]; simp
    exact (hle.trans_eq h0).trans zero_le
  · set g : X → ℝ := fun x => min 1 ((f x).toReal / m) with hgdef
    have hgm : Measurable g := measurable_const.min (hf.ennreal_toReal.div_const m)
    have hfin : ∀ᵐ x ∂μ, (f x).toReal ≤ m := by
      filter_upwards [hb] with x hx
      exact ENNReal.toReal_le_of_le_ofReal hm hx
    have hgae : g =ᵐ[μ] fun x => (f x).toReal / m := by
      filter_upwards [hfin] with x hx
      change min 1 ((f x).toReal / m) = (f x).toReal / m
      exact min_eq_right ((div_le_one hmpos).mpr hx)
    have hg01 : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
      ⟨le_min zero_le_one (div_nonneg ENNReal.toReal_nonneg hm), min_le_left _ _⟩
    have hgp : ∫ x, g x ∂μ = p := by
      have hfi : ∀ᵐ x ∂μ, f x < ∞ := by
        filter_upwards [hb] with x hx
        exact lt_of_le_of_lt hx ENNReal.ofReal_lt_top
      rw [integral_congr_ae hgae, integral_div, integral_toReal hf.aemeasurable hfi, he,
        ENNReal.toReal_ofReal (mul_nonneg hm hp.1), mul_div_cancel_left₀ p hmpos.ne']
    have hgi : Integrable g μ := Integrable.of_mem_Icc 0 1 hgm.aemeasurable (ae_of_all _ hg01)
    have hfeq : (fun x => f x) =ᵐ[μ] fun x => ENNReal.ofReal (m * g x) := by
      filter_upwards [hgae, hb] with x hgx hx2
      have hne : f x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx2
      have hmul : m * ((f x).toReal / m) = (f x).toReal := by field_simp
      rw [hgx, hmul, ENNReal.ofReal_toReal hne]
    have hlint : (∫⁻ x in S, f x ∂μ) = ∫⁻ x in S, ENNReal.ofReal (m * g x) ∂μ :=
      lintegral_congr_ae (ae_restrict_of_ae hfeq)
    have hnn : 0 ≤ᵐ[μ.restrict S] fun x => m * g x :=
      ae_of_all _ fun x => mul_nonneg hm (hg01 x).1
    have hfi : Integrable (fun x => m * g x) (μ.restrict S) :=
      (hgi.const_mul m).integrableOn
    have hint : (∫ x in S, g x ∂μ) ≤ 2 * p * (-Real.log p + Real.log 2) / R ^ 2 :=
      integral_indicator_mul_le_log μ hgm hg01 hgp hS hR ht
    rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hfi hnn, integral_const_mul]
    apply ENNReal.ofReal_le_ofReal
    calc m * ∫ x in S, g x ∂μ ≤ m * (2 * p * (-Real.log p + Real.log 2) / R ^ 2) :=
          mul_le_mul_of_nonneg_left hint hm
      _ = 2 * (m * p) * (-Real.log p + Real.log 2) / R ^ 2 := by ring

/-- The successful part of the wait-score tail costs the conditional log surprise. -/
theorem mean_large_score_le {h l R m p : ℝ} (hR : 0 < R) (hk : 1 ≤ threshIdx h l)
    {F : List (E × ℝ) → ℝ≥0∞} (hF : Test F) (hr : ∀ e, 0 ≤ s.rate e)
    (hm : 0 ≤ m) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ᵐ W ∂expSeqLaw 1, s.kernel 1 (threshIdx h l) F W ≤ ENNReal.ofReal m)
    (he : poissonLIntegral s.rate F = ENNReal.ofReal (m * p)) :
    s.mean 1 (threshIdx h l) F (fun W => if score h l W ≤ R then 0 else 1) ≤
      ENNReal.ofReal (2 * (m * p) * (-Real.log p + Real.log 2) / R ^ 2) := by
  have hF' : Measurable (s.kernel 1 (threshIdx h l) F) := s.measurable_kernel 1 _ hF.meas
  have hmean : ∫⁻ W, s.kernel 1 (threshIdx h l) F W ∂expSeqLaw 1 = ENNReal.ofReal (m * p) := by
    have h1 := s.mean_one one_pos hr (threshIdx h l) hF
    simp only [Search.mean, one_mul] at h1
    exact h1.trans he
  have hS : {W : ℕ → ℝ | R < score h l W} = {W | R < waitScore (threshIdx h l) W} := by
    ext W
    have h0 : ¬ R < 0 := not_lt.mpr hR.le
    simp only [Set.mem_ofPred_eq, score, lt_max_iff, h0, or_false]
  have hSm : MeasurableSet {W : ℕ → ℝ | R < score h l W} :=
    measurableSet_lt measurable_const ((measurable_waitScore _).max measurable_const)
  have htail : (expSeqLaw 1).real {W : ℕ → ℝ | R < score h l W} ≤
      Real.exp (-(R ^ 2 / 2)) := by
    rw [hS]
    exact expSeqLaw_tail_waitScore_le hk hR.le
  have hmain : s.mean 1 (threshIdx h l) F (fun W => if score h l W ≤ R then 0 else 1) =
      ∫⁻ W in {W : ℕ → ℝ | R < score h l W}, s.kernel 1 (threshIdx h l) F W ∂expSeqLaw 1 := by
    rw [Search.mean, ← lintegral_indicator hSm]
    refine lintegral_congr fun W => ?_
    by_cases h' : score h l W ≤ R
    · simp [h', not_lt.mpr h']
    · simp [h', not_le.mp h']
  rw [hmain]
  exact weighted_tail (expSeqLaw 1) hF' hm hp hb hmean hSm hR htail

end Search

end Percolation.Influence.Clock
