/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Percolation.Giant.CrossingRate.ExcessIntegral
public import Percolation.Giant.CrossingRate.Scalar.Derivatives
public import Percolation.Giant.CrossingRate.SeededIntegral

/-!
# A compensated likelihood bound for the integrated candidate rate

At a fixed seeded cluster with `y` atoms, use the coordinate `x = √y * exp (-L)`.
The quadratic bounds on the logarithm of the likelihood give the two sides of the
scalar comparison. Averaging it and adding the endpoint cost gives the candidate-rate
bound. See `GUIDE.md` §8, crossing rates.
-/

@[expose] public section

/-! ### A three-interval majorant for a compensated likelihood -/

open MeasureTheory Real Set

namespace Percolation.CrossingRate.Scalar

private noncomputable def nearBand (h z : ℝ) : ℝ → ℝ :=
  (Icc h 1).indicator fun x => 2 * ((exp (z * x) - 1) / x ^ 3)

private noncomputable def middleBand (z : ℝ) : ℝ → ℝ :=
  (Ioc 1 √10).indicator fun x => (2 / x ^ 3 - 0.2 / x) * exp (z * x - x ^ 2 / 2)

private noncomputable def outerBand (z : ℝ) : ℝ → ℝ :=
  (Icc 3.5 6).indicator fun x => (0.2 / x - 2 / x ^ 3) * exp (z * x - 0.501 * x ^ 2)

private theorem sqrt_ten_lt : √10 < 3.5 := (sqrt_lt' (by norm_num)).mpr (by norm_num)

private theorem weight_nonpos {x : ℝ} (hx : √10 < x) : 2 / x ^ 3 - 0.2 / x ≤ 0 := by
  have hp := (sqrt_nonneg _).trans_lt hx
  have hsq := (sqrt_lt' hp).mp hx
  rw [show 2 / x ^ 3 - 0.2 / x = (2 - 0.2 * x ^ 2) / x ^ 3 by field_simp]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hsq]) (by positivity)

private theorem nearBand_nonneg {h z : ℝ} (hh : 0 < h) (hz : 0 ≤ z) (x : ℝ) :
    0 ≤ nearBand h z x := by
  unfold nearBand
  by_cases hmem : x ∈ Icc h 1
  · rw [indicator_of_mem hmem]
    have hx := hh.trans_le hmem.1
    exact mul_nonneg zero_le_two (div_nonneg
      (sub_nonneg.mpr (one_le_exp (mul_nonneg hz hx.le))) (by positivity))
  · rw [indicator_of_notMem hmem]

private theorem middleBand_nonneg (z x : ℝ) : 0 ≤ middleBand z x := by
  unfold middleBand
  by_cases hmem : x ∈ Ioc 1 √10
  · rw [indicator_of_mem hmem]
    exact mul_nonneg (weight_nonneg (one_pos.trans hmem.1) hmem.2) (exp_pos _).le
  · rw [indicator_of_notMem hmem]

private theorem integrable_bands {h : ℝ} (hh : 0 < h) (z : ℝ) :
    Integrable (nearBand h z) ∧ Integrable (middleBand z) ∧ Integrable (outerBand z) := by
  have hn : ContinuousOn (fun x : ℝ => 2 * ((exp (z * x) - 1) / x ^ 3)) (Icc h 1) :=
    continuousOn_const.mul ((by fun_prop : Continuous fun x : ℝ => exp (z * x) - 1).continuousOn.div
      (continuousOn_pow 3) (fun x hx => pow_ne_zero 3 (hh.trans_le hx.1).ne'))
  have hm := (continuousOn_weight (b := √10) one_pos).mul
    (by fun_prop : Continuous fun x : ℝ => exp (z * x - x ^ 2 / 2)).continuousOn
  have hw : ContinuousOn (fun x : ℝ => 0.2 / x - 2 / x ^ 3) (Icc 3.5 6) := by
    refine (continuousOn_weight (a := 3.5) (b := 6) (by norm_num)).neg.congr fun x _ => ?_
    exact (neg_sub _ _).symm
  have hf := hw.mul (by fun_prop : Continuous fun x : ℝ => exp (z * x - 0.501 * x ^ 2)).continuousOn
  exact ⟨hn.integrableOn_Icc.integrable_indicator measurableSet_Icc,
    (hm.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc,
    hf.integrableOn_Icc.integrable_indicator measurableSet_Icc⟩

private theorem integral_bands_le {q z a d : ℝ} (hq : 1 ≤ q) (hz : 0 ≤ z) (ha : a ≤ √10)
    (hd : 6 ≤ d) :
    let h := q ^ (-(3 / 4 : ℝ)) / 40
    (∫ x in Icc a d, nearBand h z x + middleBand z x - outerBand z x) ≤ 563 * q := by
  intro h
  obtain ⟨hh, hh', -⟩ := cutoff_bounds hq
  change 0 < h at hh
  change h ≤ 1 at hh'
  obtain ⟨hn, hm, hf⟩ := integrable_bands hh z
  have hn' := setIntegral_le_integral (s := Icc a d) hn (ae_of_all _ (nearBand_nonneg hh hz))
  have hm' := setIntegral_le_integral (s := Icc a d) hm (ae_of_all _ (middleBand_nonneg z))
  have he : (∫ x in Icc a d, outerBand z x) = scalarV z := by
    have hsub : Icc (3.5 : ℝ) 6 ⊆ Icc a d := Icc_subset_Icc (ha.trans sqrt_ten_lt.le) hd
    rw [outerBand, setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub,
      integral_Icc_eq_integral_Ioc, scalarV, intervalIntegral.integral_of_le (by norm_num)]
  have hnm : IntegrableOn (fun x => nearBand h z x + middleBand z x) (Icc a d) :=
    (hn.add hm).integrableOn
  rw [integral_sub hnm hf.integrableOn,
    integral_add hn.integrableOn hm.integrableOn, he]
  refine (sub_le_sub (add_le_add hn' hm') le_rfl).trans ?_
  have hten : (1 : ℝ) ≤ √10 := (le_sqrt zero_le_one (by norm_num)).mpr (by norm_num)
  rw [nearBand, middleBand, integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hh', ← intervalIntegral.integral_of_le hten,
    intervalIntegral.integral_const_mul]
  exact scalarU_sub_scalarV_le hq hz

private noncomputable def netScore (h b : ℝ) (A : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Icc h b).indicator (fun x => 2 * (A x - 1) / x ^ 3) x - 0.2 * (A x / x)

private theorem netScore_le_weight {h b x : ℝ} {A : ℝ → ℝ} (hx : 0 < x) (ha : 0 ≤ A x) :
    netScore h b A x ≤ (2 / x ^ 3 - 0.2 / x) * A x := by
  have he : (2 / x ^ 3 - 0.2 / x) * A x = 2 * A x / x ^ 3 - 0.2 * (A x / x) := by ring
  rw [netScore, he]
  refine sub_le_sub ?_ le_rfl
  by_cases hmem : x ∈ Icc h b
  · rw [indicator_of_mem hmem]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) zero_le_two) (by positivity)
  · rw [indicator_of_notMem hmem]; positivity

private theorem netScore_le_bands {h b z x : ℝ} {A : ℝ → ℝ} (hh : 0 < h) (hz : 0 ≤ z)
    (hx : 0 < x) (hlo : exp (z * x - 0.501 * x ^ 2) ≤ A x)
    (hhi : A x ≤ exp (z * x - x ^ 2 / 2)) :
    netScore h b A x ≤ nearBand h z x + middleBand z x - outerBand z x := by
  have ha := (exp_pos _).le.trans hlo
  have hw := netScore_le_weight (h := h) (b := b) hx ha
  have hn := nearBand_nonneg hh hz x
  have hm := middleBand_nonneg z x
  rcases le_or_gt x √10 with hs | hs
  · have hnot : x ∉ Icc (3.5 : ℝ) 6 := fun h => (hs.trans_lt sqrt_ten_lt).not_ge h.1
    rw [outerBand, indicator_of_notMem hnot, sub_zero]
    rcases le_or_gt x 1 with hx' | hx'
    · refine le_add_of_le_of_nonneg ((sub_le_self _ (show 0 ≤ 0.2 * (A x / x) by positivity)).trans
        ?_) hm
      by_cases hmem : x ∈ Icc h b
      · rw [indicator_of_mem hmem, nearBand, indicator_of_mem (show x ∈ Icc h 1 from
          ⟨hmem.1, hx'⟩), ← mul_div_assoc]
        have he := hhi.trans (exp_le_exp.mpr (sub_le_self _ (by positivity)))
        gcongr
      · rw [indicator_of_notMem hmem]; exact hn
    · refine le_add_of_nonneg_of_le hn (hw.trans ?_)
      rw [middleBand, indicator_of_mem (show x ∈ Ioc 1 √10 from ⟨hx', hs⟩)]
      exact mul_le_mul_of_nonneg_left hhi (weight_nonneg hx hs)
  · refine hw.trans (le_sub_iff_add_le.mpr (le_trans ?_ (add_nonneg hn hm)))
    unfold outerBand
    by_cases hmem : x ∈ Icc (3.5 : ℝ) 6
    · rw [indicator_of_mem hmem, ← neg_sub (2 / x ^ 3), neg_mul, ← sub_eq_add_neg, sub_nonpos]
      exact mul_le_mul_of_nonpos_left hlo (weight_nonpos hs)
    · rw [indicator_of_notMem hmem, add_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (weight_nonpos hs) ha

private theorem netScore_nonpos {h b z x : ℝ} {A : ℝ → ℝ} (hx : 0 < x) (ha : 0 ≤ A x)
    (hhi : A x ≤ exp (z * x - x ^ 2 / 2)) (hbad : ¬(0 ≤ z ∧ h ≤ b ∧ x ≤ √10)) :
    netScore h b A x ≤ 0 := by
  by_cases hs : x ≤ √10
  · unfold netScore
    refine sub_nonpos.mpr (le_trans ?_ (show 0 ≤ 0.2 * (A x / x) by positivity))
    by_cases hmem : x ∈ Icc h b
    · have hz : z < 0 := lt_of_not_ge fun hz => hbad ⟨hz, hmem.1.trans hmem.2, hs⟩
      have he := hhi.trans (exp_le_one_iff.mpr
        ((sub_le_self _ (by positivity)).trans (mul_nonpos_of_nonpos_of_nonneg hz.le hx.le)))
      rw [indicator_of_mem hmem]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos zero_le_two (sub_nonpos.mpr he)) (by positivity)
    · rw [indicator_of_notMem hmem]
  · exact (netScore_le_weight hx ha).trans
      (mul_nonpos_of_nonpos_of_nonneg (weight_nonpos (lt_of_not_ge hs)) ha)

/-- On the score scale, a two-sided Gaussian bound for the likelihood controls the net
integral. If the score window is nonempty, its enlargement must reach `6`. -/
theorem integral_netScore_le {q z a b d : ℝ} (hq : 1 ≤ q) (ha : 0 < a) (hab : a ≤ b)
    (hbd : b ≤ d) (hcover : q ^ (-(3 / 4 : ℝ)) / 40 ≤ b → 6 ≤ d) {A : ℝ → ℝ}
    (hc : Continuous A) (hlik : ∀ x ∈ Icc a d, exp (z * x - 0.501 * x ^ 2) ≤ A x ∧
      A x ≤ exp (z * x - x ^ 2 / 2)) :
    let h := q ^ (-(3 / 4 : ℝ)) / 40
    (∫ x in a..b, (if h ≤ x then 2 * (A x - 1) / x ^ 2 else 0) / x) -
      0.2 * (∫ x in a..d, A x / x) ≤ 563 * q := by
  intro h
  have hx (x : ℝ) (h : x ∈ Icc a d) := ha.trans_le h.1
  have hc₁ : ContinuousOn (fun x => 2 * (A x - 1) / x ^ 3) (Icc a d) :=
    (continuous_const.mul (hc.sub continuous_const)).continuousOn.div (continuousOn_pow 3)
      fun x hx' => pow_ne_zero 3 (hx x hx').ne'
  have hc₂ : ContinuousOn (fun x => A x / x) (Icc a d) :=
    hc.continuousOn.div continuousOn_id fun x hx' => (hx x hx').ne'
  have hi := hc₁.integrableOn_Icc.indicator (measurableSet_Icc (a := h) (b := b)) (μ := volume)
  have hj := (hc₂.integrableOn_Icc (μ := volume)).const_mul 0.2
  have he : (∫ x in a..b, (if h ≤ x then 2 * (A x - 1) / x ^ 2 else 0) / x) =
      ∫ x in Icc a d, (Icc h b).indicator (fun x => 2 * (A x - 1) / x ^ 3) x := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator measurableSet_Icc, show Icc a d ∩ Icc h b = Icc a b ∩ Ici h by
        ext x; simp only [mem_inter_iff, mem_Icc, mem_Ici]; exact
          ⟨fun h => ⟨⟨h.1.1, h.2.2⟩, h.2.1⟩, fun h => ⟨⟨h.1.1, h.1.2.trans hbd⟩, h.2, h.1.2⟩⟩,
      ← setIntegral_indicator measurableSet_Ici]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
    simp only [indicator, mem_Ici, ite_div, zero_div]
    split <;> ring
  rw [he, intervalIntegral.integral_of_le (hab.trans hbd), ← integral_Icc_eq_integral_Ioc,
    ← MeasureTheory.integral_const_mul, ← integral_sub hi hj]
  change (∫ x in Icc a d, netScore h b A x) ≤ _
  by_cases good : 0 ≤ z ∧ h ≤ b ∧ a ≤ √10
  · obtain ⟨hz, hb, ha'⟩ := good
    have hh : 0 < h := (cutoff_bounds hq).1
    obtain ⟨hn, hm, hf⟩ := integrable_bands hh z
    refine le_trans ?_ (integral_bands_le hq hz ha' (hcover hb))
    exact setIntegral_mono_on (hi.sub hj) ((hn.add hm).sub hf).integrableOn measurableSet_Icc
      fun x hx' => netScore_le_bands hh hz (hx x hx') (hlik x hx').1 (hlik x hx').2
  · have hq₀ := one_pos.trans_le hq
    refine (setIntegral_nonpos measurableSet_Icc fun x hx' => ?_).trans (by positivity)
    obtain ⟨hl, hu⟩ := hlik x hx'
    exact netScore_nonpos (hx x hx') ((exp_pos _).le.trans hl) hu
      fun H => good ⟨H.1, H.2.1, hx'.1.trans H.2.2⟩

end Percolation.CrossingRate.Scalar

/-! ### Integrated candidate rate under thinning -/

open MeasureTheory Real Set

namespace Percolation.CrossingRate

private theorem integral_exp_scale (K : ℝ → ℝ) (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    (∫ L in a..b, K (c * exp (-L))) = ∫ x in (c * exp (-b))..(c * exp (-a)), K x / x := by
  let f (L : ℝ) := c * exp (-L)
  have hp (L : ℝ) : 0 < f L := mul_pos hc (exp_pos _)
  have hd (L : ℝ) : HasDerivAt f (-f L) L := by
    simpa only [f, mul_neg, mul_one] using ((hasDerivAt_neg L).exp).const_mul c
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := a) (b := b) (f := f) (f' := fun L => -f L) (g := fun x => K x / x)
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
    (fun x _ => neg_nonpos.mpr (hp x).le)
  rw [intervalIntegral.integral_symm (f a) (f b), ← he, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun L _ => ?_
  rw [Function.comp_apply, mul_neg, neg_neg, div_mul_cancel₀ _ (hp L).ne']

private theorem likelihood_sandwich {c : ℝ} (hc : 0 < c) {y : ℕ} (hy : (y : ℝ) = c ^ 2)
    (I : ℝ) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 0.0015 * c) :
    exp ((I - y) / c * x - 0.501 * x ^ 2) ≤ compLikelihood (x / c) I y ∧
      compLikelihood (x / c) I y ≤ exp ((I - y) / c * x - x ^ 2 / 2) := by
  let t := x / c
  have ht : t ≤ 0.0015 := (div_le_iff₀ hc).mpr hx'
  obtain ⟨hl, hu⟩ := log_one_sub_bounds_small (div_pos hx hc).le ht
  have ht' : 0 < 1 - t := sub_pos.mpr (ht.trans_lt (by norm_num))
  have hlin : (I - y) / c * x = t * I - y * t := by unfold t; field_simp
  have hsq : (y : ℝ) * t ^ 2 = x ^ 2 := by unfold t; rw [hy]; field_simp
  have he : compLikelihood t I y = exp (t * I + (y : ℝ) * log (1 - t)) := by
    rw [exp_add, exp_natCast_mul, exp_log ht']; rfl
  rw [he, hlin, exp_le_exp, exp_le_exp]
  have hy₀ : 0 ≤ (y : ℝ) := Nat.cast_nonneg y
  exact ⟨by linarith only [hsq, mul_le_mul_of_nonneg_left hl hy₀],
    by linarith only [hsq, mul_le_mul_of_nonneg_left hu hy₀]⟩

private theorem integral_score_le {q a b d : ℝ} (hq : 1 ≤ q) (hab : a ≤ b) (hda : d ≤ a)
    (hscale : exp (-d) = 6 * exp (-a) / (q ^ (-(3 / 4 : ℝ)) / 40))
    (hd : exp (-d) ≤ 0.0015) (I : ℝ) (y : ℕ) (hy : 0 < y) :
    let h := q ^ (-(3 / 4 : ℝ)) / 40
    (∫ L in a..b, if h ≤ exp (-L) * √(y : ℝ) then
        2 * (compLikelihood (exp (-L)) I y - 1) / (exp (-L) ^ 2 * (y : ℝ)) else 0) -
      0.2 * (∫ L in d..b, compLikelihood (exp (-L)) I y) ≤ 563 * q := by
  intro h
  let c := √(y : ℝ)
  have hc : 0 < c := sqrt_pos.mpr (Nat.cast_pos.mpr hy)
  have hy' : (y : ℝ) = c ^ 2 := (sq_sqrt (Nat.cast_nonneg _)).symm
  let A (x : ℝ) := compLikelihood (x / c) I y
  let K (x : ℝ) := if h ≤ x then 2 * (A x - 1) / x ^ 2 else 0
  have hm : Antitone fun L : ℝ => c * exp (-L) := fun _ _ hle =>
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hle)) hc.le
  have hh : 0 < h := (Scalar.cutoff_bounds hq).1
  have hcover (hl : h ≤ c * exp (-a)) : 6 ≤ c * exp (-d) := by
    rw [hscale, ← mul_div_assoc, le_div_iff₀ hh, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hl (by norm_num)
  have hA : Continuous A := by unfold A compLikelihood; fun_prop
  have hlik (x : ℝ) (hx : x ∈ Icc (c * exp (-b)) (c * exp (-d))) :=
    likelihood_sandwich hc hy' I ((mul_pos hc (exp_pos _)).trans_le hx.1)
      (hx.2.trans ((mul_le_mul_of_nonneg_left hd hc.le).trans_eq (mul_comm _ _)))
  have hnet := Scalar.integral_netScore_le hq (mul_pos hc (exp_pos (-b))) (hm hab) (hm hda)
    hcover hA hlik
  change (∫ x in (c * exp (-b))..(c * exp (-a)), K x / x) -
    0.2 * (∫ x in (c * exp (-b))..(c * exp (-d)), A x / x) ≤ 563 * q at hnet
  rw [← integral_exp_scale K a b hc, ← integral_exp_scale A d b hc] at hnet
  refine le_trans (le_of_eq ?_) hnet
  congr 1
  · refine intervalIntegral.integral_congr fun L _ => ?_
    unfold K A
    rw [mul_comm (exp (-L)) c, mul_div_cancel_left₀ _ hc.ne', mul_pow, ← hy',
      mul_comm (exp (-L) ^ 2) (y : ℝ)]
  · refine congrArg (fun v : ℝ => 0.2 * v) (intervalIntegral.integral_congr fun L _ => ?_)
    unfold A
    rw [mul_div_cancel_left₀ _ hc.ne']

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Integrated candidate rate for the thinning window of a finite loopless bond network.
The normalized rate costs at most a fifth of the window length plus `610 q`. -/
theorem candidate_integral_le {G : Network V E} (hG : G.IsBond)
    (hG2 : ∀ e, (G.members e).card = 2) {r : E → ℝ} (hr : ∀ e, 0 < r e) (hM : 0 < ∑ e, r e)
    {n : ℝ} (hn : 9800 ≤ n) :
    let q := (n / 9800) ^ (2 / 5 : ℝ)
    let D := 9800 * q
    let h := q ^ (-(3 / 4 : ℝ)) / 40
    let L₀ := 12 + Real.log q
    let L₁ := 0.44 * D
    ∫ L in L₀..L₁,
        candidateRate G r (1 - Real.exp (-L)) (h ^ 2 / Real.exp (-L) ^ 2) /
          (Real.exp (-L) * ∑ e, r e) ≤
      0.2 * (L₁ - L₀) + 610 * q := by
  intro q D h L₀ L₁
  have hq : 1 ≤ q := Real.one_le_rpow ((one_le_div (by norm_num)).mpr hn) (by norm_num)
  have hq₀ := one_pos.trans_le hq
  have hh : 0 < h := (Scalar.cutoff_bounds hq).1
  have hh' : h ≤ 6 := (Scalar.cutoff_bounds hq).2.1.trans (by norm_num)
  have h₀ : 0 < L₀ := add_pos_of_pos_of_nonneg (by norm_num) (log_nonneg hq)
  have h₀₁ : L₀ ≤ L₁ := by
    unfold L₀ L₁ D
    linarith only [hq, log_le_sub_one_of_pos hq₀]
  have hp := candidate_param_bounds hq
  have hratio : 6 * exp (-L₀) / h < 0.0015 := hp.2.1
  have hs : 1 ≤ h ^ 2 / exp (-L₀) ^ 2 := by
    rw [one_le_div (by positivity)]
    exact pow_le_pow_left₀ (exp_pos _).le
      (by linarith only [(div_lt_iff₀ hh).mp hratio, hh]) 2
  let d := L₀ - log (6 / h)
  have hd₀ : d ≤ L₀ := sub_le_self _ (log_nonneg ((one_le_div hh).mpr hh'))
  have he : exp (-d) = 6 * exp (-L₀) / h := by
    unfold d
    rw [neg_sub, exp_sub, exp_log (by positivity), exp_neg]
    ring
  have hd : exp (-d) ≤ 0.0015 := he.trans_le hratio.le
  have hd' : 0 ≤ d := neg_nonpos.mp (exp_le_one_iff.mp (hd.trans (by norm_num)))
  have hne (e : E) : (G.members e).Nonempty := Finset.card_pos.mp ((hG2 e).symm ▸ Nat.zero_lt_two)
  have hcost := integral_largeClusterCount_le_of_score hne (fun e => (hr e).le) hM hh h₀.le h₀₁
    hd' (hd₀.trans h₀₁) (c := 0.2) (by norm_num) (integral_score_le hq h₀₁ hd₀ he hd)
  refine (candidate_integral_le_excess hG hG2 hr hM hh h₀ h₀₁ hs).trans
    ((add_le_add hp.1.le hcost).trans ?_)
  change 41 * q + (563 * q + 0.2 * (L₁ - (L₀ - log (6 / h)))) ≤ _
  have hlog : 0.2 * log (6 / h) ≤ 2 * q := hp.2.2
  linarith only [hlog, hq₀]

end Percolation.CrossingRate
