/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Probability.ExpSupermartingale
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Exponential moments and Chernoff bounds

We compute the moment generating function of a finite arrival time and estimate
integrated exponential tails.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- Improper integral of a nonnegative derivative over `Ioi a`, in `ENNReal` form. -/
private theorem lintegral_Ioi_deriv {a l : ℝ} {g g' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hpos : ∀ x ∈ Set.Ioi a, 0 ≤ g' x)
    (hlim : Filter.Tendsto g Filter.atTop (nhds l)) :
    ∫⁻ x in Set.Ioi a, ENNReal.ofReal (g' x) = ENNReal.ofReal (l - g a) := by
  have hcont : ContinuousWithinAt g (Set.Ici a) a := (hg a).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioi a, HasDerivAt g (g' x) x := fun x _ => hg x
  have hint : MeasureTheory.IntegrableOn g' (Set.Ioi a) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hcont hderiv hpos hlim
  have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi a)] g' :=
    MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => hpos x hx)
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn,
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim]

/-- `∫_{(a, ∞)} 2 r e^{-c (r - a)} dr = 2 a / c + 2 / c ^ 2` for `a ≥ 0`, `c > 0`. -/
theorem lintegral_exp_linear {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    ∫⁻ r in Set.Ioi a, ENNReal.ofReal (2 * r * Real.exp (-(c * (r - a)))) =
      ENNReal.ofReal (2 * a / c + 2 / c ^ 2) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun r : ℝ => -(2 * r / c + 2 / c ^ 2) *
      Real.exp (-(c * (r - a)))) (2 * x * Real.exp (-(c * (x - a)))) x := by
    intro x
    have h1 : HasDerivAt (fun r : ℝ => -(c * (r - a))) (-c) x := by
      have := (((hasDerivAt_id' x).sub_const a).const_mul c).fun_neg
      simpa using this
    have h2 := h1.exp
    have h3 : HasDerivAt (fun r : ℝ => -(2 * r / c + 2 / c ^ 2)) (-(2 / c)) x := by
      have := ((((hasDerivAt_id' x).const_mul 2).div_const c).add_const (2 / c ^ 2)).fun_neg
      simpa using this
    have h4 := h3.mul h2
    convert h4 using 1
    field_simp
    ring
  have hlim : Filter.Tendsto (fun r : ℝ => -(2 * r / c + 2 / c ^ 2) *
      Real.exp (-(c * (r - a)))) Filter.atTop (nhds 0) := by
    have hcr : Filter.Tendsto (fun r : ℝ => c * r) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.const_mul_atTop hc
    have e1 : Filter.Tendsto (fun r : ℝ => (c * r) * Real.exp (-(c * r))) Filter.atTop
        (nhds 0) := by
      have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hcr
      simpa [Function.comp_def] using this
    have e2 : Filter.Tendsto (fun r : ℝ => Real.exp (-(c * r))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hcr
    have hfun : (fun r : ℝ => -(2 * r / c + 2 / c ^ 2) * Real.exp (-(c * (r - a)))) =
        fun r : ℝ => Real.exp (c * a) *
          (-(2 / c ^ 2) * ((c * r) * Real.exp (-(c * r))) - (2 / c ^ 2) * Real.exp (-(c * r))) := by
      funext r
      have h : Real.exp (-(c * (r - a))) = Real.exp (c * a) * Real.exp (-(c * r)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h]
      field_simp
      ring
    rw [hfun]
    have := ((e1.const_mul (-(2 / c ^ 2))).sub (e2.const_mul (2 / c ^ 2))).const_mul
      (Real.exp (c * a))
    simpa using this
  have hpos : ∀ x ∈ Set.Ioi a, 0 ≤ 2 * x * Real.exp (-(c * (x - a))) := fun x hx =>
    mul_nonneg (mul_nonneg (by norm_num) (ha.trans hx.le)) (Real.exp_pos _).le
  rw [lintegral_Ioi_deriv hd hpos hlim]
  congr 1
  simp

/-- `∫_{(a, ∞)} 2 r e^{-c r²} dr = e^{-c a²} / c` for `a ≥ 0`, `c > 0`. -/
theorem lintegral_exp_gaussian {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    ∫⁻ r in Set.Ioi a, ENNReal.ofReal (2 * r * Real.exp (-(c * r ^ 2))) =
      ENNReal.ofReal (Real.exp (-(c * a ^ 2)) / c) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun r : ℝ => -Real.exp (-(c * r ^ 2)) / c)
      (2 * x * Real.exp (-(c * x ^ 2))) x := by
    intro x
    have h1 : HasDerivAt (fun r : ℝ => -(c * r ^ 2)) (-(c * (2 * x))) x := by
      have := ((hasDerivAt_pow 2 x).const_mul c).fun_neg
      simpa using this
    have h2 := ((h1.exp).fun_neg).div_const c
    convert h2 using 1
    field_simp
  have hlim : Filter.Tendsto (fun r : ℝ => -Real.exp (-(c * r ^ 2)) / c) Filter.atTop
      (nhds 0) := by
    have hq : Filter.Tendsto (fun r : ℝ => -(c * r ^ 2)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop hc (Filter.tendsto_pow_atTop two_ne_zero))
    have := ((Real.tendsto_exp_atBot.comp hq).neg).div_const c
    simpa [Function.comp_def] using this
  have hpos : ∀ x ∈ Set.Ioi a, 0 ≤ 2 * x * Real.exp (-(c * x ^ 2)) := fun x hx =>
    mul_nonneg (mul_nonneg (by norm_num) (ha.trans hx.le)) (Real.exp_pos _).le
  rw [lintegral_Ioi_deriv hd hpos hlim]
  congr 1
  simp [neg_div]

/-- `∫_{(a, ∞)} (r - b) e^{-(r - b)²/2} dr = e^{-(a - b)²/2}` for `b ≤ a`. -/
theorem lintegral_exp_shift {a b : ℝ} (hab : b ≤ a) :
    ∫⁻ r in Set.Ioi a, ENNReal.ofReal ((r - b) * Real.exp (-((r - b) ^ 2 / 2))) =
      ENNReal.ofReal (Real.exp (-((a - b) ^ 2 / 2))) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun r : ℝ => -Real.exp (-((r - b) ^ 2 / 2)))
      ((x - b) * Real.exp (-((x - b) ^ 2 / 2))) x := by
    intro x
    have h1 : HasDerivAt (fun r : ℝ => -((r - b) ^ 2 / 2)) (-(x - b)) x := by
      have := ((((hasDerivAt_id' x).sub_const b).pow 2).div_const 2).fun_neg
      convert this using 1
      norm_num
    have h2 := (h1.exp).fun_neg
    convert h2 using 1
    ring
  have hlim : Filter.Tendsto (fun r : ℝ => -Real.exp (-((r - b) ^ 2 / 2))) Filter.atTop
      (nhds 0) := by
    have hs : Filter.Tendsto (fun r : ℝ => r - b) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.2 fun M => ⟨M + b, fun r hr => by linarith⟩
    have hq : Filter.Tendsto (fun r : ℝ => -((r - b) ^ 2 / 2)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp
        (((Filter.tendsto_pow_atTop two_ne_zero).comp hs).atTop_div_const two_pos)
    have := (Real.tendsto_exp_atBot.comp hq).neg
    simpa [Function.comp_def] using this
  have hpos : ∀ x ∈ Set.Ioi a, 0 ≤ (x - b) * Real.exp (-((x - b) ^ 2 / 2)) := fun x hx =>
    mul_nonneg (by linarith [hx.out]) (Real.exp_pos _).le
  rw [lintegral_Ioi_deriv hd hpos hlim]
  congr 1
  simp

/-! ### Layer cake for the truncated square -/

/-- Layer-cake identity: `(z ^ 2 - 27)_+ = ∫_{√27}^∞ 2 r 1_{r ≤ z} dr` for `0 ≤ z`. -/
theorem lintegral_truncated_sq {z : ℝ} (hz : 0 ≤ z) :
    ENNReal.ofReal (max (z ^ 2 - 27) 0) =
      ∫⁻ r in Set.Ioi (√27), (if r ≤ z then ENNReal.ofReal (2 * r) else 0) := by
  have hs0 : (0 : ℝ) ≤ √27 := Real.sqrt_nonneg _
  have hs2 : (√27 : ℝ) ^ 2 = 27 := Real.sq_sqrt (by norm_num)
  rcases le_total z (√27) with hzle | hzle
  · have hz2 : z ^ 2 ≤ 27 := by
      have := pow_le_pow_left₀ hz hzle 2
      linarith
    have hL : ENNReal.ofReal (max (z ^ 2 - 27) 0) = 0 := by
      rw [max_eq_right (by linarith), ENNReal.ofReal_zero]
    have h0 : Set.EqOn (fun r : ℝ => if r ≤ z then ENNReal.ofReal (2 * r) else 0)
        (fun _ => 0) (Set.Ioi (√27)) := by
      intro r hr
      have hr' : √27 < r := hr
      exact ite_eq_right_iff.2 fun h => absurd h (not_le.2 (lt_of_le_of_lt hzle hr'))
    rw [hL, setLIntegral_congr_fun measurableSet_Ioi h0, lintegral_zero]
  · have hI : ∫⁻ r in Set.Ioi (√27), (if r ≤ z then ENNReal.ofReal (2 * r) else 0) =
        ∫⁻ r in Set.Ioc (√27) z, ENNReal.ofReal (2 * r) := by
      have hfun : (fun r : ℝ => if r ≤ z then ENNReal.ofReal (2 * r) else 0) =
          (Set.Iic z).indicator (fun r : ℝ => ENNReal.ofReal (2 * r)) := by
        funext r
        by_cases hr : r ≤ z
        · simp [Set.indicator, hr]
        · simp [Set.indicator, hr]
      rw [hfun, MeasureTheory.lintegral_indicator measurableSet_Iic,
        MeasureTheory.Measure.restrict_restrict measurableSet_Iic, Set.inter_comm,
        Set.Ioi_inter_Iic]
    have hint : MeasureTheory.IntegrableOn (fun r : ℝ => 2 * r) (Set.Ioc (√27) z) :=
      ((continuous_const.mul continuous_id).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (√27) z)] (fun r : ℝ => 2 * r) :=
      MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc
        (fun r hr => mul_nonneg (by norm_num) (hs0.trans hr.1.le))
    have hcalc : ∫ r in Set.Ioc (√27) z, 2 * r = z ^ 2 - (√27) ^ 2 := by
      rw [← intervalIntegral.integral_of_le hzle]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r : ℝ => r ^ 2)
        (f' := fun r : ℝ => 2 * r)]
      · intro x _
        simpa using hasDerivAt_pow 2 x
      · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
    have hz2 : 27 ≤ z ^ 2 := by nlinarith
    rw [hI, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn, hcalc, hs2,
      max_eq_left (by linarith)]

/-- `∫ e^{θ x} dExp(1) = (1 - θ)⁻¹` for `θ < 1`. -/
private theorem lintegral_expMeasure {θ : ℝ} (hθ : θ < 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂expMeasure 1 = ENNReal.ofReal (1 - θ)⁻¹ := by
  have h := lintegral_expMeasure_one_exp θ (-θ) hθ
  have e1 : ∀ x : ℝ, Real.exp (θ * (x - 1) - -θ) = Real.exp (θ * x) := fun x => by
    congr 1; ring
  simp only [e1] at h
  rw [h]
  congr 1
  rw [show -θ - -θ = (0 : ℝ) by ring, Real.exp_zero, one_div]

/-- Measurability of `W ↦ ∑_{i < k} W i` for the σ-algebra of the first `k` coordinates. -/
private theorem measurable_waitSum_sup (k : ℕ) :
    Measurable[⨆ i ∈ Set.Iio k, MeasurableSpace.comap (fun W : ℕ → ℝ => W i) inferInstance]
      (fun W : ℕ → ℝ => waitSum k W) := by
  unfold waitSum
  refine Finset.measurable_sum _ (fun i hi => ?_)
  have hi' : i ∈ Set.Iio k := Finset.mem_range.1 hi
  exact (comap_measurable (fun W : ℕ → ℝ => W i)).mono
    (le_iSup₂ (f := fun i (_ : i ∈ Set.Iio k) =>
      MeasurableSpace.comap (fun W : ℕ → ℝ => W i) inferInstance) i hi') le_rfl

/-- Exponential moment of a partial sum: `E[e^{θ S_k}] = (1 - θ)⁻¹ ^ k` for `θ < 1`. -/
theorem lintegral_exp_mul_waitSum {θ : ℝ} (hθ : θ < 1) (k : ℕ) :
    ∫⁻ W, ENNReal.ofReal (Real.exp (θ * waitSum k W)) ∂expSeqLaw 1 =
      ENNReal.ofReal ((1 - θ)⁻¹ ^ k) := by
  induction k with
  | zero => simp [waitSum_zero]
  | succ k ih =>
    have hF : Measurable[⨆ i ∈ Set.Iio k,
        MeasurableSpace.comap (fun W : ℕ → ℝ => W i) inferInstance]
        (fun W : ℕ → ℝ => ENNReal.ofReal (Real.exp (θ * waitSum k W))) :=
      ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_const.mul (measurable_waitSum_sup k)))
    have hg : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (θ * x))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
    have hpt : ∀ W : ℕ → ℝ, ENNReal.ofReal (Real.exp (θ * waitSum (k + 1) W)) =
        ENNReal.ofReal (Real.exp (θ * waitSum k W)) * ENNReal.ofReal (Real.exp (θ * W k)) := by
      intro W
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, waitSum_succ]
      congr 2
      ring
    simp_rw [hpt]
    rw [lintegral_mul_coord_eq k hF hg, ih, lintegral_expMeasure hθ,
      ← ENNReal.ofReal_mul (by positivity), pow_succ]

/-- Markov–Chernoff bound: `P(c ≤ e^{θ S_k}) ≤ (1 - θ)⁻¹ ^ k / c` for `θ < 1`, `c > 0`. -/
theorem chernoff_waitSum {θ : ℝ} (hθ : θ < 1) (k : ℕ) {c : ℝ} (hc : 0 < c) :
    expSeqLaw 1 {W | c ≤ Real.exp (θ * waitSum k W)} ≤ ENNReal.ofReal ((1 - θ)⁻¹ ^ k / c) := by
  have hmeas : Measurable (fun W : ℕ → ℝ => ENNReal.ofReal (Real.exp (θ * waitSum k W))) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul (by
        unfold waitSum
        exact Finset.measurable_sum _ (fun i _ => measurable_pi_apply i))))
  have hM := mul_meas_ge_le_lintegral₀ (μ := expSeqLaw 1) hmeas.aemeasurable (ENNReal.ofReal c)
  rw [lintegral_exp_mul_waitSum hθ k] at hM
  have hsub : {W : ℕ → ℝ | c ≤ Real.exp (θ * waitSum k W)} ⊆
      {W | ENNReal.ofReal c ≤ ENNReal.ofReal (Real.exp (θ * waitSum k W))} := fun W hW =>
    ENNReal.ofReal_le_ofReal hW
  have h1 := le_trans (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le) hM
  rw [ENNReal.ofReal_div_of_pos hc, ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.2 hc).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h1

/-- `log (1 + x) ≥ x - x ^ 2 / 2` for `x ≥ 0`. -/
theorem sub_half_sq_le_log_one_add {x : ℝ} (hx : 0 ≤ x) : x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  have h := Real.le_log_one_add_of_nonneg hx
  have h2 : x - x ^ 2 / 2 ≤ 2 * x / (x + 2) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg hx 3]
  linarith

end ProbabilityTheory
