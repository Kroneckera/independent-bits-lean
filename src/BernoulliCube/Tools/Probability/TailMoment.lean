/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# Moments from tails

* `MeasureTheory.setIntegral_sq_le_add_of_tail`: if `μ {|X| ≥ u} ≤ 4 exp (-u / B)` for all `u ≥ 0`,
  then `∫_A X² dμ ≤ B² (l² μ A + 8 (l + 1) e⁻ˡ)` for every set `A` and every `l ≥ 0`.
* `MeasureTheory.setIntegral_sq_le_of_tail`: if `μ {|X| ≥ u} ≤ 4 exp (-u / B)` for all `u ≥ 0`, then
  on every set `A` of measure `q ≤ 1` one has `∫_A X² dμ ≤ B² q (log (e² / q) + 1)²`. The bound is
  written `B² q (3 - log q)²`; it vanishes for `q = 0`. This is the first bound with the cutoff
  `l = log (e² / q)`.
* `integral_Ioi_exp_neg_sqrt_div`: `∫_{s²}^∞ exp (-√t / B) dt = 2 B (s + B) exp (-s / B)`.
* `Real.mul_two_sub_log_sq_le`: the function `f(p) = p (2 - log p)² = p log² (e² / p)` lies below
  its tangent at every point `x ∈ (0, 1]`: `f(p) ≤ 2 L x + L (L - 2) p` with `L = 2 - log x`, for
  `0 ≤ p ≤ 1`. This tangent-line form of the concavity of `f` replaces Jensen's inequality.
* `ProbabilityTheory.expMeasure_real_Iic`, `ProbabilityTheory.memLp_id_expMeasure`: the
  distribution function of an exponential random variable, and its moments of all orders.
-/

@[expose] public section

open Set Real MeasureTheory
open scoped ENNReal NNReal

/-! ### The function `p log² (e² / p)` -/

namespace Real

/-- The case `d = -s < 0` of `sq_le_two_mul_mul_exp_sub_one_sub`, with `L = s + 2`:
`s² ≤ 2 (s + 2) (e^{-s} - 1 + s)` for `s > 0`. -/
private theorem sq_le_two_mul_add_two_mul_exp_neg {s : ℝ} (hs : 0 < s) :
    s ^ 2 ≤ 2 * (s + 2) * (exp (-s) - 1 + s) := by
  rcases le_total 2 s with hs2 | hs2
  · -- `e^{-s} > 0` suffices
    have hid : 2 * (s + 2) * (s - 1) - s ^ 2 = (s - 2) * (s + 4) + 4 := by ring
    have hpos : 0 ≤ (s - 2) * (s + 4) := mul_nonneg (sub_nonneg.2 hs2) (by linarith)
    calc s ^ 2 ≤ 2 * (s + 2) * (s - 1) := by linarith
      _ ≤ 2 * (s + 2) * (exp (-s) - 1 + s) :=
          mul_le_mul_of_nonneg_left (by linarith [exp_pos (-s)]) (by linarith)
  · -- `e^{-s} = (e^{-s/3})³ ≥ (1 - s/3)³`
    have hu : 1 - s / 3 ≤ exp (-(s / 3)) := by linarith [add_one_le_exp (-(s / 3))]
    have hcube : (1 - s / 3) ^ 3 ≤ exp (-s) := by
      calc (1 - s / 3) ^ 3 ≤ exp (-(s / 3)) ^ 3 := pow_le_pow_left₀ (by linarith) hu 3
        _ = exp (-s) := by rw [pow_succ, pow_two, ← exp_add, ← exp_add]; congr 1; ring
    have hq : 0 ≤ -2 * s ^ 2 + 14 * s + 9 := by
      have hid : -2 * s ^ 2 + 14 * s + 9 = 2 * (s * (2 - s)) + (10 * s + 9) := by ring
      have hpos : 0 ≤ s * (2 - s) := mul_nonneg hs.le (sub_nonneg.2 hs2)
      linarith
    have hlow : s ^ 2 ≤ 2 * (s + 2) * (s ^ 2 / 3 - s ^ 3 / 27) := by
      have hid : 2 * (s + 2) * (s ^ 2 / 3 - s ^ 3 / 27) - s ^ 2 =
          s ^ 2 * (-2 * s ^ 2 + 14 * s + 9) / 27 := by ring
      have hpos : 0 ≤ s ^ 2 * (-2 * s ^ 2 + 14 * s + 9) / 27 :=
        div_nonneg (mul_nonneg (sq_nonneg s) hq) (by norm_num)
      linarith
    calc s ^ 2 ≤ 2 * (s + 2) * (s ^ 2 / 3 - s ^ 3 / 27) := hlow
      _ = 2 * (s + 2) * ((1 - s / 3) ^ 3 - 1 + s) := by ring
      _ ≤ 2 * (s + 2) * (exp (-s) - 1 + s) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- The inequality behind the concavity of `p ↦ p log² (e² / p)`: `d² ≤ 2 L (e^d - 1 - d)` for
`L ≥ 2` and `d ≥ 2 - L`. -/
theorem sq_le_two_mul_mul_exp_sub_one_sub {L d : ℝ} (hL : 2 ≤ L) (hd : 2 - L ≤ d) :
    d ^ 2 ≤ 2 * L * (exp d - 1 - d) := by
  rcases le_or_gt 0 d with h0 | h0
  · -- `e^d - 1 - d ≥ d² / 2`
    have hq := quadratic_le_exp_of_nonneg h0
    calc d ^ 2 ≤ L * d ^ 2 := le_mul_of_one_le_left (sq_nonneg d) (by linarith)
      _ = 2 * L * (d ^ 2 / 2) := by ring
      _ ≤ 2 * L * (exp d - 1 - d) := by gcongr; linarith only [hq]
  -- `d = -s` with `0 < s ≤ L - 2`
  obtain ⟨s, rfl⟩ : ∃ s, d = -s := ⟨-d, by ring⟩
  have hs : 0 < s := neg_lt_zero.1 h0
  have hE : 0 ≤ exp (-s) - 1 + s := by linarith [add_one_le_exp (-s)]
  have hmain := sq_le_two_mul_add_two_mul_exp_neg hs
  calc (-s) ^ 2 = s ^ 2 := by ring
    _ ≤ 2 * (s + 2) * (exp (-s) - 1 + s) := hmain
    _ ≤ 2 * L * (exp (-s) - 1 + s) := mul_le_mul_of_nonneg_right (by linarith) hE
    _ = 2 * L * (exp (-s) - 1 - -s) := by ring

/-- **Tangent line** of `f(p) = p (2 - log p)²` at a point `x ∈ (0, 1]`: with `L = 2 - log x`,
`f(p) ≤ 2 L x + L (L - 2) p` for `0 ≤ p ≤ 1`. -/
theorem mul_two_sub_log_sq_le {p x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    p * (2 - log p) ^ 2 ≤ 2 * (2 - log x) * x + (2 - log x) * (-log x) * p := by
  have hlx : log x ≤ 0 := log_nonpos hx0.le hx1
  rcases hp0.eq_or_lt with hp | hp
  · subst hp
    simp only [mul_zero, zero_mul, add_zero]
    exact mul_nonneg (mul_nonneg zero_le_two (by linarith)) hx0.le
  · have hlp : log p ≤ 0 := log_nonpos hp0 hp1
    have hL : 2 ≤ 2 - log x := by linarith
    have hd : 2 - (2 - log x) ≤ log x - log p := by linarith
    have h1 := sq_le_two_mul_mul_exp_sub_one_sub hL hd
    have hexp : exp (log x - log p) * p = x := by
      rw [exp_sub, exp_log hx0, exp_log hp]
      field_simp
    have h2 := mul_le_mul_of_nonneg_left h1 hp0
    have h3 : p * (2 * (2 - log x) * (exp (log x - log p) - 1 - (log x - log p))) =
        2 * (2 - log x) * (x - p - p * (log x - log p)) := by
      linear_combination (2 * (2 - log x)) * hexp
    linear_combination h2.trans_eq h3

end Real

/-! ### The tail integral -/

/-- Antiderivative of `t ↦ exp (-√t / B)` on `(0, ∞)`: `-2 B (√t + B) exp (-√t / B)`. -/
private theorem hasDerivAt_antideriv_exp_neg_sqrt_div {B : ℝ} (hB : 0 < B) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (fun t => -(2 * B * (√t + B) * exp (-(√t / B)))) (exp (-(√t / B))) t := by
  have hu : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have h1 : HasDerivAt (fun u : ℝ => -(u / B)) (-(1 / B)) (√t) :=
    ((hasDerivAt_id' (√t)).div_const B).neg
  have h2 := h1.exp
  have h3 : HasDerivAt (fun u : ℝ => 2 * B * (u + B)) (2 * B * 1) (√t) :=
    ((hasDerivAt_id' (√t)).add_const B).const_mul (2 * B)
  have h4 : HasDerivAt (fun t => -(2 * B * (√t + B) * exp (-(√t / B))))
      (-(2 * B * 1 * exp (-(√t / B)) + 2 * B * (√t + B) * (exp (-(√t / B)) * -(1 / B))) *
        (1 / (2 * √t))) t :=
    ((h3.mul h2).neg).comp t (Real.hasDerivAt_sqrt ht.ne')
  refine h4.congr_deriv ?_
  field_simp
  ring

/-- The antiderivative `-2 B (√t + B) exp (-√t / B)` tends to `0` at `+∞`. -/
private theorem tendsto_antideriv_exp_neg_sqrt_div {B : ℝ} (hB : 0 < B) :
    Filter.Tendsto (fun t => -(2 * B * (√t + B) * exp (-(√t / B)))) Filter.atTop (nhds 0) := by
  have hy : Filter.Tendsto (fun t : ℝ => √t / B) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.atTop_div_const hB
  have hlim : Filter.Tendsto (fun y : ℝ => y ^ 1 * exp (-y) + exp (-y)) Filter.atTop
      (nhds 0) := by
    have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add tendsto_exp_neg_atTop_nhds_zero
    rwa [add_zero] at h
  have h := (hlim.comp hy).const_mul (-(2 * B ^ 2))
  rw [mul_zero] at h
  refine Filter.Tendsto.congr (fun t => ?_) h
  simp only [Function.comp_apply]
  field_simp

/-- The function `exp (-√t / B)` is integrable on `(s², ∞)`. -/
theorem integrableOn_Ioi_exp_neg_sqrt_div {B s : ℝ} (hB : 0 < B) (hs : 0 < s) :
    IntegrableOn (fun t => exp (-(√t / B))) (Ioi (s ^ 2)) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun t ht => hasDerivAt_antideriv_exp_neg_sqrt_div hB (lt_of_lt_of_le (by positivity) ht))
    (fun _ _ => (exp_pos _).le) (tendsto_antideriv_exp_neg_sqrt_div hB)

/-- `∫_{s²}^∞ exp (-√t / B) dt = 2 B (s + B) exp (-s / B)`. -/
theorem integral_Ioi_exp_neg_sqrt_div {B s : ℝ} (hB : 0 < B) (hs : 0 < s) :
    ∫ t in Ioi (s ^ 2), exp (-(√t / B)) = 2 * B * (s + B) * exp (-(s / B)) := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := s ^ 2)
    (f := fun t => -(2 * B * (√t + B) * exp (-(√t / B)))) (f' := fun t => exp (-(√t / B)))
    (m := 0)
    (fun t ht => hasDerivAt_antideriv_exp_neg_sqrt_div hB (lt_of_lt_of_le (by positivity) ht))
    (integrableOn_Ioi_exp_neg_sqrt_div hB hs) (tendsto_antideriv_exp_neg_sqrt_div hB)
  rw [h]
  simp only [Real.sqrt_sq hs.le]
  ring

namespace MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}

/-- The integral of `c · 1_{(0, s²]}` over `(0, ∞)` is `c s²`. -/
private theorem setIntegral_indicator_Ioc_const (c s : ℝ) :
    ∫ t in Ioi (0 : ℝ), (Ioc 0 (s ^ 2)).indicator (fun _ => c) t = c * s ^ 2 := by
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.2 Set.Ioc_subset_Ioi_self, setIntegral_const,
    Real.volume_real_Ioc_of_le (by positivity), smul_eq_mul]
  ring

/-- The integral of `1_{(s², ∞)}(t) · 4 exp (-√t / B)` over `(0, ∞)` is
`8 B (s + B) exp (-s / B)`. -/
private theorem setIntegral_indicator_Ioi_exp {B s : ℝ} (hB : 0 < B) (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), (Ioi (s ^ 2)).indicator (fun t => 4 * exp (-(√t / B))) t =
      8 * B * (s + B) * exp (-(s / B)) := by
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.2 (Set.Ioi_subset_Ioi (by positivity)), integral_const_mul,
    integral_Ioi_exp_neg_sqrt_div hB hs]
  ring

/-- `L² + 8 (L + 1) e⁻² ≤ (L + 1)²` for `L ≥ 2`, from `e² ≥ 7`. -/
private theorem sq_add_eight_mul_exp_neg_two_le {L : ℝ} (hL : 2 ≤ L) :
    L ^ 2 + 8 * (L + 1) * exp (-2) ≤ (L + 1) ^ 2 := by
  have hexp2 : (7 : ℝ) ≤ exp 2 := by
    calc (7 : ℝ) ≤ 2.7182818283 * 2.7182818283 := by norm_num
      _ ≤ exp 1 * exp 1 := by
          have h1' := Real.exp_one_gt_d9
          gcongr
      _ = exp 2 := by rw [← Real.exp_add]; norm_num
  have hE7 : exp (-2) ≤ 1 / 7 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hexp2
  have h8 := mul_le_mul_of_nonneg_left hE7 (show (0 : ℝ) ≤ 8 * (L + 1) by linarith)
  linarith

/-- Pointwise majorant of the layer-cake integrand of `X²` on `A`: below `s²` it is at most
`μ.real A`, above it at most `4 exp (-√t / B)`. -/
private theorem measureReal_sq_gt_le_majorant [IsFiniteMeasure μ] {X : Ω → ℝ} {B : ℝ}
    (hX : ∀ u, 0 ≤ u → μ.real {ω | u ≤ |X ω|} ≤ 4 * exp (-(u / B)))
    (A : Set Ω) (s : ℝ)
    {t : ℝ} (ht0 : 0 < t) :
    (μ.restrict A).real {a | t < X a ^ 2} ≤
      (Ioc 0 (s ^ 2)).indicator (fun _ => μ.real A) t +
        (Ioi (s ^ 2)).indicator (fun t => 4 * exp (-(√t / B))) t := by
  by_cases hts : t ≤ s ^ 2
  · have hnot : t ∉ Ioi (s ^ 2) := fun h => absurd hts (not_le.2 h)
    rw [indicator_of_mem (show t ∈ Ioc 0 (s ^ 2) from ⟨ht0, hts⟩), indicator_of_notMem hnot,
      add_zero]
    calc (μ.restrict A).real {a | t < X a ^ 2}
        ≤ (μ.restrict A).real univ := measureReal_mono (subset_univ _)
      _ = μ.real A := by rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter]
  · have hmem : t ∈ Ioi (s ^ 2) := not_le.1 hts
    rw [indicator_of_notMem (show t ∉ Ioc 0 (s ^ 2) from fun h => hts h.2),
      indicator_of_mem hmem, zero_add]
    have hsub : {a | t < X a ^ 2} ⊆ {a | √t ≤ |X a|} := by
      intro a ha
      have ha' : t < X a ^ 2 := ha
      calc √t ≤ √(X a ^ 2) := Real.sqrt_le_sqrt ha'.le
        _ = |X a| := Real.sqrt_sq_eq_abs _
    have hres : (μ.restrict A).real {a | t < X a ^ 2} ≤ μ.real {a | t < X a ^ 2} := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top μ _) (Measure.restrict_apply_le A _)
    calc (μ.restrict A).real {a | t < X a ^ 2}
        ≤ μ.real {a | t < X a ^ 2} := hres
      _ ≤ μ.real {a | √t ≤ |X a|} := measureReal_mono hsub
      _ ≤ 4 * exp (-(√t / B)) := hX _ (Real.sqrt_nonneg t)

/-- **Second moment on a rare event, with a free cutoff**: if `μ {|X| ≥ u} ≤ 4 exp (-u / B)` for
all `u ≥ 0`, then `∫_A X² dμ ≤ B² (l² μ A + 8 (l + 1) exp (-l))` for every set `A` and every
`l ≥ 0`. -/
theorem setIntegral_sq_le_add_of_tail [IsFiniteMeasure μ] {X : Ω → ℝ} {B : ℝ} (hB : 0 < B)
    (hX : ∀ u, 0 ≤ u → μ.real {ω | u ≤ |X ω|} ≤ 4 * exp (-(u / B))) (A : Set Ω) {l : ℝ}
    (hl : 0 ≤ l) :
    ∫ ω in A, X ω ^ 2 ∂μ ≤ B ^ 2 * (l ^ 2 * μ.real A + 8 * (l + 1) * exp (-l)) := by
  by_cases hint : Integrable (fun ω => X ω ^ 2) (μ.restrict A)
  swap
  · rw [integral_undef hint]
    have : 0 ≤ μ.real A := measureReal_nonneg
    positivity
  have key (l : ℝ) (hl : 0 < l) :
      ∫ ω in A, X ω ^ 2 ∂μ ≤ B ^ 2 * (l ^ 2 * μ.real A + 8 * (l + 1) * exp (-l)) := by
    have hs : 0 < B * l := mul_pos hB hl
    have h1 : Integrable ((Ioc 0 ((B * l) ^ 2)).indicator (fun _ => μ.real A))
        (volume.restrict (Ioi (0 : ℝ))) := by
      have hc : IntegrableOn (fun _ : ℝ => μ.real A) (Ioc 0 ((B * l) ^ 2)) := integrableOn_const
      exact (hc.mono_measure Measure.restrict_le_self).integrable_indicator measurableSet_Ioc
    have h2 : Integrable ((Ioi ((B * l) ^ 2)).indicator (fun t => 4 * exp (-(√t / B))))
        (volume.restrict (Ioi (0 : ℝ))) := by
      have hc : IntegrableOn (fun t => 4 * exp (-(√t / B))) (Ioi ((B * l) ^ 2)) :=
        (integrableOn_Ioi_exp_neg_sqrt_div hB hs).const_mul 4
      exact (hc.mono_measure Measure.restrict_le_self).integrable_indicator measurableSet_Ioi
    rw [hint.integral_eq_integral_meas_lt (ae_of_all _ fun ω => sq_nonneg (X ω))]
    refine (integral_mono_of_nonneg (ae_of_all _ fun t => measureReal_nonneg) (h1.add h2)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
        measureReal_sq_gt_le_majorant hX A (B * l) ht)).trans_eq ?_
    rw [integral_add' h1 h2, setIntegral_indicator_Ioc_const, setIntegral_indicator_Ioi_exp hB hs,
      mul_div_cancel_left₀ l hB.ne']
    ring
  rcases hl.eq_or_lt with rfl | hl
  · have hc : Continuous fun l : ℝ => B ^ 2 * (l ^ 2 * μ.real A + 8 * (l + 1) * exp (-l)) := by
      fun_prop
    exact ge_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      (eventually_nhdsWithin_of_forall key)
  · exact key l hl

/-- **Second moment on a rare event**: if `μ {|X| ≥ u} ≤ 4 exp (-u / B)` for all `u ≥ 0`,
then `∫_A X² dμ ≤ B² q (log (e² / q) + 1)²` for every set `A` of measure `q = μ A ≤ 1`. -/
theorem setIntegral_sq_le_of_tail [IsFiniteMeasure μ] {X : Ω → ℝ} {B : ℝ} (hB : 0 < B)
    (hX : ∀ u, 0 ≤ u → μ.real {ω | u ≤ |X ω|} ≤ 4 * exp (-(u / B))) {A : Set Ω}
    (hA : μ.real A ≤ 1) :
    ∫ ω in A, X ω ^ 2 ∂μ ≤ B ^ 2 * μ.real A * (3 - log (μ.real A)) ^ 2 := by
  rcases (measureReal_nonneg (μ := μ) (s := A)).eq_or_lt with hq | hq
  · have hμA : μ A = 0 := (measureReal_eq_zero_iff (measure_ne_top μ A)).1 hq.symm
    rw [setIntegral_measure_zero _ hμA, ← hq]
    simp
  -- the cutoff `l = log (e² / q)`
  obtain ⟨l, hl⟩ : ∃ l, l = 2 - log (μ.real A) := ⟨_, rfl⟩
  have hl2 : 2 ≤ l := by linarith [Real.log_nonpos hq.le hA]
  have hexp : exp (-l) = μ.real A * exp (-2) := by
    rw [hl, neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hq]
  calc ∫ ω in A, X ω ^ 2 ∂μ ≤ B ^ 2 * (l ^ 2 * μ.real A + 8 * (l + 1) * exp (-l)) :=
        setIntegral_sq_le_add_of_tail hB hX A (by linarith)
    _ = B ^ 2 * μ.real A * (l ^ 2 + 8 * (l + 1) * exp (-2)) := by rw [hexp]; ring
    _ ≤ B ^ 2 * μ.real A * (l + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (sq_add_eight_mul_exp_neg_two_le hl2)
          (mul_nonneg (sq_nonneg B) hq.le)
    _ = B ^ 2 * μ.real A * (3 - log (μ.real A)) ^ 2 := by rw [hl]; ring

end MeasureTheory

/-! ### Exponential times -/

namespace ProbabilityTheory

/-- An exponential time of rate `r` is at most `t ≥ 0` with probability `1 - exp (-(r * t))`. -/
theorem expMeasure_real_Iic {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    (expMeasure r).real (Set.Iic t) = 1 - Real.exp (-(r * t)) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [← cdf_eq_real, cdf_expMeasure_eq hr, ite_eq_left ht]

/-- An exponential random variable has moments of all orders. -/
theorem memLp_id_expMeasure {r : ℝ} (hr : 0 < r) (p : ℝ≥0) : MemLp id p (expMeasure r) := by
  refine memLp_of_mem_interior_integrableExpSet (mem_interior_iff_mem_nhds.2 <|
    Filter.mem_of_superset (Iio_mem_nhds hr) fun u (hu : u < r) => ?_) p
  change Integrable (fun x => Real.exp (u * x)) (volume.withDensity (exponentialPDF r))
  rw [integrable_withDensity_iff (f := exponentialPDF r)
    (measurable_exponentialPDFReal r).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have h : (fun x => Real.exp (u * x) * (exponentialPDF r x).toReal) =
      (Set.Ici 0).indicator fun x => r * Real.exp (-(r - u) * x) := by
    funext x
    rw [exponentialPDF_eq]
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx, Set.indicator_of_mem (Set.mem_Ici.2 hx),
        ENNReal.toReal_ofReal (by positivity), mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    · rw [ite_eq_right hx, Set.indicator_of_notMem (by simpa using hx), ENNReal.ofReal_zero,
        ENNReal.toReal_zero, mul_zero]
  rw [h, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  exact (exp_neg_integrableOn_Ioi 0 (sub_pos.2 hu)).const_mul r

end ProbabilityTheory
