/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Prod
public import Percolation.Giant.CrossingRate.DesignatedRoad
public import Percolation.Giant.CrossingRate.Scalar.TailNumbers

/-!
# Variance of a scale-averaged prefix score

Two prefixes share only the waits in the shorter one. Their scalar product therefore decays
exponentially in the distance between scales. Integrating this kernel gives a bound uniform
in the truncation index. We also bound the logarithmic correction for rounding the prefix
length up to an integer. See `GUIDE.md` §8, crossing rates.
-/

@[expose] public section

open Finset MeasureTheory

namespace Percolation.CrossingRate

private theorem measurable_prefixLength (h : ℝ) :
    Measurable fun L : ℝ => ⌈h ^ 2 / Real.exp (-L) ^ 2⌉₊ :=
  Measurable.comp Nat.measurable_ceil
    (measurable_const.div (measurable_id.neg.exp.pow_const (2 : ℕ)))

/-- Each wait coefficient is measurable in the scale. -/
theorem measurable_prefixCoeff (h : ℝ) (k : ℕ) : Measurable fun L => prefixCoeff h L k :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_prefixLength h))
    measurable_id.neg.exp measurable_const

/-- The logarithmic correction is measurable in the scale. -/
theorem measurable_prefixPenalty (h : ℝ) : Measurable (prefixPenalty h) := by
  unfold prefixPenalty
  have ht : Measurable fun L : ℝ => Real.exp (-L) := measurable_id.neg.exp
  exact (measurable_from_nat.comp (measurable_prefixLength h)).mul
    (((measurable_const.sub ht).log).neg.sub ht)

private theorem prefixCoeff_mem_exp (h L : ℝ) (k : ℕ) :
    prefixCoeff h L k ∈ Set.Icc 0 (Real.exp (-L)) := by
  unfold prefixCoeff
  split
  · exact ⟨(Real.exp_pos _).le, le_rfl⟩
  · exact ⟨le_rfl, (Real.exp_pos _).le⟩

private theorem rounded_length_mul_sq_le (h : ℝ) {t : ℝ} (ht : 0 < t) :
    (⌈h ^ 2 / t ^ 2⌉₊ : ℝ) * t ^ 2 ≤ h ^ 2 + t ^ 2 := by
  refine (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le
    (sq_nonneg t)).trans_eq ?_
  rw [add_mul, div_mul_cancel₀ _ (by positivity : t ^ 2 ≠ 0), one_mul]

/-- On the averaging interval the thinning probability is small even relative to `h`. -/
theorem scale_thinning_bounds {q L : ℝ} (hq : 1 ≤ q) (hL : 12 + Real.log q ≤ L) :
    Real.exp (-L) ≤ 1 / 10000 ∧
      Real.exp (-L) ^ 2 ≤ 0.00005 * (q ^ (-(3 / 4 : ℝ)) / 40) ^ 2 := by
  have hq0 := zero_lt_one.trans_le hq
  have he : Real.exp (-12) ≤ 1 / 10000 := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
    have h : (2.718 : ℝ) ^ 12 ≤ Real.exp 12 := by exact_mod_cast Real.pow_le_exp_natCast 12
    exact le_trans (by norm_num) h
  have ht := Real.exp_le_exp.mpr (neg_le_neg hL)
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log q), Real.exp_log hq0] at ht
  have hq' : q⁻¹ ≤ q ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
  refine ⟨ht.trans ((mul_le_of_le_one_right (Real.exp_pos _).le
    (inv_le_one_of_one_le₀ hq)).trans he), ?_⟩
  have hsmall := ht.trans (mul_le_mul he hq' (by positivity) (by norm_num))
  refine (pow_le_pow_left₀ (Real.exp_pos _).le hsmall 2).trans ?_
  rw [mul_pow, div_pow (q ^ (-(3 / 4 : ℝ))), ← mul_div_assoc, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

private theorem log_remainder_mem {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 10000) :
    -Real.log (1 - t) - t ∈ Set.Icc 0 (0.501 * t ^ 2) := by
  have h1 := ht'.trans_lt (by norm_num : (1 : ℝ) / 10000 < 1)
  have hpos := sub_pos.mpr h1
  refine ⟨by linarith only [Real.log_le_sub_one_of_pos hpos], ?_⟩
  have hs := Real.abs_log_sub_add_sum_range_le (by rwa [abs_of_nonneg ht] : |t| < 1) 2
  rw [abs_of_nonneg ht] at hs
  norm_num [sum_range_succ] at hs
  have hrem : t ^ 3 / (1 - t) ≤ 0.001 * t ^ 2 := by
    rw [div_le_iff₀ hpos, pow_succ, mul_comm (0.001 : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [ht']) (sq_nonneg _)
  linarith only [(abs_le.mp (hs.trans hrem)).1]

/-- The prefix coefficients and penalty lie in the ranges needed for exponential tilting.
The rounding allowance is absorbed in the constant `0.51`. -/
theorem prefix_score_bounds {h L : ℝ} (ht : Real.exp (-L) ≤ 1 / 10000)
    (ht' : Real.exp (-L) ^ 2 ≤ 0.00005 * h ^ 2) :
    (∀ k, prefixCoeff h L k ∈ Set.Icc 0 (1 / 2)) ∧
      prefixPenalty h L ∈ Set.Icc 0 (0.51 * h ^ 2) := by
  have hp := Real.exp_pos (-L)
  have hr := log_remainder_mem hp.le ht
  refine ⟨fun k => ⟨(prefixCoeff_mem_exp h L k).1,
    (prefixCoeff_mem_exp h L k).2.trans (ht.trans (by norm_num))⟩, ?_⟩
  unfold prefixPenalty
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hr.1, ?_⟩
  refine (mul_le_mul_of_nonneg_left hr.2 (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm]
  linarith only [rounded_length_mul_sq_le h hp, ht', sq_nonneg h]

private theorem prefix_overlap_of_le (N : ℕ) (h : ℝ) {a x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) :
    ∑ k ∈ range N, prefixCoeff h x k * prefixCoeff h y k ≤
      (h ^ 2 + Real.exp (-a) ^ 2) * Real.exp (-|x - y|) := by
  let s := (range N).filter fun k => k < ⌈h ^ 2 / Real.exp (-x) ^ 2⌉₊
  have hcard : s.card ≤ ⌈h ^ 2 / Real.exp (-x) ^ 2⌉₊ := by
    exact (card_le_card (t := range _) fun k hk => mem_range.mpr (mem_filter.mp hk).2).trans_eq
      (card_range _)
  have he : Real.exp (-y) = Real.exp (-x) * Real.exp (-|x - y|) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_neg, ← Real.exp_add,
      sub_eq_add_neg, neg_add_cancel_left]
  have hc := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
    (sq_nonneg (Real.exp (-x)))).trans (rounded_length_mul_sq_le h (Real.exp_pos _))
  have hs : (s.card : ℝ) * Real.exp (-x) ^ 2 ≤ h ^ 2 + Real.exp (-a) ^ 2 :=
    hc.trans (add_le_add_right (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr (neg_le_neg hx)) 2) _)
  calc
    _ ≤ ∑ k ∈ range N, prefixCoeff h x k * Real.exp (-y) :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (prefixCoeff_mem_exp h y k).2
        (prefixCoeff_mem_exp h x k).1
    _ = (s.card : ℝ) * Real.exp (-x) ^ 2 * Real.exp (-|x - y|) := by
      simp only [prefixCoeff, ite_mul, zero_mul, ← sum_filter, sum_const, nsmul_eq_mul]
      simp only [s, he, sq, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le

private theorem prefix_overlap (N : ℕ) (h : ℝ) {a x y : ℝ} (hx : a ≤ x) (hy : a ≤ y) :
    ∑ k ∈ range N, prefixCoeff h x k * prefixCoeff h y k ≤
      (h ^ 2 + Real.exp (-a) ^ 2) * Real.exp (-|x - y|) := by
  rcases le_total x y with hxy | hyx
  · exact prefix_overlap_of_le N h hx hxy
  · simp_rw [mul_comm (prefixCoeff h x _), abs_sub_comm x y]
    exact prefix_overlap_of_le N h hy hyx

private theorem integral_exp_distance_le {a b x : ℝ} (hx : x ∈ Set.Ioc a b) :
    (∫ y in Set.Ioc a b, Real.exp (-|y - x|)) ≤ 2 := by
  have hc : Continuous fun y : ℝ => Real.exp (-|y - x|) :=
    (continuous_id.sub continuous_const).abs.neg.rexp
  rw [← intervalIntegral.integral_of_le (hx.1.le.trans hx.2),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a x)
      (hc.intervalIntegrable x b)]
  have hl : (∫ y in a..x, Real.exp (-|y - x|)) = ∫ y in a..x, Real.exp (y - x) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le hx.1.le] at hy
    dsimp only
    rw [abs_of_nonpos (sub_nonpos.mpr hy.2), neg_neg]
  have hr : (∫ y in x..b, Real.exp (-|y - x|)) = ∫ y in x..b, Real.exp (x - y) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le hx.2] at hy
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr hy.1), neg_sub]
  rw [hl, hr, intervalIntegral.integral_comp_sub_right Real.exp,
    intervalIntegral.integral_comp_sub_left Real.exp, integral_exp, integral_exp,
    sub_self, Real.exp_zero]
  linarith only [Real.exp_pos (a - x), Real.exp_pos (x - b)]

private theorem integrated_overlap_le {a b : ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    (hw₀ : ∀ x, 0 ≤ w x) (N : ℕ) (h : ℝ) :
    ∑ k ∈ range N, (∫ x in Set.Ioc a b, w x * prefixCoeff h x k) ^ 2 ≤
      2 * (h ^ 2 + Real.exp (-a) ^ 2) * ∫ x in Set.Ioc a b, w x ^ 2 := by
  let μ := volume.restrict (Set.Ioc a b)
  let f (k : ℕ) (x : ℝ) := w x * prefixCoeff h x k
  let K (z : ℝ × ℝ) := Real.exp (-|z.2 - z.1|) * w z.1 ^ 2
  let c := h ^ 2 + Real.exp (-a) ^ 2
  have hc : 0 ≤ c := by unfold c; positivity
  have hf (k : ℕ) : Integrable (f k) μ := by
    have hcont : Continuous fun x => w x * Real.exp (-x) := hw.mul continuous_id.neg.rexp
    refine (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).mono'
      (hw.measurable.mul (measurable_prefixCoeff h k)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw₀ x) (prefixCoeff_mem_exp h x k).1)]
    exact mul_le_mul_of_nonneg_left (prefixCoeff_mem_exp h x k).2 (hw₀ x)
  have hK : Integrable K (μ.prod μ) := by
    have hcont : Continuous K :=
      (continuous_snd.sub continuous_fst).abs.neg.rexp.mul ((hw.comp continuous_fst).pow 2)
    unfold μ
    rw [Measure.prod_restrict]
    exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hrow : (∫ z, K z ∂μ.prod μ) ≤ 2 * ∫ x, w x ^ 2 ∂μ := by
    rw [integral_prod _ hK, ← integral_const_mul]
    refine integral_mono_ae hK.integral_prod_left
      (((hw.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul _) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
      with x hx
    simp only [K, integral_mul_const]
    exact mul_le_mul_of_nonneg_right (integral_exp_distance_le hx) (sq_nonneg _)
  have hprod (k : ℕ) := (hf k).mul_prod (hf k)
  calc
    _ = ∫ z, ∑ k ∈ range N, f k z.1 * f k z.2 ∂μ.prod μ := by
      rw [integral_finsetSum _ fun k _ => hprod k]
      exact sum_congr rfl fun k _ => (sq _).trans (integral_prod_mul (f k) (f k)).symm
    _ ≤ ∫ z, c / 2 * (K z + K z.swap) ∂μ.prod μ := by
      refine integral_mono_ae (integrable_finsetSum _ fun k _ => hprod k)
        ((hK.add hK.swap).const_mul _) ?_
      have hm : ∀ᵐ z ∂μ.prod μ, z ∈ Set.Ioc a b ×ˢ Set.Ioc a b := by
        unfold μ
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      filter_upwards [hm] with z hz
      obtain ⟨x, y⟩ := z
      have hpair := prefix_overlap N h hz.1.1.le hz.2.1.le
      change ∑ k ∈ range N, (w x * prefixCoeff h x k) * (w y * prefixCoeff h y k) ≤ _
      simp_rw [mul_mul_mul_comm (w x) _ (w y), ← mul_sum]
      refine (mul_le_mul_of_nonneg_left hpair (mul_nonneg (hw₀ x) (hw₀ y))).trans ?_
      have ham : w x * w y ≤ (w x ^ 2 + w y ^ 2) / 2 := by
        linarith only [two_mul_le_add_sq (w x) (w y)]
      refine (mul_le_mul_of_nonneg_right ham (mul_nonneg hc (Real.exp_pos _).le)).trans_eq ?_
      simp only [K, Prod.swap, abs_sub_comm y x, c]
      ring
    _ = c * ∫ z, K z ∂μ.prod μ := by
      have hswap : Integrable (fun z => K z.swap) (μ.prod μ) := hK.swap
      rw [integral_const_mul, integral_add hK hswap, integral_prod_swap]
      ring
    _ ≤ _ := by
      rw [mul_comm 2, mul_assoc]
      exact mul_le_mul_of_nonneg_left hrow hc

/-- The variance proxy of the normalized, scale-averaged prefix score is bounded
independently of the number of waits. The term `exp (-a) ^ 2` pays for rounding up. -/
theorem sum_sq_integral_prefixCoeff_le {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}
    (hw : Continuous w) (hw₀ : ∀ x, 0 ≤ w x) (N : ℕ) (h J : ℝ) :
    ∑ k ∈ range N, ((∫ x in a..b, w x * prefixCoeff h x k) / J) ^ 2 ≤
      2 * (h ^ 2 + Real.exp (-a) ^ 2) * (∫ x in a..b, w x ^ 2) / J ^ 2 := by
  simp only [intervalIntegral.integral_of_le hab, div_pow, ← sum_div]
  exact div_le_div_of_nonneg_right (integrated_overlap_le hw hw₀ N h) (sq_nonneg _)

end Percolation.CrossingRate
