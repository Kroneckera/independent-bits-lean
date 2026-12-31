/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Moments of waiting times

Mathlib-only tool. A random time `T ≥ 0` whose tail is submultiplicative,
`P(T > a + u) ≤ P(T > a) P(T > u)`, is after the time `a` not worse than a new waiting time.

* `MeasureTheory.integral_max_sub_pow_le`: `E ((T - a)⁺)ⁿ ≤ P(T > a) E Tⁿ` for `n ≥ 1`, by the
  layer-cake formula.
* `MeasureTheory.integral_pow_le_of_geometric_tail`: if `P(T > j t₀) ≤ 2⁻ʲ` for all `j`, then
  `E Tⁿ ≤ C t₀ⁿ`, where `C` bounds the partial sums of `∑ ((j + 1)ⁿ - jⁿ) / 2ʲ`.
* `MeasureTheory.integral_sq_le_of_geometric_tail`: `E T² ≤ 6 t₀²` under the same hypothesis.
-/

@[expose] public section

open Finset Set
open scoped ENNReal

/-- The partial sums of `∑_j ((j + 1)² - j²) / 2^j = 6`. -/
private theorem sum_range_sq_sub_div_eq (n : ℕ) :
    ∑ j ∈ range n, (((j : ℝ) + 1) ^ 2 - (j : ℝ) ^ 2) / 2 ^ j = 6 - (4 * (n : ℝ) + 6) / 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, ih, pow_succ]
    push_cast
    field_simp
    ring

namespace MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {T : Ω → ℝ}

/-- **The time that is still missing is not longer than a new waiting time**: if `T ≥ 0` and
`P(T > a + u) ≤ P(T > a) P(T > u)` for all `u ≥ 0`, then `E ((T - a)⁺)ⁿ ≤ P(T > a) E Tⁿ`. -/
theorem integral_max_sub_pow_le [IsFiniteMeasure μ] (hT : Measurable T) (hT0 : ∀ ω, 0 ≤ T ω)
    {a : ℝ} {n : ℕ} (hn : n ≠ 0) (hint : Integrable (fun ω => T ω ^ n) μ)
    (h : ∀ u, 0 ≤ u → μ.real {ω | a + u < T ω} ≤ μ.real {ω | a < T ω} * μ.real {ω | u < T ω}) :
    ∫ ω, max (T ω - a) 0 ^ n ∂μ ≤ μ.real {ω | a < T ω} * ∫ ω, T ω ^ n ∂μ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hS : Measurable fun ω => max (T ω - a) 0 := (hT.sub_const a).max measurable_const
  have hTfin : ∫⁻ ω, ENNReal.ofReal (T ω ^ n) ∂μ ≠ ∞ :=
    hint.lintegral_lt_top.ne
  have hlin : ∫⁻ ω, ENNReal.ofReal (max (T ω - a) 0 ^ n) ∂μ ≤
      μ {ω | a < T ω} * ∫⁻ ω, ENNReal.ofReal (T ω ^ n) ∂μ := by
    simp only [← Real.rpow_natCast]
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (f := fun ω => max (T ω - a) 0)
        (ae_of_all _ fun ω => le_max_right _ _) hS.aemeasurable hn0,
      lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ hT0) hT.aemeasurable hn0,
      mul_left_comm, ← lintegral_const_mul' _ _ (measure_ne_top _ _)]
    gcongr ENNReal.ofReal _ * ?_
    refine setLIntegral_mono' measurableSet_Ioi fun u (hu : 0 < u) => ?_
    rw [← mul_assoc]
    gcongr
    calc μ {ω | u < max (T ω - a) 0} = μ {ω | a + u < T ω} := by
          congr 1
          ext ω
          simp only [mem_ofPred_eq, lt_max_iff, hu.not_gt, or_false, lt_sub_iff_add_lt']
      _ ≤ μ {ω | a < T ω} * μ {ω | u < T ω} := by
          have := h u hu.le
          rwa [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul,
            ENNReal.toReal_le_toReal (measure_ne_top _ _)
              (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))] at this
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ω => pow_nonneg (le_max_right _ _) n) (hS.pow_const n).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => pow_nonneg (hT0 ω) n)
      (hT.pow_const n).aestronglyMeasurable, measureReal_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) hTfin) hlin

/-- **Moments from a geometric tail**: if `T ≥ 0` and `P(T > j t₀) ≤ 2⁻ʲ` for all `j`, then
`E Tⁿ ≤ C t₀ⁿ` for every bound `C` of the partial sums of `∑ ((j + 1)ⁿ - jⁿ) / 2ʲ`. -/
theorem integral_pow_le_of_geometric_tail [IsFiniteMeasure μ] (hT : Measurable T)
    (hT0 : ∀ ω, 0 ≤ T ω) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (htail : ∀ j : ℕ, μ.real {ω | j * t₀ < T ω} ≤ (1 / 2) ^ j) {n : ℕ} (hn : n ≠ 0) {C : ℝ}
    (hC : ∀ k, ∑ j ∈ range k, (((j : ℝ) + 1) ^ n - (j : ℝ) ^ n) / 2 ^ j ≤ C) :
    ∫ ω, T ω ^ n ∂μ ≤ C * t₀ ^ n := by
  have hC0 : 0 ≤ C := by simpa using hC 0
  set a : ℕ → ℝ := fun j => ((j : ℝ) + 1) ^ n - (j : ℝ) ^ n with ha_def
  have ha (j : ℕ) : 0 ≤ a j :=
    sub_nonneg.2 (pow_le_pow_left₀ (Nat.cast_nonneg j) (le_add_of_nonneg_right zero_le_one) n)
  set S : ℕ → Set Ω := fun j => {ω | (j : ℝ) * t₀ < T ω}
  have hS (j : ℕ) : MeasurableSet (S j) := measurableSet_lt measurable_const hT
  have hpt (ω : Ω) : ENNReal.ofReal (T ω ^ n) ≤
      ∑' j, (S j).indicator (fun _ => ENNReal.ofReal (t₀ ^ n * a j)) ω := by
    set N := ⌈T ω / t₀⌉₊
    have hmem (j : ℕ) (hj : j ∈ range N) : ω ∈ S j :=
      (lt_div_iff₀ ht₀).1 (Nat.lt_ceil.1 (mem_range.1 hj))
    have hsum : ∑ j ∈ range N, a j = (N : ℝ) ^ n := by
      simpa only [Nat.cast_succ, Nat.cast_zero, zero_pow hn, sub_zero] using
        sum_range_sub (fun j : ℕ => (j : ℝ) ^ n) N
    calc ENNReal.ofReal (T ω ^ n) ≤ ENNReal.ofReal (t₀ ^ n * ∑ j ∈ range N, a j) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hsum, ← mul_pow, mul_comm]
          exact pow_le_pow_left₀ (hT0 ω) ((div_le_iff₀ ht₀).1 (Nat.le_ceil (T ω / t₀))) n
      _ = ∑ j ∈ range N, (S j).indicator (fun _ => ENNReal.ofReal (t₀ ^ n * a j)) ω := by
          rw [mul_sum, ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (by positivity) (ha j)]
          exact sum_congr rfl fun j hj =>
            (Set.indicator_of_mem (hmem j hj) fun _ => ENNReal.ofReal (t₀ ^ n * a j)).symm
      _ ≤ _ := sum_le_tsum _
  have hlin : ∫⁻ ω, ENNReal.ofReal (T ω ^ n) ∂μ ≤ ENNReal.ofReal (C * t₀ ^ n) := by
    calc ∫⁻ ω, ENNReal.ofReal (T ω ^ n) ∂μ
        ≤ ∫⁻ ω, ∑' j, (S j).indicator (fun _ => ENNReal.ofReal (t₀ ^ n * a j)) ω ∂μ :=
          lintegral_mono hpt
      _ = ∑' j, ENNReal.ofReal (t₀ ^ n * a j) * μ (S j) := by
          rw [lintegral_tsum fun j => (measurable_const.indicator (hS j)).aemeasurable]
          simp_rw [lintegral_indicator_const (hS _)]
      _ ≤ ∑' j, ENNReal.ofReal (t₀ ^ n * (a j / 2 ^ j)) := tsum_le_tsum fun j => by
          rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (ha j)),
            ← mul_div_assoc, div_eq_mul_one_div, ← one_div_pow]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (htail j) (mul_nonneg (by positivity) (ha j)))
      _ ≤ ENNReal.ofReal (C * t₀ ^ n) := ENNReal.tsum_le_of_sum_range_le fun k => by
          rw [← ENNReal.ofReal_sum_of_nonneg fun j _ =>
            mul_nonneg (by positivity) (div_nonneg (ha j) (by positivity)), ← mul_sum, mul_comm]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hC k) (by positivity))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => pow_nonneg (hT0 ω) n)
    (hT.pow_const n).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin

/-- **Second moment from a geometric tail**: if `T ≥ 0` and `P(T > j t₀) ≤ 2⁻ʲ` for all `j`, then
`E T² ≤ 6 t₀²`. -/
theorem integral_sq_le_of_geometric_tail [IsFiniteMeasure μ] (hT : Measurable T)
    (hT0 : ∀ ω, 0 ≤ T ω) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (htail : ∀ j : ℕ, μ.real {ω | j * t₀ < T ω} ≤ (1 / 2) ^ j) :
    ∫ ω, T ω ^ 2 ∂μ ≤ 6 * t₀ ^ 2 :=
  integral_pow_le_of_geometric_tail hT hT0 ht₀ htail two_ne_zero fun k => by
    rw [sum_range_sq_sub_div_eq]
    exact sub_le_self _ (by positivity)

end MeasureTheory
