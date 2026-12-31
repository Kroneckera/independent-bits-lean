/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# An exponential moment from an exponential tail

Mathlib-only tool. If a random natural number `N` satisfies `P(N ≥ n) ≤ C exp (-a n)` for all `n`,
then `E exp (s N) ≤ 2` for some `s > 0` that may be chosen below any given positive number
(`MeasureTheory.exists_lintegral_exp_mul_natCast_le_two`).
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

/-- **An exponential moment from an exponential tail.** Let `N` be a random natural number with
`P(N ≥ n) ≤ C exp (-a n)` for all `n`, where `a > 0`. Then `E exp (s N) ≤ 2` for some
`s ∈ (0, b]`, for every `b > 0`. No measurability of `N` is needed. -/
theorem exists_lintegral_exp_mul_natCast_le_two {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : Ω → ℕ} {C a b : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (hb : 0 < b) (h : ∀ n : ℕ, μ {ω | n ≤ N ω} ≤ ENNReal.ofReal (C * Real.exp (-(a * n)))) :
    ∃ s, 0 < s ∧ s ≤ b ∧ ∫⁻ ω, ENNReal.ofReal (Real.exp (s * N ω)) ∂μ ≤ 2 := by
  -- the geometric sum at the rate `a / 2`
  set r := Real.exp (-(a / 2)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set D := C * (1 - r)⁻¹ with hD
  have hD0 : 0 ≤ D := mul_nonneg hC (inv_nonneg.2 (by linarith))
  -- the choice of `s`: at most `b` and `a / 2`, and `(exp s - 1) D ≤ 1`
  obtain ⟨s, hs0, hsb, hsa, hsD⟩ : ∃ s, 0 < s ∧ s ≤ b ∧ s ≤ a / 2 ∧ (Real.exp s - 1) * D ≤ 1 := by
    have hD1 : 0 < (D + 1)⁻¹ := inv_pos.2 (by linarith)
    have hlog : 0 < Real.log (1 + (D + 1)⁻¹) := Real.log_pos (by linarith)
    refine ⟨min (min b (a / 2)) (Real.log (1 + (D + 1)⁻¹)), lt_min (lt_min hb (by linarith)) hlog,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    have hle : Real.exp (min (min b (a / 2)) (Real.log (1 + (D + 1)⁻¹))) - 1 ≤ (D + 1)⁻¹ := by
      rw [sub_le_iff_le_add']
      exact (Real.exp_le_exp.2 (min_le_right _ _)).trans_eq (Real.exp_log (by positivity))
    calc _ ≤ (D + 1)⁻¹ * D := mul_le_mul_of_nonneg_right hle hD0
      _ ≤ (D + 1)⁻¹ * (D + 1) := by gcongr; linarith
      _ = 1 := inv_mul_cancel₀ (by linarith)
  refine ⟨s, hs0, hsb, ?_⟩
  have hs1 : 0 ≤ Real.exp s - 1 := by linarith [Real.one_le_exp hs0.le]
  set S : ℕ → Set Ω := fun j => toMeasurable μ {ω | j + 1 ≤ N ω}
  -- a telescoping sum over the values below `N`
  have hpt (ω : Ω) : ENNReal.ofReal (Real.exp (s * N ω)) ≤ 1 + ∑' j : ℕ,
      (S j).indicator (fun _ => ENNReal.ofReal ((Real.exp s - 1) * Real.exp (s * j))) ω := by
    have htel (n : ℕ) : Real.exp (s * n) =
        1 + ∑ j ∈ Finset.range n, (Real.exp s - 1) * Real.exp (s * j) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ← ih, Nat.cast_succ, mul_add, mul_one, Real.exp_add]
        ring
    rw [htel, ENNReal.ofReal_add zero_le_one
      (Finset.sum_nonneg fun j _ => mul_nonneg hs1 (Real.exp_pos _).le), ENNReal.ofReal_one,
      ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg hs1 (Real.exp_pos _).le]
    gcongr
    refine (Finset.sum_congr rfl fun j hj => ?_).trans_le (sum_le_tsum (Finset.range (N ω)))
    have hω : ω ∈ S j := subset_toMeasurable μ {ω | j + 1 ≤ N ω} (Finset.mem_range.1 hj)
    rw [Set.indicator_of_mem hω]
  have hterm (j : ℕ) : ENNReal.ofReal ((Real.exp s - 1) * Real.exp (s * j)) * μ (S j) ≤
      ENNReal.ofReal ((Real.exp s - 1) * C * r ^ j) := by
    rw [measure_toMeasurable]
    refine (mul_le_mul_right (h (j + 1)) _).trans ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hs1 (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (Real.exp s - 1) * Real.exp (s * j) * (C * Real.exp (-(a * (j + 1 : ℕ))))
        = (Real.exp s - 1) * C * Real.exp (s * j + -(a * (j + 1 : ℕ))) := by
          rw [Real.exp_add]
          ring
      _ ≤ (Real.exp s - 1) * C * Real.exp (j * -(a / 2)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg hs1 hC)
          have := mul_le_mul_of_nonneg_right hsa (Nat.cast_nonneg (α := ℝ) j)
          push_cast
          linarith
      _ = (Real.exp s - 1) * C * r ^ j := by rw [hr, Real.exp_natCast_mul]
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (s * N ω)) ∂μ
      ≤ ∫⁻ ω, (1 + ∑' j : ℕ, (S j).indicator
          (fun _ => ENNReal.ofReal ((Real.exp s - 1) * Real.exp (s * j))) ω) ∂μ :=
        lintegral_mono hpt
    _ = 1 + ∑' j : ℕ, ENNReal.ofReal ((Real.exp s - 1) * Real.exp (s * j)) * μ (S j) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_tsum fun j => (measurable_const.indicator
            (measurableSet_toMeasurable μ _)).aemeasurable]
        exact congrArg _ (tsum_congr fun j =>
          lintegral_indicator_const (measurableSet_toMeasurable μ _) _)
    _ ≤ 1 + ∑' j : ℕ, ENNReal.ofReal ((Real.exp s - 1) * C * r ^ j) := by
        gcongr with j
        exact hterm j
    _ = 1 + ENNReal.ofReal ((Real.exp s - 1) * D) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun j => mul_nonneg (mul_nonneg hs1 hC) (pow_nonneg hr0 j))
          ((summable_geometric_of_lt_one hr0 hr1).mul_left _), tsum_mul_left,
          tsum_geometric_of_lt_one hr0 hr1, mul_assoc]
    _ ≤ 1 + 1 := by
        gcongr
        exact ENNReal.ofReal_le_one.2 hsD
    _ = 2 := one_add_one_eq_two

end MeasureTheory
