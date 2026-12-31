/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.MidpointQuantization.Defs

/-!
# Expressing energy by moments

Integrate the truncated powers of each atom and their pairwise products. The resulting
formula involves the first four moments and two absolute difference moments.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped Topology

namespace Percolation

/-- Raw and ordered moments of a finite weighted family. -/
noncomputable def MomentData.ofFinset (S : Finset ℝ) (w : ℝ → ℝ) : MomentData :=
  ⟨![∑ a ∈ S, w a * a, ∑ a ∈ S, w a * a ^ 2, ∑ a ∈ S, w a * a ^ 3,
      ∑ a ∈ S, w a * a ^ 4],
    1 / 2 * ∑ a ∈ S, ∑ b ∈ S, w a * w b * |a - b|,
    1 / 2 * ∑ a ∈ S, ∑ b ∈ S, w a * w b * |a - b| ^ 3⟩

/-- The step function `y ↦ if c ≤ y then k else 0` is monotone when `0 ≤ k`. -/
private theorem monotone_step (c k : ℝ) (hk : 0 ≤ k) :
    Monotone (fun y : ℝ => if c ≤ y then k else 0) := by
  intro y z hyz
  dsimp only
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (le_trans h1 hyz) h2
  · exact hk
  · exact le_rfl

/-- Integral of a step function: `∫₀ᵗ (if c ≤ y then k else 0) dy = k * (t - c)₊`. -/
private theorem integral_step_eq {c k t : ℝ} (hk : 0 ≤ k) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    ∫ y in (0:ℝ)..t, (if c ≤ y then k else 0) = k * max 0 (t - c) := by
  have hmono := monotone_step c k hk
  have hae : ∀ᵐ y ∂(volume : Measure ℝ), y ∉ ({c} : Set ℝ) :=
    (Set.countable_singleton c).ae_notMem volume
  rcases le_total c t with hct | htc
  · have h1 : ∫ y in (0:ℝ)..c, (if c ≤ y then k else 0) = ∫ _ in (0:ℝ)..c, (0:ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hae] with y hy hyI
      rw [Set.uIoc_of_le hc] at hyI
      have hyc : y < c := lt_of_le_of_ne hyI.2 (fun h => hy (Set.mem_singleton_iff.mpr h))
      simp [not_le.mpr hyc]
    have h2 : ∫ y in c..t, (if c ≤ y then k else 0) = ∫ _ in c..t, k := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [Set.uIcc_of_le hct] at hy
      simp [hy.1]
    rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := c) (c := t)
      hmono.intervalIntegrable hmono.intervalIntegrable, h1, h2, intervalIntegral.integral_zero,
      zero_add, intervalIntegral.integral_const, max_eq_right (sub_nonneg.mpr hct), smul_eq_mul,
      mul_comm]
  · have h1 : ∫ y in (0:ℝ)..t, (if c ≤ y then k else 0) = ∫ _ in (0:ℝ)..t, (0:ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hae] with y hy hyI
      rw [Set.uIoc_of_le ht] at hyI
      have hyc : y < c :=
        lt_of_le_of_ne (le_trans hyI.2 htc) (fun h => hy (Set.mem_singleton_iff.mpr h))
      simp [not_le.mpr hyc]
    rw [h1, intervalIntegral.integral_zero, max_eq_left (show t - c ≤ 0 by linarith), mul_zero]

/-- `∫₀¹ (t - c)₊ dt = (1 - c) ^ 2 / 2` for `c ∈ [0, 1]`. -/
private theorem integral_max_sub_eq {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ t in (0:ℝ)..1, max 0 (t - c) = (1 - c) ^ 2 / 2 := by
  have hcont : Continuous fun t : ℝ => max 0 (t - c) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := c) (c := 1)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have h1 : ∫ t in (0:ℝ)..c, max 0 (t - c) = ∫ _ in (0:ℝ)..c, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hc0] at ht
    simp only [max_eq_left (show t - c ≤ 0 by linarith [ht.2])]
  have h2 : ∫ t in c..(1:ℝ), max 0 (t - c) = ∫ t in c..(1:ℝ), (t - c) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hc1] at ht
    simp only [max_eq_right (show (0:ℝ) ≤ t - c by linarith [ht.1])]
  rw [h1, h2, intervalIntegral.integral_zero, zero_add, intervalIntegral.integral_sub,
    integral_id, intervalIntegral.integral_const]
  · simp only [smul_eq_mul]
    ring
  all_goals (apply Continuous.intervalIntegrable; fun_prop)

/-- `∫₀¹ t² (t - c)₊ dt = 1 / 4 - c / 3 + c ^ 4 / 12` for `c ∈ [0, 1]`. -/
private theorem integral_t2_max_sub {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ t in (0:ℝ)..1, t ^ 2 * max 0 (t - c) = 1 / 4 - c / 3 + c ^ 4 / 12 := by
  have hcont : Continuous fun t : ℝ => t ^ 2 * max 0 (t - c) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := c) (c := 1)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have h1 : ∫ t in (0:ℝ)..c, t ^ 2 * max 0 (t - c) = ∫ _ in (0:ℝ)..c, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hc0] at ht
    simp only [max_eq_left (show t - c ≤ 0 by linarith [ht.2]), mul_zero]
  have h2 : ∫ t in c..(1:ℝ), t ^ 2 * max 0 (t - c)
      = ∫ t in c..(1:ℝ), (t ^ 3 - c * t ^ 2) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hc1] at ht
    simp only [max_eq_right (show (0:ℝ) ≤ t - c by linarith [ht.1])]
    ring
  rw [h1, h2, intervalIntegral.integral_zero, zero_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  · norm_num
    ring
  all_goals (apply Continuous.intervalIntegrable; fun_prop)

/-- `∫₀¹ (t - a)₊ (t - b)₊ dt` for `0 ≤ a ≤ b ≤ 1`. -/
private theorem integral_max_prod_le {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    ∫ t in (0:ℝ)..1, max 0 (t - a) * max 0 (t - b) =
      ((1 - a) ^ 2 * (1 - b) + (1 - a) * (1 - b) ^ 2) / 4 - ((1 - a) ^ 3 + (1 - b) ^ 3) / 12
        + (b - a) ^ 3 / 12 := by
  have hcont : Continuous fun t : ℝ => max 0 (t - a) * max 0 (t - b) := by fun_prop
  have hb0 : 0 ≤ b := le_trans ha0 hab
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := b) (c := 1)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have h1 : ∫ t in (0:ℝ)..b, max 0 (t - a) * max 0 (t - b) = ∫ _ in (0:ℝ)..b, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hb0] at ht
    simp only [max_eq_left (show t - b ≤ 0 by linarith [ht.2]), mul_zero]
  have h2 : ∫ t in b..(1:ℝ), max 0 (t - a) * max 0 (t - b)
      = ∫ t in b..(1:ℝ), (t ^ 2 - (a + b) * t + a * b) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hb1] at ht
    simp only [max_eq_right (show (0:ℝ) ≤ t - a by linarith [ht.1]),
      max_eq_right (show (0:ℝ) ≤ t - b by linarith [ht.1])]
    ring
  rw [h1, h2, intervalIntegral.integral_zero, zero_add, intervalIntegral.integral_add,
    intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_id, intervalIntegral.integral_const]
  · simp only [smul_eq_mul]
    norm_num
    ring
  all_goals (apply Continuous.intervalIntegrable; fun_prop)

/-- Symmetric form of `integral_max_prod_le` with `|a - b|`. -/
private theorem integral_max_prod {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) :
    ∫ t in (0:ℝ)..1, max 0 (t - a) * max 0 (t - b) =
      ((1 - a) ^ 2 * (1 - b) + (1 - a) * (1 - b) ^ 2) / 4 - ((1 - a) ^ 3 + (1 - b) ^ 3) / 12
        + |a - b| ^ 3 / 12 := by
  rcases le_total a b with hab | hab
  · rw [integral_max_prod_le ha0 hab hb1, abs_of_nonpos (by linarith : a - b ≤ 0)]
    ring
  · have e : ∫ t in (0:ℝ)..1, max 0 (t - a) * max 0 (t - b)
        = ∫ t in (0:ℝ)..1, max 0 (t - b) * max 0 (t - a) :=
      intervalIntegral.integral_congr fun t _ => mul_comm _ _
    rw [e, integral_max_prod_le hb0 hab ha1, abs_of_nonneg (by linarith : 0 ≤ a - b)]
    ring

/-- Pointwise splitting `t · 𝟙[a ≤ t] k = k (t - a)₊ + 𝟙[a ≤ t] a k`. -/
private theorem t_mul_step_eq {a k : ℝ} (t : ℝ) :
    t * (if a ≤ t then k else 0) = k * max 0 (t - a) + (if a ≤ t then a * k else 0) := by
  by_cases h : a ≤ t
  · simp only [h, ↓reduceIte]
    rw [max_eq_right (sub_nonneg.mpr h)]
    ring
  · simp only [h, ↓reduceIte]
    rw [max_eq_left (show t - a ≤ 0 by linarith [not_le.mp h])]
    ring

/-- The function `t ↦ t · (if a ≤ t then k else 0)` is interval integrable. -/
private theorem integrable_t_mul_step {a k : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k) (p q : ℝ) :
    IntervalIntegrable (fun t : ℝ => t * (if a ≤ t then k else 0)) volume p q := by
  have hc : Continuous fun t : ℝ => k * max 0 (t - a) := by fun_prop
  simp only [t_mul_step_eq]
  exact (hc.intervalIntegrable p q).add
    (monotone_step a (a * k) (mul_nonneg ha hk)).intervalIntegrable

/-- `∫₀¹ t · (if a ≤ t then k else 0) dt = k (1 - a²) / 2` for `a ∈ [0, 1]`, `k ≥ 0`. -/
private theorem integral_t_step {a k : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hk : 0 ≤ k) :
    ∫ t in (0:ℝ)..1, t * (if a ≤ t then k else 0) = k * ((1 - a ^ 2) / 2) := by
  have hc : Continuous fun t : ℝ => k * max 0 (t - a) := by fun_prop
  simp only [t_mul_step_eq]
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    (monotone_step a (a * k) (mul_nonneg ha hk)).intervalIntegrable,
    intervalIntegral.integral_const_mul, integral_max_sub_eq ha ha1,
    integral_step_eq (mul_nonneg ha hk) ha zero_le_one, max_eq_right (sub_nonneg.mpr ha1)]
  ring

/-- Linear sum of the `t`-moments of the `(t - a)₊` family. -/
private theorem integral_sum_P (S : Finset ℝ) (w : ℝ → ℝ) (hS : ∀ a ∈ S, a ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0:ℝ)..1, (∑ a ∈ S, w a * max 0 (t - a)) = ∑ a ∈ S, w a * ((1 - a) ^ 2 / 2) := by
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun a ha => by
      rw [intervalIntegral.integral_const_mul, integral_max_sub_eq (hS a ha).1 (hS a ha).2]
  · intro a _
    apply Continuous.intervalIntegrable
    fun_prop

/-- Second moment of the `(t - a)₊` family against `t²`. -/
private theorem integral_sum_t2_P (S : Finset ℝ) (w : ℝ → ℝ) (hS : ∀ a ∈ S, a ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0:ℝ)..1, t ^ 2 * (∑ a ∈ S, w a * max 0 (t - a))
      = ∑ a ∈ S, w a * (1 / 4 - a / 3 + a ^ 4 / 12) := by
  have hpt : ∀ t : ℝ, t ^ 2 * (∑ a ∈ S, w a * max 0 (t - a))
      = ∑ a ∈ S, w a * (t ^ 2 * max 0 (t - a)) := by
    intro t
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [hpt]
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun a ha => by
      rw [intervalIntegral.integral_const_mul, integral_t2_max_sub (hS a ha).1 (hS a ha).2]
  · intro a _
    apply Continuous.intervalIntegrable
    fun_prop

/-- Quadratic moment of the `(t - a)₊` family as a double sum. -/
private theorem integral_sum_P_sq (S : Finset ℝ) (w : ℝ → ℝ) (hS : ∀ a ∈ S, a ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0:ℝ)..1, (∑ a ∈ S, w a * max 0 (t - a)) ^ 2
      = ∑ a ∈ S, ∑ b ∈ S, w a * w b * (((1 - a) ^ 2 * (1 - b) + (1 - a) * (1 - b) ^ 2) / 4
          - ((1 - a) ^ 3 + (1 - b) ^ 3) / 12 + |a - b| ^ 3 / 12) := by
  have hpt : ∀ t : ℝ, (∑ a ∈ S, w a * max 0 (t - a)) ^ 2
      = ∑ a ∈ S, ∑ b ∈ S, w a * w b * (max 0 (t - a) * max 0 (t - b)) := by
    intro t
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [hpt]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun b hb => ?_
      rw [intervalIntegral.integral_const_mul,
        integral_max_prod (hS a ha).1 (hS a ha).2 (hS b hb).1 (hS b hb).2]
    · intro b _
      apply Continuous.intervalIntegrable
      fun_prop
  · intro a _
    apply Continuous.intervalIntegrable
    fun_prop

/-- Second moment of the discrete distribution function as a double sum. -/
private theorem integral_discreteCDF_sq (S : Finset ℝ) (w : ℝ → ℝ)
    (hS : ∀ a ∈ S, a ∈ Icc (0 : ℝ) 1) (hw : ∀ a ∈ S, 0 ≤ w a) :
    ∫ t in (0:ℝ)..1, discreteCDF S w t ^ 2 = ∑ a ∈ S, ∑ b ∈ S, w a * w b * (1 - max a b) := by
  have hpt : ∀ t : ℝ, discreteCDF S w t ^ 2
      = ∑ a ∈ S, ∑ b ∈ S, (if max a b ≤ t then w a * w b else 0) := by
    intro t
    unfold discreteCDF
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h1 : a ≤ t <;> by_cases h2 : b ≤ t <;> simp [h1, h2, max_le_iff]
  simp only [hpt]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun b hb => ?_
      rw [integral_step_eq (mul_nonneg (hw a ha) (hw b hb))
        (le_max_of_le_left (hS a ha).1) zero_le_one,
        max_eq_right (sub_nonneg.mpr (max_le (hS a ha).2 (hS b hb).2))]
    · intro b hb
      exact (monotone_step _ _ (mul_nonneg (hw a ha) (hw b hb))).intervalIntegrable
  · intro a ha
    apply Monotone.intervalIntegrable
    intro x y hxy
    exact Finset.sum_le_sum fun b hb => monotone_step _ _ (mul_nonneg (hw a ha) (hw b hb)) hxy

/-- First moment of the discrete distribution function against `t`. -/
private theorem integral_t_discreteCDF (S : Finset ℝ) (w : ℝ → ℝ)
    (hS : ∀ a ∈ S, a ∈ Icc (0 : ℝ) 1) (hw : ∀ a ∈ S, 0 ≤ w a) :
    ∫ t in (0:ℝ)..1, t * discreteCDF S w t = ∑ a ∈ S, w a * ((1 - a ^ 2) / 2) := by
  have hpt : ∀ t : ℝ, t * discreteCDF S w t
      = ∑ a ∈ S, t * (if a ≤ t then w a else 0) := by
    intro t
    unfold discreteCDF
    rw [Finset.mul_sum]
  simp only [hpt]
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun a ha => integral_t_step (hS a ha).1 (hS a ha).2 (hw a ha)
  · intro a ha
    exact integrable_t_mul_step (hS a ha).1 (hw a ha) 0 1

/-- `max a b = (a + b + |a - b|) / 2`. -/
private theorem max_eq_half_sum_abs (a b : ℝ) : max a b = 1 / 2 * (a + b + |a - b|) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith : a - b ≤ 0)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith : 0 ≤ a - b)]
    ring

/-- `∑ w(a) (1 - a)² = 1 - 2 m₁ + m₂` for a probability weight. -/
private theorem sum_w_mul_one_sub_sq (S : Finset ℝ) (w : ℝ → ℝ) (hsum : ∑ a ∈ S, w a = 1) :
    ∑ a ∈ S, w a * (1 - a) ^ 2 = 1 - 2 * (∑ a ∈ S, w a * a) + (∑ a ∈ S, w a * a ^ 2) := by
  have e : ∀ a : ℝ, w a * (1 - a) ^ 2 = w a - 2 * (w a * a) + w a * a ^ 2 := fun a => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]

/-- `∑ w(a) (1 - a) = 1 - m₁` for a probability weight. -/
private theorem sum_w_mul_one_sub (S : Finset ℝ) (w : ℝ → ℝ) (hsum : ∑ a ∈ S, w a = 1) :
    ∑ a ∈ S, w a * (1 - a) = 1 - (∑ a ∈ S, w a * a) := by
  have e : ∀ a : ℝ, w a * (1 - a) = w a - w a * a := fun a => by ring
  simp only [e, Finset.sum_sub_distrib, hsum]

/-- `∑ w(a) (1 - a)³ = 1 - 3 m₁ + 3 m₂ - m₃` for a probability weight. -/
private theorem sum_w_mul_one_sub_cube (S : Finset ℝ) (w : ℝ → ℝ) (hsum : ∑ a ∈ S, w a = 1) :
    ∑ a ∈ S, w a * (1 - a) ^ 3
      = 1 - 3 * (∑ a ∈ S, w a * a) + 3 * (∑ a ∈ S, w a * a ^ 2) - (∑ a ∈ S, w a * a ^ 3) := by
  have e : ∀ a : ℝ, w a * (1 - a) ^ 3
      = w a - 3 * (w a * a) + 3 * (w a * a ^ 2) - w a * a ^ 3 := fun a => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]

/-- `∑ w(a) (1 - a)² / 2 = (1 - 2 m₁ + m₂) / 2`. -/
private theorem sum_w_mul_half_sq (S : Finset ℝ) (w : ℝ → ℝ) (hsum : ∑ a ∈ S, w a = 1) :
    ∑ a ∈ S, w a * ((1 - a) ^ 2 / 2)
      = (1 - 2 * (∑ a ∈ S, w a * a) + (∑ a ∈ S, w a * a ^ 2)) / 2 := by
  rw [← sum_w_mul_one_sub_sq S w hsum, Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- `∑ w(a) (1 / 4 - a / 3 + a⁴ / 12) = 1 / 4 - m₁ / 3 + m₄ / 12`. -/
private theorem sum_w_mul_t2 (S : Finset ℝ) (w : ℝ → ℝ) (hsum : ∑ a ∈ S, w a = 1) :
    ∑ a ∈ S, w a * (1 / 4 - a / 3 + a ^ 4 / 12)
      = 1 / 4 - (∑ a ∈ S, w a * a) / 3 + (∑ a ∈ S, w a * a ^ 4) / 12 := by
  have e : ∀ a : ℝ, w a * (1 / 4 - a / 3 + a ^ 4 / 12)
      = w a * (1 / 4) - (w a * a) / 3 + (w a * a ^ 4) / 12 := fun a => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, hsum, one_mul]

/-- `∑ w(a) (1 - a²) / 2 = (1 - m₂) / 2`. -/
private theorem sum_w_mul_t_half (S : Finset ℝ) (w : ℝ → ℝ) (hsum : ∑ a ∈ S, w a = 1) :
    ∑ a ∈ S, w a * ((1 - a ^ 2) / 2) = (1 - (∑ a ∈ S, w a * a ^ 2)) / 2 := by
  have e : ∀ a : ℝ, w a * ((1 - a ^ 2) / 2) = (w a - w a * a ^ 2) / 2 := fun a => by ring
  simp only [e, ← Finset.sum_div, Finset.sum_sub_distrib, hsum]

/-- The double sum of the kernel `∫ (t - a)₊ (t - b)₊ dt` equals the moment expression for the
second moment of the cumulative energy. -/
private theorem sum_pair_kernel (S : Finset ℝ) (w : ℝ → ℝ) (hsum : ∑ a ∈ S, w a = 1) :
    ∑ a ∈ S, ∑ b ∈ S, w a * w b * (((1 - a) ^ 2 * (1 - b) + (1 - a) * (1 - b) ^ 2) / 4
          - ((1 - a) ^ 3 + (1 - b) ^ 3) / 12 + |a - b| ^ 3 / 12)
      = (1 - (∑ a ∈ S, w a * a)) * (1 - 2 * (∑ a ∈ S, w a * a) + (∑ a ∈ S, w a * a ^ 2)) / 2
        - (1 - 3 * (∑ a ∈ S, w a * a) + 3 * (∑ a ∈ S, w a * a ^ 2) - (∑ a ∈ S, w a * a ^ 3)) / 6
        + (1 / 2 * ∑ a ∈ S, ∑ b ∈ S, w a * w b * |a - b| ^ 3) / 6 := by
  have e : ∀ a b : ℝ, w a * w b * (((1 - a) ^ 2 * (1 - b) + (1 - a) * (1 - b) ^ 2) / 4
          - ((1 - a) ^ 3 + (1 - b) ^ 3) / 12 + |a - b| ^ 3 / 12)
      = 1 / 4 * ((w a * (1 - a) ^ 2) * (w b * (1 - b)))
        + 1 / 4 * ((w a * (1 - a)) * (w b * (1 - b) ^ 2))
        - 1 / 12 * ((w a * (1 - a) ^ 3) * w b) - 1 / 12 * (w a * (w b * (1 - b) ^ 3))
        + 1 / 12 * (w a * w b * |a - b| ^ 3) := by
    intro a b
    ring
  have hA := sum_w_mul_one_sub_sq S w hsum
  have hB := sum_w_mul_one_sub S w hsum
  have hC := sum_w_mul_one_sub_cube S w hsum
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hA, hB, hC, hsum, mul_one, one_mul]
  ring

/-- The double sum of `1 - max a b` equals `1 - m₁ - I₁`. -/
private theorem sum_pair_max (S : Finset ℝ) (w : ℝ → ℝ) (hsum : ∑ a ∈ S, w a = 1) :
    ∑ a ∈ S, ∑ b ∈ S, w a * w b * (1 - max a b)
      = 1 - (∑ a ∈ S, w a * a) - 1 / 2 * (∑ a ∈ S, ∑ b ∈ S, w a * w b * |a - b|) := by
  have e : ∀ a b : ℝ, w a * w b * (1 - max a b)
      = w a * w b - 1 / 2 * ((w a * a) * w b) - 1 / 2 * (w a * (w b * b))
        - 1 / 2 * (w a * w b * |a - b|) := by
    intro a b
    rw [max_eq_half_sum_abs a b]
    ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum,
    mul_one, one_mul]
  ring

/-- **Exact energy-moment identity** for any finitely supported probability law `(S, w)` on
`[0, 1]`. -/
theorem midpointEnergy_eq_energyOfMoments (S : Finset ℝ) (w : ℝ → ℝ)
    (hS : ∀ a ∈ S, a ∈ Icc (0 : ℝ) 1) (hw : ∀ a ∈ S, 0 ≤ w a) (hsum : ∑ a ∈ S, w a = 1)
    (s : ℝ) :
    midpointEnergy (discreteCDF S w) s =
      energyOfMoments s (.ofFinset S w) := by
  have hFm := discreteCDF_monotone_of_nonneg S w hw
  have hF0 := discreteCDF_nonneg_of_nonneg S w hw
  have hF2m : Monotone (fun t : ℝ => discreteCDF S w t ^ 2) := fun x y hxy =>
    pow_le_pow_left₀ (hF0 x) (hFm hxy) 2
  have hF2int : IntervalIntegrable (fun t : ℝ => discreteCDF S w t ^ 2) volume 0 1 :=
    hF2m.intervalIntegrable
  have htF : IntervalIntegrable (fun t : ℝ => t * discreteCDF S w t) volume 0 1 :=
    hFm.intervalIntegrable.continuousOn_mul continuousOn_id
  have hV : ∀ t ∈ Icc (0 : ℝ) 1, ∫ y in (0 : ℝ)..t, energyV (discreteCDF S w) y
      = (∑ a ∈ S, w a * max 0 (t - a)) - t ^ 2 / 2 := by
    intro t ht
    have hFint : ∫ y in (0 : ℝ)..t, discreteCDF S w y
        = ∑ a ∈ S, w a * max 0 (t - a) := by
      change ∫ y in (0 : ℝ)..t, (∑ a ∈ S, if a ≤ y then w a else 0) = _
      rw [intervalIntegral.integral_finsetSum]
      · exact Finset.sum_congr rfl fun a ha => integral_step_eq (hw a ha) (hS a ha).1 ht.1
      · intro a ha
        exact (monotone_step a (w a) (hw a ha)).intervalIntegrable
    have hid : IntervalIntegrable (fun y : ℝ => y) volume 0 t :=
      (continuous_id).intervalIntegrable _ _
    change ∫ y in (0 : ℝ)..t, (discreteCDF S w y - y) = _
    rw [intervalIntegral.integral_sub hFm.intervalIntegrable hid, integral_id, hFint]
    ring
  have hU : ∀ t ∈ Icc (0 : ℝ) 1, energyU (discreteCDF S w) s t
      = (s / 2) ^ 2 / 6 + ((∑ a ∈ S, w a * max 0 (t - a)) - t ^ 2 / 2) := by
    intro t ht
    unfold energyU
    rw [hV t ht]
  have hI : ∫ t in (0 : ℝ)..1, (energyU (discreteCDF S w) s t ^ 2
        - 2 * (s / 2) ^ 2 / 15 * energyV (discreteCDF S w) t ^ 2 + (s / 2) ^ 4 / 45)
      = ∫ t in (0 : ℝ)..1,
        ((((s / 2) ^ 2 / 6) ^ 2 + 2 * ((s / 2) ^ 2 / 6) * (∑ a ∈ S, w a * max 0 (t - a))
          - (s / 2) ^ 2 / 6 * t ^ 2 + (∑ a ∈ S, w a * max 0 (t - a)) ^ 2
          - t ^ 2 * (∑ a ∈ S, w a * max 0 (t - a)) + 1 / 4 * t ^ 4 + (s / 2) ^ 4 / 45
          - 2 * (s / 2) ^ 2 / 15 * t ^ 2)
          + (-(2 * (s / 2) ^ 2 / 15) * discreteCDF S w t ^ 2
            + 2 * (2 * (s / 2) ^ 2 / 15) * (t * discreteCDF S w t))) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    simp only [energyV]
    rw [hU t ht]
    ring
  have hE : ∫ t in (0 : ℝ)..1, (-(2 * (s / 2) ^ 2 / 15) * discreteCDF S w t ^ 2
        + 2 * (2 * (s / 2) ^ 2 / 15) * (t * discreteCDF S w t))
      = -(2 * (s / 2) ^ 2 / 15) * (∫ t in (0 : ℝ)..1, discreteCDF S w t ^ 2)
        + 2 * (2 * (s / 2) ^ 2 / 15) * (∫ t in (0 : ℝ)..1, t * discreteCDF S w t) := by
    rw [intervalIntegral.integral_add (hF2int.const_mul _) (htF.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hL1 := integral_sum_P S w hS
  have hL2 := integral_sum_t2_P S w hS
  have hL3 := integral_sum_P_sq S w hS
  have hL4 := integral_discreteCDF_sq S w hS hw
  have hL5 := integral_t_discreteCDF S w hS hw
  have hJP := sum_w_mul_half_sq S w hsum
  have hJPt := sum_w_mul_t2 S w hsum
  have hJtF := sum_w_mul_t_half S w hsum
  have hJPP := sum_pair_kernel S w hsum
  have hJFF := sum_pair_max S w hsum
  change ∫ t in (0 : ℝ)..1, (energyU (discreteCDF S w) s t ^ 2
        - 2 * (s / 2) ^ 2 / 15 * energyV (discreteCDF S w) t ^ 2 + (s / 2) ^ 4 / 45) = _
  rw [hI, intervalIntegral.integral_add (Continuous.intervalIntegrable ?_ _ _)
    ((hF2int.const_mul (-(2 * (s / 2) ^ 2 / 15))).add
      (htF.const_mul (2 * (2 * (s / 2) ^ 2 / 15)))), hE, hL4, hL5]
  · simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
      [intervalIntegral.integral_add, intervalIntegral.integral_sub,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_pow,
        hL1, hL2, hL3, smul_eq_mul]
    rw [hJP, hJPt, hJPP, hJFF, hJtF]
    simp [energyOfMoments, MomentData.ofFinset]
    ring
  · fun_prop

end Percolation
