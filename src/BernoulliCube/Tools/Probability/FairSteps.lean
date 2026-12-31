/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Sums of fair steps

Mathlib-only tool.

Let `X 0, X 1, …` be random variables with values in `[-1, 1]` such that the mean of each `X r`,
given the past, is zero. Then `S = ∑ r < n, b r * X r` is sub-Gaussian with the variance proxy
`∑ r < n, (b r)²` (`hasSubgaussianMGF_sum_mul_of_condExp_eq_zero`), that is,
`E e^{z S} ≤ exp (z² / 2 * ∑ r < n, (b r)²)` for all real `z`
(`integral_exp_mul_sum_le_of_condExp_eq_zero`). This is the inequality of Azuma and Hoeffding.

The past at time `r` is any σ-algebra `m r` for which the earlier variables are measurable, for
instance the one that they generate. Mathlib has the sum rule for conditionally sub-Gaussian
variables on standard Borel spaces (`HasSubgaussianMGF.sum_of_hasCondSubgaussianMGF`); the direct
proof here works on every probability space.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real

namespace BernoulliCube

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ}

/-- **Sums of fair steps.** Let `X r` have values in `[-1, 1]` and conditional mean zero given a
σ-algebra `m r` for which the earlier variables are measurable. Then `∑ r < n, b r * X r` is
sub-Gaussian with the variance proxy `∑ r < n, (b r)²`. -/
theorem hasSubgaussianMGF_sum_mul_of_condExp_eq_zero (hm : ∀ r, m r ≤ mΩ)
    (hX : ∀ r, Measurable (X r)) (hXm : ∀ r, ∀ j < r, Measurable[m r] (X j))
    (hb : ∀ r, ∀ᵐ ω ∂μ, |X r ω| ≤ 1) (h0 : ∀ r, μ[X r | m r] =ᵐ[μ] 0) (b : ℕ → ℝ) (n : ℕ) :
    HasSubgaussianMGF (fun ω => ∑ r ∈ range n, b r * X r ω) (∑ r ∈ range n, ‖b r‖₊ ^ 2) μ := by
  -- the sums are bounded, so their exponentials are integrable
  have hmeas (n : ℕ) : Measurable fun ω => ∑ r ∈ range n, b r * X r ω :=
    Finset.measurable_fun_sum _ fun r _ => (hX r).const_mul _
  have hbound (n : ℕ) : ∀ᵐ ω ∂μ, |∑ r ∈ range n, b r * X r ω| ≤ ∑ r ∈ range n, |b r| := by
    filter_upwards [ae_all_iff.2 hb] with ω hω
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hω r)
  have hexp (n : ℕ) (z : ℝ) : ∀ᵐ ω ∂μ, ‖exp (z * ∑ r ∈ range n, b r * X r ω)‖ ≤
      exp (|z| * ∑ r ∈ range n, |b r|) := by
    filter_upwards [hbound n] with ω hω
    rw [norm_of_nonneg (exp_pos _).le, exp_le_exp]
    exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  have hint (n : ℕ) (z : ℝ) : Integrable (fun ω => exp (z * ∑ r ∈ range n, b r * X r ω)) μ :=
    .of_bound ((hmeas n).const_mul z).exp.aestronglyMeasurable _ (hexp n z)
  refine ⟨fun z => hint n z, fun z => ?_⟩
  induction n with
  | zero => simp [mgf]
  | succ n ih =>
    set S := fun ω => ∑ r ∈ range n, b r * X r ω
    have hXint : Integrable (X n) μ := .of_bound (hX n).aestronglyMeasurable 1 (hb n)
    have hprod : Integrable (fun ω => exp (z * S ω) * X n ω) μ :=
      (hint n z).mul_bdd (c := 1) (hX n).aestronglyMeasurable (hb n)
    -- the past does not see the next step
    have hzero : ∫ ω, exp (z * S ω) * X n ω ∂μ = 0 := by
      have hSm : StronglyMeasurable[m n] fun ω => exp (z * S ω) :=
        ((Finset.measurable_fun_sum _ fun r hr =>
          (hXm n r (mem_range.1 hr)).const_mul (b r)).const_mul z).exp.stronglyMeasurable
      calc ∫ ω, exp (z * S ω) * X n ω ∂μ = ∫ ω, (μ[(fun ω => exp (z * S ω)) * X n | m n]) ω ∂μ :=
            (integral_condExp (hm n)).symm
        _ = ∫ _, (0 : ℝ) ∂μ := integral_congr_ae <| by
            filter_upwards [condExp_mul_of_stronglyMeasurable_left hSm hprod hXint, h0 n]
              with ω h₁ h₂
            rw [h₁, Pi.mul_apply, h₂, Pi.zero_apply, mul_zero]
        _ = 0 := integral_zero _ _
    -- the exponential function lies below its chord
    have hstep : ∀ᵐ ω ∂μ, exp (z * ∑ r ∈ range (n + 1), b r * X r ω) ≤
        exp (z * S ω) * cosh (z * b n) + exp (z * S ω) * X n ω * sinh (z * b n) := by
      filter_upwards [hb n] with ω hω
      rw [sum_range_succ, mul_add, exp_add, mul_assoc (exp _), ← mul_add]
      gcongr
      have := exp_mul_le_cosh_add_mul_sinh hω (z * b n)
      rwa [show X n ω * (z * b n) = z * (b n * X n ω) by ring] at this
    calc mgf (fun ω => ∑ r ∈ range (n + 1), b r * X r ω) μ z
        ≤ ∫ ω, (exp (z * S ω) * cosh (z * b n) + exp (z * S ω) * X n ω * sinh (z * b n)) ∂μ :=
          integral_mono_ae (hint (n + 1) z)
            (((hint n z).mul_const _).add (hprod.mul_const _)) hstep
      _ = mgf S μ z * cosh (z * b n) := by
          rw [integral_add ((hint n z).mul_const _) (hprod.mul_const _), integral_mul_const,
            integral_mul_const, hzero, zero_mul, add_zero]
          rfl
      _ ≤ exp (↑(∑ r ∈ range n, ‖b r‖₊ ^ 2) * z ^ 2 / 2) * exp ((z * b n) ^ 2 / 2) :=
          mul_le_mul ih (cosh_le_exp_half_sq _) (cosh_pos _).le (exp_pos _).le
      _ = exp (↑(∑ r ∈ range (n + 1), ‖b r‖₊ ^ 2) * z ^ 2 / 2) := by
          rw [← exp_add, sum_range_succ]
          congr 1
          push_cast
          rw [Real.norm_eq_abs, sq_abs]
          ring

/-- **Sums of fair steps**, the exponential moments: `E e^{z S} ≤ exp (z² / 2 * ∑ r < n, (b r)²)`
for `S = ∑ r < n, b r * X r`. -/
theorem integral_exp_mul_sum_le_of_condExp_eq_zero (hm : ∀ r, m r ≤ mΩ)
    (hX : ∀ r, Measurable (X r)) (hXm : ∀ r, ∀ j < r, Measurable[m r] (X j))
    (hb : ∀ r, ∀ᵐ ω ∂μ, |X r ω| ≤ 1) (h0 : ∀ r, μ[X r | m r] =ᵐ[μ] 0) (b : ℕ → ℝ) (n : ℕ)
    (z : ℝ) : ∫ ω, exp (z * ∑ r ∈ range n, b r * X r ω) ∂μ ≤
      exp (z ^ 2 / 2 * ∑ r ∈ range n, b r ^ 2) := by
  refine ((hasSubgaussianMGF_sum_mul_of_condExp_eq_zero hm hX hXm hb h0 b n).mgf_le z).trans_eq ?_
  congr 1
  push_cast
  simp only [Real.norm_eq_abs, sq_abs]
  ring

end BernoulliCube
