/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import PosetLaws.Laws.Covariance

/-!
# Mean and covariance on a finite set with masses

For a mass vector `μ` on a finite set and real functions `f`, `g` let `E f = ∑ x, μ x * f x`
(`mean`) and `Cov(f, g) = E[f g] - E f E g` (`cov`). No sign and no normalization of `μ` is assumed.

The two special cases that have their own names:
* for independent bits, `μ = bernWeight p`, they are `bernExp p` and `bernCov p` (`mean_bernWeight`,
  `cov_bernWeight`);
* for indicators the mean is the mass of the set (`mean_indicator_one`), and the covariance is
  `setCov` (`cov_indicator_one`).
-/

@[expose] public section

namespace PosetLaws.Laws

open Finset BernoulliCube

variable {Ω : Type*} [Fintype Ω]

/-- The mean `∑ x, μ x * f x` of `f` for the masses `μ`. -/
def mean (μ f : Ω → ℝ) : ℝ := ∑ x, μ x * f x

/-- The covariance `E[f g] - E f E g` for the masses `μ`. -/
def cov (μ f g : Ω → ℝ) : ℝ := mean μ (f * g) - mean μ f * mean μ g

theorem mean_add (μ f g : Ω → ℝ) : mean μ (f + g) = mean μ f + mean μ g := by
  simp only [mean, Pi.add_apply, mul_add, sum_add_distrib]

theorem mean_sub (μ f g : Ω → ℝ) : mean μ (f - g) = mean μ f - mean μ g := by
  simp only [mean, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem mean_smul (μ : Ω → ℝ) (c : ℝ) (f : Ω → ℝ) : mean μ (c • f) = c * mean μ f := by
  simp only [mean, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm]

theorem mean_one {μ : Ω → ℝ} (h1 : ∑ x, μ x = 1) : mean μ 1 = 1 := by
  simp [mean, h1]

theorem mean_nonneg {μ f : Ω → ℝ} (hμ : 0 ≤ μ) (hf : 0 ≤ f) : 0 ≤ mean μ f :=
  sum_nonneg fun x _ => mul_nonneg (hμ x) (hf x)

theorem mean_mono {μ f g : Ω → ℝ} (hμ : 0 ≤ μ) (hfg : f ≤ g) : mean μ f ≤ mean μ g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfg x) (hμ x)

/-- If a nonnegative function has mean zero, then every product with it has mean zero. -/
theorem mean_mul_eq_zero {μ f : Ω → ℝ} (hμ : 0 ≤ μ) (hf : 0 ≤ f) (h0 : mean μ f = 0)
    (g : Ω → ℝ) : mean μ (f * g) = 0 :=
  sum_eq_zero fun x hx => by
    have := (sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (hμ y) (hf y)).1 h0 x hx
    rw [Pi.mul_apply, ← mul_assoc, this, zero_mul]

theorem cov_comm (μ f g : Ω → ℝ) : cov μ f g = cov μ g f := by
  rw [cov, cov, mul_comm f, mul_comm (mean μ f)]

/-! ### Independent bits -/

section Bits

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For independent bits the mean is the expectation. -/
theorem mean_bernWeight (p : ι → ℝ) (f : (ι → Bool) → ℝ) : mean (bernWeight p) f = bernExp p f :=
  rfl

/-- For independent bits the covariance is `bernCov`. -/
theorem cov_bernWeight (p : ι → ℝ) (f g : (ι → Bool) → ℝ) :
    cov (bernWeight p) f g = bernCov p f g := rfl

end Bits

/-! ### Indicators -/

/-- The mean of an indicator is the mass of the set. -/
theorem mean_indicator_one (μ : Ω → ℝ) (A : Finset Ω) :
    mean μ ((A : Set Ω).indicator 1) = ∑ x ∈ A, μ x := by
  classical
  simp [mean, Set.indicator_apply]

/-- The covariance of two indicators is `setCov`. -/
theorem cov_indicator_one [DecidableEq Ω] (μ : Ω → ℝ) (A B : Finset Ω) :
    cov μ ((A : Set Ω).indicator 1) ((B : Set Ω).indicator 1) = setCov μ A B := by
  rw [cov, ← Set.inter_indicator_one, ← coe_inter, mean_indicator_one, mean_indicator_one,
    mean_indicator_one, setCov]

end PosetLaws.Laws
