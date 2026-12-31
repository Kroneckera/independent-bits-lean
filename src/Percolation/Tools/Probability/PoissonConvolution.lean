/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Convolution of Poisson weights

We express the convolution law for `poissonMeasure` as series identities for real
and nonnegative test functions. The second form gives stochastic domination under
an increase of intensity. See `GUIDE.md` §8.1.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- Integration against a Poisson measure as a series of nonnegative terms. -/
theorem lintegral_poissonMeasure (r : ℝ≥0) (F : ℕ → ℝ≥0∞) :
    ∫⁻ n, F n ∂poissonMeasure r =
      ∑' n, ENNReal.ofReal (Real.exp (-r) * r ^ n / n.factorial) * F n := by
  rw [lintegral_countable']
  exact tsum_congr fun n => by rw [poissonMeasure_singleton, mul_comm]

/-- The Poisson series has unit mass, including at zero intensity. -/
theorem tsum_ofReal_poisson_eq_one {x : ℝ} (hx : 0 ≤ x) :
    ∑' n : ℕ, ENNReal.ofReal (Real.exp (-x) * x ^ n / n.factorial) = 1 := by
  have hs : HasSum (fun n : ℕ => Real.exp (-x) * x ^ n / n.factorial) 1 :=
    hasSum_one_poissonMeasure ⟨x, hx⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable, hs.tsum_eq,
    ENNReal.ofReal_one]

/-- The law of a sum of two Poisson variables, tested against a nonnegative function. -/
theorem tsum_poisson_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (G : ℕ → ℝ≥0∞) :
    ∑' a : ℕ, ∑' b : ℕ, ENNReal.ofReal (Real.exp (-x) * x ^ a / a.factorial) *
        ENNReal.ofReal (Real.exp (-y) * y ^ b / b.factorial) * G (a + b) =
      ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(x + y)) * (x + y) ^ k / k.factorial) * G k := by
  obtain ⟨a, rfl⟩ : ∃ a : ℝ≥0, (a : ℝ) = x := ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℝ≥0, (b : ℝ) = y := ⟨⟨y, hy⟩, rfl⟩
  have h1 : ∫⁻ k, G k ∂(poissonMeasure a ∗ poissonMeasure b) =
      ∫⁻ k, G k ∂poissonMeasure (a + b) := by
    rw [poissonMeasure_conv_poissonMeasure]
  rw [Measure.lintegral_conv Measurable.of_discrete] at h1
  simp only [lintegral_poissonMeasure, NNReal.coe_add, ENNReal.tsum_mul_left, mul_assoc] at h1 ⊢
  exact h1

/-- The probability of each possible total count, with the summation over one component. -/
theorem sum_range_poisson_conv (x y : ℝ) (n : ℕ) :
    ∑ j ∈ range (n + 1), Real.exp (-x) * x ^ j / (j.factorial : ℝ) *
      (Real.exp (-y) * y ^ (n - j) / ((n - j).factorial : ℝ)) =
      Real.exp (-(x + y)) * (x + y) ^ n / (n.factorial : ℝ) := by
  rw [neg_add, Real.exp_add, add_pow, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hc : (n.factorial : ℝ) = (n.choose j : ℝ) * j.factorial * (n - j).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hj').symm
  have hC : (n.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj').ne'
  rw [hc]
  field_simp

/-- Increasing the rate increases the integral of every nonnegative increasing test function. -/
theorem monotone_lintegral_poissonMeasure {F : ℕ → ℝ≥0∞} (hF : Monotone F) :
    Monotone fun r : ℝ≥0 => ∫⁻ n, F n ∂poissonMeasure r := by
  intro r s hrs
  have hsplit : poissonMeasure s = poissonMeasure r ∗ poissonMeasure (s - r) := by
    rw [poissonMeasure_conv_poissonMeasure, add_tsub_cancel_of_le hrs]
  change ∫⁻ n, F n ∂poissonMeasure r ≤ ∫⁻ n, F n ∂poissonMeasure s
  rw [hsplit, Measure.lintegral_conv Measurable.of_discrete]
  refine lintegral_mono fun a => ?_
  calc F a = ∫⁻ b, F a ∂poissonMeasure (s - r) := by simp
    _ ≤ ∫⁻ b, F (a + b) ∂poissonMeasure (s - r) :=
      lintegral_mono fun b => hF (Nat.le_add_right a b)

/-- Series form of stochastic monotonicity in the intensity. -/
theorem tsum_poisson_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) {F : ℕ → ℝ≥0∞}
    (hF : Monotone F) :
    ∑' n, ENNReal.ofReal (Real.exp (-x) * x ^ n / n.factorial) * F n ≤
      ∑' n, ENNReal.ofReal (Real.exp (-y) * y ^ n / n.factorial) * F n := by
  have h := monotone_lintegral_poissonMeasure hF
    (show (⟨x, hx⟩ : ℝ≥0) ≤ ⟨y, hx.trans hxy⟩ from hxy)
  exact (lintegral_poissonMeasure ⟨x, hx⟩ F).symm.trans_le
    (h.trans_eq (lintegral_poissonMeasure ⟨y, hx.trans hxy⟩ F))

end ProbabilityTheory
