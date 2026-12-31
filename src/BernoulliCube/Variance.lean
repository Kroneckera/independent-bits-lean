/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import BernoulliCube.Event
public import BernoulliCube.Tools.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Variance identities on the cube

The variance of a function `f` on the Bernoulli cube is `bernCov p f f`. This file collects the
identities and inequalities for it. All of them hold for every bias vector `p` with
`0 ≤ pᵢ ≤ 1`. See `GUIDE.md`, section 17.

* `bernCov_eq_bernExp_sub_mul_sub`, `bernCov_self_eq_bernExp_sub_sq`: the covariance is the mean of
  the product of the centred functions, and the variance is the mean square deviation.
* `bernExp_sub_sq_eq`: the mean square deviation from a constant `c` is
  `Var f + (E f - c)²`; hence `bernCov_self_le_bernExp_sub_sq`.
* `bernCov_sq_le_mul`, `bernCov_le_sqrt_mul_sqrt`: the **Cauchy–Schwarz inequality** for the
  covariance; `bernExp_mul_le_sqrt_mul_sqrt` is the one for means, with square roots.
* `sqrt_bernExp_add_sq_le`: **Minkowski's inequality** for the root mean square.
* `bernCov_self_le_sq_of_bounded`: **Popoviciu's inequality** `Var f ≤ ((b - a) / 2)²` when
  `a ≤ f ≤ b`.
* `bernCov_sub_self_le`: `Var (f - g) ≤ (1 + l) Var f + (1 + l⁻¹) E g²` for `l > 0`.
* `sq_bernExp_le_bernCov`: `(E f)² ≤ Var f` when `f ≥ 0` is positive with probability at most
  `1 / 2`.
* `bernProb_le_bernCov_div_sq`: **Chebyshev's inequality**.
* `bernCov_self_le_of_monotone`: if `c g + f` and `c g - f` are increasing, then `Var f ≤ c² Var g`
  (by Harris' inequality).
* `bernCov_intervalIntegral_le`: the standard deviation of an integral of functions on the cube is
  at most the integral of their standard deviations.
-/

@[expose] public section

open MeasureTheory

namespace BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}

/-! ### Centred moments -/

/-- The covariance is the mean of the product of the centred functions. -/
theorem bernCov_eq_bernExp_sub_mul_sub (p : ι → ℝ) (f g : (ι → Bool) → ℝ) :
    bernCov p f g = bernExp p fun x => (f x - bernExp p f) * (g x - bernExp p g) := by
  have h (x : ι → Bool) : (f x - bernExp p f) * (g x - bernExp p g) =
      (f x - bernExp p f) * g x - bernExp p g * (f x - bernExp p f) := by ring
  rw [bernCov_eq_bernExp_sub_mul, bernExp_congr p h, bernExp_sub, bernExp_const_mul, bernExp_sub,
    bernExp_const, sub_self, mul_zero, sub_zero]

/-- The mean square deviation from a constant `c` is the variance plus `(E f - c)²`. -/
theorem bernExp_sub_sq_eq (p : ι → ℝ) (f : (ι → Bool) → ℝ) (c : ℝ) :
    bernExp p (fun x => (f x - c) ^ 2) = bernCov p f f + (bernExp p f - c) ^ 2 := by
  rw [bernExp_congr p fun x => show (f x - c) ^ 2 = f x * f x + -(2 * c) * f x + c ^ 2 by ring,
    bernExp_add, bernExp_add, bernExp_const_mul, bernExp_const, bernExp_mul_eq_bernCov_add]
  ring

/-- The variance is the mean square deviation from the mean. -/
theorem bernCov_self_eq_bernExp_sub_sq (p : ι → ℝ) (f : (ι → Bool) → ℝ) :
    bernCov p f f = bernExp p fun x => (f x - bernExp p f) ^ 2 := by
  rw [bernExp_sub_sq_eq, sub_self, zero_pow two_ne_zero, add_zero]

/-- The variance is at most the mean square deviation from any constant. -/
theorem bernCov_self_le_bernExp_sub_sq (p : ι → ℝ) (f : (ι → Bool) → ℝ) (c : ℝ) :
    bernCov p f f ≤ bernExp p fun x => (f x - c) ^ 2 := by
  rw [bernExp_sub_sq_eq]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The variance is nonnegative. -/
theorem bernCov_self_nonneg (hp : IsBias p) (f : (ι → Bool) → ℝ) : 0 ≤ bernCov p f f := by
  rw [bernCov_self_eq_bernExp_sub_sq]
  exact bernExp_nonneg hp fun x => sq_nonneg _

/-! ### Cauchy–Schwarz and Minkowski -/

/-- The **Cauchy–Schwarz inequality** for the covariance: `Cov(f, g)² ≤ Var f Var g`. -/
theorem bernCov_sq_le_mul (hp : IsBias p) (f g : (ι → Bool) → ℝ) :
    bernCov p f g ^ 2 ≤ bernCov p f f * bernCov p g g := by
  rw [bernCov_self_eq_bernExp_sub_sq, bernCov_self_eq_bernExp_sub_sq,
    bernCov_eq_bernExp_sub_mul_sub]
  exact bernExp_mul_sq_le hp (fun x => f x - bernExp p f) fun x => g x - bernExp p g

/-- The **Cauchy–Schwarz inequality** for the covariance: `Cov(f, g) ≤ sd f · sd g`. -/
theorem bernCov_le_sqrt_mul_sqrt (hp : IsBias p) (f g : (ι → Bool) → ℝ) :
    bernCov p f g ≤ √(bernCov p f f) * √(bernCov p g g) := by
  rw [← Real.sqrt_mul (bernCov_self_nonneg hp f)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (bernCov_sq_le_mul hp f g))

/-- The **Cauchy–Schwarz inequality** with square roots: `E[f g] ≤ √(E f²) √(E g²)`. -/
theorem bernExp_mul_le_sqrt_mul_sqrt (hp : IsBias p) (f g : (ι → Bool) → ℝ) :
    bernExp p (fun x => f x * g x) ≤
      √(bernExp p fun x => f x ^ 2) * √(bernExp p fun x => g x ^ 2) := by
  rw [← Real.sqrt_mul (bernExp_nonneg hp fun x => sq_nonneg _)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (bernExp_mul_sq_le hp f g))

/-- **Minkowski's inequality** for the root mean square. -/
theorem sqrt_bernExp_add_sq_le (hp : IsBias p) (f g : (ι → Bool) → ℝ) :
    √(bernExp p fun x => (f x + g x) ^ 2) ≤
      √(bernExp p fun x => f x ^ 2) + √(bernExp p fun x => g x ^ 2) := by
  have hf : 0 ≤ bernExp p fun x => f x ^ 2 := bernExp_nonneg hp fun x => sq_nonneg _
  have hg : 0 ≤ bernExp p fun x => g x ^ 2 := bernExp_nonneg hp fun x => sq_nonneg _
  have hfg := bernExp_mul_le_sqrt_mul_sqrt hp f g
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [bernExp_congr p fun x => show (f x + g x) ^ 2 = f x ^ 2 + 2 * (f x * g x) + g x ^ 2 by ring,
    bernExp_add, bernExp_add, bernExp_const_mul, add_sq, Real.sq_sqrt hf, Real.sq_sqrt hg]
  linarith

/-! ### Bounds for the variance -/

/-- **Popoviciu's inequality**: a function with values in `[a, b]` has variance at most
`((b - a) / 2)²`. -/
theorem bernCov_self_le_sq_of_bounded (hp : IsBias p) {f : (ι → Bool) → ℝ} {a b : ℝ}
    (h : ∀ x, f x ∈ Set.Icc a b) : bernCov p f f ≤ ((b - a) / 2) ^ 2 :=
  calc bernCov p f f ≤ bernExp p fun x => (f x - (a + b) / 2) ^ 2 :=
        bernCov_self_le_bernExp_sub_sq p f _
    _ ≤ bernExp p fun _ => ((b - a) / 2) ^ 2 := bernExp_mono hp fun x => by
        rw [show (f x - (a + b) / 2) ^ 2 = ((b - a) / 2) ^ 2 - (b - f x) * (f x - a) by ring]
        exact sub_le_self _ (mul_nonneg (sub_nonneg.2 (h x).2) (sub_nonneg.2 (h x).1))
    _ = ((b - a) / 2) ^ 2 := bernExp_const p _

/-- The variance of a difference: `Var (f - g) ≤ (1 + l) Var f + (1 + l⁻¹) E g²` for `l > 0`. -/
theorem bernCov_sub_self_le (hp : IsBias p) (f g : (ι → Bool) → ℝ) {l : ℝ} (hl : 0 < l) :
    bernCov p (fun x => f x - g x) (fun x => f x - g x) ≤
      (1 + l) * bernCov p f f + (1 + l⁻¹) * bernExp p (fun x => g x ^ 2) := by
  refine (bernCov_self_le_bernExp_sub_sq p _ (bernExp p f)).trans ?_
  rw [bernCov_self_eq_bernExp_sub_sq p f, ← bernExp_const_mul, ← bernExp_const_mul,
    ← bernExp_add]
  refine bernExp_mono hp fun x => ?_
  have h := add_sq_le_one_add_mul (a := f x - bernExp p f) (b := -g x) hl
  rwa [← sub_eq_add_neg, neg_sq, sub_right_comm] at h

/-- A nonnegative function that is positive with probability at most `1 / 2` has squared mean at
most its variance: by Cauchy–Schwarz, `(E f)² ≤ P(f > 0) E f² ≤ (Var f + (E f)²) / 2`. -/
theorem sq_bernExp_le_bernCov (hp : IsBias p) {f : (ι → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hhalf : bernProb p {x | 0 < f x} ≤ 1 / 2) : bernExp p f ^ 2 ≤ bernCov p f f := by
  have hCS := bernExp_mul_sq_le hp f ({x | 0 < f x}.indicator 1)
  have h1 : bernExp p (fun x => f x * {x | 0 < f x}.indicator 1 x) = bernExp p f :=
    bernExp_congr p fun x => by
      by_cases h : 0 < f x
      · simp [Set.indicator_of_mem (show x ∈ {x | 0 < f x} from h)]
      · simp [le_antisymm (not_lt.1 h) (hf x)]
  have h2 : bernExp p (fun x => {x | 0 < f x}.indicator (1 : (ι → Bool) → ℝ) x ^ 2) =
      bernProb p {x | 0 < f x} := by
    rw [bernProb_def]
    exact bernExp_congr p fun x => by by_cases h : 0 < f x <;> simp [Set.indicator, h]
  have h3 : bernExp p (fun x => f x ^ 2) = bernCov p f f + bernExp p f ^ 2 := by
    simp only [sq]
    exact bernExp_mul_eq_bernCov_add p f f
  have h4 : 0 ≤ bernCov p f f + bernExp p f ^ 2 := h3 ▸ bernExp_nonneg hp fun x => sq_nonneg _
  rw [h1, h2, h3] at hCS
  linarith [mul_le_mul_of_nonneg_left hhalf h4]

/-- **Chebyshev's inequality**: `f` differs from its mean by at least `δ > 0` with probability at
most its variance divided by `δ²`. -/
theorem bernProb_le_bernCov_div_sq (hp : IsBias p) (f : (ι → Bool) → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    bernProb p {x | δ ≤ |f x - bernExp p f|} ≤ bernCov p f f / δ ^ 2 := by
  rw [bernCov_self_eq_bernExp_sub_sq]
  refine (bernProb_mono hp ?_).trans
    (bernProb_le_bernExp_div hp (fun x => sq_nonneg (f x - bernExp p f)) (pow_pos hδ 2))
  intro x (hx : δ ≤ |f x - bernExp p f|)
  change δ ^ 2 ≤ (f x - bernExp p f) ^ 2
  rw [← sq_abs (f x - _)]
  exact pow_le_pow_left₀ hδ.le hx 2

/-- **Comparison by Harris' inequality**: if `c g + f` and `c g - f` are increasing, then
`Var f ≤ c² Var g`. -/
theorem bernCov_self_le_of_monotone (hp : IsBias p) {f g : (ι → Bool) → ℝ} {c : ℝ}
    (h₁ : Monotone fun x => c * g x + f x) (h₂ : Monotone fun x => c * g x - f x) :
    bernCov p f f ≤ c ^ 2 * bernCov p g g := by
  have key : bernCov p (fun x => c * g x + f x) (fun x => c * g x - f x) =
      c ^ 2 * bernCov p g g - bernCov p f f := by
    simp only [bernCov_add_left, bernCov_sub_right, bernCov_const_mul_left,
      bernCov_const_mul_right, bernCov_comm p g f]
    ring
  exact sub_nonneg.1 (key ▸ bernCov_nonneg hp h₁ h₂)

/-! ### Integrals of functions on the cube -/

section Integral

variable {f : ℝ → (ι → Bool) → ℝ} {a b : ℝ}

/-- The expectation of an integrable family is integrable. -/
theorem intervalIntegrable_bernExp (p : ι → ℝ)
    (hf : ∀ x, IntervalIntegrable (fun u => f u x) volume a b) :
    IntervalIntegrable (fun u => bernExp p (f u)) volume a b := by
  simpa only [bernExp, Finset.sum_fn] using
    IntervalIntegrable.sum Finset.univ fun x _ => (hf x).const_mul (bernWeight p x)

/-- Expectation commutes with an interval integral. -/
theorem bernExp_intervalIntegral (p : ι → ℝ)
    (hf : ∀ x, IntervalIntegrable (fun u => f u x) volume a b) :
    bernExp p (fun x => ∫ u in a..b, f u x) = ∫ u in a..b, bernExp p (f u) := by
  simp only [bernExp, ← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_finsetSum fun x _ => (hf x).const_mul (bernWeight p x)]

/-- Covariance commutes with an interval integral in the first function. -/
theorem bernCov_intervalIntegral_left (p : ι → ℝ)
    (hf : ∀ x, IntervalIntegrable (fun u => f u x) volume a b) (g : (ι → Bool) → ℝ) :
    bernCov p (fun x => ∫ u in a..b, f u x) g = ∫ u in a..b, bernCov p (f u) g := by
  have h1 : (fun x => (∫ u in a..b, f u x) * g x) = fun x => ∫ u in a..b, f u x * g x :=
    funext fun x => (intervalIntegral.integral_mul_const _ _).symm
  unfold bernCov
  rw [h1, bernExp_intervalIntegral p fun x => (hf x).mul_const (g x),
    bernExp_intervalIntegral p hf, intervalIntegral.integral_sub
      (intervalIntegrable_bernExp p fun x => (hf x).mul_const (g x))
      ((intervalIntegrable_bernExp p hf).mul_const _), intervalIntegral.integral_mul_const]

/-- **The standard deviation of an integral is at most the integral of the standard
deviations**: if `sd (f u) ≤ σ u` for `a < u < b`, then `Var (∫ₐᵇ f u du) ≤ (∫ₐᵇ σ)²`. The proof
uses only Cauchy–Schwarz: `Var X = ∫ Cov (f u, X) du ≤ sd X ∫ σ`. -/
theorem bernCov_intervalIntegral_le (hp : IsBias p) (hab : a ≤ b)
    (hf : ∀ x, IntervalIntegrable (fun u => f u x) volume a b) {σ : ℝ → ℝ}
    (hσ : IntervalIntegrable σ volume a b)
    (h : ∀ u ∈ Set.Ioo a b, √(bernCov p (f u) (f u)) ≤ σ u) :
    bernCov p (fun x => ∫ u in a..b, f u x) (fun x => ∫ u in a..b, f u x) ≤
      (∫ u in a..b, σ u) ^ 2 := by
  set X : (ι → Bool) → ℝ := fun x => ∫ u in a..b, f u x
  set v := bernCov p X X
  have hcov : IntervalIntegrable (fun u => bernCov p (f u) X) volume a b :=
    (intervalIntegrable_bernExp p fun x => (hf x).mul_const _).sub
      ((intervalIntegrable_bernExp p hf).mul_const _)
  have hv : v ≤ √v * ∫ u in a..b, σ u :=
    calc v = ∫ u in a..b, bernCov p (f u) X := bernCov_intervalIntegral_left p hf X
      _ ≤ ∫ u in a..b, σ u * √v :=
        intervalIntegral.integral_mono_on_of_le_Ioo hab hcov (hσ.mul_const _) fun u hu =>
          (bernCov_le_sqrt_mul_sqrt hp _ _).trans
            (mul_le_mul_of_nonneg_right (h u hu) (Real.sqrt_nonneg _))
      _ = √v * ∫ u in a..b, σ u := by rw [intervalIntegral.integral_mul_const, mul_comm]
  have hv0 : 0 ≤ v := bernCov_self_nonneg hp X
  rcases hv0.eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · have hle : √v ≤ ∫ u in a..b, σ u :=
      le_of_mul_le_mul_left (by rwa [Real.mul_self_sqrt hv0]) (Real.sqrt_pos.2 hpos)
    calc v = √v ^ 2 := (Real.sq_sqrt hv0).symm
      _ ≤ (∫ u in a..b, σ u) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg v) hle 2

end Integral

end BernoulliCube
