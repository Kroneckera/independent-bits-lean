/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Sahi.Payment

/-!
# Sahi's order-3 inequality with a quarter of the Harris slack

Outline: GUIDE.md §12.

Statements in words: let `f₁, f₂, f₃` be nonnegative increasing functions on a Bernoulli cube,
endpoint biases allowed, `eᵢ = E fᵢ`, `eᵢⱼ = E[fᵢ fⱼ]`, `e₁₂₃ = E[f₁ f₂ f₃]` and
`Σ = e₁ e₂₃ + e₂ e₁₃ + e₃ e₁₂`. Then `4 Σ ≤ 9 e₁₂₃ + 3 e₁ e₂ e₃` (`sahi_quarter`), that is,
Sahi's functional `E₃ = 2 e₁₂₃ - Σ + e₁ e₂ e₃` is at least `-(e₁₂₃ - e₁ e₂ e₃) / 4`
(`sahi_quarter_harris_slack`); and `Σ ≤ (2 + t) e₁₂₃ + (1 - t) e₁ e₂ e₃` for every
`t ∈ [1/4, 1]` (`sahi_interval`), in particular for the indicators of three up-sets
(`sahi_interval_bernProb`).

The proof: one pair pays a third, `E₃ ≥ -(1/3) eᵢ (eⱼₖ - eⱼ eₖ)` for each `i`
(`neg_third_mul_cov_le_sahiThree`). The sum over the three pairs is
`9 E₃ ≥ -(Σ - 3 e₁ e₂ e₃)`, which is the quarter inequality. For `t ≥ 1/4`, the interval inequality
is the quarter inequality plus `(t - 1/4)(e₁₂₃ - e₁ e₂ e₃) ≥ 0`, where
`e₁ e₂ e₃ ≤ e₁ e₂₃ ≤ e₁₂₃` by Harris twice.
-/

@[expose] public section

namespace PosetLaws.Sahi

open BernoulliCube PosetLaws.Laws

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {f₁ f₂ f₃ : (ι → Bool) → ℝ}

/-- **Sahi's order-3 inequality with a quarter of the Harris slack**, cleared of fractions: for
nonnegative increasing `f₁, f₂, f₃` on a Bernoulli cube,
`4 (E f₁ E[f₂ f₃] + E f₂ E[f₁ f₃] + E f₃ E[f₁ f₂]) ≤ 9 E[f₁ f₂ f₃] + 3 E f₁ E f₂ E f₃`. -/
theorem sahi_quarter (hp : IsBias p) (hf₁ : Monotone f₁) (hf₂ : Monotone f₂)
    (hf₃ : Monotone f₃) (h₁ : 0 ≤ f₁) (h₂ : 0 ≤ f₂) (h₃ : 0 ≤ f₃) :
    4 * (bernExp p f₁ * bernExp p (f₂ * f₃) + bernExp p f₂ * bernExp p (f₁ * f₃) +
        bernExp p f₃ * bernExp p (f₁ * f₂)) ≤
      9 * bernExp p (f₁ * f₂ * f₃) + 3 * (bernExp p f₁ * bernExp p f₂ * bernExp p f₃) := by
  have k₁ := neg_third_mul_cov_le_sahiThree hp hf₁ hf₂ hf₃ h₁ h₂ h₃
  have k₂ := neg_third_mul_cov_le_sahiThree hp hf₂ hf₁ hf₃ h₂ h₁ h₃
  have k₃ := neg_third_mul_cov_le_sahiThree hp hf₃ hf₁ hf₂ h₃ h₁ h₂
  rw [sahiThree_swap_left] at k₂
  rw [sahiThree_swap_left, sahiThree_swap_right] at k₃
  simp only [sahiThree_bernWeight, ← cov_bernWeight, cov, mean_bernWeight] at k₁ k₂ k₃
  linarith

/-- **Sahi's order-3 inequality with a quarter of the Harris slack**: for nonnegative increasing
`f₁, f₂, f₃` on a Bernoulli cube, Sahi's functional `E₃(f₁, f₂, f₃)` (`sahiThree`) is at least
`-(E[f₁ f₂ f₃] - E f₁ E f₂ E f₃) / 4`. -/
theorem sahi_quarter_harris_slack (hp : IsBias p) (hf₁ : Monotone f₁) (hf₂ : Monotone f₂)
    (hf₃ : Monotone f₃) (h₁ : 0 ≤ f₁) (h₂ : 0 ≤ f₂) (h₃ : 0 ≤ f₃) :
    -(bernExp p (f₁ * f₂ * f₃) - bernExp p f₁ * bernExp p f₂ * bernExp p f₃) / 4 ≤
      sahiThree (bernWeight p) f₁ f₂ f₃ := by
  rw [sahiThree_bernWeight]
  linarith [sahi_quarter hp hf₁ hf₂ hf₃ h₁ h₂ h₃]

/-- **Sahi's order-3 inequality on `[1/4, 1]`.** For nonnegative increasing `f₁, f₂, f₃` on a
Bernoulli cube and every `t ∈ [1/4, 1]`,
`E f₁ E[f₂ f₃] + E f₂ E[f₁ f₃] + E f₃ E[f₁ f₂] ≤ (2 + t) E[f₁ f₂ f₃] + (1 - t) E f₁ E f₂ E f₃`. -/
theorem sahi_interval (hp : IsBias p) (hf₁ : Monotone f₁) (hf₂ : Monotone f₂)
    (hf₃ : Monotone f₃) (h₁ : 0 ≤ f₁) (h₂ : 0 ≤ f₂) (h₃ : 0 ≤ f₃) {t : ℝ}
    (ht : t ∈ Set.Icc (1 / 4 : ℝ) 1) :
    bernExp p f₁ * bernExp p (f₂ * f₃) + bernExp p f₂ * bernExp p (f₁ * f₃) +
        bernExp p f₃ * bernExp p (f₁ * f₂) ≤
      (2 + t) * bernExp p (f₁ * f₂ * f₃) +
        (1 - t) * (bernExp p f₁ * bernExp p f₂ * bernExp p f₃) := by
  have hq := sahi_quarter hp hf₁ hf₂ hf₃ h₁ h₂ h₃
  -- Harris twice: `e₁ e₂ e₃ ≤ e₁ e₂₃ ≤ e₁₂₃`
  have h1 : bernExp p f₁ * bernExp p (f₂ * f₃) ≤ bernExp p (f₁ * f₂ * f₃) := by
    rw [mul_assoc f₁]
    exact bernExp_mul_bernExp_le_bernExp_mul hp hf₁ (hf₂.mul hf₃ h₂ h₃)
  have hP : bernExp p f₁ * bernExp p f₂ * bernExp p f₃ ≤ bernExp p (f₁ * f₂ * f₃) := by
    rw [mul_assoc (bernExp p f₁)]
    exact (mul_le_mul_of_nonneg_left (bernExp_mul_bernExp_le_bernExp_mul hp hf₂ hf₃)
      (bernExp_nonneg hp h₁)).trans h1
  linarith [mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 hP)]

/-- **Sahi's order-3 inequality on `[1/4, 1]`, for up-sets.** For up-sets `A₁, A₂, A₃` of a
Bernoulli cube and every `t ∈ [1/4, 1]`, with `μ = bernProb p`,
`μ A₁ μ (A₂ ∩ A₃) + μ A₂ μ (A₁ ∩ A₃) + μ A₃ μ (A₁ ∩ A₂) ≤
(2 + t) μ (A₁ ∩ A₂ ∩ A₃) + (1 - t) μ A₁ μ A₂ μ A₃`. -/
theorem sahi_interval_bernProb (hp : IsBias p) {A₁ A₂ A₃ : Set (ι → Bool)}
    (hA₁ : IsUpperSet A₁) (hA₂ : IsUpperSet A₂) (hA₃ : IsUpperSet A₃) {t : ℝ}
    (ht : t ∈ Set.Icc (1 / 4 : ℝ) 1) :
    bernProb p A₁ * bernProb p (A₂ ∩ A₃) + bernProb p A₂ * bernProb p (A₁ ∩ A₃) +
        bernProb p A₃ * bernProb p (A₁ ∩ A₂) ≤
      (2 + t) * bernProb p (A₁ ∩ A₂ ∩ A₃) +
        (1 - t) * (bernProb p A₁ * bernProb p A₂ * bernProb p A₃) := by
  have := sahi_interval hp hA₁.monotone_indicator_one hA₂.monotone_indicator_one
    hA₃.monotone_indicator_one (Set.indicator_one_nonneg A₁) (Set.indicator_one_nonneg A₂)
    (Set.indicator_one_nonneg A₃) ht
  simpa only [← Set.inter_indicator_one, ← bernProb_def] using this

end PosetLaws.Sahi
