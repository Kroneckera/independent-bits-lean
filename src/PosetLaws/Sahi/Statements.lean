/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Event

/-!
# Sahi's order-3 inequality with a quarter of the Harris slack: statements

Outline: GUIDE.md §12.

Let `E = bernExp p` be the expectation under the product of Bernoulli laws with success
probabilities `p ∈ [0, 1]^ι` on the cube `ι → Bool` (any finite `ι`, endpoint biases allowed), and
let `f₁, f₂, f₃` be nonnegative increasing functions on the cube. Write `eᵢ = E fᵢ`,
`eᵢⱼ = E (fᵢ fⱼ)`, `e₁₂₃ = E (f₁ f₂ f₃)` and `Σ = e₁ e₂₃ + e₂ e₁₃ + e₃ e₁₂`. Sahi's order-3
functional is `E₃ = 2 e₁₂₃ - Σ + e₁ e₂ e₃`.

* `SahiIntervalFun`: `Σ ≤ (2 + t) e₁₂₃ + (1 - t) e₁ e₂ e₃` for every `t ∈ [1/4, 1]`. At `t = 1/4`
  this is `4 Σ ≤ 9 e₁₂₃ + 3 e₁ e₂ e₃`, that is `E₃ ≥ -(e₁₂₃ - e₁ e₂ e₃) / 4`.
* `SahiInterval`: the same for the indicators of three up-sets `A₁, A₂, A₃`, with
  `μ = bernProb p`: `Σ = μ₁ μ₂₃ + μ₂ μ₁₃ + μ₃ μ₁₂ ≤ (2 + t) μ₁₂₃ + (1 - t) μ₁ μ₂ μ₃`.

Sahi's inequality `E₃ ≥ 0`, the case `t = 0`, is not claimed. The case `t = 1` is Harris'
inequality summed over the three choices of the singled-out function.

The proof (`Sahi/Quarter`) adds the three bounds `E₃ ≥ -(1/3) eᵢ (eⱼₖ - eⱼ eₖ)`
(`neg_third_mul_cov_le_sahiThree` in `Sahi/Payment`) and uses Harris' inequality.
-/

@[expose] public section

namespace PosetLaws.Sahi

open BernoulliCube

/-- **Sahi's order-3 inequality with a quarter of the Harris slack, for functions.** For three
nonnegative increasing functions `f₁, f₂, f₃` on the cube, every Bernoulli product and every
`t ∈ [1/4, 1]`,
`E f₁ E[f₂ f₃] + E f₂ E[f₁ f₃] + E f₃ E[f₁ f₂] ≤ (2 + t) E[f₁ f₂ f₃] + (1 - t) E f₁ E f₂ E f₃`. -/
def SahiIntervalFun : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p : ι → ℝ), IsBias p →
    ∀ f₁ f₂ f₃ : (ι → Bool) → ℝ, Monotone f₁ → Monotone f₂ → Monotone f₃ →
      0 ≤ f₁ → 0 ≤ f₂ → 0 ≤ f₃ → ∀ t ∈ Set.Icc (1 / 4 : ℝ) 1,
        bernExp p f₁ * bernExp p (f₂ * f₃) + bernExp p f₂ * bernExp p (f₁ * f₃) +
            bernExp p f₃ * bernExp p (f₁ * f₂) ≤
          (2 + t) * bernExp p (f₁ * f₂ * f₃) +
            (1 - t) * (bernExp p f₁ * bernExp p f₂ * bernExp p f₃)

/-- **Sahi's order-3 inequality with a quarter of the Harris slack, for up-sets.** For three
up-sets `A₁, A₂, A₃` of the cube, every Bernoulli product `μ` and every `t ∈ [1/4, 1]`,
`μ₁ μ₂₃ + μ₂ μ₁₃ + μ₃ μ₁₂ ≤ (2 + t) μ₁₂₃ + (1 - t) μ₁ μ₂ μ₃`. -/
def SahiInterval : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p : ι → ℝ), IsBias p →
    ∀ A₁ A₂ A₃ : Set (ι → Bool), IsUpperSet A₁ → IsUpperSet A₂ → IsUpperSet A₃ →
      ∀ t ∈ Set.Icc (1 / 4 : ℝ) 1,
        bernProb p A₁ * bernProb p (A₂ ∩ A₃) + bernProb p A₂ * bernProb p (A₁ ∩ A₃) +
            bernProb p A₃ * bernProb p (A₁ ∩ A₂) ≤
          (2 + t) * bernProb p (A₁ ∩ A₂ ∩ A₃) +
            (1 - t) * (bernProb p A₁ * bernProb p A₂ * bernProb p A₃)

end PosetLaws.Sahi
