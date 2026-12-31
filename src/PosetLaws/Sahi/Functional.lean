/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.Mean
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# Sahi's functional of order three

For a mass vector `μ` on a finite set and real functions `f, g, h` let `E f` be the mean and
`Cov(f, g)` the covariance (`mean` and `cov`, `Laws/Mean`), and let
`E₃(f, g, h) = 2 E[f g h] - E[f g] E h - E[f h] E g - E[g h] E f + E f E g E h` (`sahiThree`).

Statements in words:
* `E₃` is symmetric (`sahiThree_swap_left`, `sahiThree_swap_right`) and linear in each function
  (`sahiThree_add_left`, `sahiThree_smul_left`), and `E₃(1, g, h) = Cov(g, h)`
  (`sahiThree_one_left`);
* `E₃(f, g, h) = Cov(f g, h) + Cov(f h, g) - E f Cov(g, h)` (`sahiThree_eq_cov_mul`);
* `E₃(f, g, h) = 2 E[f̂ ĝ ĥ] + E f Cov(g, h) + E g Cov(f, h) + E h Cov(f, g)` with the centered
  functions `f̂ = f - E f` (`sahiThree_eq_cumulant`);
* if `E f = 1`, then `E₃(f, g, h) = Cov_f(g, h) + Cov(f, g h) + Cov(f, g) Cov(f, h)`, where `Cov_f`
  is the covariance for the masses `f μ` (`sahiThree_eq_tilt`; without the normalization
  `mean_mul_sahiThree`);
* `E₃(1 - f, 1 - g, 1 - h) = Cov(f, g) + Cov(f, h) + Cov(g, h) - E₃(f, g, h)`
  (`sahiThree_one_sub`).

The functional is due to Sahi. The mathematics is in *Monotone Functions of Independent Bits*, the
chapter on three functions.
-/

@[expose] public section

namespace PosetLaws.Sahi

open Finset BernoulliCube PosetLaws.Laws

variable {Ω : Type*} [Fintype Ω]

/-- **Sahi's functional of order three**:
`E₃(f, g, h) = 2 E[f g h] - E[f g] E h - E[f h] E g - E[g h] E f + E f E g E h`. -/
def sahiThree (μ f g h : Ω → ℝ) : ℝ :=
  2 * mean μ (f * g * h) - mean μ (f * g) * mean μ h - mean μ (f * h) * mean μ g -
    mean μ (g * h) * mean μ f + mean μ f * mean μ g * mean μ h

/-- Sahi's functional for independent bits, in terms of the expectation `bernExp`. -/
theorem sahiThree_bernWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (f g h : (ι → Bool) → ℝ) : sahiThree (bernWeight p) f g h =
      2 * bernExp p (f * g * h) - bernExp p (f * g) * bernExp p h -
        bernExp p (f * h) * bernExp p g - bernExp p (g * h) * bernExp p f +
        bernExp p f * bernExp p g * bernExp p h := rfl

/-! ### The identities -/

/-- `E₃` does not change if the first two functions are exchanged. -/
theorem sahiThree_swap_left (μ f g h : Ω → ℝ) : sahiThree μ f g h = sahiThree μ g f h := by
  rw [sahiThree, sahiThree, mul_comm f g]
  ring

/-- `E₃` does not change if the last two functions are exchanged. -/
theorem sahiThree_swap_right (μ f g h : Ω → ℝ) : sahiThree μ f g h = sahiThree μ f h g := by
  rw [sahiThree, sahiThree, mul_right_comm f g h, mul_comm g h]
  ring

/-- `E₃` is additive in the first function. -/
theorem sahiThree_add_left (μ f f' g h : Ω → ℝ) :
    sahiThree μ (f + f') g h = sahiThree μ f g h + sahiThree μ f' g h := by
  simp only [sahiThree, add_mul, mean_add]
  ring

/-- A constant factor may be taken out of the first function of `E₃`. -/
theorem sahiThree_smul_left (μ : Ω → ℝ) (c : ℝ) (f g h : Ω → ℝ) :
    sahiThree μ (c • f) g h = c * sahiThree μ f g h := by
  simp only [sahiThree, smul_mul_assoc, mean_smul]
  ring

/-- `E₃` of functions multiplied by constants. -/
theorem sahiThree_smul_smul_smul (μ : Ω → ℝ) (a b c : ℝ) (f g h : Ω → ℝ) :
    sahiThree μ (a • f) (b • g) (c • h) = a * b * c * sahiThree μ f g h := by
  rw [sahiThree_smul_left, sahiThree_swap_left, sahiThree_smul_left, sahiThree_swap_right,
    sahiThree_swap_left, sahiThree_smul_left, sahiThree_swap_left, sahiThree_swap_right,
    sahiThree_swap_left]
  ring

/-- `E₃` of functions of mean one is `2 d + 1 - s`. -/
theorem sahiThree_of_mean_eq_one {μ X Y Z : Ω → ℝ} (hEX : mean μ X = 1)
    (hEY : mean μ Y = 1) (hEZ : mean μ Z = 1) :
    sahiThree μ X Y Z =
      2 * mean μ (X * Y * Z) + 1 - (mean μ (Y * Z) + mean μ (X * Z) + mean μ (X * Y)) := by
  rw [sahiThree, hEX, hEY, hEZ]
  ring

/-- `E₃(1, g, h) = Cov(g, h)`. -/
theorem sahiThree_one_left {μ : Ω → ℝ} (h1 : ∑ x, μ x = 1) (g h : Ω → ℝ) :
    sahiThree μ 1 g h = cov μ g h := by
  simp only [sahiThree, cov, one_mul, mean_one h1]
  ring

/-- `E₃(f, g, h) = Cov(f g, h) + Cov(f h, g) - E f Cov(g, h)`. -/
theorem sahiThree_eq_cov_mul (μ f g h : Ω → ℝ) :
    sahiThree μ f g h = cov μ (f * g) h + cov μ (f * h) g - mean μ f * cov μ g h := by
  rw [sahiThree, cov, cov, cov, mul_right_comm f h g]
  ring

/-- `E₃` is twice the third cumulant plus a term with the pair covariances. -/
theorem sahiThree_eq_cumulant {μ : Ω → ℝ} (h1 : ∑ x, μ x = 1) (f g h : Ω → ℝ) :
    sahiThree μ f g h =
      2 * mean μ (fun x => (f x - mean μ f) * (g x - mean μ g) * (h x - mean μ h)) +
        mean μ f * cov μ g h + mean μ g * cov μ f h + mean μ h * cov μ f g := by
  have key : ∀ a b c : ℝ, (fun x => (f x - a) * (g x - b) * (h x - c)) =
      f * g * h - a • (g * h) - b • (f * h) - c • (f * g) + (a * b) • h + (a * c) • g +
        (b * c) • f - (a * b * c) • (1 : Ω → ℝ) := fun a b c => funext fun x => by
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
    ring
  rw [key]
  simp only [mean_add, mean_sub, mean_smul, mean_one h1, sahiThree, cov]
  ring

/-- **Looking through one function**, without normalization:
`E f E₃(f, g, h) = (E f E[f g h] - E[f g] E[f h]) + E f Cov(f, g h) + Cov(f, g) Cov(f, h)`. -/
theorem mean_mul_sahiThree (μ f g h : Ω → ℝ) :
    mean μ f * sahiThree μ f g h =
      (mean μ f * mean μ (f * g * h) - mean μ (f * g) * mean μ (f * h)) +
        mean μ f * cov μ f (g * h) + cov μ f g * cov μ f h := by
  rw [sahiThree, cov, cov, cov, mul_assoc f g h]
  ring

/-- **The tilted law**: if `E f = 1`, then
`E₃(f, g, h) = Cov_f(g, h) + Cov(f, g h) + Cov(f, g) Cov(f, h)`, where `Cov_f` is the covariance for
the masses `f μ`. -/
theorem sahiThree_eq_tilt {μ f : Ω → ℝ} (hf : mean μ f = 1) (g h : Ω → ℝ) :
    sahiThree μ f g h = cov (f * μ) g h + cov μ f (g * h) + cov μ f g * cov μ f h := by
  have ht : ∀ u : Ω → ℝ, mean (f * μ) u = mean μ (f * u) := fun u =>
    sum_congr rfl fun x _ => by simp only [Pi.mul_apply]; ring
  have hc : cov (f * μ) g h = mean μ (f * g * h) - mean μ (f * g) * mean μ (f * h) := by
    rw [cov, ht, ht, ht, mul_assoc]
  simpa only [hf, one_mul, hc] using mean_mul_sahiThree μ f g h

/-- **Complements**:
`E₃(1 - f, 1 - g, 1 - h) = Cov(f, g) + Cov(f, h) + Cov(g, h) - E₃(f, g, h)`. -/
theorem sahiThree_one_sub {μ : Ω → ℝ} (h1 : ∑ x, μ x = 1) (f g h : Ω → ℝ) :
    sahiThree μ (1 - f) (1 - g) (1 - h) =
      cov μ f g + cov μ f h + cov μ g h - sahiThree μ f g h := by
  simp only [sahiThree, cov, sub_mul, mul_sub, one_mul, mul_one, mean_sub, mean_one h1]
  ring

end PosetLaws.Sahi
