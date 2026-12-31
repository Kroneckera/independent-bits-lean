/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Real.Sqrt

/-!
# The expectation conditional on an event

For a weight `w ≥ 0` on the cube, `bernCondExp p w φ = E[w φ] / E w`. For the indicator `w` of an
event this is the expectation of `φ` conditional on the event. It is a positive linear functional in
`φ`, and `1` has the value one if `E w > 0`. This file proves the monotonicity, the triangle
inequality, and the Cauchy–Schwarz inequality `bernCondExp_mul_sq_le`. See `GUIDE.md`, section 2.
-/

@[expose] public section

namespace BernoulliCube

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The expectation of `φ` conditional on the weight `w`, for example the indicator of an event. -/
noncomputable def bernCondExp (p : ι → ℝ) (w φ : (ι → Bool) → ℝ) : ℝ :=
  bernExp p (fun x => w x * φ x) / bernExp p w

variable (p : ι → ℝ) (w φ ψ : (ι → Bool) → ℝ)

/-- The conditional expectation is additive. -/
theorem bernCondExp_add :
    bernCondExp p w (fun x => φ x + ψ x) = bernCondExp p w φ + bernCondExp p w ψ := by
  simp only [bernCondExp, mul_add, bernExp_add, add_div]

/-- The conditional expectation of a difference. -/
theorem bernCondExp_sub :
    bernCondExp p w (fun x => φ x - ψ x) = bernCondExp p w φ - bernCondExp p w ψ := by
  simp only [bernCondExp, mul_sub, bernExp_sub, sub_div]

/-- The conditional expectation of a negative. -/
theorem bernCondExp_neg : bernCondExp p w (fun x => -φ x) = -bernCondExp p w φ := by
  simp only [bernCondExp, mul_neg, bernExp_neg, neg_div]

/-- The conditional expectation is homogeneous. -/
theorem bernCondExp_const_mul (c : ℝ) :
    bernCondExp p w (fun x => c * φ x) = c * bernCondExp p w φ := by
  simp only [bernCondExp, mul_left_comm _ c, bernExp_const_mul, mul_div_assoc]

/-- The conditional expectation of a finite sum. -/
theorem bernCondExp_finset_sum {β : Type*} (s : Finset β) (φ : β → (ι → Bool) → ℝ) :
    bernCondExp p w (fun x => ∑ b ∈ s, φ b x) = ∑ b ∈ s, bernCondExp p w (φ b) := by
  simp only [bernCondExp, mul_sum, bernExp_finset_sum, sum_div]

variable {p w φ ψ}

/-- The conditional expectation of a constant, when the condition has positive probability. -/
theorem bernCondExp_const (h : 0 < bernExp p w) (c : ℝ) : bernCondExp p w (fun _ => c) = c := by
  simp only [bernCondExp, mul_comm _ c, bernExp_const_mul]
  exact mul_div_cancel_right₀ c h.ne'

/-- The conditional expectation of the complement `1 - φ`. -/
theorem bernCondExp_one_sub (h : 0 < bernExp p w) (φ : (ι → Bool) → ℝ) :
    bernCondExp p w (fun x => 1 - φ x) = 1 - bernCondExp p w φ := by
  rw [bernCondExp_sub, bernCondExp_const h]

section Order

variable (hp : IsBias p) (hw : ∀ x, 0 ≤ w x)

include hp hw

/-- The conditional expectation is monotone. -/
theorem bernCondExp_mono (h : ∀ x, φ x ≤ ψ x) : bernCondExp p w φ ≤ bernCondExp p w ψ :=
  div_le_div_of_nonneg_right (bernExp_mono hp fun x => mul_le_mul_of_nonneg_left (h x) (hw x))
    (bernExp_nonneg hp hw)

/-- A nonnegative function has a nonnegative conditional expectation. -/
theorem bernCondExp_nonneg (h : ∀ x, 0 ≤ φ x) : 0 ≤ bernCondExp p w φ :=
  div_nonneg (bernExp_nonneg hp fun x => mul_nonneg (hw x) (h x)) (bernExp_nonneg hp hw)

/-- The triangle inequality for the conditional expectation. -/
theorem abs_bernCondExp_le (φ : (ι → Bool) → ℝ) :
    |bernCondExp p w φ| ≤ bernCondExp p w fun x => |φ x| := by
  refine abs_le.2 ⟨?_, bernCondExp_mono hp hw fun x => le_abs_self _⟩
  rw [← bernCondExp_neg]
  exact bernCondExp_mono hp hw fun x => neg_abs_le _

/-- Conditional means differ by at most the conditional mean distance. -/
theorem abs_bernCondExp_sub_le (φ ψ : (ι → Bool) → ℝ) :
    |bernCondExp p w φ - bernCondExp p w ψ| ≤ bernCondExp p w fun x => |φ x - ψ x| :=
  bernCondExp_sub p w φ ψ ▸ abs_bernCondExp_le hp hw _

/-- A bound for the absolute value of the function bounds its conditional expectation. -/
theorem abs_bernCondExp_le_of_abs_le {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, |φ x| ≤ c) :
    |bernCondExp p w φ| ≤ c := by
  refine (abs_bernCondExp_le hp hw φ).trans ((bernCondExp_mono hp hw h).trans ?_)
  simp only [bernCondExp, mul_comm _ c, bernExp_const_mul, mul_div_assoc]
  exact mul_le_of_le_one_right hc (div_self_le_one _)

/-- The conditional mean of a function with values in `[0, 1]` lies in `[0, 1]`. -/
theorem bernCondExp_mem_Icc (h : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) :
    bernCondExp p w φ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨bernCondExp_nonneg hp hw fun x => (h x).1, (le_abs_self _).trans
    (abs_bernCondExp_le_of_abs_le hp hw zero_le_one fun x =>
      (abs_of_nonneg (h x).1).trans_le (h x).2)⟩

/-- **Cauchy–Schwarz** for the conditional expectation. -/
theorem bernCondExp_mul_sq_le (φ ψ : (ι → Bool) → ℝ) :
    bernCondExp p w (fun x => φ x * ψ x) ^ 2 ≤
      bernCondExp p w (fun x => φ x ^ 2) * bernCondExp p w fun x => ψ x ^ 2 := by
  have h := bernExp_mul_sq_le hp (fun x => √(w x) * φ x) fun x => √(w x) * ψ x
  simp only [mul_mul_mul_comm (√(w _)) (φ _), Real.mul_self_sqrt (hw _), mul_pow,
    Real.sq_sqrt (hw _)] at h
  rw [bernCondExp, bernCondExp, bernCondExp, div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

/-- The square of the first moment is at most the second moment. -/
theorem bernCondExp_abs_sq_le (φ : (ι → Bool) → ℝ) :
    bernCondExp p w (fun x => |φ x|) ^ 2 ≤ bernCondExp p w fun x => φ x ^ 2 := by
  have h := bernCondExp_mul_sq_le hp hw (fun x => |φ x|) fun _ => 1
  simp only [mul_one, one_pow, sq_abs] at h
  exact h.trans (mul_le_of_le_one_right (bernCondExp_nonneg hp hw fun x => sq_nonneg _)
    ((le_abs_self _).trans (abs_bernCondExp_le_of_abs_le hp hw zero_le_one fun _ => abs_one.le)))

end Order

end BernoulliCube
