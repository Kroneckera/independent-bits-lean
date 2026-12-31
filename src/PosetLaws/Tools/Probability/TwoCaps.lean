/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Two caps

Mathlib-only tool. If two functions are bounded by `a` and `b` wherever the weight `X ≥ 0` is
positive, then the mean of their product under this weight is bounded from below by their means:
`E[X Q R] ≥ b E[X Q] + a E[X R] - a b E X` (`two_caps`). The proof expands
`E[X (a - Q) (b - R)] ≥ 0`.

Source: *Monotone Functions of Independent Bits*, the chapter on the nearest increasing function.
-/

@[expose] public section

namespace PosetLaws.Tools

open Finset

/-- **Two caps**: let `Q ≤ a` and `R ≤ b` wherever `X > 0`, for a function `X ≥ 0` on a finite
space with the weights `P ≥ 0`. Then `b E[X Q] + a E[X R] - a b E X ≤ E[X Q R]`. -/
theorem two_caps {Ω : Type*} [Fintype Ω] {P X Q R : Ω → ℝ} (hP : ∀ x, 0 ≤ P x)
    (hX : ∀ x, 0 ≤ X x) {a b : ℝ} (hQ : ∀ x, 0 < X x → Q x ≤ a) (hR : ∀ x, 0 < X x → R x ≤ b) :
    b * ∑ x, P x * (X x * Q x) + a * ∑ x, P x * (X x * R x) - a * b * ∑ x, P x * X x ≤
      ∑ x, P x * (X x * Q x * R x) := by
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  rcases (hX x).eq_or_lt with h | h
  · simp [← h]
  · linarith [mul_nonneg (mul_nonneg (hP x) (hX x))
      (mul_nonneg (sub_nonneg.2 (hQ x h)) (sub_nonneg.2 (hR x h)))]

end PosetLaws.Tools
