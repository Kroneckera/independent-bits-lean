/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.PolyList

/-!
# Uniform coefficient bounds

The sum of absolute coefficients controls evaluation and weighted errors on the unit
cube. See `GUIDE.md` §10, polynomial reductions.
-/

@[expose] public section

namespace PosetLaws.PolyList

variable {σ : Type*}

/-- Bound the coefficient-weighted sum of uniformly bounded errors. -/
theorem abs_sum_mul_le_coeffSum (Q : PolyList σ) (E : ℤ × List σ → ℝ) {B : ℝ}
    (hE : ∀ t ∈ Q, |E t| ≤ B) :
    |(Q.map fun t => (t.1 : ℝ) * E t).sum| ≤ Q.coeffSum * B := by
  induction Q with
  | nil => simp
  | cons t Q ih =>
    rw [List.map_cons, List.sum_cons, coeffSum_cons, Nat.cast_add, Nat.cast_natAbs,
      Int.cast_abs, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih fun s hs => hE s (List.mem_cons_of_mem _ hs)))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hE t List.mem_cons_self) (abs_nonneg _)

/-- On the closed unit cube, the absolute coefficient sum bounds the polynomial. -/
theorem abs_eval_le_coeffSum (Q : PolyList σ) {x : σ → ℝ} (hx : ∀ a, |x a| ≤ 1) :
    |Q.eval x| ≤ Q.coeffSum := by
  refine (Q.abs_sum_mul_le_coeffSum (fun t => (t.2.map x).prod) (B := 1) ?_).trans_eq (mul_one _)
  intro t _
  induction t.2 with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, abs_mul]
    exact (mul_le_mul (hx a) ih (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

end PosetLaws.PolyList
