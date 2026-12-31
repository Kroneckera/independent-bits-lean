/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# The recursion `y' = y (1 - c y)`

Mathlib-only tool. Used by the critical trees of `GUIDE.md` §7.3 and §7.6.

* `tendsto_div_natCast_of_tendsto_sub`, `tendsto_natCast_div_of_tendsto_sub` (**Cesàro**): if the
  increments of a real sequence `a` tend to `c`, then `a n / n → c`, and `n / a n → 1 / c` for
  `c ≠ 0`.
* Let `y (n + 1) = y n * (1 - c * y n)` with `c > 0`, started with `y 0 > 0` and `c * y 0 < 1`. The
  numbers stay in this range (`quadraticRecursion_bounds`), and `1 / y` grows by
  `c / (1 - c * y) ≥ c` in every step. So `1 / y n ≥ 1 / y 0 + c n`
  (`add_natCast_mul_le_one_div`), `y → 0` (`tendsto_zero_of_quadraticRecursion`), and
  `n * y n → 1 / c` (`tendsto_natCast_mul_of_quadraticRecursion`).
-/

@[expose] public section

open Filter Finset Topology

/-! ### Cesàro -/

/-- **Cesàro**: if the increments of a real sequence tend to `c`, then `a n / n` tends to `c`. -/
theorem tendsto_div_natCast_of_tendsto_sub {a : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n => a (n + 1) - a n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => a n / n) atTop (𝓝 c) := by
  have h1 := h.cesaro
  simp only [sum_range_sub] at h1
  have h2 : Tendsto (fun n : ℕ => (n⁻¹ : ℝ) * a 0) atTop (𝓝 0) := by
    simpa [div_eq_inv_mul] using tendsto_const_div_atTop_nhds_zero_nat (a 0)
  simpa [div_eq_inv_mul, mul_sub] using h1.add h2

/-- If the increments of `b` tend to `c ≠ 0`, then `n / b n` tends to `c⁻¹`. -/
theorem tendsto_natCast_div_of_tendsto_sub {b : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : Tendsto (fun n => b (n + 1) - b n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => n / b n) atTop (𝓝 c⁻¹) :=
  ((tendsto_div_natCast_of_tendsto_sub h).inv₀ hc).congr fun _ => inv_div _ _

namespace Percolation

/-! ### The recursion -/

variable {c : ℝ} {y : ℕ → ℝ} (hc : 0 < c) (h0 : 0 < y 0) (h1 : c * y 0 < 1)
  (hy : ∀ n, y (n + 1) = y n * (1 - c * y n))

include hc h0 h1 hy

/-- The recursion stays positive and below `1 / c`. -/
theorem quadraticRecursion_bounds (n : ℕ) : 0 < y n ∧ c * y n < 1 := by
  induction n with
  | zero => exact ⟨h0, h1⟩
  | succ n ih =>
    have h := mul_pos hc ih.1
    rw [hy, ← mul_assoc]
    exact ⟨mul_pos ih.1 (sub_pos.2 ih.2),
      (mul_le_of_le_one_right h.le (sub_le_self 1 h.le)).trans_lt ih.2⟩

/-- One step of `1 / y`. -/
theorem one_div_quadraticRecursion_succ (n : ℕ) :
    1 / y (n + 1) - 1 / y n = c / (1 - c * y n) := by
  obtain ⟨hn, hn'⟩ := quadraticRecursion_bounds hc h0 h1 hy n
  have h := (sub_pos.2 hn').ne'
  rw [hy, div_sub_div _ _ (mul_ne_zero hn.ne' h) hn.ne',
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hn.ne' h) hn.ne') h]
  ring

/-- `1 / y n` grows at least linearly. -/
theorem add_natCast_mul_le_one_div (n : ℕ) : 1 / y 0 + n * c ≤ 1 / y n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hn, hn'⟩ := quadraticRecursion_bounds hc h0 h1 hy n
    have hstep : c ≤ c / (1 - c * y n) :=
      le_div_self hc.le (sub_pos.2 hn') (sub_le_self 1 (mul_pos hc hn).le)
    rw [← one_div_quadraticRecursion_succ hc h0 h1 hy] at hstep
    push_cast
    linarith

/-- The recursion tends to zero. -/
theorem tendsto_zero_of_quadraticRecursion : Tendsto y atTop (𝓝 0) := by
  have h : Tendsto (fun n => 1 / y n) atTop atTop :=
    tendsto_atTop_mono (add_natCast_mul_le_one_div hc h0 h1 hy)
      (tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hc))
  exact (tendsto_inv_atTop_zero.comp h).congr fun n => by simp

/-- **The rate of the recursion**: `n * y n → 1 / c`. -/
theorem tendsto_natCast_mul_of_quadraticRecursion :
    Tendsto (fun n : ℕ => n * y n) atTop (𝓝 (1 / c)) := by
  have h : Tendsto (fun n => 1 / y (n + 1) - 1 / y n) atTop (𝓝 c) := by
    simp only [one_div_quadraticRecursion_succ hc h0 h1 hy]
    have hz := (tendsto_zero_of_quadraticRecursion hc h0 h1 hy).const_mul c
    simpa [div_eq_mul_inv] using ((hz.const_sub 1).inv₀ (by simp)).const_mul c
  simpa using tendsto_natCast_div_of_tendsto_sub (b := fun n => 1 / y n) hc.ne' h

end Percolation
