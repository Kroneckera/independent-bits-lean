/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Real.Sqrt

/-!
# The scale of the tests

Outline: `GUIDE.md` §10.6 and §10.7. Catalog:
`docs/06-law-spaces-computability-and-undecidability.md`,
Theorems 6.3 and 6.4.

The tests of the reductions read a small number `x` (the *scale*), the parameters `s_i` of some
registers, and two slack numbers `u`, `v`. This file contains the elementary estimates that all of
them use.

* **Soundness.** From small residuals: `x > 0` (`pos_and_mul_div_le_of_signal`); the residual
  `N (x + u) - 1` gives `N x ≤ 2` (`mul_le_two_of_abs_sub_one_le`), and the residual
  `x + v - ∏ s_i` gives `∏ s_i ≥ x / 2` (`half_le_of_abs_add_sub_le`).
* **Completeness.** Finitely many conditions hold for a small scale (`exists_small_scale`).
-/

@[expose] public section

open Filter Topology

namespace Percolation

/-! ### Small residuals -/

/-- **The scale is positive**: from `Z = x ^ n + O(Z / h)` and `h` large, `x > 0`, and `C' Z / h` is
at most half of `x ^ n`. -/
theorem pos_and_mul_div_le_of_signal {Z x C C' h : ℝ} {n : ℕ} (hn : n ≠ 0) (hZ : 0 < Z)
    (hx : 0 ≤ x) (hh0 : 0 < h) (hCC' : C ≤ C') (hh : 4 * C' ≤ h)
    (hZx : |Z - x ^ n| ≤ C * (Z / h)) : 0 < x ∧ C' * (Z / h) ≤ x ^ n / 2 := by
  have hq : 0 ≤ Z / h := div_nonneg hZ.le hh0.le
  have h₁ : 4 * C' * (Z / h) ≤ h * (Z / h) := mul_le_mul_of_nonneg_right hh hq
  have h₂ : C * (Z / h) ≤ C' * (Z / h) := mul_le_mul_of_nonneg_right hCC' hq
  rw [mul_div_cancel₀ _ hh0.ne'] at h₁
  have hxn : Z - Z / 4 ≤ x ^ n := by linarith [(abs_le.1 hZx).2]
  refine ⟨hx.lt_of_ne fun h₀ => ?_, by linarith⟩
  rw [← h₀, zero_pow hn] at hxn
  linarith

/-- **The scale is small**: a residual `N (x + u) - 1` at most one gives `N x ≤ 2`. -/
theorem mul_le_two_of_abs_sub_one_le {N x u δ : ℝ} (hN : 0 ≤ N) (hu : 0 ≤ u) (hδ : δ ≤ 1)
    (h : |N * x + N * u - 1| ≤ δ) : N * x ≤ 2 := by
  linarith [(abs_le.1 h).2, mul_nonneg hN hu]

/-- **The product of the parameters**: a small residual `x + v - P`, for a reading `P` of `S`, gives
`S ≥ x / 2`. -/
theorem half_le_of_abs_add_sub_le {x v P S δ ε : ℝ} (hv : 0 ≤ v) (h₁ : |x + v - P| ≤ δ)
    (h₂ : |P - S| ≤ ε) (h : δ + ε ≤ x / 2) : x / 2 ≤ S := by
  linarith [(abs_le.1 h₁).2, (abs_le.1 h₂).2]

/-! ### A small scale -/

/-- **A small scale**: finitely many conditions on a positive number `x` that hold near `0`. -/
theorem exists_small_scale {ν : ℕ} {a : ℝ} (ha : 0 < a) {t : Fin ν → ℝ} (ht : ∀ i, 0 < t i)
    {A B : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (c : ℝ) :
    ∃ x : ℝ, 0 < x ∧ x < a ∧ (∀ i, x ^ A < t i) ∧ c * (x ^ B) ^ 2 < 1 := by
  have h₁ : ∀ᶠ x : ℝ in 𝓝 0, x < a := gt_mem_nhds ha
  have h₂ : ∀ᶠ x : ℝ in 𝓝 0, ∀ i, x ^ A < t i := eventually_all.2 fun i =>
    ((continuous_pow A).tendsto' 0 0 (zero_pow hA)).eventually_lt_const (ht i)
  have h₃ : ∀ᶠ x : ℝ in 𝓝 0, c * (x ^ B) ^ 2 < 1 :=
    Tendsto.eventually_lt_const zero_lt_one
      (Continuous.tendsto' (by fun_prop) 0 0 (by simp [hB]))
  obtain ⟨x, ⟨⟨hx₁, hx₂⟩, hx₃⟩, hx⟩ := ((((h₁.and h₂).and h₃).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
  exact ⟨x, hx, hx₁, hx₂, hx₃⟩

end Percolation
