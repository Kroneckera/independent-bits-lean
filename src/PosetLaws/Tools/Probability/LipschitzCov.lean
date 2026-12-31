/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Increments
public import Mathlib.Tactic.Positivity.Basic

/-!
# Covariances of Lipschitz transforms on a Bernoulli cube

Tool on Mathlib and BernoulliCube. Outline: GUIDE.md §6.7,
the conditional factorization (9) of the integer test.

For increasing functions `X, Y, W` of the input bits with values in `[0, 3]` and functions
`F, F'` that are `b`-Lipschitz on `[0, 3]` (`LipIcc`), the increments of `F ∘ X` are at most `b`
times those of `X` (`LipIcc.incrementLE`). Hence, by Newman's inequality
(`BernoulliCube.IncrementLE.abs_bernCov_le`):
* `|Cov(F ∘ X, W)| ≤ 2b Cov(X, W)`;
* `|Cov(F ∘ X, F' ∘ Y)| ≤ 8b² Cov(X, Y)`;
* `|Cov((F ∘ X - F 0)(F' ∘ Y - F' 0), W)| ≤ 24b² (Cov(X, W) + Cov(Y, W))`;
and covariances grow along increasing increments in both arguments. The constants are those that
the integer test uses; the proofs give `b`, `b²` and `3b²`.
-/

@[expose] public section

namespace PosetLaws.Tools

open BernoulliCube

/-- `F` is `b`-Lipschitz on `[0, 3]`. -/
def LipIcc (F : ℝ → ℝ) (b : ℝ) : Prop :=
  ∀ z ∈ Set.Icc (0 : ℝ) 3, ∀ z' ∈ Set.Icc (0 : ℝ) 3, |F z - F z'| ≤ b * |z - z'|

namespace LipIcc

variable {F : ℝ → ℝ} {b : ℝ}

/-- A Lipschitz constant on `[0, 3]` is nonnegative. -/
theorem nonneg (hF : LipIcc F b) : 0 ≤ b := by
  have h := hF 0 ⟨le_rfl, by norm_num⟩ 3 ⟨by norm_num, le_rfl⟩
  norm_num at h
  linarith [abs_nonneg (F 0 - F 3)]

/-- `|F z - F 0| ≤ b z` on `[0, 3]`. -/
theorem abs_sub_zero_le (hF : LipIcc F b) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 3) :
    |F z - F 0| ≤ b * z := by
  simpa [abs_of_nonneg hz.1] using hF z hz 0 ⟨le_rfl, by norm_num⟩

/-- The increments of a Lipschitz transform are bounded by a multiple of the function. -/
theorem incrementLE {α : Type*} [Preorder α] {X : α → ℝ} (hF : LipIcc F b) (hX : Monotone X)
    (hX3 : ∀ x, X x ∈ Set.Icc (0 : ℝ) 3) : IncrementLE (fun x => F (X x)) fun x => b * X x :=
  fun x y h => by
    simpa only [abs_of_nonneg (sub_nonneg.2 (hX h)), mul_sub] using hF _ (hX3 y) _ (hX3 x)

end LipIcc

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}

/-- Covariance grows along increasing increments in both arguments. -/
theorem bernCov_mem_of_le (hp : IsBias p) {X Y X' Y' : (ι → Bool) → ℝ}
    (hX : Monotone X) (hY : Monotone Y) (hX' : Monotone X')
    (hXX : Monotone fun x => X' x - X x) (hYY : Monotone fun x => Y' x - Y x) :
    0 ≤ bernCov p X Y ∧ bernCov p X Y ≤ bernCov p X' Y' := by
  have h1 := bernCov_le_bernCov_of_monotone_sub hp hXX hY
  have h2 := bernCov_le_bernCov_of_monotone_sub hp hYY hX'
  rw [bernCov_comm p Y, bernCov_comm p Y'] at h2
  exact ⟨bernCov_nonneg hp hX hY, h1.trans h2⟩

/-- A Lipschitz transform against an increasing function. -/
theorem abs_bernCov_comp_left_le (hp : IsBias p) {X W : (ι → Bool) → ℝ}
    (hX : Monotone X) (hW : Monotone W) (hX3 : ∀ x, X x ∈ Set.Icc (0 : ℝ) 3) {F : ℝ → ℝ}
    {b : ℝ} (hF : LipIcc F b) :
    |bernCov p (fun x => F (X x)) W| ≤ 2 * b * bernCov p X W := by
  have h := (hF.incrementLE hX hX3).abs_bernCov_le_of_monotone hp hW
  rw [bernCov_const_mul_left] at h
  linarith [mul_nonneg hF.nonneg (bernCov_nonneg hp hX hW)]

/-- Lipschitz transforms of increasing `[0, 3]`-valued functions keep their covariance within
`8 b²` times. -/
theorem abs_bernCov_comp_le (hp : IsBias p) {X Y : (ι → Bool) → ℝ}
    (hX : Monotone X) (hY : Monotone Y) (hX3 : ∀ x, X x ∈ Set.Icc (0 : ℝ) 3)
    (hY3 : ∀ x, Y x ∈ Set.Icc (0 : ℝ) 3) {F F' : ℝ → ℝ} {b : ℝ}
    (hF : LipIcc F b) (hF' : LipIcc F' b) :
    |bernCov p (fun x => F (X x)) (fun x => F' (Y x))| ≤ 8 * b ^ 2 * bernCov p X Y := by
  have h := (hF.incrementLE hX hX3).abs_bernCov_le hp (hF'.incrementLE hY hY3)
  rw [bernCov_const_mul_left, bernCov_const_mul_right] at h
  linarith [mul_nonneg (sq_nonneg b) (bernCov_nonneg hp hX hY)]

/-- A product of two Lipschitz transforms vanishing at zero against an increasing function. -/
theorem abs_bernCov_comp_mul_le (hp : IsBias p) {X Y W : (ι → Bool) → ℝ}
    (hX : Monotone X) (hY : Monotone Y) (hW : Monotone W) (hX3 : ∀ x, X x ∈ Set.Icc (0 : ℝ) 3)
    (hY3 : ∀ x, Y x ∈ Set.Icc (0 : ℝ) 3) {F F' : ℝ → ℝ} {b : ℝ}
    (hF : LipIcc F b) (hF' : LipIcc F' b) :
    |bernCov p (fun x => (F (X x) - F 0) * (F' (Y x) - F' 0)) W| ≤
      24 * b ^ 2 * (bernCov p X W + bernCov p Y W) := by
  have hb := hF.nonneg
  have h3 : ∀ {G : ℝ → ℝ}, LipIcc G b → ∀ z ∈ Set.Icc (0 : ℝ) 3, |G z - G 0| ≤ 3 * b :=
    fun hG z hz => (hG.abs_sub_zero_le hz).trans (by linarith [mul_le_mul_of_nonneg_left hz.2 hb])
  have hI : IncrementLE (fun x => (F (X x) - F 0) * (F' (Y x) - F' 0))
      fun x => 3 * b ^ 2 * (X x + Y x) := fun x y h => by
    have h₁ := mul_le_mul (hF.incrementLE hX hX3 h) (h3 hF' _ (hY3 y)) (abs_nonneg _)
      ((abs_nonneg _).trans (hF.incrementLE hX hX3 h))
    have h₂ := mul_le_mul (h3 hF _ (hX3 x)) (hF'.incrementLE hY hY3 h) (abs_nonneg _)
      (by linarith)
    rw [← abs_mul] at h₁ h₂
    refine le_trans (le_of_eq (congrArg _ (by ring))) ((abs_add_le ((F (X y) - F (X x)) *
      (F' (Y y) - F' 0)) ((F (X x) - F 0) * (F' (Y y) - F' (Y x)))).trans ?_)
    linarith
  have h := hI.abs_bernCov_le_of_monotone hp hW
  rw [bernCov_const_mul_left, bernCov_add_left] at h
  linarith [mul_nonneg (sq_nonneg b) (add_nonneg (bernCov_nonneg hp hX hW)
    (bernCov_nonneg hp hY hW))]

end PosetLaws.Tools
