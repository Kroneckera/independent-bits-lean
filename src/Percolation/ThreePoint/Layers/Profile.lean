/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.ZMod.Basic

/-!
# An exponential profile on a circle

Mathlib-only tool. On the circle `ZMod L` consider the function
`circleProfile μ L j = exp (-μ j) + exp (-μ (L - j))`, where `j` stands for the representative in
`{0, …, L - 1}`. Away from `0` it solves the equation `f (j + 1) + f (j - 1) = 2 cosh μ * f j`
(`Percolation.circleProfile_add_one_add_sub_one`), and at `0` it has a kink
(`Percolation.circleProfile_zero_sub`).
-/

@[expose] public section

open Real

namespace Percolation

/-- The function `exp (-μ j) + exp (-μ (L - j))` of `j ∈ {0, …, L - 1}` on the circle `ZMod L`. -/
noncomputable def circleProfile (μ : ℝ) (L : ℕ) (j : ZMod L) : ℝ :=
  exp (-μ * j.val) + exp (-μ * (L - j.val))

variable {μ : ℝ} {L : ℕ}

/-- Unfolding of `circleProfile`. -/
theorem circleProfile_def (μ : ℝ) (L : ℕ) (j : ZMod L) :
    circleProfile μ L j = exp (-μ * j.val) + exp (-μ * (L - j.val)) :=
  rfl

/-- The profile is positive. -/
theorem circleProfile_pos (μ : ℝ) (L : ℕ) (j : ZMod L) : 0 < circleProfile μ L j :=
  add_pos (exp_pos _) (exp_pos _)

variable [NeZero L]

/-- The profile is at most two. -/
theorem circleProfile_le_two (hμ : 0 ≤ μ) (j : ZMod L) : circleProfile μ L j ≤ 2 := by
  have hj : (j.val : ℝ) ≤ L := Nat.cast_le.2 (ZMod.val_lt j).le
  have h1 : exp (-μ * j.val) ≤ 1 :=
    exp_le_one_iff.2 (by linarith [mul_nonneg hμ (Nat.cast_nonneg j.val : (0 : ℝ) ≤ _)])
  have h2 : exp (-μ * (L - j.val)) ≤ 1 :=
    exp_le_one_iff.2 (by linarith [mul_nonneg hμ (sub_nonneg.2 hj)])
  rw [circleProfile_def]
  linarith

/-- The value one step further. -/
theorem circleProfile_add_one (hL : 2 ≤ L) (j : ZMod L) : circleProfile μ L (j + 1) =
    exp (-μ * (j.val + 1)) + exp (-μ * (L - (j.val + 1))) := by
  have h1 : (1 : ZMod L).val = 1 := ZMod.val_one'' (by omega)
  rcases (Nat.succ_le_of_lt (ZMod.val_lt j)).lt_or_eq with h | h
  · rw [circleProfile_def, ZMod.val_add_of_lt (by rwa [h1]), h1]
    push_cast
    rfl
  · have h' : j + 1 = 0 := by
      rw [← ZMod.val_eq_zero, ZMod.val_add_of_le (by rw [h1]; omega), h1]
      omega
    have hc : (j.val : ℝ) + 1 = L := by exact_mod_cast h
    rw [h', circleProfile_def, ZMod.val_zero, hc]
    simp [add_comm]

/-- The profile is even. -/
theorem circleProfile_neg (j : ZMod L) : circleProfile μ L (-j) = circleProfile μ L j := by
  rcases eq_or_ne j 0 with rfl | hj
  · rw [neg_zero]
  have hv : j.val ≠ 0 := fun h => hj ((ZMod.val_eq_zero j).1 h)
  have hlt := ZMod.val_lt j
  have hn : (-j).val = L - j.val := by
    rw [ZMod.neg_val', Nat.mod_eq_of_lt (by omega)]
  rw [circleProfile_def, circleProfile_def, hn, Nat.cast_sub hlt.le, sub_sub_cancel, add_comm]

/-- The value one step back, away from `0`. -/
theorem circleProfile_sub_one (hL : 2 ≤ L) {j : ZMod L} (hj : j ≠ 0) :
    circleProfile μ L (j - 1) = exp (-μ * (j.val - 1)) + exp (-μ * (L - (j.val - 1))) := by
  have hv : 1 ≤ j.val := Nat.one_le_iff_ne_zero.2 fun h => hj ((ZMod.val_eq_zero j).1 h)
  have h1 : (1 : ZMod L).val = 1 := ZMod.val_one'' (by omega)
  have h : (j - 1).val = j.val - 1 := by
    have := ZMod.val_sub (a := j) (b := 1) (by rw [h1]; exact hv)
    rw [this, h1]
  rw [circleProfile_def, h, Nat.cast_sub hv, Nat.cast_one]

/-- **The equation away from `0`.** -/
theorem circleProfile_add_one_add_sub_one (hL : 2 ≤ L) {j : ZMod L} (hj : j ≠ 0) :
    circleProfile μ L (j + 1) + circleProfile μ L (j - 1) = 2 * cosh μ * circleProfile μ L j := by
  rw [circleProfile_add_one hL, circleProfile_sub_one hL hj, circleProfile_def, cosh_eq]
  have e1 : exp (-μ * (j.val + 1)) = exp (-μ * j.val) * exp (-μ) := by rw [← exp_add]; ring_nf
  have e2 : exp (-μ * (L - (j.val + 1))) = exp (-μ * (L - j.val)) * exp μ := by
    rw [← exp_add]; ring_nf
  have e3 : exp (-μ * (j.val - 1)) = exp (-μ * j.val) * exp μ := by rw [← exp_add]; ring_nf
  have e4 : exp (-μ * (L - (j.val - 1))) = exp (-μ * (L - j.val)) * exp (-μ) := by
    rw [← exp_add]; ring_nf
  rw [e1, e2, e3, e4]
  ring

/-- **The kink at `0`.** -/
theorem circleProfile_zero_sub (hL : 2 ≤ L) :
    circleProfile μ L 0 - circleProfile μ L 1 / cosh μ = tanh μ * (1 - exp (-μ * L)) := by
  have h := circleProfile_add_one (μ := μ) hL 0
  rw [zero_add, ZMod.val_zero, Nat.cast_zero, zero_add] at h
  rw [h, circleProfile_def, ZMod.val_zero, tanh_eq_sinh_div_cosh]
  have hc := (cosh_pos μ).ne'
  have e1 : exp (-μ * (L - 1)) = exp (-μ * L) * exp μ := by rw [← exp_add]; ring_nf
  simp only [e1, Nat.cast_zero, mul_zero, sub_zero, mul_one, exp_zero]
  field_simp
  rw [cosh_eq, sinh_eq]
  ring

omit [NeZero L] in
/-- A lower bound for the profile at `k < L`. -/
theorem exp_le_circleProfile {k : ℕ} (hk : k < L) :
    exp (-μ * k) ≤ circleProfile μ L (k : ZMod L) := by
  rw [circleProfile_def, ZMod.val_cast_of_lt hk]
  exact le_add_of_nonneg_right (exp_pos _).le

end Percolation
