/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.GateMachine.Defs

/-!
# The display gate machine: basic API

Basic facts about the objects of `GateMachine/Defs`: decidable equality of residual forms, the
value of the residual form of an affine constraint on a law of total mass one (the constraint
evaluated at the readings, `ResForm.eval_affForm`), the largest residual `η = resMax R`
(nonnegative, at least every `|ρ|` with `ρ ∈ R`, and attained when positive), and the range of a
reading on a probability vector.

Outline: GUIDE.md §11.4.
-/

@[expose] public section

namespace PosetLaws.Undecidability.GateMachine

open Finset

deriving instance DecidableEq for ResForm

variable {m : ℕ}

/-! ### Residual forms of affine constraints -/

/-- On a law of total mass one, the residual form of an affine constraint is the constraint
evaluated at the readings. -/
theorem ResForm.eval_affForm {V : Type*} [Fintype V] (d : ℕ) (S : V → Finset (Cube m))
    (a : AffConstr V) (t : ℝ) {μ : Cube m → ℝ} (hμ : ∑ y, μ y = 1) :
    (affForm d S a).eval t μ = a.eval t fun v => reading d (S v) μ := by
  have key : ∀ v, ∑ y, (if y ∈ S v then (2 : ℝ) ^ d else 0) * μ y = 2 ^ d * ∑ y ∈ S v, μ y := by
    intro v
    rw [Finset.mul_sum]
    simp only [ite_mul, zero_mul, Finset.sum_ite_mem, univ_inter]
  simp only [ResForm.eval, affForm, AffConstr.eval, reading]
  push_cast
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, ← Finset.mul_sum, hμ, mul_one]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, apply_ite (fun q : ℚ => (q : ℝ)), Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_zero, key]
  rw [add_right_comm]

/-! ### The largest residual -/

/-- The residual maximum is nonnegative. -/
theorem resMax_nonneg (R : List (ResForm m)) (t : ℝ) (μ : Cube m → ℝ) : 0 ≤ resMax R t μ := by
  unfold resMax
  induction R with
  | nil => exact le_rfl
  | cons ρ R ih => exact le_max_of_le_right ih

/-- Every residual of the list is bounded by the residual maximum. -/
theorem abs_le_resMax {R : List (ResForm m)} {ρ : ResForm m} (hρ : ρ ∈ R) (t : ℝ)
    (μ : Cube m → ℝ) : |ρ.eval t μ| ≤ resMax R t μ := by
  unfold resMax
  induction R with
  | nil => simp at hρ
  | cons ρ' R ih =>
    rcases List.mem_cons.1 hρ with rfl | hρ
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hρ)

/-- The largest residual is `0` or attained by a form of the list. -/
theorem resMax_eq_zero_or_exists (R : List (ResForm m)) (t : ℝ) (μ : Cube m → ℝ) :
    resMax R t μ = 0 ∨ ∃ ρ ∈ R, |ρ.eval t μ| = resMax R t μ := by
  unfold resMax
  induction R with
  | nil => exact Or.inl rfl
  | cons ρ R ih =>
    simp only [List.map_cons, List.foldr_cons, List.mem_cons, exists_eq_or_imp]
    rcases le_total |ρ.eval t μ| ((R.map fun ρ => |ρ.eval t μ|).foldr max 0) with h | h
    · rw [max_eq_right h]
      rcases ih with ih | ⟨ρ', hρ', e⟩
      · exact Or.inl ih
      · exact Or.inr (Or.inr ⟨ρ', hρ', e⟩)
    · rw [max_eq_left h]
      exact Or.inr (Or.inl rfl)

/-- The square of the largest residual is at most the sum of the squares of the distinct forms. -/
theorem resMax_sq_le_sum (R : List (ResForm m)) (t : ℝ) (μ : Cube m → ℝ) :
    resMax R t μ ^ 2 ≤ ∑ ρ ∈ R.toFinset, ρ.eval t μ ^ 2 := by
  rcases resMax_eq_zero_or_exists R t μ with h | ⟨ρ, hρ, e⟩
  · rw [h, sq, zero_mul]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · rw [← e, sq_abs]
    exact Finset.single_le_sum (f := fun ρ => ρ.eval t μ ^ 2) (fun _ _ => sq_nonneg _)
      (List.mem_toFinset.2 hρ)

/-! ### Readings -/

/-- Readings of nonnegative vectors are nonnegative. -/
theorem reading_nonneg (d : ℕ) (S : Finset (Cube m)) {μ : Cube m → ℝ} (hμ : ∀ y, 0 ≤ μ y) :
    0 ≤ reading d S μ :=
  mul_nonneg (pow_nonneg zero_le_two _) (Finset.sum_nonneg fun y _ => hμ y)

/-- Readings of probability vectors are at most `2^d`. -/
theorem reading_le (d : ℕ) (S : Finset (Cube m)) {μ : Cube m → ℝ} (hμ : μ ∈ simplex (Cube m)) :
    reading d S μ ≤ 2 ^ d := by
  have h : ∑ y ∈ S, μ y ≤ 1 :=
    hμ.2 ▸ Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S) fun y _ _ => hμ.1 y
  calc reading d S μ ≤ 2 ^ d * 1 := mul_le_mul_of_nonneg_left h (pow_nonneg zero_le_two _)
    _ = 2 ^ d := mul_one _

end PosetLaws.Undecidability.GateMachine
