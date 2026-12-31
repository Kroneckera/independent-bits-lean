/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.IntegerTest.Setup

/-!
# The law of three singletons

Outline: GUIDE.md §6.7.

`singleExp s` is the expectation over the thirteen weak orders of three singletons, a weak order
with `k` distinct ranks having weight `s^(3-k) ∏_{l<k} (1 - l s) / k!`: one tie of all three
(`s²`), six orders with two ranks (`s(1 - s)/2` each) and six strict orders
(`(1 - s)(1 - 2s)/6` each). Statements: the explicit expansion, linearity, dependence on single
reports only, and the chances of each sign between two types (`(1 - s)/2`, `s`, `(1 - s)/2`)
and of a type strictly lowest or strictly highest (`nameBelow s`).
-/

@[expose] public section

namespace PosetLaws.Undecidability.IntegerTest

open Finset PosetLaws.Tools

theorem filter_isRanking_eq :
    (univ.filter IsRanking : Finset (Fin 3 → Fin 3)) =
      {![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![1, 0, 0], ![0, 1, 1], ![1, 0, 1], ![1, 1, 0],
        ![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]} := by
  decide

theorem sum_isRanking (f : (Fin 3 → Fin 3) → ℝ) :
    ∑ x ∈ univ.filter IsRanking, f x = f ![0, 0, 0] + f ![0, 0, 1] + f ![0, 1, 0] +
      f ![1, 0, 0] + f ![0, 1, 1] + f ![1, 0, 1] + f ![1, 1, 0] + f ![0, 1, 2] +
      f ![0, 2, 1] + f ![1, 0, 2] + f ![1, 2, 0] + f ![2, 0, 1] + f ![2, 1, 0] := by
  rw [filter_isRanking_eq]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  ring

theorem singleExp_eq_filter (s : ℝ) (φ : Cube 12 → ℝ) :
    singleExp s φ = ∑ x ∈ univ.filter IsRanking, orderWeight₃ s x * φ (singleReport x) := by
  rw [singleExp, sum_filter]

/-- The thirteen weak orders of three singletons, with their weights. -/
theorem singleExp_expand (s : ℝ) (φ : Cube 12 → ℝ) :
    singleExp s φ = s ^ 2 * φ (singleReport ![0, 0, 0]) +
      s * (1 - s) / 2 * (φ (singleReport ![0, 0, 1]) + φ (singleReport ![0, 1, 0]) +
        φ (singleReport ![1, 0, 0]) + φ (singleReport ![0, 1, 1]) + φ (singleReport ![1, 0, 1]) +
        φ (singleReport ![1, 1, 0])) +
      (1 - s) * (1 - 2 * s) / 6 * (φ (singleReport ![0, 1, 2]) + φ (singleReport ![0, 2, 1]) +
        φ (singleReport ![1, 0, 2]) + φ (singleReport ![1, 2, 0]) + φ (singleReport ![2, 0, 1]) +
        φ (singleReport ![2, 1, 0])) := by
  rw [singleExp_eq_filter, sum_isRanking]
  simp only [orderWeight₃_of_card_one (o := ![0, 0, 0]) (by decide),
    orderWeight₃_of_card_two (o := ![0, 0, 1]) (by decide),
    orderWeight₃_of_card_two (o := ![0, 1, 0]) (by decide),
    orderWeight₃_of_card_two (o := ![1, 0, 0]) (by decide),
    orderWeight₃_of_card_two (o := ![0, 1, 1]) (by decide),
    orderWeight₃_of_card_two (o := ![1, 0, 1]) (by decide),
    orderWeight₃_of_card_two (o := ![1, 1, 0]) (by decide),
    orderWeight₃_of_card_three (o := ![0, 1, 2]) (by decide),
    orderWeight₃_of_card_three (o := ![0, 2, 1]) (by decide),
    orderWeight₃_of_card_three (o := ![1, 0, 2]) (by decide),
    orderWeight₃_of_card_three (o := ![1, 2, 0]) (by decide),
    orderWeight₃_of_card_three (o := ![2, 0, 1]) (by decide),
    orderWeight₃_of_card_three (o := ![2, 1, 0]) (by decide)]
  ring

theorem singleExp_add (s : ℝ) (φ ψ : Cube 12 → ℝ) :
    singleExp s (fun y => φ y + ψ y) = singleExp s φ + singleExp s ψ := by
  simp only [singleExp, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

/-- Only the values on single reports matter. -/
theorem singleExp_congr (s : ℝ) {φ ψ : Cube 12 → ℝ} (h : ∀ y, IsSingle y → φ y = ψ y) :
    singleExp s φ = singleExp s ψ := by
  refine sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · rw [h _ ⟨x, hx, rfl⟩]
  · rfl

/-- `singleExp s` is a probability law. -/
theorem singleExp_const (s c : ℝ) : singleExp s (fun _ => c) = c := by
  rw [singleExp_expand]
  ring

theorem singleExp_notSingle (s : ℝ) : singleExp s notSingle = 0 :=
  sum_eq_zero fun x _ => by
    split_ifs with hx
    · simp [notSingle, show IsSingle (singleReport x) from ⟨x, hx, rfl⟩]
    · rfl

/-- The chance that `i` ranks strictly below `j`. -/
theorem singleExp_cmpBit_lt (s : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    singleExp s (cmpBit i j 0) = (1 - s) / 2 := by
  rw [singleExp_expand]
  fin_cases i <;> fin_cases j <;> simp (config := {decide := true}) [cmpBit] at hij ⊢ <;> ring

/-- The chance that `i` and `j` tie. -/
theorem singleExp_cmpBit_eq (s : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    singleExp s (cmpBit i j 1) = s := by
  rw [singleExp_expand]
  fin_cases i <;> fin_cases j <;> simp (config := {decide := true}) [cmpBit] at hij ⊢ <;> ring

/-- The chance that `i` ranks strictly above `j`. -/
theorem singleExp_cmpBit_gt (s : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    singleExp s (cmpBit i j 2) = (1 - s) / 2 := by
  rw [singleExp_expand]
  fin_cases i <;> fin_cases j <;> simp (config := {decide := true}) [cmpBit] at hij ⊢ <;> ring

/-- The chance that `i` is strictly lowest. -/
theorem singleExp_low (s : ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    singleExp s (fun y => cmpBit i j 0 y * cmpBit i k 0 y) = nameBelow s := by
  rw [singleExp_expand]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp (config := {decide := true}) [cmpBit, nameBelow] at hij hik hjk ⊢ <;> ring

/-- The chance that `i` is strictly highest. -/
theorem singleExp_high (s : ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    singleExp s (fun y => cmpBit i j 2 y * cmpBit i k 2 y) = nameBelow s := by
  rw [singleExp_expand]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp (config := {decide := true}) [cmpBit, nameBelow] at hij hik hjk ⊢ <;> ring

end PosetLaws.Undecidability.IntegerTest
