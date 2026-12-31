/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.IntegerTest.TieVarianceBasic

/-!
# Twelve-bit report facts for the rounding

Outline: GUIDE.md §6.7.

Statements in words: off the reports that are not those of three singletons (the indicator
`notSingle`), an untied pair carries the strict flag in one of the two orientations; on
`i < j`, `k ≤ i` implies `k < j`; on `i = j`, `k < i` iff `k < j`; a tied pair `j, k` carries
no other sign. The singleton chance of the tie flag is `s`.
-/

@[expose] public section

namespace PosetLaws.Undecidability.IntegerTest

open Finset PosetLaws.Tools

/-! ### Reports of three singletons -/

/-- The report of three singletons is a singleton report. -/
theorem notSingle_singleReport {x : Fin 3 → Fin 3} (hx : IsRanking x) :
    notSingle (singleReport x) = 0 :=
  ite_eq_left ⟨x, hx, rfl⟩

/-- Off singleton reports, `notSingle` is one. -/
theorem notSingle_eq_one {y : Cube 12} (h : ¬IsSingle y) : notSingle y = 1 := ite_eq_right h

/-- The singleton chance of the tie flag. -/
theorem singleExp_flag_tie (s : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    singleExp s (flag i j 1) = s :=
  (singleExp_congr s fun _ hy => flag_eq_cmpBit_of_isSingle 1 hy).trans
    (singleExp_cmpBit_eq s hij)

/-! ### Order facts off non-singleton reports -/

/-- An untied pair carries a strict flag, off non-singleton reports. -/
theorem one_sub_flag_tie_le {i j : Fin 3} (hij : i ≠ j) (y : Cube 12) :
    1 - flag i j 1 y ≤ flag i j 0 y + flag j i 0 y + notSingle y := by
  by_cases hS : IsSingle y
  · simp only [flag_eq_cmpBit_of_isSingle _ hS]
    obtain ⟨x, hx, rfl⟩ := hS
    rw [notSingle_singleReport hx, cmpBit_singleReport_eq x hij, cmpBit_singleReport_lt x hij,
      cmpBit_singleReport_lt x hij.symm]
    generalize x i = p
    generalize x j = q
    fin_cases p <;> fin_cases q <;> simp +decide
  · rw [notSingle_eq_one hS]
    linarith [(flag_mem_Icc i j 1 y).1, (flag_mem_Icc i j 0 y).1, (flag_mem_Icc j i 0 y).1]

/-- On `i < j`, `k ≤ i` implies `k < j`, off non-singleton reports. -/
theorem flag_lt_mul_le {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (y : Cube 12) :
    flag i j 0 y * (flag k i 0 y + flag k i 1 y - flag k j 0 y) ≤ 2 * notSingle y := by
  by_cases hS : IsSingle y
  · simp only [flag_eq_cmpBit_of_isSingle _ hS]
    obtain ⟨x, hx, rfl⟩ := hS
    rw [notSingle_singleReport hx, cmpBit_singleReport_lt x hij,
      cmpBit_singleReport_lt x hik.symm, cmpBit_singleReport_eq x hik.symm,
      cmpBit_singleReport_lt x hjk.symm]
    generalize x i = p
    generalize x j = q
    generalize x k = r
    fin_cases p <;> fin_cases q <;> fin_cases r <;> simp +decide
  · rw [notSingle_eq_one hS]
    have hb : flag k i 0 y + flag k i 1 y - flag k j 0 y ≤ 2 := by
      linarith [(flag_mem_Icc k i 0 y).2, (flag_mem_Icc k i 1 y).2, (flag_mem_Icc k j 0 y).1]
    nlinarith [flag_mem_Icc i j 0 y]

/-- On `i = j`, `k < i` iff `k < j`, off non-singleton reports. -/
theorem abs_flag_tie_mul_sub_le {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (y : Cube 12) : |flag i j 1 y * (flag k i 0 y - flag k j 0 y)| ≤ notSingle y := by
  by_cases hS : IsSingle y
  · simp only [flag_eq_cmpBit_of_isSingle _ hS]
    obtain ⟨x, hx, rfl⟩ := hS
    rw [notSingle_singleReport hx, cmpBit_singleReport_eq x hij, cmpBit_singleReport_lt x hik.symm,
      cmpBit_singleReport_lt x hjk.symm]
    generalize x i = p
    generalize x j = q
    generalize x k = r
    fin_cases p <;> fin_cases q <;> fin_cases r <;> simp +decide
  · rw [notSingle_eq_one hS]
    exact abs_mul_le_one (abs_flag_le i j 1 y) (abs_sub_le_of_nonneg_of_le
      (flag_mem_Icc k i 0 y).1 (flag_mem_Icc k i 0 y).2 (flag_mem_Icc k j 0 y).1
      (flag_mem_Icc k j 0 y).2)

/-- A tied pair carries no other sign, off non-singleton reports. -/
theorem abs_uniq_sub_flag_le {j k : Fin 3} (hjk : j ≠ k) (y : Cube 12) :
    |uniq j k 1 y - flag k j 1 y| ≤ notSingle y := by
  by_cases hS : IsSingle y
  · rw [uniq_eq_cmpBit_of_isSingle hjk 1 hS, flag_eq_cmpBit_of_isSingle 1 hS]
    obtain ⟨x, hx, rfl⟩ := hS
    rw [notSingle_singleReport hx, cmpBit_singleReport_eq x hjk, cmpBit_singleReport_eq x hjk.symm]
    generalize x j = p
    generalize x k = q
    fin_cases p <;> fin_cases q <;> simp +decide
  · rw [notSingle_eq_one hS]
    exact abs_sub_le_of_nonneg_of_le (uniq_mem_Icc j k 1 y).1 (uniq_mem_Icc j k 1 y).2
      (flag_mem_Icc k j 1 y).1 (flag_mem_Icc k j 1 y).2

end PosetLaws.Undecidability.IntegerTest
