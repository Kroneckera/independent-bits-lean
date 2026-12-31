/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.IntegerTest.Primitive

/-!
# Twelve-bit facts for the tie variance bound

Outline: GUIDE.md §6.7.

Statement in words: the unique-sign event `uniq j k a` is the indicator that both guards of
`j, k` are on and `a` is the only sign of `j` against `k`; at most one sign is unique, the event
lies below the flag `flag j k a`, and "sign `a` and another sign" (`flag j k a - uniq j k a`) is
increasing. On the report of three singletons the sign bits are the comparisons of the ranks;
hence the unique sign is the sign, the strict extremes are read off consistently from the
opponents' sign, a tied opponent pair is compared alike by the third type, and all three types
tie with probability `s²`. Conditional on all three types present, a bounded function vanishing
on single reports has mean `O(t)`.
-/

@[expose] public section

namespace PosetLaws.Undecidability.IntegerTest

open Finset PosetLaws.Tools Filter

/-! ### The unique-sign events -/

theorem uniq_eq_zero_or_one (j k a : Fin 3) (y : Cube 12) :
    uniq j k a y = 0 ∨ uniq j k a y = 1 := by
  rw [Ref.uniq_eq_ite_uniqB]; split_ifs <;> simp

/-- At most one sign of `j` against `k` is unique. -/
theorem sum_uniq_le_one (j k : Fin 3) (y : Cube 12) : ∑ a, uniq j k a y ≤ 1 := by
  simp only [Ref.uniq_eq_ite_uniqB, sum_boole]
  exact_mod_cast card_le_one.2 fun a ha b hb => by
    simp only [mem_filter, mem_univ, true_and, Ref.uniqB, Ref.flagB, Bool.and_eq_true,
      decide_eq_true_eq] at ha hb
    by_contra hab
    simp [hb.2 a hab] at ha

theorem uniq_add_uniq_le_one (j k : Fin 3) {a b : Fin 3} (hab : a ≠ b) (y : Cube 12) :
    uniq j k a y + uniq j k b y ≤ 1 :=
  (add_le_sum (fun c _ => (uniq_mem_Icc j k c y).1) (mem_univ a) (mem_univ b) hab).trans
    (sum_uniq_le_one j k y)

/-- No sign other than `a`: the product `∏_{b ≠ a} (1 - cmpBit j k b)` lies in `[0, 1]`. -/
theorem prod_one_sub_cmpBit_mem_Icc (j k a : Fin 3) (y : Cube 12) :
    0 ≤ ∏ b ∈ univ.erase a, (1 - cmpBit j k b y) ∧
      ∏ b ∈ univ.erase a, (1 - cmpBit j k b y) ≤ 1 :=
  ⟨prod_nonneg fun b _ => sub_nonneg.2 (cmpBit_mem_Icc j k b y).2,
    prod_le_one₀ (fun b _ => sub_nonneg.2 (cmpBit_mem_Icc j k b y).2)
      fun b _ => sub_le_self _ (cmpBit_mem_Icc j k b y).1⟩

theorem uniq_le_flag (j k a : Fin 3) (y : Cube 12) : uniq j k a y ≤ flag j k a y :=
  mul_le_of_le_one_right (flag_mem_Icc j k a y).1 (prod_one_sub_cmpBit_mem_Icc j k a y).2

/-- "Sign `a` and another sign" is an event. -/
theorem flag_sub_uniq_mem_Icc (j k a : Fin 3) (y : Cube 12) :
    0 ≤ flag j k a y - uniq j k a y ∧ flag j k a y - uniq j k a y ≤ 1 :=
  ⟨sub_nonneg.2 (uniq_le_flag j k a y),
    by linarith [(flag_mem_Icc j k a y).2, (uniq_mem_Icc j k a y).1]⟩

/-- "Sign `a` and another sign" is increasing. -/
theorem monotone_flag_sub_uniq (j k a : Fin 3) :
    Monotone fun y => flag j k a y - uniq j k a y := by
  have hP : Monotone fun y => 1 - ∏ b ∈ univ.erase a, (1 - cmpBit j k b y) := fun y y' h =>
    sub_le_sub_left (prod_le_prod₀ (fun b _ => sub_nonneg.2 (cmpBit_mem_Icc j k b y').2)
      fun b _ => sub_le_sub_left (monotone_cmpBit j k b h) 1) 1
  intro y y' h
  simp only [uniq, ← mul_one_sub]
  exact mul_le_mul (monotone_flag j k a h) (hP h)
    (sub_nonneg.2 (prod_one_sub_cmpBit_mem_Icc j k a y).2) (flag_mem_Icc j k a y').1

/-- With both opponents present, all three are present iff the third is. -/
theorem allGuard_mul_uniq {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a : Fin 3)
    (y : Cube 12) : allGuard y * uniq j k a y = guard i y * uniq j k a y := by
  rw [allGuard_eq_of_ne hij hik hjk, Ref.uniq_eq_ite_uniqB]
  split_ifs with h
  · simp only [Ref.uniqB, Ref.flagB, Bool.and_eq_true] at h
    simp [guard, h.1.1.1, h.1.1.2]
  · simp

theorem PairDep.sub {i j : Fin 3} {φ ψ : Cube 12 → ℝ} (hφ : PairDep i j φ) (hψ : PairDep i j ψ) :
    PairDep i j fun y => φ y - ψ y := fun y y' h₁ h₂ h₃ => by
  simp only [hφ y y' h₁ h₂ h₃, hψ y y' h₁ h₂ h₃]

/-! ### Single reports -/

theorem singleReport_vec_sgnPos_lt : ∀ u v w i j : Fin 3, i ≠ j →
    singleReport ![u, v, w] (sgnPos i j 0) = decide (![u, v, w] i < ![u, v, w] j) := by
  decide

theorem singleReport_vec_sgnPos_eq : ∀ u v w i j : Fin 3, i ≠ j →
    singleReport ![u, v, w] (sgnPos i j 1) = decide (![u, v, w] i = ![u, v, w] j) := by
  decide

theorem singleReport_vec_sgnPos_gt : ∀ u v w i j : Fin 3, i ≠ j →
    singleReport ![u, v, w] (sgnPos i j 2) = decide (![u, v, w] j < ![u, v, w] i) := by
  decide

/-- A function on the three types is the vector of its values. -/
theorem eq_vec_three (x : Fin 3 → Fin 3) : x = ![x 0, x 1, x 2] := by
  funext m; fin_cases m <;> rfl

theorem cmpBit_singleReport_lt (x : Fin 3 → Fin 3) {i j : Fin 3} (hij : i ≠ j) :
    cmpBit i j 0 (singleReport x) = if x i < x j then 1 else 0 := by
  rw [cmpBit, eq_vec_three x, singleReport_vec_sgnPos_lt _ _ _ _ _ hij]
  simp only [decide_eq_true_eq]

theorem cmpBit_singleReport_eq (x : Fin 3 → Fin 3) {i j : Fin 3} (hij : i ≠ j) :
    cmpBit i j 1 (singleReport x) = if x i = x j then 1 else 0 := by
  rw [cmpBit, eq_vec_three x, singleReport_vec_sgnPos_eq _ _ _ _ _ hij]
  simp only [decide_eq_true_eq]

theorem cmpBit_singleReport_gt (x : Fin 3 → Fin 3) {i j : Fin 3} (hij : i ≠ j) :
    cmpBit i j 2 (singleReport x) = if x j < x i then 1 else 0 := by
  rw [cmpBit, eq_vec_three x, singleReport_vec_sgnPos_gt _ _ _ _ _ hij]
  simp only [decide_eq_true_eq]

theorem flag_eq_cmpBit_of_isSingle {i j : Fin 3} (a : Fin 3) {y : Cube 12} (hy : IsSingle y) :
    flag i j a y = cmpBit i j a y := by
  simp [flag, guard_eq_one_of_isSingle hy]

theorem uniq_eq_cmpBit_of_isSingle {j k : Fin 3} (hjk : j ≠ k) (a : Fin 3) {y : Cube 12}
    (hy : IsSingle y) : uniq j k a y = cmpBit j k a y := by
  have e : ∀ a : Fin 3, univ.erase a = {a + 1, a + 2} := by decide
  rw [uniq, flag_eq_cmpBit_of_isSingle a hy, e, prod_pair (by fin_cases a <;> decide)]
  obtain ⟨x, -, rfl⟩ := hy
  fin_cases a <;>
    simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd, cmpBit_singleReport_lt x hjk,
      cmpBit_singleReport_eq x hjk, cmpBit_singleReport_gt x hjk] <;>
    split_ifs <;> first | (exfalso; simp only [Fin.lt_def, Fin.ext_iff] at *; omega) | norm_num

theorem sum_uniq_of_isSingle {j k : Fin 3} (hjk : j ≠ k) {y : Cube 12} (hy : IsSingle y) :
    ∑ a, uniq j k a y = 1 := by
  simp only [Fin.sum_univ_three, uniq_eq_cmpBit_of_isSingle hjk _ hy]
  obtain ⟨x, -, rfl⟩ := hy
  rw [cmpBit_singleReport_lt x hjk, cmpBit_singleReport_eq x hjk, cmpBit_singleReport_gt x hjk]
  rcases lt_trichotomy (x j) (x k) with h | h | h
  · simp [h, h.ne, not_lt.2 h.le]
  · simp [h]
  · simp [h, h.ne', not_lt.2 h.le]

/-- The strict extreme `e` of `i` (`e = 0`: strictly lowest, `e = 2`: strictly highest) read off
from the opponents' unique sign. -/
theorem extreme_of_isSingle {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {e f : Fin 3} (he : e ≠ 1) (hf : f ≠ 1) (hef : e ≠ f) {y : Cube 12} (hy : IsSingle y) :
    (uniq j k e y + uniq j k 1 y) * flag i j e y + uniq j k f y * flag i k e y =
      cmpBit i j e y * cmpBit i k e y := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : e = 0 ∧ f = 2 ∨ e = 2 ∧ f = 0 := by revert e f; decide
  all_goals
    simp only [uniq_eq_cmpBit_of_isSingle hjk _ hy, flag_eq_cmpBit_of_isSingle _ hy]
    obtain ⟨x, -, rfl⟩ := hy
    simp only [cmpBit_singleReport_lt x hij,
      cmpBit_singleReport_gt x hij, cmpBit_singleReport_lt x hik, cmpBit_singleReport_gt x hik,
      cmpBit_singleReport_lt x hjk, cmpBit_singleReport_eq x hjk, cmpBit_singleReport_gt x hjk]
    split_ifs <;> first | (exfalso; simp only [Fin.lt_def, Fin.ext_iff] at *; omega) | norm_num

/-- A tied opponent pair is compared alike by the third type. -/
theorem tie_of_isSingle {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a : Fin 3)
    {y : Cube 12} (hy : IsSingle y) : uniq j k 1 y * (flag i j a y - flag i k a y) = 0 := by
  simp only [uniq_eq_cmpBit_of_isSingle hjk _ hy, flag_eq_cmpBit_of_isSingle _ hy]
  obtain ⟨x, -, rfl⟩ := hy
  rw [cmpBit_singleReport_eq x hjk]
  by_cases h : x j = x k
  · fin_cases a <;>
      simp [cmpBit_singleReport_lt x hij, cmpBit_singleReport_eq x hij,
        cmpBit_singleReport_gt x hij, cmpBit_singleReport_lt x hik, cmpBit_singleReport_eq x hik,
        cmpBit_singleReport_gt x hik, h]
  · simp [h]

/-- All three singletons tie with probability `s²`: only the one-rank order ties them all. -/
theorem singleExp_allTie (s : ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    singleExp s (fun y => cmpBit j k 1 y * cmpBit i j 1 y) = s ^ 2 := by
  unfold singleExp
  rw [sum_eq_single (fun _ => 0)]
  · simp [cmpBit_singleReport_eq _ hjk, cmpBit_singleReport_eq _ hij,
      orderWeight₃_of_card_one (o := fun _ => 0) (by decide),
      show IsRanking fun _ : Fin 3 => (0 : Fin 3) by decide]
  · intro x _ hx
    simp only [cmpBit_singleReport_eq _ hjk, cmpBit_singleReport_eq _ hij]
    by_cases hn : IsRanking x
    · by_cases h1 : x j = x k
      · by_cases h2 : x i = x j
        · -- all three ranks agree, and normalization forces the common rank to be `0`
          have hall : ∀ m, x m = x i := fun m => by
            rcases Fin.eq_or_eq_or_eq_of_ne hij hik hjk m with rfl | rfl | rfl
            exacts [rfl, h2.symm, h1.symm.trans h2.symm]
          refine absurd (funext fun m => ?_) hx
          rcases hn 0 with ⟨m', hm'⟩ | h0
          · rw [hall m, ← hall m', hm']
          · exact absurd (h0 i) (Fin.not_lt_zero _)
        · simp [h2]
      · simp [h1]
    · simp [hn]
  · exact fun h => absurd (mem_univ _) h

/-! ### On a setup -/

theorem Setup.H_mul_rd_uniq (σ : Setup) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a : Fin 3) (x : Fin σ.n → Bool) :
    σ.H x * σ.rd (uniq j k a) x = σ.G i x * σ.rd (uniq j k a) x :=
  allGuard_mul_uniq hij hik hjk a (σ.f x)

/-- A bounded function vanishing on single reports has conditional mean `O(t)`. -/
theorem EH_abs_rd_le_of_single : ∀ᶠ σ in smallT, ∀ φ : Cube 12 → ℝ,
    (∀ y, |φ y| ≤ 1) → (∀ y, IsSingle y → φ y = 0) →
      σ.EH (fun x => |σ.rd φ x|) ≤ 2112 * σ.t := by
  filter_upwards [abs_EH_rd_sub_singleExp_le] with σ hσ φ hφ hsing
  have h := hσ (fun y => |φ y|) fun y => (abs_abs (φ y)).trans_le (hφ y)
  rw [singleExp_congr σ.s (ψ := fun _ => 0) (fun y hy => by simp [hsing y hy]),
    singleExp_const, sub_zero] at h
  exact (le_abs_self _).trans h

end PosetLaws.Undecidability.IntegerTest
