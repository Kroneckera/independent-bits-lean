/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Cubic.RankSplit
public import PosetLaws.Mk.Gladkov
public import PosetLaws.Mk.PoissonBridge

/-!
# Consequences of the sharp cubic inequality

Let `(o; x₁, …, x_k; w)` be the law of an increasing map of independent bits into the star `Mₖ`,
or a limit of such laws, `H = o w - e₂` and `e₂`, `e₃` the elementary symmetric functions of the
colors. The sharp cubic inequality `e₃ ≤ max(o, w) H` is proved in `Mk/Cubic/RankSplit`. It has the
following consequences, stated in words, for every `k`:
* `(o + w) H ≥ e₃` (`e_three_le_add_mul_H_of_mem_closure`);
* `o w ≥ e₂ + e₃` (`e_two_add_e_three_le_of_mem_closure`), and if Gladkov's inequality is an
  equality, `o w = e₂`, then at most two colors have positive mass
  (`card_support_le_two_of_H_eq_zero`). For limits of laws this answers a question of Gladkov.

The first of these inequalities can also be seen from a count. Toss all bits three times. The
triples with three different values in a certain order (`strictWords`) have the probability
`o w e₁ + (o + w) e₂ + e₃` (`sum_strictWords`), and there are at most as many of them as triples
whose first value is `⊥` and whose third value is `⊤` (`sum_strictWords_wordCount_le`).
See `GUIDE.md` §§3.5–3.8.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset

variable {k : ℕ}

/-- The words of three letters in which the third letter comes first in the row `⊤, 1, …, k, ⊥`,
the first letter next and the second letter last. -/
def strictWords (k : ℕ) : Finset (Mk k × Mk k × Mk k) :=
  {t | rowIndex t.2.2 < rowIndex t.1 ∧ rowIndex t.1 < rowIndex t.2.1}

/-- Three copies: the partitions with strict values are at most as many as those with the values
`(⊥, any, ⊤)`. -/
theorem sum_strictWords_wordCount_le {C : Type*} [Fintype C] [DecidableEq C]
    {F : Finset C → Mk k} (hF : Monotone F) :
    ∑ t ∈ strictWords k, (wordCount F [t.1, t.2.1, t.2.2] univ : ℝ) ≤
      ∑ v, (wordCount F [.bot, v, .top] univ : ℝ) := by
  -- the number of states with given values
  have key : ∀ a b c : Mk k, (wordCount F [a, b, c] univ : ℝ) = ∑ σ : C → Fin 3,
      if F (placed (fun _ => 1) σ 0) = a ∧ F (placed (fun _ => 1) σ 1) = b ∧
        F (placed (fun _ => 1) σ 2) = c then 1 else 0 := fun a b c => by
    rw [wordCount_univ_eq_sum]
    refine sum_congr rfl fun σ _ => ?_
    have hp : ∀ j, placed (fun _ => 1) σ j = ({c | σ c = j} : Finset C) :=
      fun j => by
      ext c; simp [placed, inPlace]
    simp only [hp]
    change ∏ j : Fin 3, _ = _
    rw [Fin.prod_univ_three]
    simp only [← ite_and, mul_ite, mul_one, mul_zero]
    exact if_congr (by tauto) rfl rfl
  simp only [key]
  rw [sum_comm, sum_comm (s := univ) (t := univ)]
  have h := card_strict_le_card_receiver hF fun _ : C => 1
  rw [← Nat.cast_le (α := ℝ), ← sum_boole, ← sum_boole] at h
  refine (sum_le_sum fun σ _ => le_of_eq ?_).trans (h.trans (sum_le_sum fun σ _ => le_of_eq ?_))
  · -- the values of `σ` are one word
    simp only [← Prod.mk.injEq, Prod.mk.eta, sum_ite_eq]
    simp [strictWords]
  · by_cases h0 : F (placed (fun _ => 1) σ 0) = .bot <;>
      by_cases h2 : F (placed (fun _ => 1) σ 2) = .top <;> simp [h0, h2]

/-- The masses of the strict words. -/
theorem sum_strictWords (ν : Mk k → ℝ) :
    ∑ t ∈ strictWords k, ν t.1 * ν t.2.1 * ν t.2.2 =
      ν .bot * ν .top * Mk.e 1 ν + (ν .bot + ν .top) * Mk.e 2 ν +
        Mk.e 3 ν := by
  have hk : ∀ i : Fin k, ¬ k < i := fun i => i.isLt.not_gt
  have h2 : ∑ i : Fin k, ∑ j, (if j < i then ν (.atom i) * ν .bot * ν (.atom j) else 0) =
      ν .bot * ∑ i, ∑ j, if i < j then ν (.atom i) * ν (.atom j) else 0 := by
    simp only [mul_sum, mul_ite, mul_zero]
    exact sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      if_congr Iff.rfl (by ring) rfl)
  have h3 : ∑ i : Fin k, ∑ j, ∑ l,
      (if l < i ∧ i < j then ν (.atom i) * ν (.atom j) * ν (.atom l) else 0) =
      ∑ i, ∑ j, ∑ l, if i < j ∧ j < l then ν (.atom i) * ν (.atom j) * ν (.atom l) else 0 :=
    ((sum_congr rfl fun i _ => sum_comm).trans sum_comm).trans
      (sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ =>
        if_congr Iff.rfl (by ring) rfl)
  have h2' : ∑ i : Fin k, ∑ j, (if i < j then ν (.atom i) * ν (.atom j) * ν .top else 0) =
      ν .top * ∑ i, ∑ j, if i < j then ν (.atom i) * ν (.atom j) else 0 := by
    simp only [mul_sum, mul_ite, mul_zero]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => if_congr Iff.rfl (by ring) rfl
  have h1 : ∑ i, ν (.atom i) * ν .bot * ν .top = ν .bot * ν .top * ∑ i, ν (.atom i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [strictWords, sum_filter, Fintype.sum_prod_type, sum_univ_mk, e_one, e_two_eq_sum_lt,
    e_three_eq_sum_lt, sum_filter, sum_filter]
  simp only [Fintype.sum_prod_type, sum_univ_mk, rowIndex]
  simp only [add_lt_add_iff_right, hk, sum_add_distrib, Nat.not_lt_zero, lt_irrefl, false_and,
    and_false, ite_false, Nat.succ_pos, true_and, and_true, ite_true, sum_const_zero, add_zero,
    zero_add, Fin.val_fin_lt, Fin.is_lt, h1, h2, h2', h3]
  ring

/-- For a law on `Mₖ` from independent bits, or a limit of such laws, `e₃ ≤ (o + w) H`. -/
theorem e_three_le_add_mul_H_of_mem_closure {ν : Mk k → ℝ}
    (hν : ν ∈ closure (finiteImageLaws (Mk k))) :
    Mk.e 3 ν ≤ (ν .bot + ν .top) * Mk.H ν := by
  have hs := (PosetLaws.Laws.closure_finiteImageLaws_subset_simplex hν).1
  exact (e_three_le_max_mul_H_of_mem_closure hν).trans (mul_le_mul_of_nonneg_right
    (max_le_add_of_nonneg (hs .bot) (hs .top)) (H_nonneg_of_mem_closure hν))

/-- `o w ≥ e₂ + e₃` for a law on `Mₖ` from independent bits and for a limit of such laws. -/
theorem e_two_add_e_three_le_of_mem_closure {ν : Mk k → ℝ}
    (hν : ν ∈ closure (finiteImageLaws (Mk k))) :
    Mk.e 2 ν + Mk.e 3 ν ≤ ν .bot * ν .top := by
  have hs := PosetLaws.Laws.closure_finiteImageLaws_subset_simplex hν
  have h1 := hs.2
  rw [sum_univ_mk, ← e_one] at h1
  have h2 : (ν .bot + ν .top) * Mk.H ν ≤ 1 * Mk.H ν :=
    mul_le_mul_of_nonneg_right (by linarith [e_nonneg hs.1 1]) (H_nonneg_of_mem_closure hν)
  have h3 := e_three_le_add_mul_H_of_mem_closure hν
  rw [Mk.H] at h2 h3
  linarith

/-- **Equality in Gladkov's inequality**: if a law on `Mₖ` from independent bits, or a limit of such
laws, satisfies `o w = e₂`, then at most two colors have positive mass. -/
theorem card_support_le_two_of_H_eq_zero {ν : Mk k → ℝ}
    (hν : ν ∈ closure (finiteImageLaws (Mk k))) (h : Mk.H ν = 0) :
    #{i | ν (.atom i) ≠ 0} ≤ 2 := by
  have hs := PosetLaws.Laws.closure_finiteImageLaws_subset_simplex hν
  have h3 := e_three_le_add_mul_H_of_mem_closure hν
  rw [h, mul_zero] at h3
  exact Nat.lt_succ_iff.1 (card_support_lt_of_e_eq_zero hs.1 (h3.antisymm (e_nonneg hs.1 3)))

end PosetLaws.Mk
