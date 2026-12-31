/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

/-!
# The first success in a sequence of trials

Mathlib-only tool. Outline: `GUIDE.md` §11.3.

Let the trials `k₀ ≤ k < n` succeed according to a predicate `p`.

* `Finset.sum_ite_first`: at most one trial succeeds before all the others, and one does exactly
  when some trial succeeds.
* `Finset.sum_ite_after_first`: among `N` successes, `N - 1` (truncated) come after the first.
-/

@[expose] public section

namespace Finset

variable (p : ℕ → Prop) [DecidablePred p] (k₀ n : ℕ)

/-- **The first success**: among the trials `k₀ ≤ k < n`, at most one succeeds while none of the
earlier ones did, and one does exactly when some trial succeeds. -/
theorem sum_ite_first :
    ∑ k ∈ Ico k₀ n, (if p k ∧ ∀ j ∈ Ico k₀ k, ¬p j then (1 : ℝ) else 0) =
      if ∃ k ∈ Ico k₀ n, p k then 1 else 0 := by
  split_ifs with h
  · -- the least success is the only first one
    obtain ⟨hm, hp⟩ := Nat.find_spec h
    have hlt : ∀ j ∈ Ico k₀ (Nat.find h), ¬p j := fun j hj hpj =>
      Nat.find_min h (mem_Ico.1 hj).2
        ⟨mem_Ico.2 ⟨(mem_Ico.1 hj).1, (mem_Ico.1 hj).2.trans (mem_Ico.1 hm).2⟩, hpj⟩
    rw [sum_eq_single_of_mem _ hm fun k hk hne => ?_, ite_eq_left ⟨hp, hlt⟩]
    refine ite_eq_right fun hk' => ?_
    rcases lt_or_gt_of_ne hne with hk1 | hk1
    · exact hlt k (mem_Ico.2 ⟨(mem_Ico.1 hk).1, hk1⟩) hk'.1
    · exact hk'.2 _ (mem_Ico.2 ⟨(mem_Ico.1 hm).1, hk1⟩) hp
  · exact sum_eq_zero fun k hk => ite_eq_right fun hk' => h ⟨k, hk, hk'.1⟩

/-- **The successes after the first**: among `N` successful trials `k₀ ≤ k < n`, `(N - 1)₊` succeed
after an earlier one did. -/
theorem sum_ite_after_first :
    ∑ k ∈ Ico k₀ n, (if p k ∧ ∃ j ∈ Ico k₀ k, p j then (1 : ℝ) else 0) =
      ((#{k ∈ Ico k₀ n | p k} - 1 : ℕ) : ℝ) := by
  have hsum : ∑ k ∈ Ico k₀ n, (if p k ∧ ∃ j ∈ Ico k₀ k, p j then (1 : ℝ) else 0) +
      (if ∃ k ∈ Ico k₀ n, p k then 1 else 0) = #{k ∈ Ico k₀ n | p k} := by
    rw [← sum_ite_first, ← sum_add_distrib, natCast_card_filter]
    refine sum_congr rfl fun k _ => ?_
    have hnot : (∀ j ∈ Ico k₀ k, ¬p j) ↔ ¬∃ j ∈ Ico k₀ k, p j := by simp only [not_exists, not_and]
    simp only [hnot]
    by_cases hk : p k <;> by_cases hj : ∃ j ∈ Ico k₀ k, p j <;> simp only [hk, hj] <;> simp
  by_cases h : ∃ k ∈ Ico k₀ n, p k
  · have hpos : 1 ≤ #{k ∈ Ico k₀ n | p k} := card_pos.2 (filter_nonempty_iff.2 h)
    rw [ite_eq_left h] at hsum
    rw [Nat.cast_sub hpos, ← hsum, Nat.cast_one, add_sub_cancel_right]
  · have h0 : #{k ∈ Ico k₀ n | p k} = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun k hk hp => h ⟨k, hk, hp⟩)
    rw [ite_eq_right h, add_zero, h0] at hsum
    rw [hsum, h0]

end Finset
