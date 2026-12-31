/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.SetTheory.Cardinal.Finite
public import Percolation.Lattice.Basic

/-!
# The number of walks with few steps in a wrong direction

Outline: `GUIDE.md` §12.3.

A walk in `ℤ^d` from `x` to `y` whose first coordinate has to grow by `a` contains at least `a`
steps in the direction `e₁`. If it has `a + m` steps, then the other `m` steps can stand at
`(a + m).choose m` places and go in `2 d` directions. So there are at most
`(a + m).choose a * (2 d) ^ m ≤ (2 d (a + 1)) ^ m` such walks (`card_walk_le_choose_mul_pow`,
`card_walk_le_pow`), whereas the bound by all walks is `(2 d) ^ (a + m)`. The same is true for
paths, which are walks without repeated sites, and for every coordinate in the place of the first
one.
-/

@[expose] public section

namespace Percolation.Lattice

variable {d : ℕ}

/-- A step of the lattice: the coordinate that changes, and the sign. -/
def signedStep (s : Fin d × Bool) : Site d :=
  if s.2 then step s.1 else -step s.1

/-- The number of walks with `n + 1` steps is at most the sum over the first step of the numbers of
walks with `n` steps. -/
theorem card_walk_succ_le {x y : Site d} {n : ℕ}
    (hfin : ∀ s, Finite {w : (graph d).Walk (x + signedStep s) y // w.length = n}) :
    Finite {w : (graph d).Walk x y // w.length = n + 1} ∧
      Nat.card {w : (graph d).Walk x y // w.length = n + 1} ≤
        ∑ s, Nat.card {w : (graph d).Walk (x + signedStep s) y // w.length = n} := by
  have hadj (s : Fin d × Bool) : (graph d).Adj x (x + signedStep s) := by
    obtain ⟨i, b⟩ := s
    rw [graph_adj]
    cases b
    · exact ⟨i, .inr (by simp [signedStep])⟩
    · exact ⟨i, .inl rfl⟩
  let f : (Σ s, {w : (graph d).Walk (x + signedStep s) y // w.length = n}) →
      {w : (graph d).Walk x y // w.length = n + 1} := fun p =>
    ⟨.cons (hadj p.1) p.2.val, by rw [SimpleGraph.Walk.length_cons, p.2.property]⟩
  have hf : Function.Surjective f := by
    rintro ⟨w, hw⟩
    cases w with
    | nil => simp at hw
    | @cons _ v _ h p =>
      obtain ⟨s, rfl⟩ : ∃ s, v = x + signedStep s := by
        obtain ⟨i, h | h⟩ := graph_adj.1 h
        · exact ⟨(i, true), h⟩
        · exact ⟨(i, false), by simp [signedStep, h]⟩
      exact ⟨⟨s, p, by simpa using hw⟩, rfl⟩
  exact ⟨.of_surjective f hf, (Nat.card_le_card_of_surjective f hf).trans_eq Nat.card_sigma⟩

/-- **Counting walks.** Let the `i`-th coordinate of `y - x` be at least `a ≥ 0`. Then there are at
most `n.choose a * (2 d) ^ (n - a)` walks with `n` steps from `x` to `y`. -/
theorem card_walk_le_choose_mul_pow (i : Fin d) (y : Site d) (n : ℕ) :
    ∀ (x : Site d) (a : ℕ), a ≤ (y i - x i).toNat →
      Finite {w : (graph d).Walk x y // w.length = n} ∧
        Nat.card {w : (graph d).Walk x y // w.length = n} ≤ n.choose a * (2 * d) ^ (n - a) := by
  induction n with
  | zero =>
    intro x a ha
    have : Subsingleton {w : (graph d).Walk x y // w.length = 0} := by
      refine ⟨fun ⟨w, hw⟩ ⟨w', hw'⟩ => Subtype.ext ?_⟩
      cases w with
      | nil =>
        cases w' with
        | nil => rfl
        | cons => simp at hw'
      | cons => simp at hw
    refine ⟨inferInstance, ?_⟩
    rcases a.eq_zero_or_pos with rfl | ha0
    · simpa using Finite.card_le_one_iff_subsingleton.2 this
    · have : IsEmpty {w : (graph d).Walk x y // w.length = 0} := by
        refine ⟨fun ⟨w, hw⟩ => ?_⟩
        obtain rfl := SimpleGraph.Walk.eq_of_length_eq_zero hw
        rw [sub_self, Int.toNat_zero] at ha
        omega
      rw [Nat.card_of_isEmpty]
      exact Nat.zero_le _
  | succ n ih =>
    intro x a ha
    obtain ⟨hfin, hle⟩ := card_walk_succ_le (x := x) (y := y) (n := n) fun s => (ih _ 0 (by simp)).1
    refine ⟨hfin, hle.trans ?_⟩
    have hcard : Fintype.card (Fin d × Bool) = 2 * d := by simp [mul_comm]
    rcases a with _ | a
    · refine (Finset.sum_le_card_nsmul _ _ _ fun s _ => (ih _ 0 (by simp)).2).trans_eq ?_
      simp only [Finset.card_univ, hcard, Nat.choose_zero_right, smul_eq_mul, Nat.sub_zero]
      ring
    -- the step in the direction of the coordinate, and the other steps
    have h1 := (ih (x + signedStep (i, true)) a (by
      simp only [signedStep, ite_true, Pi.add_apply, step_self]
      omega)).2
    have h2 : ∀ s ∈ Finset.univ.erase (i, true),
        Nat.card {w : (graph d).Walk (x + signedStep s) y // w.length = n} ≤
          n.choose (a + 1) * (2 * d) ^ (n - (a + 1)) := by
      rintro ⟨j, b⟩ hs
      refine (ih _ (a + 1) (ha.trans (Int.toNat_le_toNat (sub_le_sub_left ?_ _)))).2
      rw [Pi.add_apply, add_le_iff_nonpos_right]
      cases b
      · simp only [signedStep, Bool.false_eq_true, ite_false, Pi.neg_apply, step_apply]
        split_ifs <;> simp
      · have hj : i ≠ j := fun h => Finset.ne_of_mem_erase hs (by rw [h])
        simp [signedStep, step_of_ne hj]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i, true))]
    refine (add_le_add h1 (Finset.sum_le_card_nsmul _ _ _ h2)).trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard, smul_eq_mul,
      Nat.choose_succ_succ, add_mul, Nat.add_sub_add_right]
    refine Nat.add_le_add_left ?_ _
    rcases Nat.lt_or_ge n (a + 1) with hna | hna
    · simp [Nat.choose_eq_zero_of_lt hna]
    · calc (2 * d - 1) * (n.choose (a + 1) * (2 * d) ^ (n - (a + 1)))
          ≤ 2 * d * (n.choose (a + 1) * (2 * d) ^ (n - (a + 1))) :=
            Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ = n.choose (a + 1) * (2 * d) ^ (n - a) := by
            rw [show n - a = n - (a + 1) + 1 by omega, pow_succ]
            ring

/-- **Counting paths with few steps in a wrong direction.** If the `i`-th coordinate of `y - x` is
`a`, then there are at most `(2 d (a + 1)) ^ m` walks, and so also at most as many paths, with
`a + m` steps from `x` to `y`. -/
theorem card_walk_le_pow {x y : Site d} (i : Fin d) {a : ℕ} (h : y i - x i = a) (m : ℕ) :
    Nat.card {w : (graph d).Walk x y // w.length = a + m} ≤ (2 * d * (a + 1)) ^ m := by
  refine (card_walk_le_choose_mul_pow i y (a + m) x a (by simp [h])).2.trans ?_
  rw [Nat.add_sub_cancel_left, mul_comm, mul_pow (2 * d), Nat.choose_symm_add]
  exact Nat.mul_le_mul_left _ (Nat.choose_add_le_add_one_pow a m)

end Percolation.Lattice
