/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.UpperLower.Basic

/-!
# Layers of a nonnegative function

Mathlib-only tool.

Let `f ≥ 0` be a function on a finite type with the positive values `t 1 < ⋯ < t r`, and put
`t 0 = 0`. Then `f` is the sum of its layers, `f = ∑ j < r, (t (j + 1) - t j) • 1_{f ≥ t (j + 1)}`
(`eq_sum_layers`). The sets `{f ≥ t (j + 1)}` shrink with `j`, and they are upper sets if `f` is
increasing. So an inequality between two expressions that are linear in `f` holds for all increasing
`f ≥ 0` as soon as it holds for the indicators of upper sets.

`exists_eq_sum_layers` provides the enumeration `t` of the values.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {P R : Type*} [Ring R] [LinearOrder R]

/-- **Layers.** If `t` increases strictly from `t 0 = 0` to `t r` and every value of `f` is one of
the numbers `t 0, …, t r`, then `f` is the sum over `j < r` of `t (j + 1) - t j` times the indicator
of the set where `f` is at least `t (j + 1)`. -/
theorem eq_sum_layers {f : P → R} {r : ℕ} {t : ℕ → R} (h0 : t 0 = 0)
    (ht : StrictMonoOn t (Set.Iic r)) (hf : ∀ x, ∃ j ≤ r, f x = t j) (x : P) :
    f x = ∑ j ∈ range r, (t (j + 1) - t j) * {y | t (j + 1) ≤ f y}.indicator 1 x := by
  obtain ⟨k, hk, hx⟩ := hf x
  have h : ∀ j ∈ range r, (t (j + 1) - t j) * {y | t (j + 1) ≤ f y}.indicator (1 : P → R) x =
      if j < k then t (j + 1) - t j else 0 := fun j hj => by
    have hiff : t (j + 1) ≤ f x ↔ j < k := by
      rw [hx, ht.le_iff_le (Set.mem_Iic.2 (mem_range.1 hj)) hk, Nat.succ_le_iff]
    by_cases hjk : j < k <;> simp [hiff, hjk]
  have hrange : (range r).filter (· < k) = range k := by
    ext j
    simp only [mem_filter, mem_range]
    exact ⟨And.right, fun hj => ⟨hj.trans_le hk, hj⟩⟩
  rw [sum_congr rfl h, ← sum_filter, hrange, sum_range_sub, h0, sub_zero, hx]

/-- **Layers of an increasing function.** Let `f ≥ 0` be an increasing function on a finite
preorder, and let `t 1 < ⋯ < t r` be its positive values, `t 0 = 0`. The sets where `f` is at least
`t j` are upper sets, and `f` is the sum over `j < r` of `t (j + 1) - t j` times the indicator of
the set where `f` is at least `t (j + 1)`. -/
theorem exists_eq_sum_layers [Finite P] [Preorder P] {f : P → R} (hf : Monotone f)
    (h0 : ∀ x, 0 ≤ f x) :
    ∃ (r : ℕ) (t : ℕ → R), t 0 = 0 ∧ StrictMonoOn t (Set.Iic r) ∧
      t '' Set.Icc 1 r = {v | 0 < v ∧ v ∈ Set.range f} ∧ (∀ j, IsUpperSet {x | t j ≤ f x}) ∧
      ∀ x, f x = ∑ j ∈ range r, (t (j + 1) - t j) * {y | t (j + 1) ≤ f y}.indicator 1 x := by
  classical
  cases nonempty_fintype P
  set S : Finset R := insert 0 (univ.image f) with hS
  have hmem : ∀ v, v ∈ S ↔ v = 0 ∨ v ∈ Set.range f := by simp [hS]
  have hS0 : ∀ v ∈ S, 0 ≤ v := fun v hv => by
    rcases (hmem v).1 hv with rfl | ⟨x, rfl⟩
    exacts [le_rfl, h0 x]
  obtain ⟨r, hr⟩ : ∃ r, #S = r + 1 :=
    Nat.exists_eq_add_one.2 (card_pos.2 ⟨0, mem_insert_self _ _⟩)
  set s := S.orderEmbOfFin hr
  set t : ℕ → R := fun n => if h : n < r + 1 then s ⟨n, h⟩ else 0
  have ht : ∀ (n : ℕ) (hn : n < r + 1), t n = s ⟨n, hn⟩ := fun n hn => dite_eq_left hn
  have hrange : ∀ v, v ∈ S ↔ ∃ j ≤ r, v = t j := fun v => by
    have hv : v ∈ S ↔ v ∈ Set.range s := by rw [Finset.range_orderEmbOfFin, mem_coe]
    rw [hv]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, Nat.lt_succ_iff.1 i.isLt, (ht i i.isLt).symm⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, Nat.lt_succ_of_le hj⟩, (ht j _).symm⟩
  have hmono : StrictMonoOn t (Set.Iic r) := fun i hi j hj hij => by
    rw [ht i (Nat.lt_succ_of_le hi), ht j (Nat.lt_succ_of_le hj)]
    exact s.strictMono hij
  have ht0 : t 0 = 0 := by
    obtain ⟨j, hj, h⟩ := (hrange 0).1 (mem_insert_self _ _)
    refine le_antisymm ?_ (hS0 _ ((hrange _).2 ⟨0, r.zero_le, rfl⟩))
    rw [h]
    exact hmono.monotoneOn (Set.mem_Iic.2 r.zero_le) hj j.zero_le
  refine ⟨r, t, ht0, hmono, ?_, fun j x y hxy hx => le_trans hx (hf hxy),
    eq_sum_layers ht0 hmono fun x => (hrange _).1 ((hmem _).2 (.inr ⟨x, rfl⟩))⟩
  ext v
  constructor
  · rintro ⟨j, ⟨hj1, hjr⟩, rfl⟩
    have hpos : 0 < t j := ht0 ▸ hmono (Set.mem_Iic.2 r.zero_le) hjr hj1
    exact ⟨hpos, ((hmem _).1 ((hrange _).2 ⟨j, hjr, rfl⟩)).resolve_left hpos.ne'⟩
  · rintro ⟨hv, hvf⟩
    obtain ⟨j, hj, rfl⟩ := (hrange v).1 ((hmem v).2 (.inr hvf))
    exact ⟨j, ⟨Nat.one_le_iff_ne_zero.2 fun h => hv.ne' (h ▸ ht0), hj⟩, rfl⟩

end BernoulliCube
