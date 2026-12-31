/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Combinatorics.WordCode.Word
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Switches and block moments

A switch changes only its own colour sum, by a signed sum of odd cells. Splitting the
word into blocks leaves a single endpoint correction.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open Finset

namespace Percolation.WordCode

/-- The Thue–Morse parities of `0, …, 7`. -/
theorem thueMorse_vals :
    thueMorseBool 0 = false ∧ thueMorseBool 1 = true ∧ thueMorseBool 2 = true ∧
      thueMorseBool 3 = false ∧ thueMorseBool 4 = true ∧ thueMorseBool 5 = false ∧
      thueMorseBool 6 = false ∧ thueMorseBool 7 = true := by
  simp [thueMorseBool]

/-- The switch `xor true T` of a cell, split into the sign `(-1)^T` and the baseline. -/
private theorem xor_true (T : Bool) (x : ℝ) :
    (if xor true T then x else 0) = (if T then x else 0) + (if T then -1 else 1) * x := by
  cases T <;> simp

/-- A sum over `range (2 * k)` is a sum of pairs. -/
private theorem sum_two_mul (f : ℕ → ℝ) (k : ℕ) :
    ∑ p ∈ range (2 * k), f p = ∑ u ∈ range k, (f (2 * u) + f (2 * u + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    simp only [Finset.sum_range_succ, ih]
    ring

/-- The slot sum of a slot of the same colour `j`: only odd positions count, by the switch. -/
private theorem slot_same {j r a : ℕ} (x : ℕ → ℝ) (b : Bool) (hj : j = 2 ∨ j = 3) :
    ∑ p ∈ range (2 * 2 ^ r + 2), (if slotCell j r b p = j then x (a + p) else 0) =
      ∑ u ∈ range (2 ^ r), (if xor b (thueMorseBool u) then x (a + (2 * u + 1)) else 0) := by
  have h5 : 5 - j ≠ j := by omega
  have h4 : 4 ≠ j := by omega
  rw [show 2 * 2 ^ r + 2 = 2 * (2 ^ r + 1) by ring, sum_two_mul, Finset.sum_range_succ]
  have hlast : (if slotCell j r b (2 * 2 ^ r) = j then x (a + 2 * 2 ^ r) else 0) +
      (if slotCell j r b (2 * 2 ^ r + 1) = j then x (a + (2 * 2 ^ r + 1)) else 0) = 0 := by
    rw [slotCell_even j r b (p := 2 * 2 ^ r) (by omega), slotCell_last]
    simp [h5, h4]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : u < 2 ^ r := Finset.mem_range.mp hu
  rw [slotCell_even j r b (p := 2 * u) (by omega),
    slotCell_odd j r b (p := 2 * u + 1) (by omega) (by omega), show (2 * u + 1) / 2 = u by omega]
  by_cases hx : xor b (thueMorseBool u) = true <;> simp [hx, h5, h4]

/-- The slot sum of a slot of another colour `j' ≠ j`: only even positions count, whatever the
switch. -/
private theorem slot_other {j j' r a : ℕ} (x : ℕ → ℝ) (b : Bool) (hj : j = 2 ∨ j = 3)
    (hj' : j' = 2 ∨ j' = 3) (hne : j' ≠ j) :
    ∑ p ∈ range (2 * 2 ^ r + 2), (if slotCell j' r b p = j then x (a + p) else 0) =
      ∑ u ∈ range (2 ^ r + 1), x (a + 2 * u) := by
  have h4 : 4 ≠ j := by omega
  rw [show 2 * 2 ^ r + 2 = 2 * (2 ^ r + 1) by ring, sum_two_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : u < 2 ^ r + 1 := Finset.mem_range.mp hu
  have he : slotCell j' r b (2 * u) = j := by
    rw [slotCell_even j' r b (p := 2 * u) (by omega)]
    omega
  have ho : slotCell j' r b (2 * u + 1) ≠ j := by
    rcases Nat.lt_or_ge u (2 ^ r) with hlt | hge
    · rw [slotCell_odd j' r b (p := 2 * u + 1) (by omega) (by omega),
        show (2 * u + 1) / 2 = u by omega]
      split_ifs <;> omega
    · have hu2 : u = 2 ^ r := by omega
      rw [hu2, slotCell_last]
      exact h4
  rw [ite_eq_left he, ite_eq_right ho, add_zero]

/-- Switching a slot of colour `j` on adds the Thue–Morse-signed sum of its odd cells. -/
private theorem slot_delta_same {j r a : ℕ} (x : ℕ → ℝ) (b : Bool) (hj : j = 2 ∨ j = 3) :
    ∑ p ∈ range (2 * 2 ^ r + 2), (if slotCell j r b p = j then x (a + p) else 0) =
      ∑ p ∈ range (2 * 2 ^ r + 2), (if slotCell j r false p = j then x (a + p) else 0) +
        (if b then ∑ u ∈ range (2 ^ r),
          (if thueMorseBool u then (-1 : ℝ) else 1) * x (a + (2 * u + 1)) else 0) := by
  rw [slot_same x b hj, slot_same x false hj]
  cases b with
  | false => simp
  | true =>
    simp only [Bool.false_xor, ite_true]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => xor_true _ _

/-- The 76 cells of a block split into the eight slots. -/
private theorem block_split (g : ℕ → ℝ) :
    ∑ v ∈ range 76, g v =
      ∑ p ∈ range (2 * 2 ^ 0 + 2), g (0 + p) + ∑ p ∈ range (2 * 2 ^ 1 + 2), g (4 + p) +
      ∑ p ∈ range (2 * 2 ^ 2 + 2), g (10 + p) + ∑ p ∈ range (2 * 2 ^ 3 + 2), g (20 + p) +
      ∑ p ∈ range (2 * 2 ^ 0 + 2), g (38 + p) + ∑ p ∈ range (2 * 2 ^ 1 + 2), g (42 + p) +
      ∑ p ∈ range (2 * 2 ^ 2 + 2), g (48 + p) + ∑ p ∈ range (2 * 2 ^ 3 + 2), g (58 + p) := by
  have e : ∀ a b : ℕ, ∑ v ∈ range (a + b), g v = ∑ v ∈ range a, g v + ∑ p ∈ range b, g (a + p) :=
    fun a b => Finset.sum_range_add g a b
  calc ∑ v ∈ range 76, g v
      = ∑ v ∈ range ((2 * 2 ^ 0 + 2) + (2 * 2 ^ 1 + 2) + (2 * 2 ^ 2 + 2) + (2 * 2 ^ 3 + 2) +
          (2 * 2 ^ 0 + 2) + (2 * 2 ^ 1 + 2) + (2 * 2 ^ 2 + 2) + (2 * 2 ^ 3 + 2)), g v := by
        norm_num
    _ = _ := by
        rw [e, e, e, e, e, e, e]
        norm_num

/-- Colour-`k` own slot, off-state and switched: the switch adds its signed sum. -/
private theorem slot_blk_own {k r a : ℕ} {s : Fin 8} (sw : Fin 8 → Bool) (x : ℕ → ℝ)
    (hk : k = 2 ∨ k = 3)
    (hl : ∀ (τ : Fin 8 → Bool) (p : ℕ), p < 2 * 2 ^ r + 2 →
      blockCell τ (a + p) = slotCell k r (τ s) p) :
    ∑ p ∈ range (2 * 2 ^ r + 2), (if blockCell sw (a + p) = k then x (a + p) else 0) =
      ∑ p ∈ range (2 * 2 ^ r + 2),
          (if blockCell (fun _ => false) (a + p) = k then x (a + p) else 0) +
        (if sw s then ∑ u ∈ range (2 ^ r),
          (if thueMorseBool u then (-1 : ℝ) else 1) * x (a + (2 * u + 1)) else 0) := by
  have h1 : ∑ p ∈ range (2 * 2 ^ r + 2), (if blockCell sw (a + p) = k then x (a + p) else 0) =
      ∑ p ∈ range (2 * 2 ^ r + 2), (if slotCell k r (sw s) p = k then x (a + p) else 0) :=
    Finset.sum_congr rfl fun p hp => by rw [hl sw p (Finset.mem_range.1 hp)]
  have h2 : ∑ p ∈ range (2 * 2 ^ r + 2),
      (if blockCell (fun _ => false) (a + p) = k then x (a + p) else 0) =
      ∑ p ∈ range (2 * 2 ^ r + 2), (if slotCell k r false p = k then x (a + p) else 0) :=
    Finset.sum_congr rfl fun p hp => by rw [hl (fun _ => false) p (Finset.mem_range.1 hp)]
  rw [h1, h2, slot_delta_same x (sw s) hk]

/-- Colour-`k` slot of another colour: the switch does not change the colour-`k` sum. -/
private theorem slot_blk_other {k k' r a : ℕ} {s : Fin 8} (sw : Fin 8 → Bool) (x : ℕ → ℝ)
    (hk : k = 2 ∨ k = 3) (hk' : k' = 2 ∨ k' = 3) (hne : k' ≠ k)
    (hl : ∀ (τ : Fin 8 → Bool) (p : ℕ), p < 2 * 2 ^ r + 2 →
      blockCell τ (a + p) = slotCell k' r (τ s) p) :
    ∑ p ∈ range (2 * 2 ^ r + 2), (if blockCell sw (a + p) = k then x (a + p) else 0) =
      ∑ p ∈ range (2 * 2 ^ r + 2),
          (if blockCell (fun _ => false) (a + p) = k then x (a + p) else 0) := by
  have h1 : ∑ p ∈ range (2 * 2 ^ r + 2), (if blockCell sw (a + p) = k then x (a + p) else 0) =
      ∑ p ∈ range (2 * 2 ^ r + 2), (if slotCell k' r (sw s) p = k then x (a + p) else 0) :=
    Finset.sum_congr rfl fun p hp => by rw [hl sw p (Finset.mem_range.1 hp)]
  have h2 : ∑ p ∈ range (2 * 2 ^ r + 2),
      (if blockCell (fun _ => false) (a + p) = k then x (a + p) else 0) =
      ∑ p ∈ range (2 * 2 ^ r + 2), (if slotCell k' r false p = k then x (a + p) else 0) :=
    Finset.sum_congr rfl fun p hp => by rw [hl (fun _ => false) p (Finset.mem_range.1 hp)]
  rw [h1, h2, slot_other x (sw s) hk hk' hne, slot_other x false hk hk' hne]

/-- Off-state own slot of colour `k`: the Thue–Morse-selected odd cells. -/
private theorem off_own {k r a : ℕ} {s : Fin 8} (x : ℕ → ℝ) (hk : k = 2 ∨ k = 3)
    (hl : ∀ (τ : Fin 8 → Bool) (p : ℕ), p < 2 * 2 ^ r + 2 →
      blockCell τ (a + p) = slotCell k r (τ s) p) :
    ∑ p ∈ range (2 * 2 ^ r + 2),
        (if blockCell (fun _ => false) (a + p) = k then x (a + p) else 0) =
      ∑ u ∈ range (2 ^ r), (if thueMorseBool u then x (a + (2 * u + 1)) else 0) := by
  have h1 : ∑ p ∈ range (2 * 2 ^ r + 2),
      (if blockCell (fun _ => false) (a + p) = k then x (a + p) else 0) =
      ∑ p ∈ range (2 * 2 ^ r + 2), (if slotCell k r false p = k then x (a + p) else 0) :=
    Finset.sum_congr rfl fun p hp => by rw [hl (fun _ => false) p (Finset.mem_range.1 hp)]
  rw [h1, slot_same x false hk]
  simp only [Bool.false_xor]

/-- Off-state slot of another colour: the even cells `a + 2 u`, `u ≤ 2 ^ r`. -/
private theorem off_other {k k' r a : ℕ} {s : Fin 8} (x : ℕ → ℝ) (hk : k = 2 ∨ k = 3)
    (hk' : k' = 2 ∨ k' = 3) (hne : k' ≠ k)
    (hl : ∀ (τ : Fin 8 → Bool) (p : ℕ), p < 2 * 2 ^ r + 2 →
      blockCell τ (a + p) = slotCell k' r (τ s) p) :
    ∑ p ∈ range (2 * 2 ^ r + 2),
        (if blockCell (fun _ => false) (a + p) = k then x (a + p) else 0) =
      ∑ u ∈ range (2 ^ r + 1), x (a + 2 * u) := by
  have h1 : ∑ p ∈ range (2 * 2 ^ r + 2),
      (if blockCell (fun _ => false) (a + p) = k then x (a + p) else 0) =
      ∑ p ∈ range (2 * 2 ^ r + 2), (if slotCell k' r false p = k then x (a + p) else 0) :=
    Finset.sum_congr rfl fun p hp => by rw [hl (fun _ => false) p (Finset.mem_range.1 hp)]
  rw [h1, slot_other x false hk hk' hne]

/-- Block identity for colour `2`: the switches add the signed own-slot sums. -/
private theorem block_two (sw : Fin 8 → Bool) (x : ℕ → ℝ) :
    ∑ v ∈ range 76, (if blockCell sw v = 2 then x v else 0) =
      ∑ v ∈ range 76, (if blockCell (fun _ => false) v = 2 then x v else 0) +
        ((if sw 0 then ∑ u ∈ range (2 ^ 0),
            (if thueMorseBool u then (-1 : ℝ) else 1) * x (0 + (2 * u + 1)) else 0) +
          (if sw 1 then ∑ u ∈ range (2 ^ 1),
            (if thueMorseBool u then (-1 : ℝ) else 1) * x (4 + (2 * u + 1)) else 0) +
          (if sw 2 then ∑ u ∈ range (2 ^ 2),
            (if thueMorseBool u then (-1 : ℝ) else 1) * x (10 + (2 * u + 1)) else 0) +
          (if sw 3 then ∑ u ∈ range (2 ^ 3),
            (if thueMorseBool u then (-1 : ℝ) else 1) * x (20 + (2 * u + 1)) else 0)) := by
  rw [block_split, block_split,
    slot_blk_own (k := 2) sw x (Or.inl rfl)
      (show ∀ τ p, p < 2 * 2 ^ 0 + 2 → blockCell τ (0 + p) =
        slotCell 2 0 (τ 0) p from blockCell_start_add 0),
    slot_blk_own (k := 2) sw x (Or.inl rfl)
      (show ∀ τ p, p < 2 * 2 ^ 1 + 2 → blockCell τ (4 + p) =
        slotCell 2 1 (τ 1) p from blockCell_start_add 1),
    slot_blk_own (k := 2) sw x (Or.inl rfl)
      (show ∀ τ p, p < 2 * 2 ^ 2 + 2 → blockCell τ (10 + p) =
        slotCell 2 2 (τ 2) p from blockCell_start_add 2),
    slot_blk_own (k := 2) sw x (Or.inl rfl)
      (show ∀ τ p, p < 2 * 2 ^ 3 + 2 → blockCell τ (20 + p) =
        slotCell 2 3 (τ 3) p from blockCell_start_add 3),
    slot_blk_other (k := 2) (k' := 3) sw x (Or.inl rfl) (Or.inr rfl) (by norm_num)
      (show ∀ τ p, p < 2 * 2 ^ 0 + 2 → blockCell τ (38 + p) =
        slotCell 3 0 (τ 4) p from blockCell_start_add 4),
    slot_blk_other (k := 2) (k' := 3) sw x (Or.inl rfl) (Or.inr rfl) (by norm_num)
      (show ∀ τ p, p < 2 * 2 ^ 1 + 2 → blockCell τ (42 + p) =
        slotCell 3 1 (τ 5) p from blockCell_start_add 5),
    slot_blk_other (k := 2) (k' := 3) sw x (Or.inl rfl) (Or.inr rfl) (by norm_num)
      (show ∀ τ p, p < 2 * 2 ^ 2 + 2 → blockCell τ (48 + p) =
        slotCell 3 2 (τ 6) p from blockCell_start_add 6),
    slot_blk_other (k := 2) (k' := 3) sw x (Or.inl rfl) (Or.inr rfl) (by norm_num)
      (show ∀ τ p, p < 2 * 2 ^ 3 + 2 → blockCell τ (58 + p) =
        slotCell 3 3 (τ 7) p from blockCell_start_add 7)]
  ring

/-- Block identity for colour `3`: the switches add the signed own-slot sums. -/
private theorem block_three (sw : Fin 8 → Bool) (x : ℕ → ℝ) :
    ∑ v ∈ range 76, (if blockCell sw v = 3 then x v else 0) =
      ∑ v ∈ range 76, (if blockCell (fun _ => false) v = 3 then x v else 0) +
        ((if sw 4 then ∑ u ∈ range (2 ^ 0),
            (if thueMorseBool u then (-1 : ℝ) else 1) * x (38 + (2 * u + 1)) else 0) +
          (if sw 5 then ∑ u ∈ range (2 ^ 1),
            (if thueMorseBool u then (-1 : ℝ) else 1) * x (42 + (2 * u + 1)) else 0) +
          (if sw 6 then ∑ u ∈ range (2 ^ 2),
            (if thueMorseBool u then (-1 : ℝ) else 1) * x (48 + (2 * u + 1)) else 0) +
          (if sw 7 then ∑ u ∈ range (2 ^ 3),
            (if thueMorseBool u then (-1 : ℝ) else 1) * x (58 + (2 * u + 1)) else 0)) := by
  rw [block_split, block_split,
    slot_blk_other (k := 3) (k' := 2) sw x (Or.inr rfl) (Or.inl rfl) (by norm_num)
      (show ∀ τ p, p < 2 * 2 ^ 0 + 2 → blockCell τ (0 + p) =
        slotCell 2 0 (τ 0) p from blockCell_start_add 0),
    slot_blk_other (k := 3) (k' := 2) sw x (Or.inr rfl) (Or.inl rfl) (by norm_num)
      (show ∀ τ p, p < 2 * 2 ^ 1 + 2 → blockCell τ (4 + p) =
        slotCell 2 1 (τ 1) p from blockCell_start_add 1),
    slot_blk_other (k := 3) (k' := 2) sw x (Or.inr rfl) (Or.inl rfl) (by norm_num)
      (show ∀ τ p, p < 2 * 2 ^ 2 + 2 → blockCell τ (10 + p) =
        slotCell 2 2 (τ 2) p from blockCell_start_add 2),
    slot_blk_other (k := 3) (k' := 2) sw x (Or.inr rfl) (Or.inl rfl) (by norm_num)
      (show ∀ τ p, p < 2 * 2 ^ 3 + 2 → blockCell τ (20 + p) =
        slotCell 2 3 (τ 3) p from blockCell_start_add 3),
    slot_blk_own (k := 3) sw x (Or.inr rfl)
      (show ∀ τ p, p < 2 * 2 ^ 0 + 2 → blockCell τ (38 + p) =
        slotCell 3 0 (τ 4) p from blockCell_start_add 4),
    slot_blk_own (k := 3) sw x (Or.inr rfl)
      (show ∀ τ p, p < 2 * 2 ^ 1 + 2 → blockCell τ (42 + p) =
        slotCell 3 1 (τ 5) p from blockCell_start_add 5),
    slot_blk_own (k := 3) sw x (Or.inr rfl)
      (show ∀ τ p, p < 2 * 2 ^ 2 + 2 → blockCell τ (48 + p) =
        slotCell 3 2 (τ 6) p from blockCell_start_add 6),
    slot_blk_own (k := 3) sw x (Or.inr rfl)
      (show ∀ τ p, p < 2 * 2 ^ 3 + 2 → blockCell τ (58 + p) =
        slotCell 3 3 (τ 7) p from blockCell_start_add 7)]
  ring

/-- The colour-`2` cells of the all-off block (26 cells). -/
theorem off_two (x : ℕ → ℝ) :
    ∑ v ∈ range 76, (if blockCell (fun _ => false) v = 2 then x v else 0) =
      x 7 + x 13 + x 15 + x 23 + x 25 + x 29 + x 35 + x 38 + x 40 + x 42 + x 44 + x 46 +
        x 48 + x 50 + x 52 + x 54 + x 56 + x 58 + x 60 + x 62 + x 64 + x 66 + x 68 + x 70 +
        x 72 + x 74 := by
  rw [block_split,
    off_own (k := 2) x (Or.inl rfl)
      (show ∀ τ p, p < 2 * 2 ^ 0 + 2 → blockCell τ (0 + p) =
        slotCell 2 0 (τ 0) p from blockCell_start_add 0),
    off_own (k := 2) x (Or.inl rfl)
      (show ∀ τ p, p < 2 * 2 ^ 1 + 2 → blockCell τ (4 + p) =
        slotCell 2 1 (τ 1) p from blockCell_start_add 1),
    off_own (k := 2) x (Or.inl rfl)
      (show ∀ τ p, p < 2 * 2 ^ 2 + 2 → blockCell τ (10 + p) =
        slotCell 2 2 (τ 2) p from blockCell_start_add 2),
    off_own (k := 2) x (Or.inl rfl)
      (show ∀ τ p, p < 2 * 2 ^ 3 + 2 → blockCell τ (20 + p) =
        slotCell 2 3 (τ 3) p from blockCell_start_add 3),
    off_other (k := 2) (k' := 3) x (Or.inl rfl) (Or.inr rfl) (by norm_num)
      (show ∀ τ p, p < 2 * 2 ^ 0 + 2 → blockCell τ (38 + p) =
        slotCell 3 0 (τ 4) p from blockCell_start_add 4),
    off_other (k := 2) (k' := 3) x (Or.inl rfl) (Or.inr rfl) (by norm_num)
      (show ∀ τ p, p < 2 * 2 ^ 1 + 2 → blockCell τ (42 + p) =
        slotCell 3 1 (τ 5) p from blockCell_start_add 5),
    off_other (k := 2) (k' := 3) x (Or.inl rfl) (Or.inr rfl) (by norm_num)
      (show ∀ τ p, p < 2 * 2 ^ 2 + 2 → blockCell τ (48 + p) =
        slotCell 3 2 (τ 6) p from blockCell_start_add 6),
    off_other (k := 2) (k' := 3) x (Or.inl rfl) (Or.inr rfl) (by norm_num)
      (show ∀ τ p, p < 2 * 2 ^ 3 + 2 → blockCell τ (58 + p) =
        slotCell 3 3 (τ 7) p from blockCell_start_add 7)]
  simp [Finset.sum_range_succ, thueMorse_vals]
  ring

/-- The colour-`3` cells of the all-off block (26 cells). -/
theorem off_three (x : ℕ → ℝ) :
    ∑ v ∈ range 76, (if blockCell (fun _ => false) v = 3 then x v else 0) =
      x 0 + x 2 + x 4 + x 6 + x 8 + x 10 + x 12 + x 14 + x 16 + x 18 + x 20 + x 22 + x 24 +
        x 26 + x 28 + x 30 + x 32 + x 34 + x 36 + x 45 + x 51 + x 53 + x 61 + x 63 + x 67 +
        x 73 := by
  rw [block_split,
    off_other (k := 3) (k' := 2) x (Or.inr rfl) (Or.inl rfl) (by norm_num)
      (show ∀ τ p, p < 2 * 2 ^ 0 + 2 → blockCell τ (0 + p) =
        slotCell 2 0 (τ 0) p from blockCell_start_add 0),
    off_other (k := 3) (k' := 2) x (Or.inr rfl) (Or.inl rfl) (by norm_num)
      (show ∀ τ p, p < 2 * 2 ^ 1 + 2 → blockCell τ (4 + p) =
        slotCell 2 1 (τ 1) p from blockCell_start_add 1),
    off_other (k := 3) (k' := 2) x (Or.inr rfl) (Or.inl rfl) (by norm_num)
      (show ∀ τ p, p < 2 * 2 ^ 2 + 2 → blockCell τ (10 + p) =
        slotCell 2 2 (τ 2) p from blockCell_start_add 2),
    off_other (k := 3) (k' := 2) x (Or.inr rfl) (Or.inl rfl) (by norm_num)
      (show ∀ τ p, p < 2 * 2 ^ 3 + 2 → blockCell τ (20 + p) =
        slotCell 2 3 (τ 3) p from blockCell_start_add 3),
    off_own (k := 3) x (Or.inr rfl)
      (show ∀ τ p, p < 2 * 2 ^ 0 + 2 → blockCell τ (38 + p) =
        slotCell 3 0 (τ 4) p from blockCell_start_add 4),
    off_own (k := 3) x (Or.inr rfl)
      (show ∀ τ p, p < 2 * 2 ^ 1 + 2 → blockCell τ (42 + p) =
        slotCell 3 1 (τ 5) p from blockCell_start_add 5),
    off_own (k := 3) x (Or.inr rfl)
      (show ∀ τ p, p < 2 * 2 ^ 2 + 2 → blockCell τ (48 + p) =
        slotCell 3 2 (τ 6) p from blockCell_start_add 6),
    off_own (k := 3) x (Or.inr rfl)
      (show ∀ τ p, p < 2 * 2 ^ 3 + 2 → blockCell τ (58 + p) =
        slotCell 3 3 (τ 7) p from blockCell_start_add 7)]
  simp [Finset.sum_range_succ, thueMorse_vals]
  ring

/-! ### Sums over the block index and the word-level moments -/

/-- Cutting a sum over `range L` to the indices `t < M`, for `M ≤ L`. -/
private theorem sum_ite_lt (f : ℕ → ℝ) {M L : ℕ} (h : M ≤ L) :
    ∑ t ∈ range L, (if t < M then f t else 0) = ∑ t ∈ range M, f t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_range_add]
  have h1 : ∑ t ∈ range M, (if t < M then f t else 0) = ∑ t ∈ range M, f t :=
    Finset.sum_congr rfl fun t ht => ite_eq_left (Finset.mem_range.1 ht)
  have h2 : ∑ x ∈ range k, (if M + x < M then f (M + x) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => ite_eq_right (by omega)
  rw [h1, h2, add_zero]

/-- The same cut for a Boolean switch `decide (t < M)`. -/
private theorem sum_switch (f : ℕ → ℝ) {M L : ℕ} (h : M ≤ L) :
    ∑ t ∈ range L, (if decide (t < M) = true then f t else 0) = ∑ t ∈ range M, f t := by
  simp only [decide_eq_true_eq]
  exact sum_ite_lt f h

/-- A sum of a pointwise constant. -/
theorem sum_const_of_pointwise (f : ℕ → ℝ) (c : ℝ) (h : ∀ t, f t = c) (M : ℕ) :
    ∑ t ∈ range M, f t = (M : ℝ) * c := by
  simp [h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Blocks of length `76`: a sum over `range (76 * L)` is a sum over block index and offset. -/
private theorem sum_range_76 {R : Type*} [AddCommMonoid R] (G : ℕ → R) (L : ℕ) :
    ∑ k ∈ range (76 * L), G k = ∑ t ∈ range L, ∑ v ∈ range 76, G (76 * t + v) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [show 76 * (L + 1) = 76 * L + 76 by ring, Finset.sum_range_add G (76 * L) 76, ih,
      Finset.sum_range_succ (fun t => ∑ v ∈ range 76, G (76 * t + v)) L]

/-- Casts of the slot starting points, as indices of `Fin 9`. -/
private theorem cast0 : (Fin.castSucc (0 : Fin 8)) = (0 : Fin 9) := rfl
private theorem cast1 : (Fin.castSucc (1 : Fin 8)) = (1 : Fin 9) := rfl
private theorem cast2 : (Fin.castSucc (2 : Fin 8)) = (2 : Fin 9) := rfl
private theorem cast3 : (Fin.castSucc (3 : Fin 8)) = (3 : Fin 9) := rfl
private theorem cast4 : (Fin.castSucc (4 : Fin 8)) = (4 : Fin 9) := rfl
private theorem cast5 : (Fin.castSucc (5 : Fin 8)) = (5 : Fin 9) := rfl
private theorem cast6 : (Fin.castSucc (6 : Fin 8)) = (6 : Fin 9) := rfl
private theorem cast7 : (Fin.castSucc (7 : Fin 8)) = (7 : Fin 9) := rfl

/-- Word-level identity over `ℕ`: the moment of colour `j` in `encodeWord m`, corrected at the
first position (colour `3`, weight `2` instead of `3`), is the block sum. -/
private theorem moment_nat (m : Fin 9 → ℕ) (hm : ∀ i, 0 < m i) {j : ℕ} (hj : j = 2 ∨ j = 3)
    (d : ℕ) :
    wordMoment (encodeWord m) j d + (if j = 3 then 0 ^ d else 0) =
      ∑ t ∈ range (∑ i, m i), ∑ v ∈ range 76,
        (if blockCell (fun s : Fin 8 => decide (t < m s.castSucc)) v = j then
          3 * (76 * t + v) ^ d else 0) := by
  have hLpos : 0 < ∑ i, m i := by
    have h0 : m 0 ≤ ∑ i, m i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (m i)) (Finset.mem_univ 0)
    have := hm 0
    omega
  have hN : 0 < 76 * ∑ i, m i := by omega
  have h1 : wordMoment (encodeWord m) j d = ∑ k ∈ range (76 * ∑ i, m i),
      (if blockCell (fun s : Fin 8 => decide (k / 76 < m s.castSucc)) (k % 76) = j then
        wordWeight (76 * ∑ i, m i) k * k ^ d else 0) :=
    Fin.sum_univ_eq_sum_range
      (fun k => if blockCell (fun s : Fin 8 => decide (k / 76 < m s.castSucc)) (k % 76) = j then
        wordWeight (76 * ∑ i, m i) k * k ^ d else 0) (76 * ∑ i, m i)
  have h3 : ∑ k ∈ range (76 * ∑ i, m i),
      (if k = 0 then (if j = 3 then (0 : ℕ) ^ d else 0) else 0) =
      if j = 3 then (0 : ℕ) ^ d else 0 := by
    simp [hN]
  have h2 : ∑ k ∈ range (76 * ∑ i, m i),
      ((if blockCell (fun s : Fin 8 => decide (k / 76 < m s.castSucc)) (k % 76) = j then
          wordWeight (76 * ∑ i, m i) k * k ^ d else 0) +
        (if k = 0 then (if j = 3 then (0 : ℕ) ^ d else 0) else 0)) =
      ∑ k ∈ range (76 * ∑ i, m i),
        (if blockCell (fun s : Fin 8 => decide (k / 76 < m s.castSucc)) (k % 76) = j then
          3 * k ^ d else 0) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk0 : k = 0
    · subst hk0
      have h3' : blockCell (fun s : Fin 8 => decide (0 < m s.castSucc)) 0 = 3 :=
        (blockCell_proper _).2.1
      rcases hj with rfl | rfl
      · simp [h3']
      · simp [wordWeight, h3']
        ring
    · by_cases hb : blockCell (fun s : Fin 8 => decide (k / 76 < m s.castSucc)) (k % 76) = j
      · have hne : ¬(k + 1 = 76 * ∑ i, m i) := by
          intro hkN
          have hmod : k % 76 = 75 := by omega
          have h4 := (blockCell_proper (fun s : Fin 8 => decide (k / 76 < m s.castSucc))).2.2.1
          rw [hmod, h4] at hb
          rcases hj with rfl | rfl <;> omega
        have hw : wordWeight (76 * ∑ i, m i) k = 3 := by
          unfold wordWeight
          rw [ite_eq_right (show ¬(k = 0 ∨ k + 1 = 76 * ∑ i, m i) by omega)]
        simp [hb, hw, hk0]
      · simp [hb, hk0]
  rw [h1, ← h3, ← Finset.sum_add_distrib, h2, sum_range_76]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun v hv => ?_
  have hv' : v < 76 := Finset.mem_range.1 hv
  have e1 : (76 * t + v) / 76 = t := by omega
  have e2 : (76 * t + v) % 76 = v := by omega
  rw [e1, e2]

/-- The colour-`2` moments of `encodeWord m`, as sums over the block index: the all-off part and
the four own slots (`m 0, …, m 3`), each switched on for `t < m s`. -/
theorem moment_two (m : Fin 9 → ℕ) (hm : ∀ i, 0 < m i) (d : ℕ) :
    ((wordMoment (encodeWord m) 2 d : ℕ) : ℝ) =
      ∑ t ∈ range (∑ i, m i), (∑ v ∈ range 76,
          (if blockCell (fun _ => false) v = 2 then 3 * (76 * (t : ℝ) + (v : ℝ)) ^ d else 0)) +
      ∑ t ∈ range (m 0), (∑ u ∈ range (2 ^ 0), (if thueMorseBool u then (-1 : ℝ) else 1) *
          (3 * (76 * (t : ℝ) + ((0 + (2 * u + 1) : ℕ) : ℝ)) ^ d)) +
      ∑ t ∈ range (m 1), (∑ u ∈ range (2 ^ 1), (if thueMorseBool u then (-1 : ℝ) else 1) *
          (3 * (76 * (t : ℝ) + ((4 + (2 * u + 1) : ℕ) : ℝ)) ^ d)) +
      ∑ t ∈ range (m 2), (∑ u ∈ range (2 ^ 2), (if thueMorseBool u then (-1 : ℝ) else 1) *
          (3 * (76 * (t : ℝ) + ((10 + (2 * u + 1) : ℕ) : ℝ)) ^ d)) +
      ∑ t ∈ range (m 3), (∑ u ∈ range (2 ^ 3), (if thueMorseBool u then (-1 : ℝ) else 1) *
          (3 * (76 * (t : ℝ) + ((20 + (2 * u + 1) : ℕ) : ℝ)) ^ d)) := by
  have hW := congrArg (Nat.cast : ℕ → ℝ) (moment_nat m hm (j := 2) (Or.inl rfl) d)
  rw [ite_eq_right (show ¬((2 : ℕ) = 3) by norm_num), add_zero] at hW
  push_cast at hW
  have hle : ∀ s : Fin 8, m s.castSucc ≤ ∑ i, m i := fun s =>
    Finset.single_le_sum (fun i _ => Nat.zero_le (m i)) (Finset.mem_univ _)
  rw [hW, Finset.sum_congr rfl fun t _ => block_two (fun s : Fin 8 => decide (t < m s.castSucc))
    (fun v => 3 * (76 * (t : ℝ) + (v : ℝ)) ^ d)]
  simp only [Finset.sum_add_distrib]
  rw [sum_switch _ (hle 0), sum_switch _ (hle 1), sum_switch _ (hle 2),
    sum_switch _ (hle 3), cast0, cast1, cast2, cast3]
  ring

/-- The colour-`3` moments of `encodeWord m`; the first-position correction is `0 ^ d`. -/
theorem moment_three (m : Fin 9 → ℕ) (hm : ∀ i, 0 < m i) (d : ℕ) :
    ((wordMoment (encodeWord m) 3 d : ℕ) : ℝ) + (0 : ℝ) ^ d =
      ∑ t ∈ range (∑ i, m i), (∑ v ∈ range 76,
          (if blockCell (fun _ => false) v = 3 then 3 * (76 * (t : ℝ) + (v : ℝ)) ^ d else 0)) +
      ∑ t ∈ range (m 4), (∑ u ∈ range (2 ^ 0), (if thueMorseBool u then (-1 : ℝ) else 1) *
          (3 * (76 * (t : ℝ) + ((38 + (2 * u + 1) : ℕ) : ℝ)) ^ d)) +
      ∑ t ∈ range (m 5), (∑ u ∈ range (2 ^ 1), (if thueMorseBool u then (-1 : ℝ) else 1) *
          (3 * (76 * (t : ℝ) + ((42 + (2 * u + 1) : ℕ) : ℝ)) ^ d)) +
      ∑ t ∈ range (m 6), (∑ u ∈ range (2 ^ 2), (if thueMorseBool u then (-1 : ℝ) else 1) *
          (3 * (76 * (t : ℝ) + ((48 + (2 * u + 1) : ℕ) : ℝ)) ^ d)) +
      ∑ t ∈ range (m 7), (∑ u ∈ range (2 ^ 3), (if thueMorseBool u then (-1 : ℝ) else 1) *
          (3 * (76 * (t : ℝ) + ((58 + (2 * u + 1) : ℕ) : ℝ)) ^ d)) := by
  have hW := congrArg (Nat.cast : ℕ → ℝ) (moment_nat m hm (j := 3) (Or.inr rfl) d)
  rw [ite_eq_left (show (3 : ℕ) = 3 from rfl)] at hW
  push_cast at hW
  have hle : ∀ s : Fin 8, m s.castSucc ≤ ∑ i, m i := fun s =>
    Finset.single_le_sum (fun i _ => Nat.zero_le (m i)) (Finset.mem_univ _)
  rw [hW, Finset.sum_congr rfl fun t _ =>
    block_three (fun s : Fin 8 => decide (t < m s.castSucc))
    (fun v => 3 * (76 * (t : ℝ) + (v : ℝ)) ^ d)]
  simp only [Finset.sum_add_distrib]
  rw [sum_switch _ (hle 4), sum_switch _ (hle 5), sum_switch _ (hle 6),
    sum_switch _ (hle 7), cast4, cast5, cast6, cast7]
  ring

end Percolation.WordCode
