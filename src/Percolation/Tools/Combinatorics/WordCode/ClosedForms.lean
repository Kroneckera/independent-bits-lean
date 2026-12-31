/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Combinatorics.WordCode.Triangular
public import Percolation.Tools.Combinatorics.WordCode.BlockMoments

/-!
# Closed forms for the word readings

Summing each contribution over the switched prefix of blocks gives the triangular
polynomial transform, including the correction at the first cell.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open Finset

namespace Percolation.WordCode

/-! ### Closed forms of the block sums -/

private theorem sw_f01 (M : ℝ) :
    wordCodeSwitchPoly false 0 1 M = -111 * M + 114 * M ^ 2 := rfl

private theorem sw_f02 (M : ℝ) :
    wordCodeSwitchPoly false 0 2 M = 2663 * M - 8436 * M ^ 2 + 5776 * M ^ 3 := rfl

private theorem sw_f03 (M : ℝ) :
    wordCodeSwitchPoly false 0 3 M =
      8325 * M + 303582 * M ^ 2 - 641136 * M ^ 3 + 329232 * M ^ 4 := rfl

private theorem sw_f12 (M : ℝ) :
    wordCodeSwitchPoly false 1 2 M = 384 * M - 456 * M ^ 2 := rfl

private theorem sw_f13 (M : ℝ) :
    wordCodeSwitchPoly false 1 3 M = -9774 * M + 43776 * M ^ 2 - 34656 * M ^ 3 := rfl

private theorem sw_f23 (M : ℝ) :
    wordCodeSwitchPoly false 2 3 M = -3456 * M + 5472 * M ^ 2 := rfl

private theorem sw_t01 (M : ℝ) :
    wordCodeSwitchPoly true 0 1 M = 3 * M + 114 * M ^ 2 := rfl

private theorem sw_t02 (M : ℝ) :
    wordCodeSwitchPoly true 0 2 M = -1441 * M + 228 * M ^ 2 + 5776 * M ^ 3 := rfl

private theorem sw_t03 (M : ℝ) :
    wordCodeSwitchPoly true 0 3 M =
      -4329 * M - 164274 * M ^ 2 + 17328 * M ^ 3 + 329232 * M ^ 4 := rfl

private theorem sw_t12 (M : ℝ) :
    wordCodeSwitchPoly true 1 2 M = -72 * M - 456 * M ^ 2 := rfl

private theorem sw_t13 (M : ℝ) :
    wordCodeSwitchPoly true 1 3 M = 8010 * M - 8208 * M ^ 2 - 34656 * M ^ 3 := rfl

private theorem sw_t23 (M : ℝ) :
    wordCodeSwitchPoly true 2 3 M = 2016 * M + 5472 * M ^ 2 := rfl

private theorem baseline_2_0 (M : ℕ) :
    ∑ t ∈ range M, (∑ v ∈ range 76, (if blockCell (fun _ => false) v = 2 then
      3 * (76 * (t : ℝ) + (v : ℝ)) ^ 0 else 0)) = wordCodeOffPoly false 0 (M : ℝ) := by
  induction M with
  | zero => simp [wordCodeOffPoly]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, off_two]
    simp only [wordCodeOffPoly]
    push_cast
    ring

private theorem baseline_2_1 (M : ℕ) :
    ∑ t ∈ range M, (∑ v ∈ range 76, (if blockCell (fun _ => false) v = 2 then
      3 * (76 * (t : ℝ) + (v : ℝ)) ^ 1 else 0)) = wordCodeOffPoly false 1 (M : ℝ) := by
  induction M with
  | zero => simp [wordCodeOffPoly]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, off_two]
    simp only [wordCodeOffPoly]
    push_cast
    ring

private theorem baseline_2_2 (M : ℕ) :
    ∑ t ∈ range M, (∑ v ∈ range 76, (if blockCell (fun _ => false) v = 2 then
      3 * (76 * (t : ℝ) + (v : ℝ)) ^ 2 else 0)) = wordCodeOffPoly false 2 (M : ℝ) := by
  induction M with
  | zero => simp [wordCodeOffPoly]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, off_two]
    simp only [wordCodeOffPoly]
    push_cast
    ring

private theorem baseline_2_3 (M : ℕ) :
    ∑ t ∈ range M, (∑ v ∈ range 76, (if blockCell (fun _ => false) v = 2 then
      3 * (76 * (t : ℝ) + (v : ℝ)) ^ 3 else 0)) = wordCodeOffPoly false 3 (M : ℝ) := by
  induction M with
  | zero => simp [wordCodeOffPoly]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, off_two]
    simp only [wordCodeOffPoly]
    push_cast
    ring

private theorem baseline_3_0 (M : ℕ) :
    ∑ t ∈ range M, (∑ v ∈ range 76, (if blockCell (fun _ => false) v = 3 then
      3 * (76 * (t : ℝ) + (v : ℝ)) ^ 0 else 0)) = wordCodeOffPoly true 0 (M : ℝ) + 1 := by
  induction M with
  | zero => simp [wordCodeOffPoly]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, off_three]
    simp only [wordCodeOffPoly]
    push_cast
    ring

private theorem baseline_3_1 (M : ℕ) :
    ∑ t ∈ range M, (∑ v ∈ range 76, (if blockCell (fun _ => false) v = 3 then
      3 * (76 * (t : ℝ) + (v : ℝ)) ^ 1 else 0)) = wordCodeOffPoly true 1 (M : ℝ) := by
  induction M with
  | zero => simp [wordCodeOffPoly]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, off_three]
    simp only [wordCodeOffPoly]
    push_cast
    ring

private theorem baseline_3_2 (M : ℕ) :
    ∑ t ∈ range M, (∑ v ∈ range 76, (if blockCell (fun _ => false) v = 3 then
      3 * (76 * (t : ℝ) + (v : ℝ)) ^ 2 else 0)) = wordCodeOffPoly true 2 (M : ℝ) := by
  induction M with
  | zero => simp [wordCodeOffPoly]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, off_three]
    simp only [wordCodeOffPoly]
    push_cast
    ring

private theorem baseline_3_3 (M : ℕ) :
    ∑ t ∈ range M, (∑ v ∈ range 76, (if blockCell (fun _ => false) v = 3 then
      3 * (76 * (t : ℝ) + (v : ℝ)) ^ 3 else 0)) = wordCodeOffPoly true 3 (M : ℝ) := by
  induction M with
  | zero => simp [wordCodeOffPoly]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, off_three]
    simp only [wordCodeOffPoly]
    push_cast
    ring

private theorem switch_0_0 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 0), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((0 + (2 * u + 1) : ℕ) : ℝ)) ^ 0)) =
      (M : ℝ) * 3 :=
  sum_const_of_pointwise _ 3
    (fun t => by simp [thueMorse_vals]) M

private theorem switch_0_1 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 0), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((0 + (2 * u + 1) : ℕ) : ℝ)) ^ 1)) =
      wordCodeSwitchPoly false 0 1 (M : ℝ) := by
  induction M with
  | zero => simp [sw_f01]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, sw_f01, sw_f01]
    simp [thueMorse_vals]
    ring

private theorem switch_0_2 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 0), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((0 + (2 * u + 1) : ℕ) : ℝ)) ^ 2)) =
      wordCodeSwitchPoly false 0 2 (M : ℝ) := by
  induction M with
  | zero => simp [sw_f02]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, sw_f02, sw_f02]
    simp [thueMorse_vals]
    ring

private theorem switch_0_3 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 0), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((0 + (2 * u + 1) : ℕ) : ℝ)) ^ 3)) =
      wordCodeSwitchPoly false 0 3 (M : ℝ) := by
  induction M with
  | zero => simp [sw_f03]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, sw_f03, sw_f03]
    simp [thueMorse_vals]
    ring

private theorem switch_1_0 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 1), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((4 + (2 * u + 1) : ℕ) : ℝ)) ^ 0)) =
      (M : ℝ) * 0 :=
  sum_const_of_pointwise _ 0
    (fun t => by simp [Finset.sum_range_succ, thueMorse_vals]) M

private theorem switch_1_1 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 1), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((4 + (2 * u + 1) : ℕ) : ℝ)) ^ 1)) =
      (M : ℝ) * (-6) :=
  sum_const_of_pointwise _ (-6)
    (fun t => by simp [Finset.sum_range_succ, thueMorse_vals]; ring) M

private theorem switch_1_2 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 1), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((4 + (2 * u + 1) : ℕ) : ℝ)) ^ 2)) =
      wordCodeSwitchPoly false 1 2 (M : ℝ) := by
  induction M with
  | zero => simp [sw_f12]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, sw_f12, sw_f12]
    simp [Finset.sum_range_succ, thueMorse_vals]
    ring

private theorem switch_1_3 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 1), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((4 + (2 * u + 1) : ℕ) : ℝ)) ^ 3)) =
      wordCodeSwitchPoly false 1 3 (M : ℝ) := by
  induction M with
  | zero => simp [sw_f13]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, sw_f13, sw_f13]
    simp [Finset.sum_range_succ, thueMorse_vals]
    ring

private theorem switch_2_0 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 2), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((10 + (2 * u + 1) : ℕ) : ℝ)) ^ 0)) =
      (M : ℝ) * 0 :=
  sum_const_of_pointwise _ 0
    (fun t => by simp [Finset.sum_range_succ, thueMorse_vals]) M

private theorem switch_2_1 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 2), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((10 + (2 * u + 1) : ℕ) : ℝ)) ^ 1)) =
      (M : ℝ) * 0 :=
  sum_const_of_pointwise _ 0
    (fun t => by simp [Finset.sum_range_succ, thueMorse_vals]; ring) M

private theorem switch_2_2 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 2), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((10 + (2 * u + 1) : ℕ) : ℝ)) ^ 2)) =
      (M : ℝ) * 48 :=
  sum_const_of_pointwise _ 48
    (fun t => by simp [Finset.sum_range_succ, thueMorse_vals]; ring) M

private theorem switch_2_3 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 2), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((10 + (2 * u + 1) : ℕ) : ℝ)) ^ 3)) =
      wordCodeSwitchPoly false 2 3 (M : ℝ) := by
  induction M with
  | zero => simp [sw_f23]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, sw_f23, sw_f23]
    simp [Finset.sum_range_succ, thueMorse_vals]
    ring

private theorem switch_3_0 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 3), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((20 + (2 * u + 1) : ℕ) : ℝ)) ^ 0)) =
      (M : ℝ) * 0 :=
  sum_const_of_pointwise _ 0
    (fun t => by simp [Finset.sum_range_succ, thueMorse_vals]) M

private theorem switch_3_1 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 3), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((20 + (2 * u + 1) : ℕ) : ℝ)) ^ 1)) =
      (M : ℝ) * 0 :=
  sum_const_of_pointwise _ 0
    (fun t => by simp [Finset.sum_range_succ, thueMorse_vals]; ring) M

private theorem switch_3_2 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 3), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((20 + (2 * u + 1) : ℕ) : ℝ)) ^ 2)) =
      (M : ℝ) * 0 :=
  sum_const_of_pointwise _ 0
    (fun t => by simp [Finset.sum_range_succ, thueMorse_vals]; ring) M

private theorem switch_3_3 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 3), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((20 + (2 * u + 1) : ℕ) : ℝ)) ^ 3)) =
      (M : ℝ) * (-1152) :=
  sum_const_of_pointwise _ (-1152)
    (fun t => by simp [Finset.sum_range_succ, thueMorse_vals]; ring) M

private theorem switch_4_0 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 0), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((38 + (2 * u + 1) : ℕ) : ℝ)) ^ 0)) =
      (M : ℝ) * 3 :=
  sum_const_of_pointwise _ 3
    (fun t => by simp [thueMorse_vals]) M

private theorem switch_4_1 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 0), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((38 + (2 * u + 1) : ℕ) : ℝ)) ^ 1)) =
      wordCodeSwitchPoly true 0 1 (M : ℝ) := by
  induction M with
  | zero => simp [sw_t01]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, sw_t01, sw_t01]
    simp [thueMorse_vals]
    ring

private theorem switch_4_2 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 0), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((38 + (2 * u + 1) : ℕ) : ℝ)) ^ 2)) =
      wordCodeSwitchPoly true 0 2 (M : ℝ) := by
  induction M with
  | zero => simp [sw_t02]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, sw_t02, sw_t02]
    simp [thueMorse_vals]
    ring

private theorem switch_4_3 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 0), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((38 + (2 * u + 1) : ℕ) : ℝ)) ^ 3)) =
      wordCodeSwitchPoly true 0 3 (M : ℝ) := by
  induction M with
  | zero => simp [sw_t03]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, sw_t03, sw_t03]
    simp [thueMorse_vals]
    ring

private theorem switch_5_0 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 1), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((42 + (2 * u + 1) : ℕ) : ℝ)) ^ 0)) =
      (M : ℝ) * 0 :=
  sum_const_of_pointwise _ 0
    (fun t => by simp [Finset.sum_range_succ, thueMorse_vals]) M

private theorem switch_5_1 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 1), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((42 + (2 * u + 1) : ℕ) : ℝ)) ^ 1)) =
      (M : ℝ) * (-6) :=
  sum_const_of_pointwise _ (-6)
    (fun t => by simp [Finset.sum_range_succ, thueMorse_vals]; ring) M

private theorem switch_5_2 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 1), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((42 + (2 * u + 1) : ℕ) : ℝ)) ^ 2)) =
      wordCodeSwitchPoly true 1 2 (M : ℝ) := by
  induction M with
  | zero => simp [sw_t12]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, sw_t12, sw_t12]
    simp [Finset.sum_range_succ, thueMorse_vals]
    ring

private theorem switch_5_3 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 1), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((42 + (2 * u + 1) : ℕ) : ℝ)) ^ 3)) =
      wordCodeSwitchPoly true 1 3 (M : ℝ) := by
  induction M with
  | zero => simp [sw_t13]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, sw_t13, sw_t13]
    simp [Finset.sum_range_succ, thueMorse_vals]
    ring

private theorem switch_6_0 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 2), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((48 + (2 * u + 1) : ℕ) : ℝ)) ^ 0)) =
      (M : ℝ) * 0 :=
  sum_const_of_pointwise _ 0
    (fun t => by simp [Finset.sum_range_succ, thueMorse_vals]) M

private theorem switch_6_1 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 2), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((48 + (2 * u + 1) : ℕ) : ℝ)) ^ 1)) =
      (M : ℝ) * 0 :=
  sum_const_of_pointwise _ 0
    (fun t => by simp [Finset.sum_range_succ, thueMorse_vals]; ring) M

private theorem switch_6_2 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 2), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((48 + (2 * u + 1) : ℕ) : ℝ)) ^ 2)) =
      (M : ℝ) * 48 :=
  sum_const_of_pointwise _ 48
    (fun t => by simp [Finset.sum_range_succ, thueMorse_vals]; ring) M

private theorem switch_6_3 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 2), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((48 + (2 * u + 1) : ℕ) : ℝ)) ^ 3)) =
      wordCodeSwitchPoly true 2 3 (M : ℝ) := by
  induction M with
  | zero => simp [sw_t23]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, sw_t23, sw_t23]
    simp [Finset.sum_range_succ, thueMorse_vals]
    ring

private theorem switch_7_0 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 3), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((58 + (2 * u + 1) : ℕ) : ℝ)) ^ 0)) =
      (M : ℝ) * 0 :=
  sum_const_of_pointwise _ 0
    (fun t => by simp [Finset.sum_range_succ, thueMorse_vals]) M

private theorem switch_7_1 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 3), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((58 + (2 * u + 1) : ℕ) : ℝ)) ^ 1)) =
      (M : ℝ) * 0 :=
  sum_const_of_pointwise _ 0
    (fun t => by simp [Finset.sum_range_succ, thueMorse_vals]; ring) M

private theorem switch_7_2 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 3), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((58 + (2 * u + 1) : ℕ) : ℝ)) ^ 2)) =
      (M : ℝ) * 0 :=
  sum_const_of_pointwise _ 0
    (fun t => by simp [Finset.sum_range_succ, thueMorse_vals]; ring) M

private theorem switch_7_3 (M : ℕ) :
    ∑ t ∈ range M, (∑ u ∈ range (2 ^ 3), (if thueMorseBool u then (-1 : ℝ) else 1) *
      (3 * (76 * (t : ℝ) + ((58 + (2 * u + 1) : ℕ) : ℝ)) ^ 3)) =
      (M : ℝ) * (-1152) :=
  sum_const_of_pointwise _ (-1152)
    (fun t => by simp [Finset.sum_range_succ, thueMorse_vals]; ring) M

/-! ### Coordinates of the word readings -/

private theorem coord_2_0 (m : Fin 9 → ℕ) (hm : ∀ i, 0 < m i) :
    ((wordMoment (encodeWord m) 2 0 : ℕ) : ℝ) =
      wordCodeOffPoly false 0 (∑ i, (m i : ℝ)) + 3 * (m 0 : ℝ) := by
  rw [moment_two m hm 0, baseline_2_0 (∑ i, m i), switch_0_0 (m 0), switch_1_0 (m 1),
    switch_2_0 (m 2), switch_3_0 (m 3)]
  push_cast
  ring

private theorem coord_2_1 (m : Fin 9 → ℕ) (hm : ∀ i, 0 < m i) :
    ((wordMoment (encodeWord m) 2 1 : ℕ) : ℝ) =
      wordCodeOffPoly false 1 (∑ i, (m i : ℝ)) + wordCodeSwitchPoly false 0 1 (m 0 : ℝ) +
        (-6) * (m 1 : ℝ) := by
  rw [moment_two m hm 1, baseline_2_1 (∑ i, m i), switch_0_1 (m 0), switch_1_1 (m 1),
    switch_2_1 (m 2), switch_3_1 (m 3)]
  push_cast
  ring

private theorem coord_2_2 (m : Fin 9 → ℕ) (hm : ∀ i, 0 < m i) :
    ((wordMoment (encodeWord m) 2 2 : ℕ) : ℝ) =
      wordCodeOffPoly false 2 (∑ i, (m i : ℝ)) + wordCodeSwitchPoly false 0 2 (m 0 : ℝ) +
        wordCodeSwitchPoly false 1 2 (m 1 : ℝ) + 48 * (m 2 : ℝ) := by
  rw [moment_two m hm 2, baseline_2_2 (∑ i, m i), switch_0_2 (m 0), switch_1_2 (m 1),
    switch_2_2 (m 2), switch_3_2 (m 3)]
  push_cast
  ring

private theorem coord_2_3 (m : Fin 9 → ℕ) (hm : ∀ i, 0 < m i) :
    ((wordMoment (encodeWord m) 2 3 : ℕ) : ℝ) =
      wordCodeOffPoly false 3 (∑ i, (m i : ℝ)) + wordCodeSwitchPoly false 0 3 (m 0 : ℝ) +
        wordCodeSwitchPoly false 1 3 (m 1 : ℝ) + wordCodeSwitchPoly false 2 3 (m 2 : ℝ) +
        (-1152) * (m 3 : ℝ) := by
  rw [moment_two m hm 3, baseline_2_3 (∑ i, m i), switch_0_3 (m 0), switch_1_3 (m 1),
    switch_2_3 (m 2), switch_3_3 (m 3)]
  push_cast
  ring

private theorem coord_3_0 (m : Fin 9 → ℕ) (hm : ∀ i, 0 < m i) :
    ((wordMoment (encodeWord m) 3 0 : ℕ) : ℝ) =
      wordCodeOffPoly true 0 (∑ i, (m i : ℝ)) + 3 * (m 4 : ℝ) := by
  have h := moment_three m hm 0
  rw [baseline_3_0 (∑ i, m i), switch_4_0 (m 4), switch_5_0 (m 5), switch_6_0 (m 6),
    switch_7_0 (m 7)] at h
  push_cast at h ⊢
  linear_combination h

private theorem coord_3_1 (m : Fin 9 → ℕ) (hm : ∀ i, 0 < m i) :
    ((wordMoment (encodeWord m) 3 1 : ℕ) : ℝ) =
      wordCodeOffPoly true 1 (∑ i, (m i : ℝ)) + wordCodeSwitchPoly true 0 1 (m 4 : ℝ) +
        (-6) * (m 5 : ℝ) := by
  have h := moment_three m hm 1
  rw [baseline_3_1 (∑ i, m i), switch_4_1 (m 4), switch_5_1 (m 5), switch_6_1 (m 6),
    switch_7_1 (m 7)] at h
  push_cast at h ⊢
  linear_combination h

private theorem coord_3_2 (m : Fin 9 → ℕ) (hm : ∀ i, 0 < m i) :
    ((wordMoment (encodeWord m) 3 2 : ℕ) : ℝ) =
      wordCodeOffPoly true 2 (∑ i, (m i : ℝ)) + wordCodeSwitchPoly true 0 2 (m 4 : ℝ) +
        wordCodeSwitchPoly true 1 2 (m 5 : ℝ) + 48 * (m 6 : ℝ) := by
  have h := moment_three m hm 2
  rw [baseline_3_2 (∑ i, m i), switch_4_2 (m 4), switch_5_2 (m 5), switch_6_2 (m 6),
    switch_7_2 (m 7)] at h
  push_cast at h ⊢
  linear_combination h

private theorem coord_3_3 (m : Fin 9 → ℕ) (hm : ∀ i, 0 < m i) :
    ((wordMoment (encodeWord m) 3 3 : ℕ) : ℝ) =
      wordCodeOffPoly true 3 (∑ i, (m i : ℝ)) + wordCodeSwitchPoly true 0 3 (m 4 : ℝ) +
        wordCodeSwitchPoly true 1 3 (m 5 : ℝ) + wordCodeSwitchPoly true 2 3 (m 6 : ℝ) +
        (-1152) * (m 7 : ℝ) := by
  have h := moment_three m hm 3
  rw [baseline_3_3 (∑ i, m i), switch_4_3 (m 4), switch_5_3 (m 5), switch_6_3 (m 6),
    switch_7_3 (m 7)] at h
  push_cast at h ⊢
  linear_combination h

/-- **Forward word readings agree with `wordCodeEncode`.** For every tuple `m : Fin 9 → ℕ` with
positive entries, `encodeWord m` has length `76 * ∑ i, m i` and readings `wordCodeEncode m`. -/
theorem wordReadings_encodeWord {m : Fin 9 → ℕ} (hm : ∀ i, 0 < m i) :
    wordReadings (encodeWord m) = wordCodeEncode (fun i => (m i : ℝ)) := by
  funext i
  fin_cases i
  · change ((76 * ∑ i, m i : ℕ) : ℝ) = 76 * ∑ i, (m i : ℝ)
    push_cast
    rfl
  · exact coord_2_0 m hm
  · exact coord_2_1 m hm
  · exact coord_2_2 m hm
  · exact coord_2_3 m hm
  · exact coord_3_0 m hm
  · exact coord_3_1 m hm
  · exact coord_3_2 m hm
  · exact coord_3_3 m hm

end Percolation.WordCode
