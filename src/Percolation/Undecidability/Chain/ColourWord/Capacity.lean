/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.ColourWord.CellIncrement

/-!
# The capacity of an ordered cell

See `GUIDE.md` §10. Neighbouring means bound the support in a cell. Tangents to the
two-point bound give the endpoint weight two and the interior weight three, without
dividing by a possibly small observed span.
-/

@[expose] public section

namespace Percolation.BondChain.ColourWord

open Finset WordCode

variable {k n : ℕ}

/-- Both allowances are strictly positive. -/
theorem span_pos (l : Fin k) : 0 < leftSpan l ∧ 0 < rightSpan l := by
  have hk := Nat.zero_lt_of_lt l.isLt
  unfold leftSpan rightSpan
  constructor <;> split <;> positivity

/-- The nearest allowable values at the two ends of a cell lie in the unit interval. -/
theorem span_bounds (l : Fin k) : 0 ≤ center l - leftSpan l ∧ center l + rightSpan l ≤ 1 := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt l.isLt)
  unfold leftSpan rightSpan center
  constructor
  · split
    · next h => rw [h, Nat.cast_zero]; field_simp; norm_num
    · next h =>
        have h1 : (1 : ℝ) ≤ l.val := by exact_mod_cast (Nat.pos_of_ne_zero h)
        field_simp
        linarith only [h1]
  · split
    · next h =>
        have h1 : (l.val : ℝ) + 1 = k := by exact_mod_cast h
        field_simp
        linarith only [h1]
    · next h =>
        have h1 : (l.val : ℝ) + 2 ≤ k := by exact_mod_cast (show l.val + 2 ≤ k by omega)
        field_simp
        linarith only [h1]

/-- Consecutive centers differ by exactly one full allowance. -/
theorem adjacent {l m : Fin k} (h : l.val + 1 = m.val) :
    center l + rightSpan l = center m ∧ center m - leftSpan m = center l := by
  rw [rightSpan, leftSpan, ite_eq_right (show l.val + 1 ≠ k by omega),
    ite_eq_right (show m.val ≠ 0 by omega)]
  unfold center
  rw [← h, Nat.cast_add, Nat.cast_one]
  constructor <;> ring

private theorem support {a : Fin k → Cell n} (ho : OrderedCells a) {e : ℝ} (he : 0 ≤ e)
    (hm : ∀ l i, |(a l).mean i - center l| ≤ e) (l : Fin k) (i : Fin 4) (p : Fin n) :
    (a l).v i p ∈ Set.Icc (center l - leftSpan l - e) (center l + rightSpan l + e) := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt l.isLt)
  constructor
  · by_cases h : l.val = 0
    · have hz : center l - leftSpan l = 0 := by
        rw [leftSpan, ite_eq_left h, center, h, Nat.cast_zero]
        field_simp
        ring
      rw [hz]
      exact (sub_le_self _ he).trans ((a l).mem i p).1
    · let r : Fin k := ⟨l.val - 1, by omega⟩
      have hr : r.val + 1 = l.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero h)
      rw [(adjacent hr).2]
      exact (sub_le_comm.mp (abs_sub_le_iff.mp (hm r i)).2).trans
        ((a r).avg_le fun q => ho r l (Fin.lt_def.mpr (by omega)) i q p)
  · by_cases h : l.val + 1 = k
    · have hz : center l + rightSpan l = 1 := by
        rw [rightSpan, ite_eq_left h, center]
        have hh : (l.val : ℝ) + 1 = k := by exact_mod_cast h
        field_simp
        linarith only [hh]
      rw [hz]
      exact ((a l).mem i p).2.trans (le_add_of_nonneg_right he)
    · let r : Fin k := ⟨l.val + 1, by omega⟩
      rw [(adjacent (l := l) (m := r) rfl).1]
      exact ((a r).le_avg (f := (a r).v i) fun q =>
        ho l r (Fin.lt_def.mpr (by simp [r])) i p q).trans
        (by change (a r).mean i ≤ _; linarith only [(abs_le.mp (hm r i)).2])

private theorem tangent {I A B m : ℝ} (hab : A < B) (hi : I * (B - A) ≤ (m - A) * (B - m))
    (t : ℝ) : I ≤ t ^ 2 * (m - A) + (1 - t) ^ 2 * (B - m) := by
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hab)
  linarith only [hi, sq_nonneg (t * (m - A) - (1 - t) * (B - m))]

/-- No channel can exceed its ideal capacity by more than twice the mean error. -/
theorem inc_le_capacity {a : Fin k → Cell n} (ho : OrderedCells a) (hk : 4 ≤ k)
    {e : ℝ} (hn : ∀ l, (a l).Near (center l) e) (l : Fin k) (i : Fin 4) :
    (a l).inc i ≤ capacity l + 2 * e := by
  have h := (a l).inc_interval i (support ho (hn l).nn (fun r => (hn r).means) l i)
  have ht := tangent (by linarith only [(span_pos l).1, (span_pos l).2, (hn l).nn]) h
  have hm := abs_le.mp ((hn l).means i)
  unfold capacity wordWeight
  by_cases h0 : l.val = 0
  · specialize ht (2 / 3)
    simp only [leftSpan, rightSpan, h0, show (0 : ℕ) + 1 ≠ k by omega, ite_true,
      ite_false, true_or, Nat.cast_ofNat] at ht ⊢
    simp only [div_eq_mul_inv] at ht ⊢
    norm_num at ht ⊢
    linarith only [ht, hm.1, hm.2, (hn l).nn]
  by_cases h1 : l.val + 1 = k
  · specialize ht (1 / 3)
    simp only [leftSpan, rightSpan, h0, h1, ite_true, ite_false, or_true, Nat.cast_ofNat] at ht ⊢
    simp only [div_eq_mul_inv] at ht ⊢
    norm_num at ht ⊢
    linarith only [ht, hm.1, hm.2, (hn l).nn]
  · specialize ht (1 / 2)
    simp only [leftSpan, rightSpan, h0, h1, ite_false, or_false, Nat.cast_ofNat] at ht ⊢
    simp only [div_eq_mul_inv] at ht ⊢
    norm_num at ht ⊢
    linarith only [ht, (hn l).nn]

/-- The total capacity, with the area of each diagonal square included. -/
theorem capacity_sum (hk : 4 ≤ k) :
    (∑ l : Fin k, capacity l) / (k : ℝ) ^ 2 = (1 / (k : ℝ)) ^ 2 / 2 - (1 / (k : ℝ)) ^ 3 / 3 := by
  let u : Fin k := ⟨0, by omega⟩
  let v : Fin k := ⟨k - 1, by omega⟩
  have he (l : Fin k) : (wordWeight k l.val : ℝ) =
      3 - (if l = u then 1 else 0) - (if l = v then 1 else 0) := by
    have h₀ : l = u ↔ l.val = 0 := Fin.ext_iff
    have h₁ : l = v ↔ l.val + 1 = k := by rw [Fin.ext_iff]; dsimp [v]; omega
    simp only [h₀, h₁, wordWeight]
    split_ifs <;> first | omega | norm_num
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  simp only [capacity, ← sum_div, he, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Fintype.sum_ite_eq']
  field_simp
  ring

end Percolation.BondChain.ColourWord
