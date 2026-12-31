/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Reading and encoding three-colour words

Each block consists of eight slots; the relative parity of a cell controls which colours it
can carry. A slot ends in colour four and the next starts in colour two or three.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open Finset

namespace Percolation.WordCode

/-! ### Words, properness, and readings -/

/-- A word over the three-colour alphabet `{2, 3, 4}`. -/
def IsColourWord {k : ℕ} (w : Fin k → ℕ) : Prop :=
  ∀ l, w l = 2 ∨ w l = 3 ∨ w l = 4

/-- A colour word is *proper* if consecutive letters are distinct. -/
def IsProperWord {k : ℕ} (w : Fin k → ℕ) : Prop :=
  IsColourWord w ∧ ∀ l : ℕ, (h : l + 1 < k) → w ⟨l, by omega⟩ ≠ w ⟨l + 1, h⟩

/-- Endpoint weight `2` at `l = 0` or `l = k - 1`, and `3` at interior indices. -/
def wordWeight (k l : ℕ) : ℕ :=
  if l = 0 ∨ l + 1 = k then 2 else 3

/-- Weighted moment of order `r` for colour `j` in the word `w`. -/
def wordMoment {k : ℕ} (w : Fin k → ℕ) (j r : ℕ) : ℕ :=
  ∑ l : Fin k, if w l = j then wordWeight k l * (l : ℕ) ^ r else 0

/-- The nine natural-number readings of a word `w`: length `k` followed by the eight moments
`(j, r)` for `j ∈ {2, 3}`, `0 ≤ r ≤ 3` in lexicographic order. -/
def wordReadingsNat {k : ℕ} (w : Fin k → ℕ) : Fin 9 → ℕ
  | ⟨0, _⟩ => k
  | ⟨1, _⟩ => wordMoment w 2 0
  | ⟨2, _⟩ => wordMoment w 2 1
  | ⟨3, _⟩ => wordMoment w 2 2
  | ⟨4, _⟩ => wordMoment w 2 3
  | ⟨5, _⟩ => wordMoment w 3 0
  | ⟨6, _⟩ => wordMoment w 3 1
  | ⟨7, _⟩ => wordMoment w 3 2
  | ⟨8, _⟩ => wordMoment w 3 3

/-- The nine readings of a word `w`, as real numbers. -/
def wordReadings {k : ℕ} (w : Fin k → ℕ) (i : Fin 9) : ℝ :=
  (wordReadingsNat w i : ℝ)

/-! ### Proper blocks of length `76` with eight Thue–Morse switches -/

/-- Parity of the number of `1`-bits in the binary expansion of `u` (`true` for odd). -/
def thueMorseBool : ℕ → Bool
  | 0 => false
  | n + 1 => xor ((n + 1) % 2 == 1) (thueMorseBool ((n + 1) / 2))

/-- Letter at local index `pos` inside slot `(j, r)` (`j ∈ {2, 3}`, `r ≤ 3`) with switch `on`. -/
def slotCell (j r : ℕ) (on : Bool) (pos : ℕ) : ℕ :=
  if pos = 0 then 5 - j
  else if pos = 2 ^ (r + 1) + 1 then 4
  else if pos % 2 = 1 then
    if xor on (thueMorseBool (pos / 2)) then j else 4
  else 5 - j

/-- Index of the slot containing a given position. -/
def slotIndex (v : ℕ) : Fin 8 :=
  if v < 4 then 0 else if v < 10 then 1 else if v < 20 then 2 else if v < 38 then 3
  else if v < 42 then 4 else if v < 48 then 5 else if v < 58 then 6 else 7

/-- Start offsets of the eight slots. -/
def slotStart : Fin 8 → ℕ := ![0, 4, 10, 20, 38, 42, 48, 58]

/-- The first four slots code colour two, the rest colour three. -/
def slotColour (i : Fin 8) : ℕ := 2 + i.val / 4

/-- The four orders occur once for each colour. -/
def slotOrder (i : Fin 8) : ℕ := i.val % 4

/-- The letter at a given position in a block. -/
def blockCell (sw : Fin 8 → Bool) (v : ℕ) : ℕ :=
  let i := slotIndex v
  slotCell (slotColour i) (slotOrder i) (sw i) (v - slotStart i)

/-- The encoded word of length `76 * ∑ i, m i` for a tuple `m : Fin 9 → ℕ`. In block `t`,
slot `s : Fin 8` is switched on iff `t < m s.castSucc`. -/
def encodeWord (m : Fin 9 → ℕ) (l : Fin (76 * ∑ i, m i)) : ℕ :=
  blockCell (fun s : Fin 8 => decide ((l : ℕ) / 76 < m s.castSucc)) ((l : ℕ) % 76)

/-- Even positions of a slot carry the colour `5 - j`. -/
theorem slotCell_even (j r : ℕ) (b : Bool) {p : ℕ} (he : p % 2 = 0) :
    slotCell j r b p = 5 - j := by
  have h2 : (2 : ℕ) ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
  unfold slotCell
  rw [h2]
  split_ifs <;> omega

/-- Odd positions before the last position of a slot carry `j` or `4`, by the switch. -/
theorem slotCell_odd (j r : ℕ) (b : Bool) {p : ℕ} (hp : p < 2 * 2 ^ r + 1)
    (ho : p % 2 = 1) :
    slotCell j r b p = if xor b (thueMorseBool (p / 2)) then j else 4 := by
  have h2 : (2 : ℕ) ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
  unfold slotCell
  rw [h2, ite_eq_right (show ¬(p = 0) by omega), ite_eq_right (show ¬(p = 2 * 2 ^ r + 1) by omega),
    ite_eq_left ho]

/-- The last position `2 * 2 ^ r + 1` of a slot carries the colour `4`. -/
theorem slotCell_last (j r : ℕ) (b : Bool) : slotCell j r b (2 * 2 ^ r + 1) = 4 := by
  have h2 : (2 : ℕ) ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
  rw [← h2]
  simp [slotCell]

/-- Every index in a slot points back to that slot. -/
theorem slotIndex_start_add (i : Fin 8) (p : ℕ) (hp : p < 2 * 2 ^ slotOrder i + 2) :
    slotIndex (slotStart i + p) = i := by
  have key : ∀ i : Fin 8, ∀ p < 18, p < 2 * 2 ^ (i.val % 4) + 2 →
      slotIndex (slotStart i + p) = i := by decide
  have ho : slotOrder i ≤ 3 := by unfold slotOrder; omega
  have h8 : 2 ^ slotOrder i ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) ho
  have hp18 : p < 18 := by norm_num at h8; omega
  exact key i p hp18 hp

/-- A slot contributes its own cells at its indicated offset. -/
theorem blockCell_start_add (i : Fin 8) (sw : Fin 8 → Bool) (p : ℕ)
    (hp : p < 2 * 2 ^ slotOrder i + 2) :
    blockCell sw (slotStart i + p) = slotCell (slotColour i) (slotOrder i) (sw i) p := by
  simp only [blockCell, slotIndex_start_add i p hp, Nat.add_sub_cancel_left]

/-- Only the two coded colours name slots. -/
theorem slotColour_cases (i : Fin 8) : slotColour i = 2 ∨ slotColour i = 3 := by
  have key : ∀ i : Fin 8, slotColour i = 2 ∨ slotColour i = 3 := by decide
  exact key i

/-- The two possible letters at an odd position of a slot. -/
theorem slotCell_odd_mem (j r : ℕ) (b : Bool) {p : ℕ} (hp : p % 2 = 1) :
    slotCell j r b p = j ∨ slotCell j r b p = 4 := by
  unfold slotCell
  split_ifs <;> omega

/-- At consecutive positions in the same slot the colours are distinct. -/
theorem slotCell_ne_succ {j : ℕ} (hj : j = 2 ∨ j = 3) (r : ℕ) (b : Bool) (p : ℕ) :
    slotCell j r b p ≠ slotCell j r b (p + 1) := by
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · rw [slotCell_even j r b hp]
    rcases slotCell_odd_mem j r b (p := p + 1) (by omega) with h | h <;> rw [h] <;> omega
  · rw [slotCell_even j r b (p := p + 1) (by omega)]
    rcases slotCell_odd_mem j r b hp with h | h <;> rw [h] <;> omega

/-- Each consecutive pair either lies in one slot or straddles a slot boundary. -/
theorem slotIndex_step (v : ℕ) (hv : v < 75) :
    let i := slotIndex v
    let j := slotIndex (v + 1)
    (i = j ∧ slotStart i ≤ v) ∨
      (v - slotStart i = 2 * 2 ^ slotOrder i + 1 ∧ v + 1 = slotStart j) := by
  have key : ∀ w < 75, (slotIndex w = slotIndex (w + 1) ∧ slotStart (slotIndex w) ≤ w) ∨
      (w - slotStart (slotIndex w) = 2 * 2 ^ slotOrder (slotIndex w) + 1 ∧
        w + 1 = slotStart (slotIndex (w + 1))) := by decide
  exact key v hv

/-- Only letters in the alphabet occur in any slot. -/
theorem slotCell_mem {j : ℕ} (hj : j = 2 ∨ j = 3) (r : ℕ) (b : Bool) (p : ℕ) :
    slotCell j r b p = 2 ∨ slotCell j r b p = 3 ∨ slotCell j r b p = 4 := by
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · rw [slotCell_even j r b hp]; omega
  · rcases slotCell_odd_mem j r b hp with h | h <;> rw [h] <;> omega

/-- Every block cell is in `{2, 3, 4}`, first cell is `3`, last cell is `4`, and adjacent cells
within a block are distinct. -/
theorem blockCell_proper (sw : Fin 8 → Bool) :
    (∀ v < 76, blockCell sw v = 2 ∨ blockCell sw v = 3 ∨ blockCell sw v = 4) ∧
    blockCell sw 0 = 3 ∧ blockCell sw 75 = 4 ∧
    ∀ v < 75, blockCell sw v ≠ blockCell sw (v + 1) := by
  refine ⟨fun v _ => slotCell_mem (slotColour_cases _) _ _ _, ?_, ?_, fun v hv => ?_⟩
  · exact slotCell_even 2 0 (sw 0) (p := 0) (by decide)
  · exact slotCell_last 3 3 (sw 7)
  · simp only [blockCell]
    rcases slotIndex_step v hv with ⟨he, hs⟩ | ⟨he, hs⟩
    · rw [← he, show v + 1 - slotStart (slotIndex v) =
          v - slotStart (slotIndex v) + 1 by omega]
      exact slotCell_ne_succ (slotColour_cases _) _ _ _
    · rw [he, slotCell_last, show v + 1 - slotStart (slotIndex (v + 1)) = 0 from
        Nat.sub_eq_zero_of_le hs.le, slotCell_even _ _ _ (by decide)]
      have hc := slotColour_cases (slotIndex (v + 1))
      rcases hc with hc | hc <;> rw [hc] <;> decide

/-- For any tuple `m : Fin 9 → ℕ`, the encoded word `encodeWord m` is proper. -/
theorem isProperWord_encodeWord (m : Fin 9 → ℕ) : IsProperWord (encodeWord m) := by
  refine ⟨fun l => (blockCell_proper _).1 _ (Nat.mod_lt _ (by omega)), fun l hl => ?_⟩
  simp only [encodeWord]
  by_cases hmod : l % 76 < 75
  · have hq : (l + 1) / 76 = l / 76 := by omega
    have hr : (l + 1) % 76 = l % 76 + 1 := by omega
    rw [hq, hr]
    exact (blockCell_proper _).2.2.2 _ hmod
  · have hr0 : l % 76 = 75 := by omega
    have hr1 : (l + 1) % 76 = 0 := by omega
    rw [hr0, hr1, (blockCell_proper _).2.2.1, (blockCell_proper _).2.1]
    omega

end Percolation.WordCode
