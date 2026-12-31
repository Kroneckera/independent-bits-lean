/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Combinatorics.WordCode.Word
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# The triangular moment transform

The two four-coordinate branches are solved in increasing degree. Their sum and the
length determine the ninth coordinate. Both compositions are the identity.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open Finset

namespace Percolation.WordCode

/-- All-off block moment polynomials `P_{j, d}(L)` in the number of blocks `L`, over any ring `R`.
Here `j = false` stands for colour `2` and `j = true` stands for colour `3`. -/
def wordCodeOffPoly {R : Type*} [CommRing R] : Bool → Fin 4 → R → R
  | false, ⟨0, _⟩, L => 78 * L
  | false, ⟨1, _⟩, L => 669 * L + 2964 * L ^ 2
  | false, ⟨2, _⟩, L => -4439 * L + 50844 * L ^ 2 + 150176 * L ^ 3
  | false, ⟨3, _⟩, L => -455985 * L - 506046 * L ^ 2 + 3864144 * L ^ 3 + 8560032 * L ^ 4
  | true, ⟨0, _⟩, L => -1 + 78 * L
  | true, ⟨1, _⟩, L => -699 * L + 2964 * L ^ 2
  | true, ⟨2, _⟩, L => 3085 * L - 53124 * L ^ 2 + 150176 * L ^ 3
  | true, ⟨3, _⟩, L => 445869 * L + 351690 * L ^ 2 - 4037424 * L ^ 3 + 8560032 * L ^ 4

/-- Off-diagonal switch moment-sum polynomials `S_{j, r, d}(M)` for `r < d` (and `0` otherwise). -/
def wordCodeSwitchPoly {R : Type*} [CommRing R] : Bool → Fin 4 → Fin 4 → R → R
  | false, ⟨0, _⟩, ⟨1, _⟩, M => -111 * M + 114 * M ^ 2
  | false, ⟨0, _⟩, ⟨2, _⟩, M => 2663 * M - 8436 * M ^ 2 + 5776 * M ^ 3
  | false, ⟨0, _⟩, ⟨3, _⟩, M => 8325 * M + 303582 * M ^ 2 - 641136 * M ^ 3 + 329232 * M ^ 4
  | false, ⟨1, _⟩, ⟨2, _⟩, M => 384 * M - 456 * M ^ 2
  | false, ⟨1, _⟩, ⟨3, _⟩, M => -9774 * M + 43776 * M ^ 2 - 34656 * M ^ 3
  | false, ⟨2, _⟩, ⟨3, _⟩, M => -3456 * M + 5472 * M ^ 2
  | true, ⟨0, _⟩, ⟨1, _⟩, M => 3 * M + 114 * M ^ 2
  | true, ⟨0, _⟩, ⟨2, _⟩, M => -1441 * M + 228 * M ^ 2 + 5776 * M ^ 3
  | true, ⟨0, _⟩, ⟨3, _⟩, M => -4329 * M - 164274 * M ^ 2 + 17328 * M ^ 3 + 329232 * M ^ 4
  | true, ⟨1, _⟩, ⟨2, _⟩, M => -72 * M - 456 * M ^ 2
  | true, ⟨1, _⟩, ⟨3, _⟩, M => 8010 * M - 8208 * M ^ 2 - 34656 * M ^ 3
  | true, ⟨2, _⟩, ⟨3, _⟩, M => 2016 * M + 5472 * M ^ 2
  | _, _, _, _ => 0

/-- The forward polynomial map `E : ℝ^9 → ℝ^9` sending a tuple `m` (with `L = ∑ i, m i`) to its
length and eight moments. -/
def wordCodeEncode (m : Fin 9 → ℝ) : Fin 9 → ℝ :=
  let L := ∑ i, m i
  fun i =>
    match i with
    | ⟨0, _⟩ => 76 * L
    | ⟨1, _⟩ => wordCodeOffPoly false 0 L + 3 * m 0
    | ⟨2, _⟩ => wordCodeOffPoly false 1 L + wordCodeSwitchPoly false 0 1 (m 0) + (-6) * m 1
    | ⟨3, _⟩ => wordCodeOffPoly false 2 L + wordCodeSwitchPoly false 0 2 (m 0) +
        wordCodeSwitchPoly false 1 2 (m 1) + 48 * m 2
    | ⟨4, _⟩ => wordCodeOffPoly false 3 L + wordCodeSwitchPoly false 0 3 (m 0) +
        wordCodeSwitchPoly false 1 3 (m 1) + wordCodeSwitchPoly false 2 3 (m 2) + (-1152) * m 3
    | ⟨5, _⟩ => wordCodeOffPoly true 0 L + 3 * m 4
    | ⟨6, _⟩ => wordCodeOffPoly true 1 L + wordCodeSwitchPoly true 0 1 (m 4) + (-6) * m 5
    | ⟨7, _⟩ => wordCodeOffPoly true 2 L + wordCodeSwitchPoly true 0 2 (m 4) +
        wordCodeSwitchPoly true 1 2 (m 5) + 48 * m 6
    | ⟨8, _⟩ => wordCodeOffPoly true 3 L + wordCodeSwitchPoly true 0 3 (m 4) +
        wordCodeSwitchPoly true 1 3 (m 5) + wordCodeSwitchPoly true 2 3 (m 6) + (-1152) * m 7

/-- Helper decoding the four coordinates for colour `j` (`false` = 2, `true` = 3) triangularly from
`L = z 0 / 76` and the four colour moments `y₀, y₁, y₂, y₃`. -/
noncomputable def wordCodeDecodeBranch (j : Bool) (L y0 y1 y2 y3 : ℝ) : Fin 4 → ℝ :=
  let m0 := (y0 - wordCodeOffPoly j 0 L) / 3
  let m1 := (y1 - wordCodeOffPoly j 1 L - wordCodeSwitchPoly j 0 1 m0) / (-6)
  let m2 := (y2 - wordCodeOffPoly j 2 L - wordCodeSwitchPoly j 0 2 m0 -
    wordCodeSwitchPoly j 1 2 m1) / 48
  let m3 := (y3 - wordCodeOffPoly j 3 L - wordCodeSwitchPoly j 0 3 m0 -
    wordCodeSwitchPoly j 1 3 m1 - wordCodeSwitchPoly j 2 3 m2) / (-1152)
  ![m0, m1, m2, m3]

/-- The inverse polynomial map `F : ℝ^9 → ℝ^9` decoding length and eight moments back to the nine
tuple coordinates. -/
noncomputable def wordCodeDecode (z : Fin 9 → ℝ) : Fin 9 → ℝ :=
  let L := z 0 / 76
  let b2 := wordCodeDecodeBranch false L (z 1) (z 2) (z 3) (z 4)
  let b3 := wordCodeDecodeBranch true L (z 5) (z 6) (z 7) (z 8)
  ![b2 0, b2 1, b2 2, b2 3, b3 0, b3 1, b3 2, b3 3,
    L - (b2 0 + b2 1 + b2 2 + b2 3 + b3 0 + b3 1 + b3 2 + b3 3)]

/-- The sum of the nine decoded coordinates is `z 0 / 76`. -/
theorem sum_wordCodeDecode (z : Fin 9 → ℝ) : ∑ i, wordCodeDecode z i = z 0 / 76 := by
  simp only [Fin.sum_univ_succ, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    wordCodeDecode, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

/-- `F (E m) = m` for every real 9-tuple `m`. -/
theorem wordCodeDecode_encode (m : Fin 9 → ℝ) : wordCodeDecode (wordCodeEncode m) = m := by
  have hL : wordCodeEncode m 0 / 76 = ∑ i, m i := by
    simp only [wordCodeEncode]
    ring
  have hsum : ∑ i, m i = m 0 + m 1 + m 2 + m 3 + m 4 + m 5 + m 6 + m 7 + m 8 := by
    simp [Fin.sum_univ_succ, add_assoc]
  have hb (j : Bool) (x0 x1 x2 x3 L : ℝ) :
      wordCodeDecodeBranch j L
        (wordCodeOffPoly j 0 L + 3 * x0)
        (wordCodeOffPoly j 1 L + wordCodeSwitchPoly j 0 1 x0 + (-6) * x1)
        (wordCodeOffPoly j 2 L + wordCodeSwitchPoly j 0 2 x0 +
          wordCodeSwitchPoly j 1 2 x1 + 48 * x2)
        (wordCodeOffPoly j 3 L + wordCodeSwitchPoly j 0 3 x0 +
          wordCodeSwitchPoly j 1 3 x1 + wordCodeSwitchPoly j 2 3 x2 + (-1152) * x3) =
      ![x0, x1, x2, x3] := by
    have hm0 : (wordCodeOffPoly j 0 L + 3 * x0 - wordCodeOffPoly j 0 L) / 3 = x0 := by ring
    have hm1 : (wordCodeOffPoly j 1 L + wordCodeSwitchPoly j 0 1 x0 + (-6) * x1 -
        wordCodeOffPoly j 1 L - wordCodeSwitchPoly j 0 1 x0) / (-6) = x1 := by ring
    have hm2 : (wordCodeOffPoly j 2 L + wordCodeSwitchPoly j 0 2 x0 +
        wordCodeSwitchPoly j 1 2 x1 + 48 * x2 - wordCodeOffPoly j 2 L -
        wordCodeSwitchPoly j 0 2 x0 - wordCodeSwitchPoly j 1 2 x1) / 48 = x2 := by ring
    have hm3 : (wordCodeOffPoly j 3 L + wordCodeSwitchPoly j 0 3 x0 +
        wordCodeSwitchPoly j 1 3 x1 + wordCodeSwitchPoly j 2 3 x2 + (-1152) * x3 -
        wordCodeOffPoly j 3 L - wordCodeSwitchPoly j 0 3 x0 - wordCodeSwitchPoly j 1 3 x1 -
        wordCodeSwitchPoly j 2 3 x2) / (-1152) = x3 := by ring
    unfold wordCodeDecodeBranch
    simp only [hm0, hm1, hm2, hm3]
  have hdec : wordCodeDecode (wordCodeEncode m) =
      ![m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7,
        (∑ i, m i) - (m 0 + m 1 + m 2 + m 3 + m 4 + m 5 + m 6 + m 7)] := by
    unfold wordCodeDecode
    rw [hL]
    change ![wordCodeDecodeBranch false (∑ i, m i) (wordCodeEncode m 1) (wordCodeEncode m 2)
        (wordCodeEncode m 3) (wordCodeEncode m 4) 0, _, _, _, _, _, _, _, _] = _
    simp only [wordCodeEncode, hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hdec]
  ext i
  fin_cases i <;> simp [hsum]

/-- `E (F z) = z` for every real 9-tuple `z`. -/
theorem wordCodeEncode_decode (z : Fin 9 → ℝ) : wordCodeEncode (wordCodeDecode z) = z := by
  have hsum : ∑ i, wordCodeDecode z i = z 0 / 76 := sum_wordCodeDecode z
  have hb (j : Bool) (L y0 y1 y2 y3 : ℝ) :
      let b := wordCodeDecodeBranch j L y0 y1 y2 y3
      wordCodeOffPoly j 0 L + 3 * b 0 = y0 ∧
      wordCodeOffPoly j 1 L + wordCodeSwitchPoly j 0 1 (b 0) + (-6) * b 1 = y1 ∧
      wordCodeOffPoly j 2 L + wordCodeSwitchPoly j 0 2 (b 0) +
        wordCodeSwitchPoly j 1 2 (b 1) + 48 * b 2 = y2 ∧
      wordCodeOffPoly j 3 L + wordCodeSwitchPoly j 0 3 (b 0) +
        wordCodeSwitchPoly j 1 3 (b 1) + wordCodeSwitchPoly j 2 3 (b 2) + (-1152) * b 3 = y3 := by
    dsimp only [wordCodeDecodeBranch, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨by ring, by ring, by ring, by ring⟩
  ext i
  fin_cases i
  · change wordCodeEncode (wordCodeDecode z) 0 = z 0
    simp only [wordCodeEncode, hsum]
    ring
  · change wordCodeEncode (wordCodeDecode z) 1 = z 1
    simp only [wordCodeEncode, hsum]; simpa [wordCodeDecode] using
      (hb false (z 0 / 76) (z 1) (z 2) (z 3) (z 4)).1
  · change wordCodeEncode (wordCodeDecode z) 2 = z 2
    simp only [wordCodeEncode, hsum]; simpa [wordCodeDecode] using
      (hb false (z 0 / 76) (z 1) (z 2) (z 3) (z 4)).2.1
  · change wordCodeEncode (wordCodeDecode z) 3 = z 3
    simp only [wordCodeEncode, hsum]; simpa [wordCodeDecode] using
      (hb false (z 0 / 76) (z 1) (z 2) (z 3) (z 4)).2.2.1
  · change wordCodeEncode (wordCodeDecode z) 4 = z 4
    simp only [wordCodeEncode, hsum]; simpa [wordCodeDecode] using
      (hb false (z 0 / 76) (z 1) (z 2) (z 3) (z 4)).2.2.2
  · change wordCodeEncode (wordCodeDecode z) 5 = z 5
    simp only [wordCodeEncode, hsum]; simpa [wordCodeDecode] using
      (hb true (z 0 / 76) (z 5) (z 6) (z 7) (z 8)).1
  · change wordCodeEncode (wordCodeDecode z) 6 = z 6
    simp only [wordCodeEncode, hsum]; simpa [wordCodeDecode] using
      (hb true (z 0 / 76) (z 5) (z 6) (z 7) (z 8)).2.1
  · change wordCodeEncode (wordCodeDecode z) 7 = z 7
    simp only [wordCodeEncode, hsum]; simpa [wordCodeDecode] using
      (hb true (z 0 / 76) (z 5) (z 6) (z 7) (z 8)).2.2.1
  · change wordCodeEncode (wordCodeDecode z) 8 = z 8
    simp only [wordCodeEncode, hsum]; simpa [wordCodeDecode] using
      (hb true (z 0 / 76) (z 5) (z 6) (z 7) (z 8)).2.2.2

end Percolation.WordCode
