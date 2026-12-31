/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Combinatorics.WordCode.ClosedForms
public import PosetLaws.Syntax.PolyList

/-!
# Integer decoder and shifts

A common positive denominator clears the two triangular branches. Integer shifts recover
every positive tuple while the decoder polynomials have degree at most eight.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open Finset PosetLaws

namespace Percolation.WordCode

/-! ### Factored common denominator `D = 2 ^ 16 * 3 ^ 8 * 19` (`= 8169652224`) and integer syntax -/

/-- Step-0 denominator `D₀ = 2 * 3 * 19 = 114`. -/
def wordCodeD0 : ℕ := 2 * 3 * 19

/-- Step-1 denominator `D₁ = 12 * D₀ = 1368`. -/
def wordCodeD1 : ℕ := 12 * wordCodeD0

/-- Step-2 denominator `D₂ = 144 * D₁ = 196992`. -/
def wordCodeD2 : ℕ := 144 * wordCodeD1

/-- Common denominator `D = 2 ^ 9 * 3 ^ 4 * D₂ = 2 ^ 16 * 3 ^ 8 * 19`, kept in
factored form. -/
@[no_expose] def wordCodeDenom : ℕ := 2 ^ 9 * 3 ^ 4 * wordCodeD2

/-- Factored form of `wordCodeDenom`. -/
theorem wordCodeDenom_eq_factors : wordCodeDenom = 2 ^ 16 * 3 ^ 8 * 19 := by
  unfold wordCodeDenom wordCodeD2 wordCodeD1 wordCodeD0
  ring

/-- `wordCodeDenom` is positive. -/
theorem wordCodeDenom_pos : 0 < wordCodeDenom := by
  rw [wordCodeDenom_eq_factors]
  positivity

attribute [irreducible] wordCodeDenom

/-- Triangular integer polynomial `A₀ = D₀ * F_{j, 0}` as syntax `PolyList (Fin 9)`. -/
def wordCodePoly0 (j : Bool) : PolyList (Fin 9) :=
  let v0 : Fin 9 := if j then 5 else 1
  let base := (PolyList.var v0).smul 38 ++ (PolyList.var 0).smul (-39)
  if j then base ++ PolyList.const 38 else base

/-- Triangular integer polynomial `A₁ = D₁ * F_{j, 1}` as syntax `PolyList (Fin 9)`. -/
def wordCodePoly1 (j : Bool) : PolyList (Fin 9) :=
  let v1 : Fin 9 := if j then 6 else 2
  let k := PolyList.var (0 : Fin 9)
  let A0 := wordCodePoly0 j
  let pTerm := if j then k.smul (-2097) ++ (k.pow 2).smul 117
    else k.smul 2007 ++ (k.pow 2).smul 117
  let sTerm := if j then A0.smul 6 ++ (A0.pow 2).smul 2
    else A0.smul (-222) ++ (A0.pow 2).smul 2
  (PolyList.var v1).smul (-228) ++ pTerm ++ sTerm

/-- Triangular integer polynomial `A₂ = D₂ * F_{j, 2}` as syntax `PolyList (Fin 9)`. -/
def wordCodePoly2 (j : Bool) : PolyList (Fin 9) :=
  let v2 : Fin 9 := if j then 7 else 3
  let k := PolyList.var (0 : Fin 9)
  let A0 := wordCodePoly0 j
  let A1 := wordCodePoly1 j
  let pTerm := if j then
      k.smul (-166590) ++ (k.pow 2).smul 37746 ++ (k.pow 3).smul (-1404)
    else
      k.smul 239706 ++ (k.pow 2).smul (-36126) ++ (k.pow 3).smul (-1404)
  let s0Term := if j then
      A0.smul 51876 ++ (A0.pow 2).smul (-72) ++ (A0.pow 3).smul (-16)
    else
      A0.smul (-95868) ++ (A0.pow 2).smul 2664 ++ (A0.pow 3).smul (-16)
  let s1Term := if j then
      A1.smul 216 ++ (A1.pow 2).smul 1
    else
      A1.smul (-1152) ++ (A1.pow 2).smul 1
  (PolyList.var v2).smul 4104 ++ pTerm ++ s0Term ++ s1Term

/-- Triangular integer polynomial `A₃ = D * F_{j, 3}` as syntax `PolyList (Fin 9)`. Large integer
factors are built symbolically from small factors (`2 ^ 7 * 3 ^ 6`, etc.). -/
def wordCodePoly3 (j : Bool) : PolyList (Fin 9) :=
  let v3 : Fin 9 := if j then 8 else 4
  let k := PolyList.var (0 : Fin 9)
  let A0 := wordCodePoly0 j
  let A1 := wordCodePoly1 j
  let A2 := wordCodePoly2 j
  let q3 : ℤ := -(2 ^ 9 * 3 ^ 6 * 19)
  let c76 : ℤ := 2 ^ 7 * 3 ^ 6
  let c152 : ℤ := 2 ^ 6 * 3 ^ 6
  let pTerm := if j then
      k.smul (445869 * c76) ++ (k.pow 2).smul (9255 * c152) ++
        (k.pow 3).smul (-699 * c76) ++ (k.pow 4).smul (39 * c152)
    else
      k.smul (-455985 * c76) ++ (k.pow 2).smul (-13317 * c152) ++
        (k.pow 3).smul (669 * c76) ++ (k.pow 4).smul (39 * c152)
  let s0Term := if j then
      A0.smul (-4329 * (2 ^ 8 * 3 ^ 5)) ++ (A0.pow 2).smul (-164274 * (2 ^ 7 * 3 ^ 4) / 19) ++
        (A0.pow 3).smul (17328 * (2 ^ 6 * 3 ^ 3) / (19 ^ 2)) ++ (A0.pow 4).smul (13824)
    else
      A0.smul (8325 * (2 ^ 8 * 3 ^ 5)) ++ (A0.pow 2).smul (303582 * (2 ^ 7 * 3 ^ 4) / 19) ++
        (A0.pow 3).smul (-641136 * (2 ^ 6 * 3 ^ 3) / (19 ^ 2)) ++ (A0.pow 4).smul (13824)
  let s1Term := if j then
      A1.smul (8010 * (2 ^ 6 * 3 ^ 4)) ++ (A1.pow 2).smul (-8208 * (2 ^ 3 * 3 ^ 2) / 19) ++
        (A1.pow 3).smul (-96)
    else
      A1.smul (-9774 * (2 ^ 6 * 3 ^ 4)) ++ (A1.pow 2).smul (43776 * (2 ^ 3 * 3 ^ 2) / 19) ++
        (A1.pow 3).smul (-96)
  let s2Term := if j then
      A2.smul (2016 * (2 ^ 2 * 3 ^ 2)) ++ (A2.pow 2).smul 1
    else
      A2.smul (-3456 * (2 ^ 2 * 3 ^ 2)) ++ (A2.pow 2).smul 1
  (PolyList.var v3).smul q3 ++ pTerm ++ s0Term ++ s1Term ++ s2Term

/-- Integer polynomial syntax `D * F_i` for each coordinate `i : Fin 9`. -/
def wordCodeDecodeIntPoly : Fin 9 → PolyList (Fin 9)
  | ⟨0, _⟩ => (wordCodePoly0 false).smul (12 * 144 * (2 ^ 9 * 3 ^ 4))
  | ⟨1, _⟩ => (wordCodePoly1 false).smul (144 * (2 ^ 9 * 3 ^ 4))
  | ⟨2, _⟩ => (wordCodePoly2 false).smul (2 ^ 9 * 3 ^ 4)
  | ⟨3, _⟩ => wordCodePoly3 false
  | ⟨4, _⟩ => (wordCodePoly0 true).smul (12 * 144 * (2 ^ 9 * 3 ^ 4))
  | ⟨5, _⟩ => (wordCodePoly1 true).smul (144 * (2 ^ 9 * 3 ^ 4))
  | ⟨6, _⟩ => (wordCodePoly2 true).smul (2 ^ 9 * 3 ^ 4)
  | ⟨7, _⟩ => wordCodePoly3 true
  | ⟨8, _⟩ =>
      (PolyList.var 0).smul (2 ^ 14 * 3 ^ 8) ++
      ((wordCodePoly0 false).smul (-(12 * 144 * (2 ^ 9 * 3 ^ 4))) ++
       (wordCodePoly1 false).smul (-(144 * (2 ^ 9 * 3 ^ 4))) ++
       (wordCodePoly2 false).smul (-(2 ^ 9 * 3 ^ 4)) ++
       (wordCodePoly3 false).smul (-1) ++
       (wordCodePoly0 true).smul (-(12 * 144 * (2 ^ 9 * 3 ^ 4))) ++
       (wordCodePoly1 true).smul (-(144 * (2 ^ 9 * 3 ^ 4))) ++
       (wordCodePoly2 true).smul (-(2 ^ 9 * 3 ^ 4)) ++
       (wordCodePoly3 true).smul (-1))

/-- A power of the variable `0` has degree at most its exponent. -/
private theorem degree_var_pow_le (n : ℕ) :
    ((PolyList.var (0 : Fin 9)).pow n).degree ≤ n := by
  simpa using PolyList.degree_pow_le (PolyList.var (0 : Fin 9)) n

/-- The polynomial `wordCodePoly0` has degree at most `1`. -/
private theorem degree_wordCodePoly0_le (j : Bool) : (wordCodePoly0 j).degree ≤ 1 := by
  cases j <;> simp [wordCodePoly0]

/-- The polynomial `wordCodePoly1` has degree at most `2`. -/
private theorem degree_wordCodePoly1_le (j : Bool) : (wordCodePoly1 j).degree ≤ 2 := by
  have h0 := degree_wordCodePoly0_le j
  have h1 := (PolyList.degree_pow_le (wordCodePoly0 j) 2).trans (Nat.mul_le_mul_left _ h0)
  have hk := degree_var_pow_le 2
  cases j <;> simp [wordCodePoly1] <;> omega

/-- The polynomial `wordCodePoly2` has degree at most `4`. -/
private theorem degree_wordCodePoly2_le (j : Bool) : (wordCodePoly2 j).degree ≤ 4 := by
  have h0 := degree_wordCodePoly0_le j
  have h1 := degree_wordCodePoly1_le j
  have a2 := (PolyList.degree_pow_le (wordCodePoly0 j) 2).trans (Nat.mul_le_mul_left _ h0)
  have a3 := (PolyList.degree_pow_le (wordCodePoly0 j) 3).trans (Nat.mul_le_mul_left _ h0)
  have b2 := (PolyList.degree_pow_le (wordCodePoly1 j) 2).trans (Nat.mul_le_mul_left _ h1)
  have k2 := degree_var_pow_le 2
  have k3 := degree_var_pow_le 3
  cases j <;> simp [wordCodePoly2] <;> omega

/-- The polynomial `wordCodePoly3` has degree at most `8`. -/
private theorem degree_wordCodePoly3_le (j : Bool) : (wordCodePoly3 j).degree ≤ 8 := by
  have h0 := degree_wordCodePoly0_le j
  have h1 := degree_wordCodePoly1_le j
  have h2 := degree_wordCodePoly2_le j
  have a2 := (PolyList.degree_pow_le (wordCodePoly0 j) 2).trans (Nat.mul_le_mul_left _ h0)
  have a3 := (PolyList.degree_pow_le (wordCodePoly0 j) 3).trans (Nat.mul_le_mul_left _ h0)
  have a4 := (PolyList.degree_pow_le (wordCodePoly0 j) 4).trans (Nat.mul_le_mul_left _ h0)
  have b2 := (PolyList.degree_pow_le (wordCodePoly1 j) 2).trans (Nat.mul_le_mul_left _ h1)
  have b3 := (PolyList.degree_pow_le (wordCodePoly1 j) 3).trans (Nat.mul_le_mul_left _ h1)
  have c2 := (PolyList.degree_pow_le (wordCodePoly2 j) 2).trans (Nat.mul_le_mul_left _ h2)
  have k2 := degree_var_pow_le 2
  have k3 := degree_var_pow_le 3
  have k4 := degree_var_pow_le 4
  cases j <;> simp [wordCodePoly3] <;> omega

/-- Every integer decoder polynomial `D * F_i` has degree at most `8`. -/
theorem degree_wordCodeDecodeIntPoly_le (i : Fin 9) : (wordCodeDecodeIntPoly i).degree ≤ 8 := by
  have a0 := degree_wordCodePoly0_le false
  have b0 := degree_wordCodePoly0_le true
  have a1 := degree_wordCodePoly1_le false
  have b1 := degree_wordCodePoly1_le true
  have a2 := degree_wordCodePoly2_le false
  have b2 := degree_wordCodePoly2_le true
  have a3 := degree_wordCodePoly3_le false
  have b3 := degree_wordCodePoly3_le true
  fin_cases i <;> simp [wordCodeDecodeIntPoly, max_le_iff] <;> omega

/-- Triangular decoding relation of colour `2`, coordinate `0`. -/
private theorem decode_rel_false_zero (z : Fin 9 → ℝ) :
    3 * wordCodeDecode z 0 = z 1 - wordCodeOffPoly false 0 (z 0 / 76) := by
  have h : wordCodeDecode z 0 = (z 1 - wordCodeOffPoly false 0 (z 0 / 76)) / 3 := rfl
  rw [h]
  ring

/-- Triangular decoding relation of colour `2`, coordinate `1`. -/
private theorem decode_rel_false_one (z : Fin 9 → ℝ) :
    -6 * wordCodeDecode z 1 = z 2 - wordCodeOffPoly false 1 (z 0 / 76)
      - wordCodeSwitchPoly false 0 1 (wordCodeDecode z 0) := by
  have h : wordCodeDecode z 1 = (z 2 - wordCodeOffPoly false 1 (z 0 / 76)
      - wordCodeSwitchPoly false 0 1 (wordCodeDecode z 0)) / (-6) := rfl
  rw [h]
  ring

/-- Triangular decoding relation of colour `2`, coordinate `2`. -/
private theorem decode_rel_false_two (z : Fin 9 → ℝ) :
    48 * wordCodeDecode z 2 = z 3 - wordCodeOffPoly false 2 (z 0 / 76)
      - wordCodeSwitchPoly false 0 2 (wordCodeDecode z 0)
      - wordCodeSwitchPoly false 1 2 (wordCodeDecode z 1) := by
  have h : wordCodeDecode z 2 = (z 3 - wordCodeOffPoly false 2 (z 0 / 76)
      - wordCodeSwitchPoly false 0 2 (wordCodeDecode z 0)
      - wordCodeSwitchPoly false 1 2 (wordCodeDecode z 1)) / 48 := rfl
  rw [h]
  ring

/-- Triangular decoding relation of colour `2`, coordinate `3`. -/
private theorem decode_rel_false_three (z : Fin 9 → ℝ) :
    -1152 * wordCodeDecode z 3 = z 4 - wordCodeOffPoly false 3 (z 0 / 76)
      - wordCodeSwitchPoly false 0 3 (wordCodeDecode z 0)
      - wordCodeSwitchPoly false 1 3 (wordCodeDecode z 1)
      - wordCodeSwitchPoly false 2 3 (wordCodeDecode z 2) := by
  have h : wordCodeDecode z 3 = (z 4 - wordCodeOffPoly false 3 (z 0 / 76)
      - wordCodeSwitchPoly false 0 3 (wordCodeDecode z 0)
      - wordCodeSwitchPoly false 1 3 (wordCodeDecode z 1)
      - wordCodeSwitchPoly false 2 3 (wordCodeDecode z 2)) / (-1152) := rfl
  rw [h]
  ring

/-- Triangular decoding relation of colour `3`, coordinate `0`. -/
private theorem decode_rel_true_zero (z : Fin 9 → ℝ) :
    3 * wordCodeDecode z 4 = z 5 - wordCodeOffPoly true 0 (z 0 / 76) := by
  have h : wordCodeDecode z 4 = (z 5 - wordCodeOffPoly true 0 (z 0 / 76)) / 3 := rfl
  rw [h]
  ring

/-- Triangular decoding relation of colour `3`, coordinate `1`. -/
private theorem decode_rel_true_one (z : Fin 9 → ℝ) :
    -6 * wordCodeDecode z 5 = z 6 - wordCodeOffPoly true 1 (z 0 / 76)
      - wordCodeSwitchPoly true 0 1 (wordCodeDecode z 4) := by
  have h : wordCodeDecode z 5 = (z 6 - wordCodeOffPoly true 1 (z 0 / 76)
      - wordCodeSwitchPoly true 0 1 (wordCodeDecode z 4)) / (-6) := rfl
  rw [h]
  ring

/-- Triangular decoding relation of colour `3`, coordinate `2`. -/
private theorem decode_rel_true_two (z : Fin 9 → ℝ) :
    48 * wordCodeDecode z 6 = z 7 - wordCodeOffPoly true 2 (z 0 / 76)
      - wordCodeSwitchPoly true 0 2 (wordCodeDecode z 4)
      - wordCodeSwitchPoly true 1 2 (wordCodeDecode z 5) := by
  have h : wordCodeDecode z 6 = (z 7 - wordCodeOffPoly true 2 (z 0 / 76)
      - wordCodeSwitchPoly true 0 2 (wordCodeDecode z 4)
      - wordCodeSwitchPoly true 1 2 (wordCodeDecode z 5)) / 48 := rfl
  rw [h]
  ring

/-- Triangular decoding relation of colour `3`, coordinate `3`. -/
private theorem decode_rel_true_three (z : Fin 9 → ℝ) :
    -1152 * wordCodeDecode z 7 = z 8 - wordCodeOffPoly true 3 (z 0 / 76)
      - wordCodeSwitchPoly true 0 3 (wordCodeDecode z 4)
      - wordCodeSwitchPoly true 1 3 (wordCodeDecode z 5)
      - wordCodeSwitchPoly true 2 3 (wordCodeDecode z 6) := by
  have h : wordCodeDecode z 7 = (z 8 - wordCodeOffPoly true 3 (z 0 / 76)
      - wordCodeSwitchPoly true 0 3 (wordCodeDecode z 4)
      - wordCodeSwitchPoly true 1 3 (wordCodeDecode z 5)
      - wordCodeSwitchPoly true 2 3 (wordCodeDecode z 6)) / (-1152) := rfl
  rw [h]
  ring

/-- The last decoded coordinate is `z 0 / 76` minus the sum of the other eight. -/
private theorem decode_eight (z : Fin 9 → ℝ) :
    wordCodeDecode z 8 = z 0 / 76 - (wordCodeDecode z 0 + wordCodeDecode z 1
      + wordCodeDecode z 2 + wordCodeDecode z 3 + wordCodeDecode z 4 + wordCodeDecode z 5
      + wordCodeDecode z 6 + wordCodeDecode z 7) := rfl

/-- Value of the colour-`2` polynomial `wordCodePoly0` at `z`. -/
private theorem eval_wordCodePoly0_false (z : Fin 9 → ℝ) :
    (wordCodePoly0 false).eval z = 114 * wordCodeDecode z 0 := by
  have R : 3 * wordCodeDecode z 0 = z 1 - 78 * (z 0 / 76) := decode_rel_false_zero z
  simp [wordCodePoly0]
  linear_combination (-38 : ℝ) * R

/-- Value of the colour-`2` polynomial `wordCodePoly1` at `z`. -/
private theorem eval_wordCodePoly1_false (z : Fin 9 → ℝ) :
    (wordCodePoly1 false).eval z = 1368 * wordCodeDecode z 1 := by
  have R : -6 * wordCodeDecode z 1 = z 2 - (669 * (z 0 / 76) + 2964 * (z 0 / 76) ^ 2)
      - (-111 * wordCodeDecode z 0 + 114 * wordCodeDecode z 0 ^ 2) :=
    decode_rel_false_one z
  simp only [wordCodePoly1, PolyList.eval_append, PolyList.eval_smul, PolyList.eval_pow,
    PolyList.eval_var, Bool.false_eq_true, ↓reduceIte, eval_wordCodePoly0_false]
  push_cast
  linear_combination (228 : ℝ) * R

/-- Value of the colour-`2` polynomial `wordCodePoly2` at `z`. -/
private theorem eval_wordCodePoly2_false (z : Fin 9 → ℝ) :
    (wordCodePoly2 false).eval z = 196992 * wordCodeDecode z 2 := by
  have R : 48 * wordCodeDecode z 2 = z 3 - (-4439 * (z 0 / 76) + 50844 * (z 0 / 76) ^ 2
      + 150176 * (z 0 / 76) ^ 3) - (2663 * wordCodeDecode z 0 - 8436 * wordCodeDecode z 0 ^ 2
      + 5776 * wordCodeDecode z 0 ^ 3) - (384 * wordCodeDecode z 1
      - 456 * wordCodeDecode z 1 ^ 2) :=
    decode_rel_false_two z
  simp only [wordCodePoly2, PolyList.eval_append, PolyList.eval_smul, PolyList.eval_pow,
    PolyList.eval_var, Bool.false_eq_true, ↓reduceIte,
    eval_wordCodePoly0_false, eval_wordCodePoly1_false]
  push_cast
  linear_combination (-4104 : ℝ) * R

/-- Value of the colour-`2` polynomial `wordCodePoly3` at `z`. -/
private theorem eval_wordCodePoly3_false (z : Fin 9 → ℝ) :
    (wordCodePoly3 false).eval z = 2 ^ 16 * 3 ^ 8 * 19 * wordCodeDecode z 3 := by
  have R : -1152 * wordCodeDecode z 3 = z 4 - (-455985 * (z 0 / 76) - 506046 * (z 0 / 76) ^ 2
      + 3864144 * (z 0 / 76) ^ 3 + 8560032 * (z 0 / 76) ^ 4)
      - (8325 * wordCodeDecode z 0 + 303582 * wordCodeDecode z 0 ^ 2
        - 641136 * wordCodeDecode z 0 ^ 3 + 329232 * wordCodeDecode z 0 ^ 4)
      - (-9774 * wordCodeDecode z 1 + 43776 * wordCodeDecode z 1 ^ 2
        - 34656 * wordCodeDecode z 1 ^ 3)
      - (-3456 * wordCodeDecode z 2 + 5472 * wordCodeDecode z 2 ^ 2) :=
    decode_rel_false_three z
  simp only [wordCodePoly3, PolyList.eval_append, PolyList.eval_smul, PolyList.eval_pow,
    PolyList.eval_var, Bool.false_eq_true, ↓reduceIte,
    eval_wordCodePoly0_false, eval_wordCodePoly1_false, eval_wordCodePoly2_false]
  push_cast
  linear_combination (2 ^ 9 * 3 ^ 6 * 19 : ℝ) * R

/-- Value of the colour-`3` polynomial `wordCodePoly0` at `z`. -/
private theorem eval_wordCodePoly0_true (z : Fin 9 → ℝ) :
    (wordCodePoly0 true).eval z = 114 * wordCodeDecode z 4 := by
  have R : 3 * wordCodeDecode z 4 = z 5 - (-1 + 78 * (z 0 / 76)) := decode_rel_true_zero z
  simp [wordCodePoly0]
  linear_combination (-38 : ℝ) * R

/-- Value of the colour-`3` polynomial `wordCodePoly1` at `z`. -/
private theorem eval_wordCodePoly1_true (z : Fin 9 → ℝ) :
    (wordCodePoly1 true).eval z = 1368 * wordCodeDecode z 5 := by
  have R : -6 * wordCodeDecode z 5 = z 6 - (-699 * (z 0 / 76) + 2964 * (z 0 / 76) ^ 2)
      - (3 * wordCodeDecode z 4 + 114 * wordCodeDecode z 4 ^ 2) :=
    decode_rel_true_one z
  simp only [wordCodePoly1, PolyList.eval_append, PolyList.eval_smul, PolyList.eval_pow,
    PolyList.eval_var, ↓reduceIte, eval_wordCodePoly0_true]
  push_cast
  linear_combination (228 : ℝ) * R

/-- Value of the colour-`3` polynomial `wordCodePoly2` at `z`. -/
private theorem eval_wordCodePoly2_true (z : Fin 9 → ℝ) :
    (wordCodePoly2 true).eval z = 196992 * wordCodeDecode z 6 := by
  have R : 48 * wordCodeDecode z 6 = z 7 - (3085 * (z 0 / 76) - 53124 * (z 0 / 76) ^ 2
      + 150176 * (z 0 / 76) ^ 3) - (-1441 * wordCodeDecode z 4 + 228 * wordCodeDecode z 4 ^ 2
      + 5776 * wordCodeDecode z 4 ^ 3) - (-72 * wordCodeDecode z 5
      - 456 * wordCodeDecode z 5 ^ 2) :=
    decode_rel_true_two z
  simp only [wordCodePoly2, PolyList.eval_append, PolyList.eval_smul, PolyList.eval_pow,
    PolyList.eval_var, ↓reduceIte,
    eval_wordCodePoly0_true, eval_wordCodePoly1_true]
  push_cast
  linear_combination (-4104 : ℝ) * R

/-- Value of the colour-`3` polynomial `wordCodePoly3` at `z`. -/
private theorem eval_wordCodePoly3_true (z : Fin 9 → ℝ) :
    (wordCodePoly3 true).eval z = 2 ^ 16 * 3 ^ 8 * 19 * wordCodeDecode z 7 := by
  have R : -1152 * wordCodeDecode z 7 = z 8 - (445869 * (z 0 / 76) + 351690 * (z 0 / 76) ^ 2
      - 4037424 * (z 0 / 76) ^ 3 + 8560032 * (z 0 / 76) ^ 4)
      - (-4329 * wordCodeDecode z 4 - 164274 * wordCodeDecode z 4 ^ 2
        + 17328 * wordCodeDecode z 4 ^ 3 + 329232 * wordCodeDecode z 4 ^ 4)
      - (8010 * wordCodeDecode z 5 - 8208 * wordCodeDecode z 5 ^ 2
        - 34656 * wordCodeDecode z 5 ^ 3)
      - (2016 * wordCodeDecode z 6 + 5472 * wordCodeDecode z 6 ^ 2) :=
    decode_rel_true_three z
  simp only [wordCodePoly3, PolyList.eval_append, PolyList.eval_smul, PolyList.eval_pow,
    PolyList.eval_var, ↓reduceIte,
    eval_wordCodePoly0_true, eval_wordCodePoly1_true, eval_wordCodePoly2_true]
  push_cast
  linear_combination (2 ^ 9 * 3 ^ 6 * 19 : ℝ) * R

/-- Evaluating `wordCodeDecodeIntPoly i` at `z` gives `wordCodeDenom * wordCodeDecode z i`. -/
theorem eval_wordCodeDecodeIntPoly (i : Fin 9) (z : Fin 9 → ℝ) :
    (wordCodeDecodeIntPoly i).eval z = (wordCodeDenom : ℝ) * wordCodeDecode z i := by
  have hD : (wordCodeDenom : ℝ) = 2 ^ 16 * 3 ^ 8 * 19 := by
    rw [wordCodeDenom_eq_factors]
    push_cast
    ring
  rw [hD]
  fin_cases i
  · simp [wordCodeDecodeIntPoly, eval_wordCodePoly0_false]
    ring
  · simp [wordCodeDecodeIntPoly, eval_wordCodePoly1_false]
    ring
  · simp [wordCodeDecodeIntPoly, eval_wordCodePoly2_false]
    ring
  · simp [wordCodeDecodeIntPoly, eval_wordCodePoly3_false]
  · simp [wordCodeDecodeIntPoly, eval_wordCodePoly0_true]
    ring
  · simp [wordCodeDecodeIntPoly, eval_wordCodePoly1_true]
    ring
  · simp [wordCodeDecodeIntPoly, eval_wordCodePoly2_true]
    ring
  · simp [wordCodeDecodeIntPoly, eval_wordCodePoly3_true]
  · simp [wordCodeDecodeIntPoly, eval_wordCodePoly0_false, eval_wordCodePoly1_false,
      eval_wordCodePoly2_false, eval_wordCodePoly3_false, eval_wordCodePoly0_true,
      eval_wordCodePoly1_true, eval_wordCodePoly2_true, eval_wordCodePoly3_true,
      decode_eight]
    ring

/-- For any word `w`, `wordCodeDenom * wordCodeDecode (wordReadings w) i` is an integer. -/
theorem exists_int_wordCodeDenom_mul_decode {k : ℕ} (w : Fin k → ℕ) (i : Fin 9) :
    ∃ c : ℤ, (wordCodeDenom : ℝ) * wordCodeDecode (wordReadings w) i = c := by
  refine ⟨(wordCodeDecodeIntPoly i).eval (fun j => (wordReadingsNat w j : ℤ)), ?_⟩
  rw [← eval_wordCodeDecodeIntPoly i (wordReadings w)]
  exact PolyList.eval_natCast (wordCodeDecodeIntPoly i) (wordReadingsNat w)

/-! ### No congruence test needed -/

/-- **Shifts of word readings remain positive integers.** For any word `w` (even improper) with
`1 ≤ wordCodeDecode (wordReadings w) i` for all `i`, and any shift `a : Fin 9 → ℕ` with
`a i < wordCodeDenom`, `D * F_i(z(w)) - a_i` is a positive integer. -/
theorem wordCode_shifts_pos {k : ℕ} (w : Fin k → ℕ)
    (hge : ∀ i, 1 ≤ wordCodeDecode (wordReadings w) i)
    {a : Fin 9 → ℕ} (ha : ∀ i, a i < wordCodeDenom) :
    ∃ n : Fin 9 → ℕ, (∀ i, 0 < n i) ∧
      ∀ i, (wordCodeDenom : ℝ) * wordCodeDecode (wordReadings w) i - (a i : ℝ) = (n i : ℝ) := by
  choose c hc using fun i => exists_int_wordCodeDenom_mul_decode w i
  have hcpos : ∀ i, (a i : ℤ) < c i := fun i => by
    have hD : (wordCodeDenom : ℝ) ≤ (c i : ℝ) := by
      rw [← hc i]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (hge i)
    have ha' : (a i : ℝ) < (wordCodeDenom : ℝ) := by exact_mod_cast ha i
    exact_mod_cast ha'.trans_le hD
  refine ⟨fun i => (c i - a i).toNat, fun i => ?_, fun i => ?_⟩
  · dsimp only
    have := hcpos i
    omega
  · dsimp only
    have hsub : 0 ≤ c i - (a i : ℤ) := by have := hcpos i; omega
    have hcast : (((c i - (a i : ℤ)).toNat : ℕ) : ℝ) = ((c i - (a i : ℤ) : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hsub]
    rw [hc i, hcast, Int.cast_sub, Int.cast_natCast]

/-- **Realizing every positive integer tuple through shifts.** Every positive integer tuple
`n : Fin 9 → ℕ` equals `D * m - a` for a positive tuple `m` and a shift `a_i < D`, and
`encodeWord m` is a proper word of length `76 * ∑ i, m i` with `F(z(encodeWord m)) = m`. -/
theorem wordCode_shifts_exists {n : Fin 9 → ℕ} (hn : ∀ i, 0 < n i) :
    ∃ (m a : Fin 9 → ℕ), (∀ i, 0 < m i) ∧ (∀ i, a i < wordCodeDenom) ∧
      (∀ i, wordCodeDenom * m i - a i = n i) ∧
      IsProperWord (encodeWord m) ∧
      ∀ i, wordCodeDecode (wordReadings (encodeWord m)) i = (m i : ℝ) := by
  have hD : 0 < wordCodeDenom := wordCodeDenom_pos
  let m : Fin 9 → ℕ := fun i => (n i + wordCodeDenom - 1) / wordCodeDenom
  let a : Fin 9 → ℕ := fun i => wordCodeDenom * m i - n i
  have hm : ∀ i, 0 < m i := fun i => by
    have hni := hn i
    have hle : wordCodeDenom ≤ n i + wordCodeDenom - 1 := by omega
    exact Nat.div_pos hle hD
  have hnm : ∀ i, n i ≤ wordCodeDenom * m i := fun i => by
    have hni := hn i
    have hdiv := Nat.div_add_mod (n i + wordCodeDenom - 1) wordCodeDenom
    have hmod := Nat.mod_lt (n i + wordCodeDenom - 1) hD
    change n i ≤ wordCodeDenom * ((n i + wordCodeDenom - 1) / wordCodeDenom)
    omega
  have ha : ∀ i, a i < wordCodeDenom := fun i => by
    have hni := hn i
    have hdiv := Nat.div_add_mod (n i + wordCodeDenom - 1) wordCodeDenom
    have hmod := Nat.mod_lt (n i + wordCodeDenom - 1) hD
    change wordCodeDenom * ((n i + wordCodeDenom - 1) / wordCodeDenom) - n i < wordCodeDenom
    omega
  refine ⟨m, a, hm, ha, fun i => by dsimp [a]; have := hnm i; omega,
    isProperWord_encodeWord m, fun i => ?_⟩
  rw [wordReadings_encodeWord hm, wordCodeDecode_encode]

end Percolation.WordCode
