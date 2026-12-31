/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.Floor.Div
public import PosetLaws.Syntax.PolyListOps
public import Percolation.Undecidability.Lattice.Labels
public import Percolation.Undecidability.Syntax.Comp

/-!
# Rational tests for packed lattice stations

A mark stores up to one unknown per station. Define the finite certificate, the layout of
the labels, the rational readings and the integer polynomial obtained by clearing the tests.

Outline: `GUIDE.md` §10.17.
-/

@[expose] public section

open Finset PosetLaws

namespace Percolation.Lattice

/-! ### Rational kernel certificate for packed stations -/

/-- Rational kernel certificate parameters for the packed-station polynomial compiler. -/
structure PackedParam where
  /-- Large precision multiplier `m` for tests `m * (x - c)`. -/
  prec : ℕ
  /-- Large integer `C` in `(W_{ij} - 1) / (C * s)`. -/
  crossScale : ℕ
  /-- Positive integer exponent `l` in sign tests `2 * (a_j / T(X, Y_j)) ^ l`. -/
  signExp : ℕ
  /-- Positive integer coordinate `L` for `B_± = ± L (e_0 + e_1)` when `r < d`. -/
  boxL : ℕ
  /-- Numerator `p_-` of `ρ_- = p_- / q_ρ` (`1 < ρ_- < ρ`). -/
  rhoNumLo : ℕ
  /-- Numerator `p_+` of `ρ_+ = p_+ / q_ρ` (`ρ < ρ_+ < 2`). -/
  rhoNumHi : ℕ
  /-- Common positive denominator `q_ρ` of `ρ_±`. -/
  rhoDen : ℕ
  /-- Rational approximation to the unit-step value `K(e_0)`. -/
  unitApprox : ℚ
  /-- Rational approximation to `κ / (2 c_0)`. -/
  ratioApprox : ℚ
  /-- Rational approximation to `exp(ρ λ / 2)`. -/
  diagWApprox : ℚ
  /-- Rational approximation to `K(L (e_0 + e_1))` (used when `r < d`). -/
  boxApprox : ℚ

namespace PackedParam

/-- Equivalence of `PackedParam` with a nested tuple for `Primcodable`. -/
def equivTuple : PackedParam ≃ (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℚ × ℚ × ℚ × ℚ) where
  toFun p := ((p.prec, p.crossScale, p.signExp, p.boxL, p.rhoNumLo, p.rhoNumHi, p.rhoDen),
    (p.unitApprox, p.ratioApprox, p.diagWApprox, p.boxApprox))
  invFun t := ⟨t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2.1, t.1.2.2.2.2.1, t.1.2.2.2.2.2.1,
    t.1.2.2.2.2.2.2, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Encode a certificate by its seven integers and four rational approximations. -/
instance : Primcodable PackedParam :=
  Primcodable.ofEquiv _ equivTuple

section Primrec

variable {α : Type*} [Primcodable α] {p : α → PackedParam}

/-- `prec` is primitive recursive. -/
@[fun_prop] theorem primrec_prec (hp : Primrec p) : Primrec fun x => (p x).prec :=
  Primrec.fst.comp (Primrec.fst.comp (Primrec.of_equiv.comp hp))

/-- `crossScale` is primitive recursive. -/
@[fun_prop] theorem primrec_crossScale (hp : Primrec p) : Primrec fun x => (p x).crossScale :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.of_equiv.comp hp)))

/-- `signExp` is primitive recursive. -/
@[fun_prop] theorem primrec_signExp (hp : Primrec p) : Primrec fun x => (p x).signExp :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.fst.comp (Primrec.of_equiv.comp hp))))

/-- `boxL` is primitive recursive. -/
@[fun_prop] theorem primrec_boxL (hp : Primrec p) : Primrec fun x => (p x).boxL :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.fst.comp (Primrec.of_equiv.comp hp)))))

/-- `rhoNumLo` is primitive recursive. -/
@[fun_prop] theorem primrec_rhoNumLo (hp : Primrec p) : Primrec fun x => (p x).rhoNumLo :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.fst.comp (Primrec.of_equiv.comp hp))))))

/-- `rhoNumHi` is primitive recursive. -/
@[fun_prop] theorem primrec_rhoNumHi (hp : Primrec p) : Primrec fun x => (p x).rhoNumHi :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.fst.comp (Primrec.of_equiv.comp hp)))))))

/-- `rhoDen` is primitive recursive. -/
@[fun_prop] theorem primrec_rhoDen (hp : Primrec p) : Primrec fun x => (p x).rhoDen :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.fst.comp (Primrec.of_equiv.comp hp)))))))

/-- `unitApprox` is primitive recursive. -/
@[fun_prop] theorem primrec_unitApprox (hp : Primrec p) : Primrec fun x => (p x).unitApprox :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv.comp hp))

/-- `ratioApprox` is primitive recursive. -/
@[fun_prop] theorem primrec_ratioApprox (hp : Primrec p) : Primrec fun x => (p x).ratioApprox :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv.comp hp)))

/-- `diagWApprox` is primitive recursive. -/
@[fun_prop] theorem primrec_diagWApprox (hp : Primrec p) : Primrec fun x => (p x).diagWApprox :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv.comp hp))))

/-- `boxApprox` is primitive recursive. -/
@[fun_prop] theorem primrec_boxApprox (hp : Primrec p) : Primrec fun x => (p x).boxApprox :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv.comp hp))))

end Primrec

end PackedParam

/-! ### Label layout and counts -/

namespace Packed

/-- Use the three-cycle only in dimension three, and a pair of stations otherwise. -/
def stationRank (d : ℕ) : ℕ := if d = 3 then 3 else 2

/-- The rank is full or two, so only the latter can need the auxiliary box. -/
theorem stationRank_bounds {d : ℕ} (hd : 2 ≤ d) :
    2 ≤ stationRank d ∧ stationRank d ≤ d ∧ (stationRank d = d ∨ stationRank d = 2) := by
  unfold stationRank
  split <;> omega

/-- The three-cycle occurs only in dimension three. -/
@[simp] theorem stationRank_eq_three_iff (d : ℕ) : stationRank d = 3 ↔ d = 3 := by
  unfold stationRank; split_ifs with h <;> simp [h]

/-- All other dimensions use two stations. -/
@[simp] theorem stationRank_eq_two_iff (d : ℕ) : stationRank d = 2 ↔ d ≠ 3 := by
  unfold stationRank; split_ifs with h <;> simp [h]

/-- The fixed-point-free base permutation `π` on `{0, …, r - 1}`:
`(0 1 2)` for `r = 3`; `(0 1)` paired with the cycle `(2 3 … r - 1)` otherwise. -/
def basePerm (r i : ℕ) : ℕ :=
  if r = 3 then (i + 1) % 3
  else if i = 0 then 1
  else if i = 1 then 0
  else if i + 1 < r then i + 1
  else 2

/-- The first step is based at the second station, independently of the rank. -/
theorem basePerm_zero (r : ℕ) : basePerm r 0 = 1 := by
  simp [basePerm]

/-- For `2 ≤ r` and `i < r`, `basePerm r i < r`. -/
theorem basePerm_lt {r i : ℕ} (hr : 2 ≤ r) (hi : i < r) : basePerm r i < r := by
  unfold basePerm
  split_ifs <;> omega

/-- For `i < r`, `basePerm r i ≠ i`. -/
theorem basePerm_ne {r i : ℕ} (hi : i < r) : basePerm r i ≠ i := by
  unfold basePerm
  split_ifs <;> omega

/-- Label index of station `Y_i` (`i < r`). -/
def yLabel (i : ℕ) : ℕ := 1 + i

/-- Label index of step mark `Z_i` (`i < r`). -/
def zLabel (r i : ℕ) : ℕ := 1 + r + i

/-- Label index of the extra step mark `Z_*` when `r = 3`. -/
def zStarLabel (r : ℕ) : ℕ := 1 + 2 * r

/-- Label index of the calibration step `J` (`Z_*` if `r = 3`, else `Z_1`). -/
def jLabel (r : ℕ) : ℕ := if r = 3 then zStarLabel r else zLabel r 1

/-- Label index of `B_+` (used when `r < d`). -/
def bPosLabel (r : ℕ) : ℕ := 1 + 2 * r + (if r = 3 then 1 else 0)

/-- Label index of `B_-` (used when `r < d`). -/
def bNegLabel (r : ℕ) : ℕ := bPosLabel r + 1

/-- Starting label index for the variable marks. -/
def markStart (d r : ℕ) : ℕ :=
  1 + 2 * r + (if r = 3 then 1 else 0) + (if r < d then 2 else 0)

/-- Number of variable marks `⌈b / r⌉ = (b + r - 1) / r`. -/
def numMarks (r b : ℕ) : ℕ := (b + r - 1) / r

/-- Label index of the `k`-th variable mark (`k < numMarks r b`). -/
def markLabel (d r k : ℕ) : ℕ := markStart d r + k

/-- Total label count `1 + 2 r + 1_{r = 3} + 2 * 1_{r < d} + ⌈b / r⌉`. -/
def labelCount (d r b : ℕ) : ℕ :=
  markStart d r + numMarks r b

/-- Unfolding of `labelCount`. -/
theorem labelCount_def (d r b : ℕ) :
    labelCount d r b =
      1 + 2 * r + (if r = 3 then 1 else 0) + (if r < d then 2 else 0) + (b + r - 1) / r :=
  rfl

/-- Number of labels after the dimension-dependent choice of rank. -/
theorem labelCount_stationRank {d : ℕ} (hd : 2 ≤ d) (b : ℕ) :
    labelCount d (stationRank d) b =
      if d = 2 then 5 + (b + 1) / 2 else if d = 3 then 8 + (b + 2) / 3
      else 7 + (b + 1) / 2 := by
  rw [labelCount_def, stationRank]
  split_ifs <;> omega

/-- Every occupied slot has an allocated mark, even in the final partial block. -/
theorem div_lt_numMarks {r b : ℕ} (hr : 0 < r) (s : ℕ) (hs : s < b) :
    s / r < numMarks r b :=
  Nat.div_lt_of_lt_mul (hs.trans_le (le_smul_ceilDiv hr))

/-! ### Rational expressions and residuals of the packed-station formula -/

/-- `a_i = T(A, Y_i)`. -/
def aForm (i : ℕ) : RatForm (ℕ × ℕ) :=
  pairVar 0 (yLabel i)

/-- `q_i(X) = 1 - T(X, Z_i) / T(X, Y_{π(i)})`. -/
def qForm (r i X : ℕ) : RatForm (ℕ × ℕ) :=
  1 - pairVar X (zLabel r i) / pairVar X (yLabel (basePerm r i))

/-- Extra step ratio `q_*(X) = 1 - T(X, Z_*) / T(X, Y_0)` (used for `r = 3`). -/
def qStarForm (r X : ℕ) : RatForm (ℕ × ℕ) :=
  1 - pairVar X (zStarLabel r) / pairVar X (yLabel 0)

/-- Coordinate reading `z_i(X) = (1 / 2) * (1 - q_i(X) / q_i(A))`. -/
def zForm (r i X : ℕ) : RatForm (ℕ × ℕ) :=
  .const (1 / 2) * (1 - qForm r i X / qForm r i 0)

/-- Mixed calibration ratio `s = T(Y_0, Y_1) * T(J, Z_0) / (T(Y_0, Z_0) * T(J, Y_1)) - 1`. -/
def sForm (r : ℕ) : RatForm (ℕ × ℕ) :=
  pairVar (yLabel 0) (yLabel 1) * pairVar (jLabel r) (zLabel r 0) /
    (pairVar (yLabel 0) (zLabel r 0) * pairVar (jLabel r) (yLabel 1)) - 1

/-- Cross response `W_{ij} = T(Z_i, Y_j) / T(Y_{π(i)}, Y_j)`. -/
def wForm (r i j : ℕ) : RatForm (ℕ × ℕ) :=
  pairVar (zLabel r i) (yLabel j) / pairVar (yLabel (basePerm r i)) (yLabel j)

/-- Extra step cross response `W_{*, j} = T(Z_*, Y_j) / T(Y_0, Y_j)` (used for `r = 3`). -/
def wStarForm (r j : ℕ) : RatForm (ℕ × ℕ) :=
  pairVar (zStarLabel r) (yLabel j) / pairVar (yLabel 0) (yLabel j)

/-- Group 1 residuals: unit step, `q_i(A) → 0`, `q_i(A) / s → κ / (2 c_0)` (`+ Z_*` if `r = 3`). -/
def group1Tests (param : PackedParam) (r : ℕ) : List (RatForm (ℕ × ℕ)) :=
  let m : RatForm (ℕ × ℕ) := .const (param.prec : ℚ)
  let main := (List.range r).flatMap fun i =>
    [m * (pairVar (yLabel (basePerm r i)) (zLabel r i) - .const param.unitApprox),
     m * qForm r i 0,
     m * (qForm r i 0 / sForm r - .const param.ratioApprox)]
  let extra := if r = 3 then
    [m * (pairVar (yLabel 0) (zStarLabel r) - .const param.unitApprox),
     m * qStarForm r 0,
     m * (qStarForm r 0 / sForm r - .const param.ratioApprox)]
    else []
  main ++ extra

/-- Group 2 residuals: `a_i → 0`, `a_i / a_0 → 1`, `c_{ij} / a_0 → 0`, and `W_{ij}` tests. -/
def group2Tests (param : PackedParam) (r : ℕ) : List (RatForm (ℕ × ℕ)) :=
  let m : RatForm (ℕ × ℕ) := .const (param.prec : ℚ)
  let C : RatForm (ℕ × ℕ) := .const (param.crossScale : ℚ)
  let aTests := (List.range r).flatMap fun i =>
    [m * aForm i, m * (aForm i / aForm 0 - 1)]
  let cTests := (List.range r).flatMap fun i => (List.range r).flatMap fun j =>
    if i = j then [] else [m * (pairVar (yLabel i) (yLabel j) / aForm 0)]
  let wTests := (List.range r).flatMap fun i => (List.range r).flatMap fun j =>
    if j = basePerm r i then []
    else if j = i then [m * (wForm r i j - .const param.diagWApprox)]
    else [m * (wForm r i j - 1), (wForm r i j - 1) / (C * sForm r)]
  let wExtra := if r = 3 then
    [m * (wStarForm r 1 - .const param.diagWApprox),
     m * (wStarForm r 2 - 1),
     (wStarForm r 2 - 1) / (C * sForm r)]
    else []
  aTests ++ cTests ++ wTests ++ wExtra

/-- The two value tests and the four coordinate tests on the auxiliary box. -/
def boxTests (param : PackedParam) (r : ℕ) : List (RatForm (ℕ × ℕ)) :=
  let m : RatForm (ℕ × ℕ) := .const (param.prec : ℚ)
  let L : ℚ := param.boxL
  let bp := bPosLabel r
  let bm := bNegLabel r
  [m * (pairVar 0 bp - .const param.boxApprox),
   m * (pairVar 0 bm - .const param.boxApprox),
   m * (zForm r 0 bp - .const L),
   m * (zForm r 1 bp - .const L),
   m * (zForm r 0 bm - .const (-L)),
   m * (zForm r 1 bm - .const (-L))]

/-- The box has a fixed budget of six residuals. -/
@[simp] theorem length_boxTests (param : PackedParam) (r : ℕ) :
    (boxTests param r).length = 6 := rfl

/-- Tests for a deficient frame: the exponent bracket, box readings, and two squared
residuals comparing the symmetric difference with the transverse step. -/
def group3Tests (param : PackedParam) (d r : ℕ) : List (RatForm (ℕ × ℕ)) :=
  if r < d then
    let bp := bPosLabel r
    let bm := bNegLabel r
    let brackets :=
      [pairVar (yLabel 0) (yLabel 1) ^ param.rhoDen / aForm 0 ^ param.rhoNumLo,
       aForm 0 ^ param.rhoNumHi / pairVar (yLabel 0) (yLabel 1) ^ param.rhoDen]
    let extraSq := (List.range 2).map fun i =>
      (pairVar (yLabel i) bp * pairVar (yLabel i) bm / aForm i ^ 2 -
        (1 - qForm r i 0) ^ (2 * param.boxL ^ 2)) ^ 2 / sForm r ^ 3
    brackets ++ boxTests param r ++ extraSq
  else []

/-- Product `∏_X T(A, X)` over the `numMarks r b` variable marks. -/
def markProdA (d r b : ℕ) : RatForm (ℕ × ℕ) :=
  ((List.range (numMarks r b)).map fun k => pairVar 0 (markLabel d r k)).prod

/-- Slot reading `z_{s % r}(X_{s / r})` for unknown index `s < b`. -/
def slotVal (d r s : ℕ) : RatForm (ℕ × ℕ) :=
  zForm r (s % r) (markLabel d r (s / r))

/-- Sign tests `2 * (a_{s % r} / T(X_{s / r}, Y_{s % r})) ^ signExp` for occupied slots `s < b`. -/
def signTests (param : PackedParam) (d r b : ℕ) : List (RatForm (ℕ × ℕ)) :=
  (List.range b).map fun s =>
    .const 2 * (aForm (s % r) / pairVar (markLabel d r (s / r)) (yLabel (s % r))) ^ param.signExp

/-- Static residuals (independent of the input polynomial `P`). -/
def staticTests (param : PackedParam) (d r b : ℕ) : List (RatForm (ℕ × ℕ)) :=
  group1Tests param r ++ group2Tests param r ++ group3Tests param d r ++ signTests param d r b

/-- Height-dependent scale test `m * H ^ 16 * s / ∏_X T(A, X)` where `H = 1 + P.coeffSum`. -/
def scaleTest (param : PackedParam) (d r b : ℕ) (P : PolyList ℕ) : RatForm (ℕ × ℕ) :=
  .const ((param.prec * (1 + P.coeffSum) ^ 16 : ℕ) : ℚ) * sForm r / markProdA d r b

/-- Arithmetic residual `2 * P(slotVal 0, …, slotVal (b - 1))`. -/
def arithTest (d r b g : ℕ) (P : PolyList ℕ) : RatForm (ℕ × ℕ) :=
  .const 2 * PolyList.comp b g P (slotVal d r)

/-- Full list of residuals of the packed-station formula. -/
def packedTests (param : PackedParam) (d r b g : ℕ) (P : PolyList ℕ) : List (RatForm (ℕ × ℕ)) :=
  staticTests param d r b ++ [scaleTest param d r b P, arithTest d r b g P]

/-- **The packed-station integer pair polynomial** `F_P = testPoly (packedTests ...)`. -/
def packedPoly (param : PackedParam) (d r b g : ℕ) (P : PolyList ℕ) : PolyList (ℕ × ℕ) :=
  testPoly (packedTests param d r b g P)

/-- Degree bound for `packedPoly param d r b g P` (independent of the coefficients of `P`). -/
def packedDegree (param : PackedParam) (d r b g : ℕ) : ℕ :=
  2 * (((staticTests param d r b).map RatForm.degree).sum +
    ((sForm r).degree + 2 * (markProdA d r b).degree) +
    (g + 1) * ((List.range b).map fun s => (slotVal d r s).degree).sum)

end Packed
end Percolation.Lattice
