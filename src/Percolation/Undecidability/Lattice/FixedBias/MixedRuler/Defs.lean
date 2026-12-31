/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.PolyListOps

/-!
# The mixed ruler and its integer polynomial

Outline: `GUIDE.md` §10.17. The labels `A, B, Y, Z` determine one mixed difference `s`.
Each additional label supplies a numerator `wᵢ`. Homogenizing in `s` keeps the degree
independent of the moduli and of the size of the input coefficients.
-/

@[expose] public section

open PosetLaws

namespace Percolation.Lattice

/-- Rational kernel certificate parameters for the mixed-ruler polynomial compiler. -/
structure MixedRulerParam where
  /-- Moduli; the arithmetic test will use pairwise coprime odd integers. -/
  moduli : List ℕ
  /-- Rational approximation `q` to the unit-step value `K(e_0)`. -/
  unitApprox : ℚ
  /-- Rational threshold `ρ` separating positive and nonpositive signs in `P' / P`. -/
  signThresh : ℚ
  /-- Penalty multiplier `M`. -/
  penalty : ℕ

namespace MixedRulerParam

/-- Equivalence of `MixedRulerParam` with its tuple of fields for `Primcodable`. -/
def equivTuple : MixedRulerParam ≃ List ℕ × ℚ × ℚ × ℕ where
  toFun p := (p.moduli, p.unitApprox, p.signThresh, p.penalty)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Encode the certificate by its four fields. -/
instance : Primcodable MixedRulerParam :=
  Primcodable.ofEquiv _ equivTuple

/-- `moduli` is primitive recursive. -/
@[fun_prop]
theorem primrec_moduli {α : Type*} [Primcodable α] {p : α → MixedRulerParam} (hp : Primrec p) :
    Primrec fun x => (p x).moduli :=
  Primrec.fst.comp (Primrec.of_equiv.comp hp)

/-- `unitApprox` is primitive recursive. -/
@[fun_prop]
theorem primrec_unitApprox {α : Type*} [Primcodable α] {p : α → MixedRulerParam} (hp : Primrec p) :
    Primrec fun x => (p x).unitApprox :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv.comp hp))

/-- `signThresh` is primitive recursive. -/
@[fun_prop]
theorem primrec_signThresh {α : Type*} [Primcodable α] {p : α → MixedRulerParam} (hp : Primrec p) :
    Primrec fun x => (p x).signThresh :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv.comp hp)))

/-- `penalty` is primitive recursive. -/
@[fun_prop]
theorem primrec_penalty {α : Type*} [Primcodable α] {p : α → MixedRulerParam} (hp : Primrec p) :
    Primrec fun x => (p x).penalty :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv.comp hp)))

end MixedRulerParam

namespace MixedRuler

/-- The `i`-th modulus `m_i`, defaulting to `3`. -/
def modulus (param : MixedRulerParam) (i : ℕ) : ℕ :=
  (param.moduli[i]?).getD 3

/-- The midpoint offset `h_i = (m_i - 1) / 2`. -/
def halfMod (param : MixedRulerParam) (i : ℕ) : ℕ :=
  (modulus param i - 1) / 2

/-- The midpoint offset never exceeds the modulus, even for a malformed certificate. -/
theorem halfMod_le (param : MixedRulerParam) (i : ℕ) : halfMod param i ≤ modulus param i :=
  (Nat.div_le_self _ _).trans (Nat.sub_le _ _)

/-- The product `m = ∏_{i < b} m_i`. -/
def prodMod (param : MixedRulerParam) (b : ℕ) : ℕ :=
  ((List.range b).map (modulus param)).prod

/-- The cofactor `M_i = ∏_{j < b, j ≠ i} m_j`. -/
def coMod (param : MixedRulerParam) (b i : ℕ) : ℕ :=
  ((List.range b).map fun j => if j = i then 1 else modulus param j).prod

/-- Polynomial `T(A, B) = T(0, 1)`. -/
def tAB : PolyList (ℕ × ℕ) := .var (0, 1)
/-- Polynomial `a = T(A, Y) = T(0, 2)`. -/
def tAY : PolyList (ℕ × ℕ) := .var (0, 2)
/-- Polynomial `u = T(A, Z) = T(0, 3)`. -/
def tAZ : PolyList (ℕ × ℕ) := .var (0, 3)
/-- Polynomial `v = T(B, Y) = T(1, 2)`. -/
def tBY : PolyList (ℕ × ℕ) := .var (1, 2)
/-- Polynomial `T(B, Z) = T(1, 3)`. -/
def tBZ : PolyList (ℕ × ℕ) := .var (1, 3)
/-- Polynomial `T(Y, Z) = T(2, 3)`. -/
def tYZ : PolyList (ℕ × ℕ) := .var (2, 3)
/-- Polynomial `T(A, X_i) = T(0, 4 + i)`. -/
def tAX (i : ℕ) : PolyList (ℕ × ℕ) := .var (0, 4 + i)
/-- Polynomial `T(B, X_i) = T(1, 4 + i)`. -/
def tBX (i : ℕ) : PolyList (ℕ × ℕ) := .var (1, 4 + i)
/-- Polynomial `T(Y, X_i) = T(2, 4 + i)`. -/
def tXY (i : ℕ) : PolyList (ℕ × ℕ) := .var (2, 4 + i)
/-- Polynomial `T(Z, X_i) = T(3, 4 + i)`. -/
def tXZ (i : ℕ) : PolyList (ℕ × ℕ) := .var (3, 4 + i)

/-- The mixed difference `s = a + T(B, Z) - u - v` (degree at most `1`). -/
def sPoly : PolyList (ℕ × ℕ) :=
  ((tAY ++ tBZ).sub tAZ).sub tBY

/-- The numerator `w_i = T(X_i, Z) - T(X_i, Y) - u + a` of `r_i = w_i / s` (degree at most `1`). -/
def wPoly (i : ℕ) : PolyList (ℕ × ℕ) :=
  ((tXZ i).sub (tXY i)).sub tAZ ++ tAY

/-- `P = ∏_{i < b} T(A, X_i)` (degree at most `b`). -/
def pPoly (b : ℕ) : PolyList (ℕ × ℕ) :=
  PolyList.prod ((List.range b).map tAX)

/-- `P' = ∏_{i < b} T(B, X_i)` (degree at most `b`). -/
def p'Poly (b : ℕ) : PolyList (ℕ × ℕ) :=
  PolyList.prod ((List.range b).map tBX)

/-- `Q = P + P'` (degree at most `b`). -/
def qPoly (b : ℕ) : PolyList (ℕ × ℕ) :=
  pPoly b ++ p'Poly b

/-- Linear factor `m s (1 + (r_i - h_i) / m_i) = M_i w_i + M_i (m_i - h_i) s`. -/
def argPoly (param : MixedRulerParam) (b i : ℕ) : PolyList (ℕ × ℕ) :=
  (wPoly i).smul (coMod param b i : ℤ) ++
    sPoly.smul ((coMod param b i * (modulus param i - halfMod param i) : ℕ) : ℤ)

/-- Homogenization `s ^ l * G(r)` with `l = max g 3`, of degree at most `l` if `D.degree ≤ g`. -/
def gHomPoly (param : MixedRulerParam) (b g : ℕ) (D : PolyList ℕ) : PolyList (ℕ × ℕ) :=
  let l := max g 3
  let m := prodMod param b
  D.flatMap fun t =>
    PolyList.smul (t.1 * (m ^ (g - t.2.length) : ℕ)) <|
      PolyList.mul (PolyList.pow sPoly (l - t.2.length))
        (PolyList.prod (t.2.map (argPoly param b)))

/-- Homogenized checksum `2 s J(r)` (degree `≤ 1`). -/
def jHomPoly (param : MixedRulerParam) (b : ℕ) : PolyList (ℕ × ℕ) :=
  let m := prodMod param b
  let sumTerm : PolyList (ℕ × ℕ) := (List.range b).flatMap fun i =>
    ((wPoly i).sub (sPoly.smul (halfMod param i : ℤ))).smul
      ((2 * coMod param b i : ℕ) : ℤ)
  let r0Term := (sPoly ++ ((tAZ.sub tAY).smul 2)).smul (m : ℤ)
  sumTerm.sub r0Term

/-- Effective integer height upper bound `H` for `G` and `J`, linear in `D.coeffSum`. -/
def heightBound (param : MixedRulerParam) (b g : ℕ) (D : PolyList ℕ) : ℕ :=
  let m := prodMod param b
  1 + D.coeffSum * (2 * (m + 1)) ^ g + 2 * (m + 1) * (b + 1)

/-- The height used in the scale test is at least one, including for the empty polynomial. -/
theorem one_le_heightBound (param : MixedRulerParam) (b g : ℕ) (D : PolyList ℕ) :
    1 ≤ heightBound param b g D := by
  unfold heightBound
  exact (Nat.le_add_right 1 _).trans (Nat.le_add_right _ _)

/-- Sum `∑_{i < b} (T(X_i, Y) - a)^4` (degree `≤ 4`). -/
def xSumPoly (b : ℕ) : PolyList (ℕ × ℕ) :=
  (List.range b).flatMap fun i => PolyList.pow ((tXY i).sub tAY) 4

/-- Geometric penalty terms 1–4 of the mixed-ruler polynomial. -/
def anchorPenalty (param : MixedRulerParam) (b g : ℕ) (D : PolyList ℕ) : PolyList (ℕ × ℕ) :=
  let l := max g 3
  let qN : ℤ := param.unitApprox.num
  let qD : ℤ := param.unitApprox.den
  let rD : ℤ := param.signThresh.den
  let M2 : ℤ := (param.penalty : ℤ) ^ 2
  let H : ℤ := (heightBound param b g D : ℤ)
  let c : ℤ := qD ^ 2 * rD
  let a2 := PolyList.pow tAY 2
  let Qa2s2l := PolyList.mul (PolyList.mul (qPoly b) a2) (PolyList.pow sPoly (2 * l))
  let abErr := (tAB.smul qD).sub (.const qN)
  let yzErr := (tYZ.smul qD).sub (.const qN)
  let term12 := (PolyList.mul Qa2s2l
    (PolyList.pow abErr 2 ++ PolyList.pow yzErr 2)).smul (rD * M2)
  let term3 := (PolyList.mul Qa2s2l a2).smul (c * M2)
  let term4 := (PolyList.pow sPoly (2 * l + 2)).smul (c * M2 * H ^ 16)
  term12 ++ term3 ++ term4

/-- Geometric penalty terms 5–6 of the mixed-ruler polynomial. -/
def ratioPenalty (param : MixedRulerParam) (b g : ℕ) : PolyList (ℕ × ℕ) :=
  let l := max g 3
  let cM2 : ℤ := (param.unitApprox.den : ℤ) ^ 2 * param.signThresh.den * (param.penalty : ℤ) ^ 2
  let duv := PolyList.pow (tAZ.sub tAY) 8 ++ PolyList.pow (tBY.sub tAY) 8
  let term5 := (PolyList.mul (PolyList.mul (qPoly b) (PolyList.pow sPoly (2 * l - 6))) duv).smul
    cM2
  let term6 := (PolyList.mul (PolyList.mul (qPoly b) (PolyList.pow sPoly (2 * l - 2)))
    (xSumPoly b)).smul cM2
  term5 ++ term6

/-- Arithmetic and reward terms 7–9 of the mixed-ruler polynomial. -/
def arithmeticReward (param : MixedRulerParam) (b g : ℕ) (D : PolyList ℕ) : PolyList (ℕ × ℕ) :=
  let l := max g 3
  let qD : ℤ := param.unitApprox.den
  let rN : ℤ := param.signThresh.num
  let rD : ℤ := param.signThresh.den
  let c : ℤ := qD ^ 2 * rD
  let a2 := PolyList.pow tAY 2
  let Qa2 := PolyList.mul (qPoly b) a2
  let term7 := (PolyList.mul Qa2 (PolyList.pow (gHomPoly param b g D) 2)).smul (4 * c)
  let term8 := (PolyList.mul (PolyList.mul Qa2 (PolyList.pow sPoly (2 * l - 2)))
    (PolyList.pow (jHomPoly param b) 2)).smul c
  let reward := ((p'Poly b).smul rD).sub ((pPoly b).smul rN)
  let term9 := (PolyList.mul (PolyList.mul a2 (PolyList.pow sPoly (2 * l))) reward).smul
    (-(qD ^ 2))
  term7 ++ term8 ++ term9

/-- For `D` in `b` unknowns with `D.degree ≤ g`, the mixed-ruler pair polynomial uses
`b + 4` labels and has degree at most `b + 2 * max g 3 + 4`. -/
def mixedRulerPoly (param : MixedRulerParam) (b g : ℕ) (D : PolyList ℕ) : PolyList (ℕ × ℕ) :=
  anchorPenalty param b g D ++ ratioPenalty param b g ++ arithmeticReward param b g D

end Percolation.Lattice.MixedRuler
