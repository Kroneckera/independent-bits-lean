/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.CombLaw
public import PosetLaws.Undecidability.QuadSystem
public import PosetLaws.Undecidability.QuadValidity.Centers
public import PosetLaws.Undecidability.QuadValidity.Events
public import PosetLaws.Undecidability.QuadValidity.Lift

/-!
# The instance of the display construction

Outline: GUIDE.md §6.8.

From a quadratic system `S` and a penalty `h` we build an instance `(L, Z)` of quadratic validity on
`B 34`. Each display `k` is the set of tag patterns around `center k`; a *term* `(k, e, c)` stands
for `c` times the mass of the payload event `e` (`evMass`, `QuadValidity/Events`) under the
payload law of display `k`, and a list of terms has a value on every family of payload laws
(`lawVal`). Residuals are lists of terms, besides the tag and neighbour residuals, which compare
tag patterns. The forms `Lⱼ` are the multiples `h r` of the residuals, and `Z` is the output of the
last squaring gate (`instanceOf`). The values of all these forms are in `QuadValidity/Evaluation`,
and `QuadValidity/Computability` shows that the instance is primitive recursive in `S` and `h`.

Layout (display indices): `0` the free scalar `x`; `1 + i / 10` the register display of `vᵢ`
(bit `i % 10`, with bits `10, 11` of means `x, 1 - x`); `49 + i` the table display of register
`i` (bits `0–4` of mean `aᵢ = 8 sᵢ`, bit `5` of mean `q`, bits `6–9` of means `t, t², t⁴, t⁸`,
bits `10, 11` complementary to `aᵢ, q`); `524 + i` the comparison display of register `i`, of law
`w₁₂(sᵢ, t)`; `999 + γ / 4` the display of gate `γ`, with bits `P, C, H` at `3m, 3m + 1, 3m + 2`,
`m = γ % 4`. Gates: `k < 16` square the previous reading (`x ↦ x²`, so gate `k` reads
`x^(2^(k+1))`, `t` at gate `8`, `z` at gate `15`); `16 + p` multiply two scale readings; `22`
multiplies `x` and `z` and its output is the forcing residual; `23 + i` is the reciprocal gate
`aᵢ (vᵢ + 8x)/9 = 8x/9`; `498 + o` multiplies the two registers of the `o`-th quadratic term.
All gates are packed four to a display. No residual fixes the bit of mean `q`: summing the
comparison residuals over the payload forces `q D₀³ ≈ 1`.
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset

/-! ### Payload laws and the values of terms -/

/-- The tag patterns, in a fixed order. -/
def tagList : List (Cube 22) := cubeList 22

/-- The nominal payload law of display `k`: the masses at its center tag pattern, normalized by
the fair tag mass `2⁻²²`. -/
noncomputable def nomLaw (μ : Cube 34 → ℝ) (k : ℕ) (y : Cube 12) : ℝ :=
  2 ^ 22 * μ (join (center k) y)

/-! ### Terms and residuals as linear forms -/

/-- A term `(k, e, c)`: `c` times the mass of the event `e` under the payload law of display
`k`. -/
abbrev Term : Type := ℕ × ℕ × ℤ

/-- The linear form of a term. -/
def termForm (t : Term) : LinForm (Cube 34) :=
  (payList.filter (eventOf t.2.1)).map fun y => (join (center t.1) y, t.2.2)

/-- The linear form of a list of terms. -/
def resForm (r : List Term) : LinForm (Cube 34) := r.flatMap termForm

/-- The value of a list of terms on a family of payload laws, one per display. -/
noncomputable def lawVal (ν : ℕ → Cube 12 → ℝ) (r : List Term) : ℝ :=
  (r.map fun t => (t.2.2 : ℝ) * evMass (ν t.1) t.2.1).sum

/-- The negated terms. -/
def negR (r : List Term) : List Term := r.map fun t => (t.1, t.2.1, -t.2.2)

/-- The terms multiplied by `c`. -/
def smulR (c : ℤ) (r : List Term) : List Term := r.map fun t => (t.1, t.2.1, c * t.2.2)

/-! ### Layout -/

/-- The number of registers. -/
def nReg : ℕ := 475

/-- The display of the free scalar `x` (bit `0`). -/
def xDisp : ℕ := 0

/-- The register display of register `i` (bit `i % 10`; bits `10, 11` of means `x, 1 - x`). -/
def regDisp (i : ℕ) : ℕ := 1 + i / 10

/-- The table display of register `i`. -/
def tabDisp (i : ℕ) : ℕ := 49 + i

/-- The comparison display of register `i`. -/
def cmpDisp (i : ℕ) : ℕ := 524 + i

/-- The display of gate `γ`. -/
def gateDisp (γ : ℕ) : ℕ := 999 + γ / 4

/-- The event `P` of gate `γ`. -/
def gP (γ : ℕ) : ℕ := bitEv (3 * (γ % 4))
/-- The event `C` of gate `γ`. -/
def gC (γ : ℕ) : ℕ := bitEv (3 * (γ % 4) + 1)
/-- The event `H` of gate `γ`. -/
def gH (γ : ℕ) : ℕ := bitEv (3 * (γ % 4) + 2)
/-- The event `PH` of gate `γ`. -/
def gPH (γ : ℕ) : ℕ := pairEv (3 * (γ % 4)) (3 * (γ % 4) + 2)
/-- The event `CH` of gate `γ`. -/
def gCH (γ : ℕ) : ℕ := pairEv (3 * (γ % 4) + 1) (3 * (γ % 4) + 2)

/-! ### Readings -/

/-- The free scalar `x`. -/
def xR : List Term := [(xDisp, bitEv 0, 1)]

/-- The output `E[PH]` of gate `γ`. -/
def outR (γ : ℕ) : List Term := [(gateDisp γ, gPH γ, 1)]

/-- The register reading `vᵢ`. -/
def vR (i : ℕ) : List Term := [(regDisp i, bitEv (i % 10), 1)]

/-- The reading `aᵢ = 8 sᵢ`. -/
def aR (i : ℕ) : List Term := [(tabDisp i, bitEv 0, 1)]

/-- The squaring chain: `x`, then the output of gate `k - 1`. -/
def chainR : ℕ → List Term
  | 0 => xR
  | k + 1 => outR k

/-- The scale reading `t^(2^s)`, `s < 4`: the output of gate `8 + s`. -/
def scaleR (s : ℕ) : List Term := outR (8 + s)

/-- The six pairs of scale indices. -/
def scalePair (p : ℕ) : ℕ × ℕ := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)].getD p (0, 0)

/-! ### Residuals -/

/-- The four residuals of gate `γ` with inputs `a` and `b / β`:
`EP - a`, `EC - (1 - a)`, `β EH - b`, `E[(P + C) H] - EH`. -/
def gateRes (γ : ℕ) (a b : List Term) (β : ℤ) : List (List Term) :=
  [(gateDisp γ, gP γ, 1) :: negR a,
    (gateDisp γ, gC γ, 1) :: (gateDisp γ, 0, -1) :: a,
    (gateDisp γ, gH γ, β) :: negR b,
    [(gateDisp γ, gPH γ, 1), (gateDisp γ, gCH γ, 1), (gateDisp γ, gH γ, -1)]]

/-- Register displays: `EX - x`, `EX' - (1 - x)` per display, `E[(X + X') V] - EV` per register. -/
def regRes : List (List Term) :=
  ((List.range 48).flatMap fun g =>
    [[(1 + g, bitEv 10, 1), (xDisp, bitEv 0, -1)],
      [(1 + g, bitEv 11, 1), (1 + g, 0, -1), (xDisp, bitEv 0, 1)]]) ++
  (List.range nReg).map fun i =>
    [(regDisp i, pairEv 10 (i % 10), 1), (regDisp i, pairEv 11 (i % 10), 1),
      (regDisp i, bitEv (i % 10), -1)]

/-- The squaring gates. -/
def chainRes : List (List Term) :=
  (List.range 16).flatMap fun k => gateRes k (chainR k) (chainR k) 1

/-- The gates multiplying two scale readings. -/
def pairRes : List (List Term) :=
  (List.range 6).flatMap fun p =>
    gateRes (16 + p) (scaleR (scalePair p).1) (scaleR (scalePair p).2) 1

/-- The forcing gate `x z` and its output, the forcing residual. -/
def forceRes : List (List Term) := gateRes 22 xR (outR 15) 1 ++ [outR 22]

/-- The reciprocal gates `aᵢ (vᵢ + 8x)/9 = 8x/9`. -/
def recRes : List (List Term) :=
  (List.range nReg).flatMap fun i =>
    gateRes (23 + i) (aR i) (vR i ++ smulR 8 xR) 9 ++ [smulR 9 (outR (23 + i)) ++ smulR (-8) xR]

/-- The table display of register `i`: equal means of the five copies, the complements, the scale
bits, the complement tests of the first six bits against the first ten, and the joint means of
the scale bits. -/
def tabResOf (i : ℕ) : List (List Term) :=
  ((List.range 4).map fun r => [(tabDisp i, bitEv (r + 1), 1), (tabDisp i, bitEv 0, -1)]) ++
  [[(tabDisp i, bitEv 10, 1), (tabDisp i, 0, -1), (tabDisp i, bitEv 0, 1)],
    [(tabDisp i, bitEv 11, 1), (tabDisp i, 0, -1), (tabDisp i, bitEv 5, 1)]] ++
  ((List.range 4).map fun s => (tabDisp i, bitEv (6 + s), 1) :: negR (scaleR s)) ++
  ((List.range 6).flatMap fun u => ((List.range 10).filter (· ≠ u)).map fun w =>
    [(tabDisp i, pairEv u w, 1), (tabDisp i, pairEv (if u < 5 then 10 else 11) w, 1),
      (tabDisp i, bitEv w, -1)]) ++
  ((List.range 6).map fun p =>
    (tabDisp i, pairEv (6 + (scalePair p).1) (6 + (scalePair p).2), 1) :: negR (outR (16 + p)))

/-- The table displays. -/
def tabRes : List (List Term) := (List.range nReg).flatMap tabResOf

/-- The comparison display of register `i`: at each payload `y`,
`720 · 8⁵ · w(y) - ∑ c(y, a, j) 8^(5-a) E[Q A₀ ⋯ A_{a-1} S(j)]`. -/
def cmpResOf (i : ℕ) : List (List Term) :=
  payList.map fun y => (cmpDisp i, atomEv y, 720 * 8 ^ 5) ::
    ((List.range 6).flatMap fun a => (List.range 10).map fun j =>
      (tabDisp i, monoEv a j, -(combCoeff y a j * 8 ^ (5 - a))))

/-- The comparison displays. -/
def cmpRes : List (List Term) := (List.range nReg).flatMap cmpResOf

/-- The residuals that do not depend on the system. -/
def fixedRes : List (List Term) :=
  regRes ++ chainRes ++ pairRes ++ forceRes ++ recRes ++ tabRes ++ cmpRes

/-- The quadratic term occurrences of a system, in order. -/
def occs (S : QuadSystem) : List (ℤ × ℕ × ℕ) := S.flatMap (·.1)

/-- The product gates, one per quadratic term occurrence. -/
def prodRes (S : QuadSystem) : List (List Term) :=
  (List.range (occs S).length).flatMap fun o =>
    gateRes (498 + o) (vR ((occs S).getD o (0, 0, 0)).2.1) (vR ((occs S).getD o (0, 0, 0)).2.2) 1

/-- The number of quadratic term occurrences before equation `p`. -/
def occOffset (S : QuadSystem) (p : ℕ) : ℕ := ((S.take p).map (·.1.length)).sum

/-- Equation `p` multiplied by `x²`: products from the product gates, `x vᵢ` from the register
displays, `x²` from gate `0`. -/
def eqResOf (S : QuadSystem) (p : ℕ) : List Term :=
  ((List.range (S.getD p ([], [], 0)).1.length).map fun r =>
    (gateDisp (498 + occOffset S p + r), gPH (498 + occOffset S p + r),
      ((S.getD p ([], [], 0)).1.getD r (0, 0, 0)).1)) ++
  ((S.getD p ([], [], 0)).2.1.map fun t => (regDisp t.2, pairEv 10 (t.2 % 10), t.1)) ++
  [(gateDisp 0, gPH 0, (S.getD p ([], [], 0)).2.2)]

/-- The equation residuals. -/
def eqRes (S : QuadSystem) : List (List Term) := (List.range S.length).map (eqResOf S)

/-- All display residuals. -/
def dispRes (S : QuadSystem) : List (List Term) := fixedRes ++ prodRes S ++ eqRes S

/-- The tag residuals `μ(b, ·) - μ(0, ·)` (total masses), one per tag pattern. -/
def tagRes : List (LinForm (Cube 34)) :=
  tagList.map fun b =>
    (payList.map fun y => (join b y, 1)) ++ payList.map fun y => (join (fun _ => false) y, -1)

/-- The neighbour residuals: the mass of payload bit `j` at a center minus at a tag neighbour. -/
def nbRes : List (LinForm (Cube 34)) :=
  (List.range numDisplays).flatMap fun k => (List.finRange 22).flatMap fun i =>
    (List.finRange 12).map fun j =>
      ((payList.filter (· j)).map fun y => (join (center k) y, 1)) ++
        (payList.filter (· j)).map fun y => (join (flipTag (center k) i) y, -1)

/-- All residuals. -/
def residuals (S : QuadSystem) : List (LinForm (Cube 34)) :=
  tagRes ++ nbRes ++ (dispRes S).map resForm

/-- The form `Z`: the output of gate `15`, the reading of `z = x^65536`. -/
def zForm : LinForm (Cube 34) := resForm (outR 15)

/-- **The instance** of a system `S` and a penalty `h`: the multiples `h r` of the residuals, and
`Z`. -/
def instanceOf (S : QuadSystem) (h : ℕ) : List (LinForm (Cube 34)) × LinForm (Cube 34) :=
  ((residuals S).map (LinForm.smul h), zForm)

end PosetLaws.Undecidability
