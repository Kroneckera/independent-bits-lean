/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.Floor.Div
public import Percolation.Undecidability.Lattice.UniformFlag.Rule.Constants
public import Percolation.Undecidability.Syntax.Comp

/-!
# Residuals of the uniform substitution rule

Outline: `GUIDE.md` §10.18. Two clock comparisons set the precision for a frame of short steps. A
first ratio tests signs; a mixed ratio reads coordinates. Substituting those readings into the
three arithmetic checks gives a list of residuals and hence a single pair polynomial.
-/

@[expose] public section

open Filter Finset PosetLaws

namespace Percolation

variable {V : Type*} {S : Set V} {μ ν : V → ℝ}

/-- Definedness of a rational form only depends on the variables it uses. -/
theorem RatForm.UsesOnly.defined_congr {r : RatForm V} (hr : r.UsesOnly S)
    (h : ∀ e ∈ S, μ e = ν e) : r.Defined μ ↔ r.Defined ν := by
  rw [RatForm.Defined, RatForm.Defined, hr.2.eval_congr h]

/-- Definedness of a logarithmic form only depends on the variables it uses. -/
theorem LogForm.UsesOnly.defined_congr {E : LogForm V} (hE : E.UsesOnly S)
    (h : ∀ e ∈ S, μ e = ν e) : E.Defined μ ↔ E.Defined ν := by
  simp only [LogForm.Defined]
  refine forall₂_congr fun t ht => ?_
  rw [(hE t ht).defined_congr h, (hE t ht).eval_congr h]

/-- Evaluation of a logarithmic form only depends on the variables it uses. -/
theorem LogForm.UsesOnly.eval_congr {E : LogForm V} (hE : E.UsesOnly S)
    (h : ∀ e ∈ S, μ e = ν e) : E.eval μ = E.eval ν := by
  simp only [LogForm.eval]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  rw [(hE t ht).eval_congr h]

end Percolation

namespace Percolation.Lattice.UniformFlag

/-- Scale-comparison `LogForm`s (with explicit label offsets). -/
def scaleFormsRaw (nP nC : ℕ) (w : RatForm (ℕ × ℕ)) (S1 S2 : LogForm (ℕ × ℕ))
    (D1s D2s : List (LogForm (ℕ × ℕ))) (N d H : ℕ) : List (LogForm (ℕ × ℕ)) :=
  let f1 := S1 - (N : ℚ) • (.log (.const 2) - .log w)
  let f2 := D1s.map fun D1 => S2 - D1 - (N : ℚ) • (.log (.const (2 * H : ℕ)) - .log w)
  let f3 := D2s.flatMap fun D2 => (List.range d).map fun i =>
    pairLog 0 (yLabel nP nC d i) - D2 + .log w
  f1 :: (f2 ++ f3)

/-- Scale-comparison `LogForm`s:
`S_1 > N log(2 / w)`, `S_2 > D_1 + N log(2 H / w)`, `D(A, Y_i) > D_2 + log(1 / w)`. -/
def scaleForms (ph : ScaleBlock) (cl : ClockBlock) (N d H : ℕ) : List (LogForm (ℕ × ℕ)) :=
  scaleFormsRaw ph.labels cl.extraLabels ph.scale
    (cl.time (clock1Off ph.labels))
    (cl.time (clock2Off ph.labels cl.extraLabels))
    (cl.dists (clock1Off ph.labels))
    (cl.dists (clock2Off ph.labels cl.extraLabels)) N d H

/-- Frame residuals (with explicit label offsets). -/
def frameTestsRaw (nP nC : ℕ) (w : RatForm (ℕ × ℕ)) (d : ℕ) : List (RatForm (ℕ × ℕ)) :=
  let u0 := uLabel nP nC 0
  let c0 := cLabel nP nC d
  let wTests := (List.range d).map fun j => w / pairVar 0 (uLabel nP nC j)
  let anchor :=
    [(1 - pairVar u0 0).neZero,
     (1 - pairVar 0 c0).neZero,
     (pairVar u0 c0 - pairVar u0 0 * pairVar 0 c0) ^ 2 /
       (.const (shortStepConst d) * pairVar u0 0 ^ 5 * pairVar 0 c0 ^ 2)]
  let shortPairs : List (ℕ × ℕ) :=
    ((List.range d).map fun j => (0, uLabel nP nC j)) ++
    ((List.range d).map fun i => (yLabel nP nC d i, y'Label nP nC d i))
  let short := shortPairs.flatMap fun e =>
    [(1 - pairVar e.1 e.2).neZero,
     (pairVar u0 0 / (.const 2 * pairVar e.1 e.2)) ^ (2 * d + 4)]
  wTests ++ anchor ++ short

/-- Frame residuals: `T(A, U_j) > w`, anchor `shortStepResidual` on `(U_0, A, C)`, and
short-pair residuals `(u / (2 T(e))) ^ (2 d + 4)` and separation on `(A, U_j), (Y_i, Y_i')`. -/
def frameTests (ph : ScaleBlock) (cl : ClockBlock) (d : ℕ) : List (RatForm (ℕ × ℕ)) :=
  frameTestsRaw ph.labels cl.extraLabels ph.scale d

/-- First ratio `R_i(X) = T(Y_i, X) / T(Y_i, A)`. -/
def rForm (nP nC d i X : ℕ) : RatForm (ℕ × ℕ) :=
  pairVar (yLabel nP nC d i) X / pairVar (yLabel nP nC d i) 0

/-- Second-order mixed ratio `V_i(X) = T(Y_i', X) / (T(Y_i', A) * R_i(X)) - 1`. -/
def vForm (nP nC d i X : ℕ) : RatForm (ℕ × ℕ) :=
  pairVar (y'Label nP nC d i) X / (pairVar (y'Label nP nC d i) 0 * rForm nP nC d i X) - 1

/-- Coordinate reading `z_j(X) = V_i(X) / V_i(U_j)` where `i = (j + d - 1) % d`. -/
def slotCoordForm (nP nC d j X : ℕ) : RatForm (ℕ × ℕ) :=
  let i := (j + d - 1) % d
  vForm nP nC d i X / vForm nP nC d i (uLabel nP nC j)

/-- Slot reading for arithmetic unknown `s < b + 3` (`mark = s / d`, `coord = s % d`). -/
def slotForm (nP nC d s : ℕ) : RatForm (ℕ × ℕ) :=
  slotCoordForm nP nC d (s % d) (markLabel nP nC d (s / d))

/-- Readout residuals (with explicit label offsets). -/
def readoutTestsRaw (nP nC : ℕ) (w : RatForm (ℕ × ℕ)) (S2 : LogForm (ℕ × ℕ)) (d b : ℕ) :
    List (RatForm (ℕ × ℕ)) :=
  let G := rForm nP nC d 0 (uLabel nP nC 0)
  let gTest := [w / (G - 1)]
  let rTests := (List.range d).flatMap fun i => (List.range d).map fun j =>
    S2.testExpMul (if i = j then rForm nP nC d i (uLabel nP nC j) / G - 1
      else rForm nP nC d i (uLabel nP nC j) - 1)
  let yTests := (List.range d).map fun i =>
    S2.testExpMul (pairVar (y'Label nP nC d i) 0 / pairVar (yLabel nP nC d i) 0 - 1)
  let vTests := (List.range d).flatMap fun i => (List.range d).flatMap fun j =>
    let ip := (i + 1) % d
    if j = ip then []
    else [S2.testExpMul (vForm nP nC d i (uLabel nP nC j) / vForm nP nC d i (uLabel nP nC ip))]
  let markRange := (List.range (numMarks d b)).map fun k =>
    (-S2).testExpMul ((pairVar 0 (markLabel nP nC d k))⁻¹)
  let signTests := (List.range (b + 1)).map fun s =>
    .const 2 / rForm nP nC d (s % d) (markLabel nP nC d (s / d))
  let mTest := [1 / (w * slotForm nP nC d b)]
  gTest ++ rTests ++ yTests ++ vTests ++ markRange ++ signTests ++ mTest

/-- Readout residuals (`G = R_0(U_0)`, `w / (G - 1)`, `e^S (R_i(U_j) / G^{δ_{ij}} - 1)`,
`e^S (T(Y_i', A) / T(Y_i, A) - 1)`, `e^S V_i(U_j) / V_i(U_{i^+})`, mark ranges `e^{-S} / T(A, X)`,
sign tests `2 / R_j(X)`, and `1 / (w * M)`). -/
def readoutTests (ph : ScaleBlock) (cl : ClockBlock) (d b : ℕ) : List (RatForm (ℕ × ℕ)) :=
  readoutTestsRaw ph.labels cl.extraLabels ph.scale
    (cl.time (clock2Off ph.labels cl.extraLabels)) d b

/-- Arithmetic residuals: `2 * D_0 ^ k * F(slotForm 0, …, slotForm (b + 2))` for the three
polynomials `intCheckPoly d b`, `coprimeCheckPoly b`, `clearedTargetPoly b g P`. -/
def arithTests (nP nC d b g : ℕ) (P : PolyList ℕ) : List (RatForm (ℕ × ℕ)) :=
  let k := arithDeg d b g
  let c : RatForm (ℕ × ℕ) := .const ((2 * frameDenom d ^ k : ℕ) : ℚ)
  [c * PolyList.comp (b + 3) k (intCheckPoly d b) (slotForm nP nC d),
   c * PolyList.comp (b + 3) k (coprimeCheckPoly b) (slotForm nP nC d),
   c * PolyList.comp (b + 3) k (clearedTargetPoly b g P) (slotForm nP nC d)]

/-- Static residuals (independent of `P`). -/
def staticTests (ph : ScaleBlock) (cl : ClockBlock) (d b : ℕ) : List (RatForm (ℕ × ℕ)) :=
  ph.tests ++ cl.tests (clock1Off ph.labels) ++ cl.tests (clock2Off ph.labels cl.extraLabels) ++
    frameTests ph cl d ++ readoutTests ph cl d b

/-- Full residual list of the substitution rule. -/
def ruleTests (ph : ScaleBlock) (cl : ClockBlock) (N d b g : ℕ) (P : PolyList ℕ) :
    List (RatForm (ℕ × ℕ)) :=
  staticTests ph cl d b ++
    ((scaleForms ph cl N d (arithHeight d b g P)).map LogForm.testPos) ++
    arithTests ph.labels cl.extraLabels d b g P

/-- **The substitution-rule pair polynomial** `F_P = testPoly (ruleTests ...)`. -/
def rulePoly (ph : ScaleBlock) (cl : ClockBlock) (N d b g : ℕ) (P : PolyList ℕ) :
    PolyList (ℕ × ℕ) :=
  testPoly (ruleTests ph cl N d b g P)

/-- Sum of degrees of the `b + 3` slot readings. -/
def slotDegSum (nP nC d b : ℕ) : ℕ :=
  ((List.range (b + 3)).map fun s => (slotForm nP nC d s).degree).sum

/-- Degree bound for `rulePoly ph cl N d b g P` (independent of the coefficients of `P`). -/
def ruleDegree (ph : ScaleBlock) (cl : ClockBlock) (N d b g : ℕ) : ℕ :=
  2 * (((staticTests ph cl d b).map RatForm.degree).sum +
    ((scaleForms ph cl N d 1).map LogForm.degreeBound).sum +
    3 * ((arithDeg d b g + 1) * slotDegSum ph.labels cl.extraLabels d b))

/-- The probe preceding column `j` has pivot `j`, including when `j = 0`. -/
theorem pivot_predecessor {d : ℕ} (j : Fin d) :
    ((j.val + d - 1) % d + 1) % d = j.val := by
  rw [Nat.mod_add_mod, Nat.sub_add_cancel (by have := j.isLt; omega), Nat.add_mod_right,
    Nat.mod_eq_of_lt j.isLt]

/-- Every slot has a mark in the reserved block. -/
theorem div_lt_numMarks {s d b : ℕ} (hd : 0 < d) (hs : s < b + 3) :
    s / d < numMarks d b :=
  Nat.div_lt_of_lt_mul (hs.trans_le (le_smul_ceilDiv hd))

section Ratios

variable {d nP nC : ℕ} {p : unitInterval} {x : ℕ → Site d}

/-- Positivity of the kernel makes each first ratio well defined. -/
theorem defined_rForm (hp : 0 < p) (i X : ℕ) :
    (rForm nP nC d i X).Defined (pairReading p x) :=
  RatForm.defined_div.mpr ⟨defined_pairVar _ _ _, defined_pairVar _ _ _, by
    rw [eval_pairVar]; exact (twoPoint_pos hp _ _).ne'⟩

/-- The first ratio is strictly positive at any positive bias. -/
theorem eval_rForm_pos (hp : 0 < p) (i X : ℕ) :
    0 < (rForm nP nC d i X).eval (pairReading p x) := by
  rw [rForm, RatForm.eval_div, eval_pairVar, eval_pairVar]
  exact div_pos (twoPoint_pos hp _ _) (twoPoint_pos hp _ _)

/-- Positivity of the kernel also makes the mixed ratio well defined. -/
theorem defined_vForm (hp : 0 < p) (i X : ℕ) :
    (vForm nP nC d i X).Defined (pairReading p x) := by
  refine RatForm.defined_sub.mpr ⟨RatForm.defined_div.mpr ⟨defined_pairVar _ _ _,
    RatForm.defined_mul.mpr ⟨defined_pairVar _ _ _, defined_rForm hp i X⟩, ?_⟩,
    RatForm.defined_one⟩
  rw [RatForm.eval_mul, eval_pairVar]
  exact (mul_pos (twoPoint_pos hp _ _) (eval_rForm_pos hp i X)).ne'

/-- Formula for the mixed ratio at a placement. -/
theorem eval_vForm (hp : 0 < p) (i X : ℕ) :
    (vForm nP nC d i X).eval (pairReading p x) =
      twoPoint p (x (y'Label nP nC d i)) (x X) /
        (twoPoint p (x (y'Label nP nC d i)) (x 0) *
          (twoPoint p (x (yLabel nP nC d i)) (x X) /
            twoPoint p (x (yLabel nP nC d i)) (x 0))) - 1 := by
  have h := (RatForm.defined_sub.mp (defined_vForm (nP := nP) (nC := nC) (x := x) hp i X)).1
  rw [vForm, RatForm.eval_sub h RatForm.defined_one, RatForm.eval_one, RatForm.eval_div,
    RatForm.eval_mul, rForm, RatForm.eval_div, eval_pairVar, eval_pairVar, eval_pairVar,
    eval_pairVar]

end Ratios

end Percolation.Lattice.UniformFlag
