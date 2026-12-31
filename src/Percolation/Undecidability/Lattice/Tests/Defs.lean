/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.ShortSteps
public import Percolation.Undecidability.Lattice.Labels
public import Percolation.Undecidability.Lattice.Soundness.Defs
public import Percolation.Undecidability.Lattice.Tests.Constants
public import Percolation.Undecidability.Syntax.Matrix

/-!
# The list of tests, as syntax

Outline: `GUIDE.md` §10.12.

All tests of the algorithm are residuals in the pair variables `T(i, j)` of labels, which are
natural numbers (`pairVar i j`, `pairLog i j = -ln T(i, j)`). Every group of labels occupies an
interval of numbers with a given first label:

* the *chain* of the phase test: `Z = o`, `Z' = o + 1`, `U_j = o + 2 + j`;
* the *anchor* `S_0, S_1, S_2 = o, o + 1, o + 2`, three sites in a row;
* a *clock* with the grid labels `X_z = o + k`, where `k < (m + 1) ^ d` is the number of `z` (the
  digits of `k` in base `m + 1` are the coordinates of `z`), and with the sensors
  `T_i^± = sensorLabel o d m i s`, where the sign is `(-1) ^ s`, `s < 2`;
* the *grid* `P_z = o + k`, `k < (l + 1) ^ d`, with the origin `O = o`;
* the *probes* `Y_i = o + 2 i` and `Y_i' = o + 2 i + 1`;
* the *unknowns* `V_j = o + j`.

The lists of residuals are `phaseTests`, `anchorTests`, `shortTests` (for the pairs of labels
`shortPairs`), `clockTests`, `distinctTests`, `inverseTests`, `fitTests`, and the residuals
`LogForm.testPos` of the strict comparisons `firstForm`, `orderForms`, `heightForms`, `rangeForms`.
The values that are inserted into the polynomial of the arithmetic test are `valueForm`. The
conditions behind the residuals are the hypotheses of `lt_criticalBias_of_forall_lt_chainBound`,
`shortStepResidual`, and the structures `Clock.Accepts` and `Reader.Accepts`.
-/

@[expose] public section

namespace Percolation.Lattice

/-! ### The phase test -/

/-- The expression `ρ = z (1 - z) / (2 d)` with `z = T(Z, Z')`. -/
def massForm (o d : ℕ) : RatForm (ℕ × ℕ) :=
  pairVar o (o + 1) * (1 - pairVar o (o + 1)) / .const (2 * d)

/-- The expression `T_j = T(U_j, U_{j+1})`. -/
def chainStep (o j : ℕ) : RatForm (ℕ × ℕ) :=
  pairVar (o + 2 + j) (o + 2 + (j + 1))

/-- The expression `w = ρ ∏ T_j ^ A / C₀`. -/
def scaleForm (o d : ℕ) : RatForm (ℕ × ℕ) :=
  massForm o d * ((List.range (phaseLength d)).map fun j => chainStep o j ^ armExp d).prod /
    .const (phaseScale d)

/-- The expression `c ρ ^ a T_j ^ b`. -/
def boundForm (o d j : ℕ) : RatForm (ℕ × ℕ) :=
  massForm o d ^ biasExp d * chainStep o j ^ valueExp d / .const (phaseConst d)

/-- The residuals `T(U_0, U_m) / (c ρ ^ a T_j ^ b)` of the phase test. -/
def phaseTests (o d : ℕ) : List (RatForm (ℕ × ℕ)) :=
  (List.range (phaseLength d)).map fun j =>
    pairVar (o + 2) (o + 2 + phaseLength d) / boundForm o d j

/-! ### The anchor and the short pairs -/

/-- The residuals of the anchor `S_0, S_1, S_2`: consecutive sites are different, and
`(T(S_0, S_2) - u v)² / (C u ^ 5 v ^ 2)` for `u = T(S_0, S_1)`, `v = T(S_1, S_2)`. -/
def anchorTests (o d : ℕ) : List (RatForm (ℕ × ℕ)) :=
  [(1 - pairVar o (o + 1)).neZero, (1 - pairVar (o + 1) (o + 2)).neZero,
    (pairVar o (o + 2) - pairVar o (o + 1) * pairVar (o + 1) (o + 2)) ^ 2 /
      (.const (shortStepConst d) * pairVar o (o + 1) ^ 5 * pairVar (o + 1) (o + 2) ^ 2)]

/-- The pairs of labels that are designated short: the pairs of probes, with the first label `o'`,
and the steps of the grid of side `l` with the first label `o`. -/
def shortPairs (o o' d l : ℕ) : List (ℕ × ℕ) :=
  ((List.range d).map fun i => (o' + 2 * i, o' + 2 * i + 1)) ++
    (List.range ((l + 1) ^ d)).flatMap fun k => (List.range d).flatMap fun i =>
      if digit (l + 1) k i = l then [] else [(o + k, o + (k + (l + 1) ^ i))]

/-- The residuals `(u / (2 T(i, j))) ^ q` of the designated short pairs `(i, j)` of the list `l`,
where `u = T(S_0, S_1)` for the anchor with the first label `o`. -/
def shortTests (o q : ℕ) (l : List (ℕ × ℕ)) : List (RatForm (ℕ × ℕ)) :=
  l.map fun e => (pairVar o (o + 1) / (.const 2 * pairVar e.1 e.2)) ^ q

/-! ### Clocks -/

/-- The label of the sensor `T_i^+` (`s = 0`) or `T_i^-` (`s = 1`) of the clock with the first label
`o` and the side `m`. -/
def sensorLabel (o d m i s : ℕ) : ℕ :=
  o + ((m + 1) ^ d + (2 * i + s))

/-- The unit `R = ℓ(T_0^+, X_e) - ℓ(T_0^+, X_0)` of a clock. -/
def unitForm (o d m : ℕ) : LogForm (ℕ × ℕ) :=
  pairLog (sensorLabel o d m 0 0) (o + 1) - pairLog (sensorLabel o d m 0 0) (o + 0)

/-- The time `S = 2 ℓ(X_0, X_e) - ℓ(X_0, X_{2 e})` of a clock. -/
def timeForm (o : ℕ) : LogForm (ℕ × ℕ) :=
  (2 : ℚ) • pairLog (o + 0) (o + 1) - pairLog (o + 0) (o + 2)

/-- The comparison `ℓ(X_0, X_z) < 2 d m R` of a clock, for the grid point number `k`. -/
def spreadForm (o d m k : ℕ) : LogForm (ℕ × ℕ) :=
  ((2 * d * m : ℕ) : ℚ) • unitForm o d m - pairLog (o + 0) (o + k)

/-- The error `ℓ(T_i^±, X_z) - ℓ(T_i^±, X_0) ∓ R zᵢ` of a sensor, for the grid point number `k`. -/
def sensorForm (o d m k i s : ℕ) : LogForm (ℕ × ℕ) :=
  pairLog (sensorLabel o d m i s) (o + k) - pairLog (sensorLabel o d m i s) (o + 0) -
    (((1 - 2 * s) * digit (m + 1) k i : ℤ) : ℚ) • unitForm o d m

/-- The residuals of the acceptance of a clock with the first label `o` and the side `m`. -/
def clockTests (o d m : ℕ) : List (RatForm (ℕ × ℕ)) :=
  (unitForm o d m).testPos :: (List.range ((m + 1) ^ d)).flatMap fun k =>
    (spreadForm o d m k).testPos :: (List.range d).flatMap fun i =>
      (List.range 2).map fun s => (sensorForm o d m k i s).testBounded

/-! ### The order of the scales

The first labels are `o₁` and `o₂` for the clocks, `o` for the grid, and `o'` for the probes. -/

/-- The comparison `M ln(2 / w) < S₁` of the first clock with the scale `w`. -/
def firstForm (o₁ M : ℕ) (w : RatForm (ℕ × ℕ)) : LogForm (ℕ × ℕ) :=
  timeForm o₁ - (M : ℚ) • (.log (.const 2) - .log w)

/-- The comparisons `ℓ(T_i^±, X_z) < ℓ(O, Y_j)` of the second clock with the probes. -/
def orderForms (o₂ o o' d m : ℕ) : List (LogForm (ℕ × ℕ)) :=
  (List.range ((m + 1) ^ d)).flatMap fun k => (List.range d).flatMap fun i =>
    (List.range 2).flatMap fun s => (List.range d).map fun j =>
      pairLog (o + 0) (o' + 2 * j) - pairLog (sensorLabel o₂ d m i s) (o₂ + k)

/-- The comparisons `ℓ(T_i^±, X_z) + M ln(2 H / w) < S` of the first clock with the time of the
second one. These are the only comparisons that contain the coefficients of the given polynomial,
through the number `H`. -/
def heightForms (o₁ o₂ d m M H : ℕ) (w : RatForm (ℕ × ℕ)) : List (LogForm (ℕ × ℕ)) :=
  (List.range ((m + 1) ^ d)).flatMap fun k => (List.range d).flatMap fun i =>
    (List.range 2).map fun s =>
      timeForm o₂ - pairLog (sensorLabel o₁ d m i s) (o₁ + k) -
        (M : ℚ) • (.log (.const (2 * H : ℕ)) - .log w)

/-! ### The readings -/

/-- The conditions that the labels `o, …, o + n - 1` are different. -/
def distinctTests (o n : ℕ) : List (RatForm (ℕ × ℕ)) :=
  (List.range n).flatMap fun k => (List.range k).map fun k' =>
    (1 - pairVar (o + k) (o + k')).neZero

/-- The reading `R_i(V) = T(Y_i', V) / T(Y_i, V)` of the probe `i` at the label `v`. -/
def ratioForm (o' i v : ℕ) : RatForm (ℕ × ℕ) :=
  pairVar (o' + 2 * i + 1) v / pairVar (o' + 2 * i) v

/-- The increment `A_{ij} = R_i(P_{e_j}) - R_i(O)`. -/
def slopeForm (o o' l i j : ℕ) : RatForm (ℕ × ℕ) :=
  ratioForm o' i (o + (l + 1) ^ j) - ratioForm o' i (o + 0)

/-- The residuals of `|(A⁻¹)_{ij}| < e ^ {K S}`, where `S` is the time of the second clock. -/
def inverseTests (o₂ o o' d l : ℕ) : List (RatForm (ℕ × ℕ)) :=
  (List.range d).flatMap fun i => (List.range d).map fun j =>
    ((-Reader.slopeRate d) • timeForm o₂).testExpMul (invForm d (slopeForm o o' l) i j)

/-- The residuals of `|R_i(P_z) - R_i(O) - ∑ⱼ A_{ij} zⱼ| < e ^ {-J S}`. -/
def fitTests (o₂ o o' d l : ℕ) : List (RatForm (ℕ × ℕ)) :=
  (List.range ((l + 1) ^ d)).flatMap fun k => (List.range d).map fun i =>
    (Reader.fitRate d • timeForm o₂).testExpMul
      (ratioForm o' i (o + k) - ratioForm o' i (o + 0) -
        ((List.range d).map fun j => slopeForm o o' l i j * .const (digit (l + 1) k j)).sum)

/-- The comparisons `ℓ(O, V_j) < δ S` for the unknowns `j < n`, with the first label `o₃`. -/
def rangeForms (o₂ o o₃ d n : ℕ) : List (LogForm (ℕ × ℕ)) :=
  (List.range n).map fun j => Reader.rangeRate d • timeForm o₂ - pairLog (o + 0) (o₃ + j)

/-- The value `q_j = (A⁻¹ (R_i(V_j) - R_i(O))_i)_0` of the unknown `j`. -/
def valueForm (o o' o₃ d l j : ℕ) : RatForm (ℕ × ℕ) :=
  ((List.range d).map fun i => invForm d (slopeForm o o' l) 0 i *
    (ratioForm o' i (o₃ + j) - ratioForm o' i (o + 0))).sum

/-! ### Computability -/

section Primrec

variable {α : Type*} [Primcodable α]

/-- `shortStepConst` is primitive recursive. -/
@[fun_prop]
theorem primrec_shortStepConst {d : α → ℕ} (hd : Primrec d) :
    Primrec fun x => shortStepConst (d x) := by
  unfold shortStepConst
  primrec

variable {o o' o₁ o₂ o₃ d m l n k i j s q M H v : α → ℕ} {w : α → RatForm (ℕ × ℕ)}

/-- `massForm` is primitive recursive. -/
@[fun_prop]
theorem primrec_massForm (ho : Primrec o) (hd : Primrec d) :
    Primrec fun x => massForm (o x) (d x) := by
  unfold massForm
  primrec

/-- `chainStep` is primitive recursive. -/
@[fun_prop]
theorem primrec_chainStep (ho : Primrec o) (hj : Primrec j) :
    Primrec fun x => chainStep (o x) (j x) := by
  unfold chainStep
  primrec

/-- `scaleForm` is primitive recursive. -/
@[fun_prop]
theorem primrec_scaleForm (ho : Primrec o) (hd : Primrec d) :
    Primrec fun x => scaleForm (o x) (d x) := by
  unfold scaleForm
  primrec

/-- `boundForm` is primitive recursive. -/
@[fun_prop]
theorem primrec_boundForm (ho : Primrec o) (hd : Primrec d) (hj : Primrec j) :
    Primrec fun x => boundForm (o x) (d x) (j x) := by
  unfold boundForm
  primrec

/-- `phaseTests` is primitive recursive. -/
@[fun_prop]
theorem primrec_phaseTests (ho : Primrec o) (hd : Primrec d) :
    Primrec fun x => phaseTests (o x) (d x) := by
  unfold phaseTests
  primrec

/-- `anchorTests` is primitive recursive. -/
@[fun_prop]
theorem primrec_anchorTests (ho : Primrec o) (hd : Primrec d) :
    Primrec fun x => anchorTests (o x) (d x) := by
  unfold anchorTests
  primrec

/-- `shortPairs` is primitive recursive. -/
@[fun_prop]
theorem primrec_shortPairs (ho : Primrec o) (ho' : Primrec o') (hd : Primrec d) (hl : Primrec l) :
    Primrec fun x => shortPairs (o x) (o' x) (d x) (l x) := by
  unfold shortPairs
  primrec

/-- `shortTests` is primitive recursive. -/
@[fun_prop]
theorem primrec_shortTests {e : α → List (ℕ × ℕ)} (ho : Primrec o) (hq : Primrec q)
    (he : Primrec e) : Primrec fun x => shortTests (o x) (q x) (e x) := by
  unfold shortTests
  primrec

/-- `sensorLabel` is primitive recursive. -/
@[fun_prop]
theorem primrec_sensorLabel (ho : Primrec o) (hd : Primrec d) (hm : Primrec m) (hi : Primrec i)
    (hs : Primrec s) : Primrec fun x => sensorLabel (o x) (d x) (m x) (i x) (s x) := by
  unfold sensorLabel
  primrec

/-- `unitForm` is primitive recursive. -/
@[fun_prop]
theorem primrec_unitForm (ho : Primrec o) (hd : Primrec d) (hm : Primrec m) :
    Primrec fun x => unitForm (o x) (d x) (m x) := by
  unfold unitForm
  primrec

/-- `timeForm` is primitive recursive. -/
@[fun_prop]
theorem primrec_timeForm (ho : Primrec o) : Primrec fun x => timeForm (o x) := by
  unfold timeForm
  primrec

/-- `spreadForm` is primitive recursive. -/
@[fun_prop]
theorem primrec_spreadForm (ho : Primrec o) (hd : Primrec d) (hm : Primrec m) (hk : Primrec k) :
    Primrec fun x => spreadForm (o x) (d x) (m x) (k x) := by
  unfold spreadForm
  primrec

/-- `sensorForm` is primitive recursive. -/
@[fun_prop]
theorem primrec_sensorForm (ho : Primrec o) (hd : Primrec d) (hm : Primrec m) (hk : Primrec k)
    (hi : Primrec i) (hs : Primrec s) :
    Primrec fun x => sensorForm (o x) (d x) (m x) (k x) (i x) (s x) := by
  unfold sensorForm
  primrec

/-- `clockTests` is primitive recursive. -/
@[fun_prop]
theorem primrec_clockTests (ho : Primrec o) (hd : Primrec d) (hm : Primrec m) :
    Primrec fun x => clockTests (o x) (d x) (m x) := by
  unfold clockTests
  primrec

/-- `firstForm` is primitive recursive. -/
@[fun_prop]
theorem primrec_firstForm (ho : Primrec o₁) (hM : Primrec M) (hw : Primrec w) :
    Primrec fun x => firstForm (o₁ x) (M x) (w x) := by
  unfold firstForm
  primrec

/-- `orderForms` is primitive recursive. -/
@[fun_prop]
theorem primrec_orderForms (ho₂ : Primrec o₂) (ho : Primrec o) (ho' : Primrec o')
    (hd : Primrec d) (hm : Primrec m) :
    Primrec fun x => orderForms (o₂ x) (o x) (o' x) (d x) (m x) := by
  unfold orderForms
  primrec

/-- `heightForms` is primitive recursive. -/
@[fun_prop]
theorem primrec_heightForms (ho₁ : Primrec o₁) (ho₂ : Primrec o₂) (hd : Primrec d)
    (hm : Primrec m) (hM : Primrec M) (hH : Primrec H) (hw : Primrec w) :
    Primrec fun x => heightForms (o₁ x) (o₂ x) (d x) (m x) (M x) (H x) (w x) := by
  unfold heightForms
  primrec

/-- `distinctTests` is primitive recursive. -/
@[fun_prop]
theorem primrec_distinctTests (ho : Primrec o) (hn : Primrec n) :
    Primrec fun x => distinctTests (o x) (n x) := by
  unfold distinctTests
  primrec

/-- `ratioForm` is primitive recursive. -/
@[fun_prop]
theorem primrec_ratioForm (ho' : Primrec o') (hi : Primrec i) (hv : Primrec v) :
    Primrec fun x => ratioForm (o' x) (i x) (v x) := by
  unfold ratioForm
  primrec

/-- `slopeForm` is primitive recursive. -/
@[fun_prop]
theorem primrec_slopeForm (ho : Primrec o) (ho' : Primrec o') (hl : Primrec l) (hi : Primrec i)
    (hj : Primrec j) : Primrec fun x => slopeForm (o x) (o' x) (l x) (i x) (j x) := by
  unfold slopeForm
  primrec

/-- `inverseTests` is primitive recursive. -/
@[fun_prop]
theorem primrec_inverseTests (ho₂ : Primrec o₂) (ho : Primrec o) (ho' : Primrec o')
    (hd : Primrec d) (hl : Primrec l) :
    Primrec fun x => inverseTests (o₂ x) (o x) (o' x) (d x) (l x) := by
  unfold inverseTests
  primrec

/-- `fitTests` is primitive recursive. -/
@[fun_prop]
theorem primrec_fitTests (ho₂ : Primrec o₂) (ho : Primrec o) (ho' : Primrec o')
    (hd : Primrec d) (hl : Primrec l) :
    Primrec fun x => fitTests (o₂ x) (o x) (o' x) (d x) (l x) := by
  unfold fitTests
  primrec

/-- `rangeForms` is primitive recursive. -/
@[fun_prop]
theorem primrec_rangeForms (ho₂ : Primrec o₂) (ho : Primrec o) (ho₃ : Primrec o₃)
    (hd : Primrec d) (hn : Primrec n) :
    Primrec fun x => rangeForms (o₂ x) (o x) (o₃ x) (d x) (n x) := by
  unfold rangeForms
  primrec

/-- `valueForm` is primitive recursive. -/
@[fun_prop]
theorem primrec_valueForm (ho : Primrec o) (ho' : Primrec o') (ho₃ : Primrec o₃) (hd : Primrec d)
    (hl : Primrec l) (hj : Primrec j) :
    Primrec fun x => valueForm (o x) (o' x) (o₃ x) (d x) (l x) (j x) := by
  unfold valueForm
  primrec

end Primrec

end Percolation.Lattice
