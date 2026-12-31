/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Primrec.Tactic
public import Percolation.Lattice.Phase.Constants
public import Percolation.Undecidability.Lattice.Soundness.Constants
public import Percolation.Undecidability.Lattice.Soundness.Defs

/-!
# The constants of the algorithm are primitive recursive

Outline: `GUIDE.md` §10.12.

`stepBound d` is the bound for the length of the designated short pairs. The constants of the phase
test, of the clocks and of the reader are primitive recursive functions of the dimension `d`, of the
bound `L` for the short steps, and of the degree `r` of the arithmetic test. The lemmas have the
form that the tactic `primrec` uses.
-/

@[expose] public section

namespace Percolation.Lattice

/-- An explicit bound `C (2 / p₀²) ^ A` for the length of the designated short pairs, where
`p₀ = subcriticalStepBias d = 1 / (2 ^ 23 d ^ 17 40 ^ (4 d))`, and `A = armExp d`, `C = armConst d`
are the constants of the finite-scale alternative. -/
def stepBound (d : ℕ) : ℕ :=
  armConst d * (2 * (2 ^ 23 * d ^ 17 * 40 ^ (4 * d)) ^ 2) ^ armExp d

variable {α : Type*} [Primcodable α] {d L r : α → ℕ}

/-! ### The phase test -/

/-- `flatExp` is primitive recursive. -/
@[fun_prop]
theorem primrec_flatExp (hd : Primrec d) : Primrec fun x => flatExp (d x) := by
  unfold flatExp faceCount
  primrec

/-- `armExp` is primitive recursive. -/
@[fun_prop]
theorem primrec_armExp (hd : Primrec d) : Primrec fun x => armExp (d x) := by
  unfold armExp flatBase
  primrec

/-- `armConst` is primitive recursive. -/
@[fun_prop]
theorem primrec_armConst (hd : Primrec d) : Primrec fun x => armConst (d x) := by
  unfold armConst flatStart
  primrec

/-- `biasExp` is primitive recursive. -/
@[fun_prop]
theorem primrec_biasExp (hd : Primrec d) : Primrec fun x => biasExp (d x) := by
  unfold biasExp
  primrec

/-- `valueExp` is primitive recursive. -/
@[fun_prop]
theorem primrec_valueExp (hd : Primrec d) : Primrec fun x => valueExp (d x) := by
  unfold valueExp
  primrec

/-- `phaseLength` is primitive recursive. -/
@[fun_prop]
theorem primrec_phaseLength (hd : Primrec d) : Primrec fun x => phaseLength (d x) := by
  unfold phaseLength
  primrec

/-- `phaseScale` is primitive recursive. -/
@[fun_prop]
theorem primrec_phaseScale (hd : Primrec d) : Primrec fun x => phaseScale (d x) := by
  unfold phaseScale
  primrec

/-- `phaseConst` is primitive recursive. -/
@[fun_prop]
theorem primrec_phaseConst (hd : Primrec d) : Primrec fun x => phaseConst (d x) := by
  unfold phaseConst
  primrec

/-- `stepBound` is primitive recursive. -/
@[fun_prop]
theorem primrec_stepBound (hd : Primrec d) : Primrec fun x => stepBound (d x) := by
  unfold stepBound
  primrec

/-! ### The reader -/

/-- `clockSide` is primitive recursive. -/
@[fun_prop]
theorem primrec_clockSide (hd : Primrec d) : Primrec fun x => clockSide (d x) := by
  unfold clockSide
  primrec

/-- `timeConst` is primitive recursive. -/
@[fun_prop]
theorem primrec_timeConst (hd : Primrec d) : Primrec fun x => timeConst (d x) := by
  unfold timeConst clockConst correctionExponent
  primrec

namespace Reader

/-- `order` is primitive recursive. -/
@[fun_prop]
theorem primrec_order (hd : Primrec d) : Primrec fun x => order (d x) := by
  unfold order
  primrec

/-- `fitDegree` is primitive recursive. -/
@[fun_prop]
theorem primrec_fitDegree (hd : Primrec d) : Primrec fun x => fitDegree (d x) := by
  unfold fitDegree
  primrec

/-- `gridSide` is primitive recursive. -/
@[fun_prop]
theorem primrec_gridSide (hd : Primrec d) (hL : Primrec L) :
    Primrec fun x => gridSide (d x) (L x) := by
  unfold gridSide frequentIncrementSide
  primrec

/-- `denom` is primitive recursive. -/
@[fun_prop]
theorem primrec_denom (hd : Primrec d) (hL : Primrec L) :
    Primrec fun x => denom (d x) (L x) := by
  unfold denom
  primrec

/-- `rowConst` is primitive recursive. -/
@[fun_prop]
theorem primrec_rowConst (hd : Primrec d) (hL : Primrec L) :
    Primrec fun x => rowConst (d x) (L x) := by
  unfold rowConst
  primrec

/-- `radius` is primitive recursive. -/
@[fun_prop]
theorem primrec_radius (hd : Primrec d) (hL : Primrec L) :
    Primrec fun x => radius (d x) (L x) := by
  unfold radius
  primrec

/-- `boundExp` is primitive recursive. -/
@[fun_prop]
theorem primrec_boundExp (hd : Primrec d) (hL : Primrec L) :
    Primrec fun x => boundExp (d x) (L x) := by
  unfold boundExp
  primrec

/-- `interpExp` is primitive recursive. -/
@[fun_prop]
theorem primrec_interpExp (hd : Primrec d) (hL : Primrec L) :
    Primrec fun x => interpExp (d x) (L x) := by
  unfold interpExp
  primrec

private theorem primrec_samplingConst {m : α → ℕ} (hd : Primrec d) (hm : Primrec m)
    (hr : Primrec r) : Primrec fun x => MvPolynomial.samplingConst (d x) (m x) (r x) := by
  unfold MvPolynomial.samplingConst
  primrec

/-- `stepExp` is primitive recursive. -/
@[fun_prop]
theorem primrec_stepExp (hd : Primrec d) (hL : Primrec L) :
    Primrec fun x => stepExp (d x) (L x) := by
  have h : Primrec fun x => MvPolynomial.samplingConst (d x) (2 * fitDegree (d x))
      (d x * L x * gridSide (d x) (L x)) :=
    primrec_samplingConst (by primrec) (by primrec) (by primrec)
  unfold stepExp
  primrec

/-- `fitExp` is primitive recursive. -/
@[fun_prop]
theorem primrec_fitExp (hd : Primrec d) (hL : Primrec L) :
    Primrec fun x => fitExp (d x) (L x) := by
  have h : Primrec fun x => MvPolynomial.samplingConst (d x) (fitDegree (d x) + 1)
      (fitDegree (d x) + 1) :=
    primrec_samplingConst (by primrec) (by primrec) (by primrec)
  unfold fitExp
  primrec

/-- `totalExp` is primitive recursive. -/
@[fun_prop]
theorem primrec_totalExp (hd : Primrec d) (hL : Primrec L) (hr : Primrec r) :
    Primrec fun x => totalExp (d x) (L x) (r x) := by
  unfold totalExp
  primrec

/-- `margin` is primitive recursive. -/
@[fun_prop]
theorem primrec_margin (hd : Primrec d) (hL : Primrec L) (hr : Primrec r) :
    Primrec fun x => margin (d x) (L x) (r x) := by
  unfold margin smoothExponent
  primrec

/-- `slopeRate` is primitive recursive. -/
@[fun_prop]
theorem primrec_slopeRate (hd : Primrec d) : Primrec fun x => slopeRate (d x) := by
  unfold slopeRate
  primrec

/-- `fitRate` is primitive recursive. -/
@[fun_prop]
theorem primrec_fitRate (hd : Primrec d) : Primrec fun x => fitRate (d x) := by
  unfold fitRate
  primrec

/-- `rangeRate` is primitive recursive. -/
@[fun_prop]
theorem primrec_rangeRate (hd : Primrec d) : Primrec fun x => rangeRate (d x) := by
  unfold rangeRate
  primrec

end Reader

end Percolation.Lattice
