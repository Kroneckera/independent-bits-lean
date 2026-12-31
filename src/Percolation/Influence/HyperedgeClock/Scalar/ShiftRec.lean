/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Tactic.NormNum.NatFactorial
public import Percolation.Tools.Analysis.MellinTail
public import Percolation.Tools.Analysis.MellinUnitInterval

/-!
# Quadrature at the hyperedge tilt

The sums below have two rational coordinates. We sum each coordinate before estimating
`log (200 / 9)` or `log 6`, so cancellation in the shifted moments costs no precision.
The tail entries exclude the Gaussian prefactor and the remainder. See `GUIDE.md` §11.6.
-/

@[expose] public section

open Real Finset

namespace Percolation.Influence.HyperedgeClock

/-- Upper unit quadrature for the value, omitting the constant monomial. -/
theorem unit_value_quadrature_le :
    evalLog (200 / 9) (w1J1UpperRat (9 / 200) (1 / 20) (41 / 20) (303 / 1000) (7 / 2) 34 12) ≤
      20414 / 100 := by
  have h : (0, 0) ∈ range (12 + 1) ×ˢ range 5 := by simp
  simp only [evalLog, w1J1UpperRat, unitQuadrature, sum_erase_eq_sub h, sum_product,
    sum_range_succ, sum_range_zero, zero_add]
  norm_num only [mellinExpCoeff, gaussCoeff, w1MonomialInt, ite_true, ite_false]
  linarith only [log_200_9_bounds.2]

/-- Lower unit quadrature for the first moment. -/
theorem le_unit_moment_quadrature :
    8432 / 100 ≤
      evalLog (200 / 9) (w1Jp1LowerRat (9 / 200) (1 / 20) (41 / 20) (303 / 1000) (7 / 2) 12) := by
  simp only [evalLog, w1Jp1LowerRat, unitQuadrature, sum_product, sum_range_succ,
    sum_range_zero, zero_add]
  norm_num only [mellinExpCoeff, gaussCoeff, w1MonomialInt, ite_true, ite_false]
  linarith only [log_200_9_bounds.1]

/-- Upper unit quadrature for the first moment. -/
theorem unit_moment_quadrature_le :
    evalLog (200 / 9) (w1Jp1UpperRat (9 / 200) (1 / 20) (41 / 20) (303 / 1000) (7 / 2) 34 12) ≤
      8437 / 100 := by
  simp only [evalLog, w1Jp1UpperRat, unitQuadrature, sum_product, sum_range_succ,
    sum_range_zero, zero_add]
  norm_num only [mellinExpCoeff, gaussCoeff, w1MonomialInt, ite_true, ite_false]
  linarith only [log_200_9_bounds.2]

/-- Upper enclosure for the centered tail polynomial of the value. -/
theorem tail_value_quadrature_le :
    evalLog 6 (tailJ2PolyRat (7 / 2) (1027 / 500) (-303 / 1000) (303 / 2000000) 9) ≤
      -682 / 100000 := by
  simp only [evalLog, tailJ2PolyRat, gaussQuadrature, Nat.reduceMul, sum_range_succ,
    sum_range_zero, zero_add, tailDivMoment]
  norm_num only [shiftRec, shiftPolyInt, gaussCoeff]
  linarith only [log_six_bounds.1]

/-- Two-sided enclosure for the centered tail polynomial of the first moment. -/
theorem tail_moment_quadrature_bounds :
    evalLog 6 (tailJp2PolyRat (7 / 2) (1027 / 500) (-303 / 1000) (303 / 2000000) 9) ∈
      Set.Icc (-18619 / 100000) (-18618 / 100000) := by
  simp only [Set.mem_Icc, evalLog, tailJp2PolyRat, gaussQuadrature, Nat.reduceMul,
    sum_range_succ, sum_range_zero, zero_add, tailMoment]
  norm_num only [shiftRec, shiftPolyInt, gaussCoeff]
  constructor <;> linarith only [log_six_bounds.1, log_six_bounds.2]

end Percolation.Influence.HyperedgeClock
