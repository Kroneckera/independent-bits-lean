/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Bond.Main
public import Percolation.Undecidability.Pair.Bond.Compile.Headlines
public import Percolation.Undecidability.Pair.Bond.NotSemialgebraic

/-!
# Arithmetic of bond pair connection matrices

The eight-terminal anchor face supplies the input to the pair compiler. The resulting
inequalities apply to every set between the finite-network matrices and their closure.
For the geometry of these sets see `bondPairLawsNotSemialgebraic`, re-exported here.
See `GUIDE.md` §10.
-/

@[expose] public section

namespace Percolation

private theorem bondPair_arithmetic :
    BondPairEquationReduction ∧ BondPairPolynomialComplete ∧ BondPairInequalityOfProgram ∧
    BondPairQuadraticReduction ∧ BondPairQuadraticUndecidable := by
  apply bondPair_of_eight_zeroFace (E := anchorForbiddenEvent 0 1)
  obtain ⟨D, F, hF, hs⟩ := bondFaceEquationReduction
  exact ⟨D, F, hF, fun P => ⟨(hs P).1,
    (hs P).2 (bondLaws (Fin 8)) subset_rfl (bondLaws_subset_bondClosure _)⟩⟩

/-- From 6451 terminals on, positive integral solvability reduces computably to strict
violation on bond pair matrices, with one degree bound for all sizes. -/
theorem bondPairEquationReduction : BondPairEquationReduction :=
  bondPair_arithmetic.1

/-- Strict violation on bond pair matrices is c.e.-complete at a uniform degree bound
for every size from 6451 onwards. -/
theorem bondPairPolynomialComplete : BondPairPolynomialComplete :=
  bondPair_arithmetic.2.1

/-- From 6451 terminals on, a program yields a bounded-degree inequality on bond pair
matrices that is valid exactly when the program does not halt on zero. -/
theorem bondPairInequalityOfProgram : BondPairInequalityOfProgram :=
  bondPair_arithmetic.2.2.1

/-- For all sufficiently large sizes, positive integral solvability reduces to strict
violation of reduced quadratics in the strict upper triangle of bond pair matrices. -/
theorem bondPairQuadraticReduction : BondPairQuadraticReduction :=
  bondPair_arithmetic.2.2.2.1

/-- For all sufficiently large sizes, reduced quadratic violation is c.e.-complete and
validity on bond pair matrices is neither c.e. nor decidable. -/
theorem bondPairQuadraticUndecidable : BondPairQuadraticUndecidable :=
  bondPair_arithmetic.2.2.2.2

end Percolation
