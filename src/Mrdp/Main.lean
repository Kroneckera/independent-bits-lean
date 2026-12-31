/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Statements
public import Mrdp.NumberTheory.Dioph.Hilbert10
public import Mrdp.NumberTheory.Dioph.REPred
public import Mrdp.NumberTheory.Dioph.Hilbert10Uniform
public import Mrdp.Computability.HatamiNorine

/-!
# Proofs of the target statements

The statements of `Mrdp.Statements`, proved from `Dioph.of_rePred` (DPRM), `Dioph.rePred` (its
converse), `Dioph.exists_not_computablePred` (Hilbert's tenth problem), and
`Mrdp.PolyExpr.not_computablePred_exists_int_root`,
`Mrdp.PolyExpr.not_computablePred_exists_nat_root` (its uniform form), and
`Mrdp.PolyExpr.hatamiNorine_lemma51` (Hatami–Norine, Lemma 5.1).
-/

@[expose] public section

namespace Mrdp

/-- The DPRM theorem holds. -/
theorem rePredImpliesDioph : REPredImpliesDioph := fun _ _ h => Dioph.of_rePred h

/-- The converse of DPRM holds. -/
theorem diophImpliesREPred : DiophImpliesREPred := fun _ _ h => Dioph.rePred h

/-- Hilbert's tenth problem has a negative answer. -/
theorem hilbertTenth : HilbertTenth := Dioph.exists_not_computablePred

/-- Hilbert's tenth problem, as Hilbert posed it (integer solutions), has a negative answer. -/
theorem hilbertTenthUniform : HilbertTenthUniform :=
  PolyExpr.not_computablePred_exists_int_root

/-- Hilbert's tenth problem for solutions in natural numbers has a negative answer. -/
theorem hilbertTenthUniformNat : HilbertTenthUniformNat :=
  PolyExpr.not_computablePred_exists_nat_root

/-- Hatami–Norine, Lemma 5.1, holds. -/
theorem hatamiNorineLemma51 : HatamiNorineLemma51 :=
  PolyExpr.hatamiNorine_lemma51

end Mrdp
