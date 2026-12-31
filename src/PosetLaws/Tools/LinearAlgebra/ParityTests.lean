/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Tools.LinearAlgebra.RankMethod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Dual
public import PosetLaws.Tools.LinearAlgebra.TriangularIndependent

/-!
# Parity tests

Mathlib-only tool. Let `S` ("sources") and `T` ("receivers") be finite sets, let `U s t` be `1` or
`0` modulo 2 ("an arrow leads from `s` to `t`"), and give every source `s'` a test `t ↦ V t s'`. The
source `s` *reads* `∑ t, U s t * V t s'` from the test of `s'`.

Statement in words: if for some order of the sources every source reads `1` from its own test and
`0` from the tests of the sources that are listed after it, then the rows of `U` are linearly
independent modulo 2 (`linearIndependent_of_parity_tests`), so there is an injective map from the
sources to the receivers along arrows (`exists_injective_of_parity_tests`).
The mathematics is in *Monotone Functions of Independent Bits*, the chapter on proofs by counting.
-/

@[expose] public section

namespace PosetLaws.Tools

variable {S T α : Type*} [Finite S] [Fintype T] [LinearOrder α] {U : S → T → ZMod 2}
  {V : T → S → ZMod 2} {ρ : S → α}

/-- **Parity tests**: the rows of `U` are linearly independent if every source reads `1` from its
own test and can read `1` from the test of another source `s'` only if `ρ s < ρ s'`. -/
theorem linearIndependent_of_parity_tests (hdiag : ∀ s, ∑ t, U s t * V t s = 1)
    (htri : ∀ s s', s ≠ s' → ∑ t, U s t * V t s' ≠ 0 → ρ s < ρ s') :
    LinearIndependent (ZMod 2) U := by
  classical
  refine LinearIndependent.of_comp (dotProductEquiv (ZMod 2) T).toLinearMap
    (linearIndependent_of_triangular _ (fun s t => V t s) ρ (fun s => ?_) htri)
  change ∑ t, U s t * V t s ≠ 0
  rw [hdiag]
  exact one_ne_zero

/-- **An injective map along arrows** from parity tests. -/
theorem exists_injective_of_parity_tests (hdiag : ∀ s, ∑ t, U s t * V t s = 1)
    (htri : ∀ s s', s ≠ s' → ∑ t, U s t * V t s' ≠ 0 → ρ s < ρ s') :
    ∃ a : S → T, Function.Injective a ∧ ∀ s, U s (a s) ≠ 0 :=
  BernoulliCube.exists_injective_apply_ne_zero (linearIndependent_of_parity_tests hdiag htri)

end PosetLaws.Tools
