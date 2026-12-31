/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Extension
public import PosetLaws.Sahi.CrossedTail

/-!
# The crossed-tail bound for nonnegative increasing functions

Outline: GUIDE.md §12.

Statement in words (`crossedTail_le_of_monotone`): on every Bernoulli product, endpoint biases
allowed, let `X, Y, Z` be nonnegative increasing functions of mean one, and put `a = E[YZ]`,
`b = E[XZ]`, `c = E[XY]`, `d = E[XYZ]`, `A = a + b + c`. Then
`3 - d² A / (abc) ≤ (A + 3)(2d + 1 - A)`.

The proof reduces to the case of positive multiples of indicators of up-sets on a full-support
product (`crossedTail_le_of_isUpperSet_indicator`). The bound depends only on the squarefree
moments `E X, E Y, E Z, E[YZ], E[XZ], E[XY], E[XYZ]`, and these are realized by multiples of
increasing indicators on a full-support product (`exists_upperSet_indicator_moments`): pin the
deterministic coordinates, and replace each field `F` by `M · 1_{B = 1}` for a bound `M` of `F`
and a bit `B` that succeeds with conditional probability `F / M`, increasing in the old and in
fresh coordinates, with separate fresh coordinates for the three fields.
-/

@[expose] public section

namespace PosetLaws.Sahi

open BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}

/-- **The crossed-tail symmetric bound** for nonnegative increasing functions of mean one on a
Bernoulli product: with `a = E[YZ]`, `b = E[XZ]`, `c = E[XY]`, `d = E[XYZ]` and `A = a + b + c`,
`3 - d² A / (abc) ≤ (A + 3)(2d + 1 - A)`. -/
theorem crossedTail_le_of_monotone (hp : IsBias p) {X Y Z : (ι → Bool) → ℝ}
    (hX : Monotone X) (hY : Monotone Y) (hZ : Monotone Z) (hX0 : ∀ x, 0 ≤ X x)
    (hY0 : ∀ x, 0 ≤ Y x) (hZ0 : ∀ x, 0 ≤ Z x) (hEX : bernExp p X = 1) (hEY : bernExp p Y = 1)
    (hEZ : bernExp p Z = 1) :
    3 - bernExp p (X * Y * Z) ^ 2 *
          (bernExp p (Y * Z) + bernExp p (X * Z) + bernExp p (X * Y)) /
        (bernExp p (Y * Z) * bernExp p (X * Z) * bernExp p (X * Y)) ≤
      (bernExp p (Y * Z) + bernExp p (X * Z) + bernExp p (X * Y) + 3) *
        (2 * bernExp p (X * Y * Z) + 1 -
          (bernExp p (Y * Z) + bernExp p (X * Z) + bernExp p (X * Y))) := by
  obtain ⟨k, q, -, S, r, hq, -, hS, -, hmom⟩ := exists_upperSet_indicator_moments hp
    (f := ![X, Y, Z]) (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> assumption)
  have eX : bernExp q ((S 0).indicator fun _ => r 0) = bernExp p X := by
    convert hmom {0} using 2 <;> funext w <;> simp
  have eY : bernExp q ((S 1).indicator fun _ => r 1) = bernExp p Y := by
    convert hmom {1} using 2 <;> funext w <;> simp
  have eZ : bernExp q ((S 2).indicator fun _ => r 2) = bernExp p Z := by
    convert hmom {2} using 2 <;> funext w <;> simp
  have eYZ : bernExp q (((S 1).indicator fun _ => r 1) * (S 2).indicator fun _ => r 2) =
      bernExp p (Y * Z) := by
    convert hmom {1, 2} using 2 <;> funext w <;>
      simp [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
  have eXZ : bernExp q (((S 0).indicator fun _ => r 0) * (S 2).indicator fun _ => r 2) =
      bernExp p (X * Z) := by
    convert hmom {0, 2} using 2 <;> funext w <;>
      simp [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)]
  have eXY : bernExp q (((S 0).indicator fun _ => r 0) * (S 1).indicator fun _ => r 1) =
      bernExp p (X * Y) := by
    convert hmom {0, 1} using 2 <;> funext w <;>
      simp [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
  have eXYZ : bernExp q (((S 0).indicator fun _ => r 0) * ((S 1).indicator fun _ => r 1) *
      (S 2).indicator fun _ => r 2) = bernExp p (X * Y * Z) := by
    convert hmom Finset.univ using 2 <;> funext w <;> simp [Fin.prod_univ_three, mul_assoc]
  have H := crossedTail_le_of_isUpperSet_indicator hq ⟨S 0, r 0, hS 0, rfl⟩
    ⟨S 1, r 1, hS 1, rfl⟩ ⟨S 2, r 2, hS 2, rfl⟩ (eX.trans hEX) (eY.trans hEY) (eZ.trans hEZ)
  rwa [eYZ, eXZ, eXY, eXYZ] at H

end PosetLaws.Sahi
