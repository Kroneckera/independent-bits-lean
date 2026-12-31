/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.NumberTheory.Dioph
public import Mathlib.Computability.Halting
public import Mrdp.Computability.PolyExpr
public import Mathlib.Algebra.Order.Ring.Rat

/-!
# The target statements

This file states, as propositions, the targets of the project:

* `Mrdp.REPredImpliesDioph`: the Davis–Putnam–Robinson–Matiyasevich (DPRM) theorem, every
  recursively enumerable relation on `ℕⁿ` is Diophantine;
* `Mrdp.DiophImpliesREPred`: the converse, every Diophantine relation on `ℕⁿ` is recursively
  enumerable;
* `Mrdp.HilbertTenth`: the negative answer to Hilbert's tenth problem, some Diophantine set of
  natural numbers is not decidable. A set `S ⊆ ℕ` counts as Diophantine when
  `{v : Fin 1 → ℕ | v 0 ∈ S}` is, since Mathlib's `Dioph` is a property of sets of functions
  `α → ℕ`.
* `Mrdp.HilbertTenthUniform`: Hilbert's tenth problem as Hilbert posed it (negative answer): no
  algorithm decides whether a polynomial equation with integer coefficients, given as syntax
  (`Mrdp.PolyExpr`, coded by natural numbers as in `Mrdp.Computability.PolyExpr`), has a
  solution in integers.
* `Mrdp.HilbertTenthUniformNat`: the same for solutions in natural numbers.
* `Mrdp.HatamiNorineLemma51`: Lemma 5.1 of H. Hatami, S. Norine, *Undecidability of linear
  inequalities in graph homomorphism densities*, J. Amer. Math. Soc. 24 (2011): whether an
  integer polynomial takes a negative value at some point with coordinates in
  `{1 - 1/n : n ≥ 1}` is undecidable.

Here "recursively enumerable" is Mathlib's `REPred` and "decidable" is Mathlib's
`ComputablePred`, for the `Primcodable` structures on `Fin n → ℕ` (`Primcodable.finArrow`) and
on `ℕ`, and "Diophantine" is Mathlib's `Dioph`.

Each statement is proved in `Mrdp.Main`, from the theorems `Dioph.of_rePred`,
`Dioph.rePred`, `Dioph.exists_not_computablePred`,
`Mrdp.PolyExpr.not_computablePred_exists_int_root`,
`Mrdp.PolyExpr.not_computablePred_exists_nat_root` and `Mrdp.PolyExpr.hatamiNorine_lemma51`.

## References

* M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), 233–269.
-/

@[expose] public section

namespace Mrdp

/-- **DPRM theorem.** Every recursively enumerable relation on `ℕⁿ` is Diophantine. -/
def REPredImpliesDioph : Prop :=
  ∀ (n : ℕ) (S : Set (Fin n → ℕ)), REPred (· ∈ S) → Dioph S

/-- The converse of DPRM: every Diophantine relation on `ℕⁿ` is recursively enumerable. -/
def DiophImpliesREPred : Prop :=
  ∀ (n : ℕ) (S : Set (Fin n → ℕ)), Dioph S → REPred (· ∈ S)

/-- **Hilbert's tenth problem** (negative answer): some Diophantine set of natural numbers is not
decidable. -/
def HilbertTenth : Prop :=
  ∃ S : Set ℕ, Dioph {v : Fin 1 → ℕ | v 0 ∈ S} ∧ ¬ComputablePred (· ∈ S)

/-- **Hilbert's tenth problem**, uniform form, as Hilbert posed it (negative answer): no algorithm
decides whether a polynomial equation `p = 0` with integer coefficients, given as syntax, has a
solution in integers. -/
def HilbertTenthUniform : Prop :=
  ¬ComputablePred fun p : PolyExpr => ∃ x : ℕ → ℤ, p.eval x = 0

/-- **Hilbert's tenth problem**, uniform form for natural numbers (negative answer): no algorithm
decides whether a polynomial equation `p = 0` with integer coefficients, given as syntax, has a
solution in natural numbers. -/
def HilbertTenthUniformNat : Prop :=
  ¬ComputablePred fun p : PolyExpr => ∃ x : ℕ → ℕ, (p.eval fun i => (x i : ℤ)) = 0

/-- **Hatami–Norine, Lemma 5.1** (negative answer): the following problem is undecidable.
* Instance: a natural number `k ≥ 6` and a polynomial `p` with integer coefficients in the
  variables `x 0, …, x (k - 1)`, given as syntax.
* Question: is `p (x) < 0` at some point `x` all of whose coordinates lie in
  `{1 - 1/n : n a positive integer} = {0, 1/2, 2/3, …}`?

The predicate below is the question on instances and is false on the other pairs `(k, p)`.
Whether a pair is an instance is decidable (a comparison and a finite check of variable indices;
`Mrdp.PolyExpr.computablePred_lemma51Instance`), so this is the undecidability of the problem on
its instances (`Mrdp.PolyExpr.hatamiNorine_lemma51_on_instances`). -/
def HatamiNorineLemma51 : Prop :=
  ¬ComputablePred fun e : ℕ × PolyExpr =>
    6 ≤ e.1 ∧ e.2.vars ⊆ Finset.range e.1 ∧
      ∃ x : ℕ → ℚ, (∀ i, ∃ n : ℕ, 0 < n ∧ x i = 1 - 1 / n) ∧ e.2.eval x < 0

end Mrdp
