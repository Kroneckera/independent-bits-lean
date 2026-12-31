/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.Finset.Basic

/-!
# Rank functions of matroids on finite sets

Mathlib-only tool. Outline: `GUIDE.md` §1.6.

`RankFunction E` is a function `rk : Finset E → ℕ` that is zero on the empty set, monotone,
submodular, and grows by at most one when an element is added. Working with the function instead of
a `Matroid` makes contraction and truncation explicit formulas, and covers at once the ranks of
matroids (`RankFunction.ofMatroid`), of families of vectors (`RankFunction.ofSpan`), and of set
systems (`RankFunction.transversal`).
-/

@[expose] public section

namespace Percolation

/-- A rank function on the finite subsets of `E`: zero on the empty set, monotone, submodular, and
growing by at most one with every element. -/
structure RankFunction (E : Type*) [DecidableEq E] where
  /-- The rank of a finite set. -/
  rk : Finset E → ℕ
  /-- The empty set has rank zero. -/
  rk_empty : rk ∅ = 0
  /-- The rank grows with the set. -/
  mono : Monotone rk
  /-- One more element adds at most one to the rank. -/
  rk_insert_le : ∀ e A, rk (insert e A) ≤ rk A + 1
  /-- The rank is submodular. -/
  submodular : ∀ A B, rk (A ∪ B) + rk (A ∩ B) ≤ rk A + rk B

end Percolation
