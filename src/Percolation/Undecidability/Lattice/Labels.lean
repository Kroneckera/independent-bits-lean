/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Basic
public import Percolation.Undecidability.Lattice.Statements
public import Percolation.Undecidability.Syntax.LogTest

/-!
# Pair variables of labels

Outline: `GUIDE.md` §10.15.

A polynomial inequality for the two-point function has the variables `(i, j)` with `i < j < N`,
the pairs of `N` labels. This file writes the two-point function `T(i, j)` of two labels as a
rational expression, for all `i` and `j` in any order:

* `pairVar i j` is the variable of the pair, and the constant `1` for `i = j`. At the readings of a
  placement `x` it has the value `τ_p(x i, x j)` (`eval_pairVar`).
* `pairLog i j` is the combination of logarithms `-ln T(i, j)` (`eval_pairLog`), written `ℓ(i, j)`
  in the source.
* `not_valid_testPoly_iff`: the inequality of a test fails for some placement exactly if the test
  accepts the readings of some placement.
* `usesLabels_testPoly`: a test built from labels below `N` gives a polynomial in the pairs of `N`
  labels. The tactic `uses_labels` proves `r.UsesOnly (labelPairs N)` for expressions `r` built from
  `pairVar`, `pairLog` and constants by the arithmetic operations and the residuals of
  `LogForm`; it leaves inequalities between labels that `omega` cannot prove.
-/

@[expose] public section

open PosetLaws

namespace Percolation

namespace Lattice

/-- The pairs `i < j` of the labels `0, …, N - 1`. -/
def labelPairs (N : ℕ) : Set (ℕ × ℕ) :=
  {e | e.1 < e.2 ∧ e.2 < N}

/-- `UsesLabels` in terms of the set `labelPairs N`. -/
theorem usesLabels_iff {N : ℕ} {G : PolyList (ℕ × ℕ)} :
    UsesLabels N G ↔ G.UsesOnly (labelPairs N) :=
  Iff.rfl

/-- The two-point function `T(i, j)` of the labels `i` and `j` as a rational expression: the
variable of the pair, or `1` for equal labels. -/
def pairVar (i j : ℕ) : RatForm (ℕ × ℕ) :=
  if i = j then 1 else .var (min i j, max i j)

/-- The combination of logarithms `-ln T(i, j)`. -/
def pairLog (i j : ℕ) : LogForm (ℕ × ℕ) :=
  -LogForm.log (pairVar i j)

section Eval

variable {d : ℕ} (p : unitInterval) (x : ℕ → Site d) (i j : ℕ)

/-- `pairVar i j` is defined everywhere. -/
@[simp]
theorem defined_pairVar (μ : ℕ × ℕ → ℝ) : (pairVar i j).Defined μ := by
  unfold pairVar
  split_ifs <;> simp

/-- The value of `pairVar i j` at a placement is the two-point function. -/
@[simp]
theorem eval_pairVar : (pairVar i j).eval (pairReading p x) = twoPoint p (x i) (x j) := by
  unfold pairVar
  split_ifs with h
  · rw [h, RatForm.eval_one, twoPoint_self]
  · rw [RatForm.eval_var, pairReading]
    rcases le_total i j with hij | hij
    · rw [min_eq_left hij, max_eq_right hij]
    · rw [min_eq_right hij, max_eq_left hij, twoPoint_comm]

/-- The value of `pairLog i j` at a placement is `-ln τ_p`. -/
@[simp]
theorem eval_pairLog :
    (pairLog i j).eval (pairReading p x) = -Real.log (twoPoint p (x i) (x j)) := by
  simp [pairLog]

/-- `pairLog i j` is defined if the two-point function is positive. -/
@[simp]
theorem defined_pairLog :
    (pairLog i j).Defined (pairReading p x) ↔ 0 < twoPoint p (x i) (x j) := by
  simp [pairLog]

/-- The argument of the logarithm in `pairLog i j` is nonnegative. -/
@[simp]
theorem argsNonneg_pairLog : (pairLog i j).ArgsNonneg (pairReading p x) := by
  simp [pairLog, twoPoint_nonneg]

end Eval

section Syntax

variable (i j : ℕ)

/-- The common denominator of `pairLog i j` is `1`. -/
@[simp]
theorem clearing_pairLog : (pairLog i j).clearing = 1 := by
  simp [pairLog]

variable {i j} {N : ℕ}

/-- The variables of `pairVar i j`. -/
theorem usesOnly_pairVar (hi : i < N) (hj : j < N) : (pairVar i j).UsesOnly (labelPairs N) := by
  unfold pairVar
  split_ifs with h
  · exact RatForm.usesOnly_one
  · exact RatForm.usesOnly_var ⟨min_lt_max.2 h, max_lt hi hj⟩

/-- The variables of `pairLog i j`. -/
theorem usesOnly_pairLog (hi : i < N) (hj : j < N) : (pairLog i j).UsesOnly (labelPairs N) :=
  (LogForm.usesOnly_log (usesOnly_pairVar hi hj)).neg

/-- `uses_labels` proves that a rational expression or a combination of logarithms uses only the
pairs of `N` labels, by the structure of the expression; inequalities `i < N` are left to `omega`
and to the hypotheses. -/
macro (name := usesLabels) "uses_labels" : tactic => `(tactic| repeat' first
  | assumption
  | omega
  | with_reducible first
    | apply usesOnly_pairVar
    | apply usesOnly_pairLog
    | apply RatForm.usesOnly_const
    | apply RatForm.usesOnly_zero
    | apply RatForm.usesOnly_one
    | apply RatForm.UsesOnly.add
    | apply RatForm.UsesOnly.sub
    | apply RatForm.UsesOnly.neg
    | apply RatForm.UsesOnly.mul
    | apply RatForm.UsesOnly.div
    | apply RatForm.UsesOnly.inv
    | apply RatForm.UsesOnly.pow
    | apply RatForm.UsesOnly.neZero
    | apply LogForm.usesOnly_log
    | apply LogForm.usesOnly_zero
    | apply LogForm.UsesOnly.add
    | apply LogForm.UsesOnly.sub
    | apply LogForm.UsesOnly.neg
    | apply LogForm.UsesOnly.smul
    | apply LogForm.UsesOnly.testPos
    | apply LogForm.UsesOnly.testBounded
    | apply LogForm.UsesOnly.testExpMul)

variable {α : Type*} [Primcodable α] {f g : α → ℕ}

/-- `pairVar` is primitive recursive. -/
@[fun_prop]
theorem primrec_pairVar (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => pairVar (f a) (g a) := by
  unfold pairVar
  primrec

/-- `pairLog` is primitive recursive. -/
@[fun_prop]
theorem primrec_pairLog (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => pairLog (f a) (g a) := by
  unfold pairLog
  primrec

end Syntax

/-- **A test as an inequality for the two-point function.** The inequality `testPoly L ≥ 0` fails
for some placement of the labels exactly if the test `L` accepts the readings of some placement. -/
theorem not_valid_testPoly_iff {d : ℕ} {p : unitInterval} {L : List (RatForm (ℕ × ℕ))} :
    ¬Valid d p (testPoly L) ↔ ∃ x : ℕ → Site d, Accepts L (pairReading p x) := by
  simp only [Valid, not_forall, not_le, eval_testPoly_neg_iff]

/-- The polynomial of a test with residuals in the pairs of `N` labels uses only these pairs. -/
theorem usesLabels_testPoly {N : ℕ} {L : List (RatForm (ℕ × ℕ))}
    (h : ∀ r ∈ L, r.UsesOnly (labelPairs N)) : UsesLabels N (testPoly L) :=
  usesOnly_testPoly h

end Lattice

end Percolation
