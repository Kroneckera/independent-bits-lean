/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Computability.Reduce
public import Percolation.Lattice.Defs
public import Percolation.Undecidability.Defs

/-!
# Statements: undecidable inequalities for the line, with the bias visible

Every bond of the line `ℤ` is open with probability `p`. We mark the sites `a 0, …, a n` and
consider integer polynomials in the bias `p` and the `n` connection probabilities of `a 0` with the
other sites.

* `LineEquationReduction`: one algorithm turns an equation in `b` unknowns into such an inequality
  for `b + 1` sites, and the inequality fails exactly if the equation has a solution in positive
  integers.
* `LineValidityUndecidable`: no algorithm can tell which of these polynomials are nonnegative for
  all biases and all positions, for ten sites and some fixed degree, and for `59` sites and the
  degree `10`.

(If the polynomial does not contain `p`, then such inequalities on the line can be decided.)

The statements are recorded as `def … : Prop`, without proofs.
-/

@[expose] public section

open PosetLaws

namespace Percolation

namespace Line

open Percolation.Lattice

/-- The values of the variables: the variable `0` is the bias `p`, and the variable `i + 1` is the
probability that the sites `a 0` and `a (i + 1)` of the line are connected. -/
noncomputable def reading {n : ℕ} (p : unitInterval) (a : Fin (n + 1) → Site 1) :
    Fin (n + 1) → ℝ :=
  Fin.cons (p : ℝ) fun i : Fin n => twoPoint p (a 0) (a i.succ)

/-- The inequality `f ≥ 0` is valid on the line at the bias `p`: it holds for all positions of the
`n + 1` marked sites. -/
def Valid {n : ℕ} (p : unitInterval) (f : PolyList (Fin (n + 1))) : Prop :=
  ∀ a : Fin (n + 1) → Site 1, 0 ≤ f.eval (reading p a)

end Line

/-- **Equations become inequalities for the line.** For every `n` one algorithm `F` turns an integer
polynomial `P` of degree at most `g`, `g ≥ 1`, in the unknowns `0, …, b - 1`, `b ≤ n`, into an
integer polynomial `F (b, g, P)` of degree at most `2 g + 2` in the bias `p` and the connection
probabilities of the site `a 0` of the line with the sites `a 1, …, a n`, such that the following
are equivalent:

* `P` has a zero in positive integers;
* `F (b, g, P)` is negative for some bias `p ∈ [0, 1]` and some positions of the sites;
* for every bias `p < 1` close enough to `1`, `F (b, g, P)` is negative for some positions. -/
def LineEquationReduction : Prop :=
  ∀ n : ℕ, ∃ F : ℕ × ℕ × PolyList ℕ → PolyList (Fin (n + 1)), Computable F ∧
    ∀ b g : ℕ, b ≤ n → 1 ≤ g → ∀ P : PolyList ℕ, (∀ t ∈ P, ∀ i ∈ t.2, i < b) → P.degree ≤ g →
      (F (b, g, P)).degree ≤ 2 * g + 2 ∧
      [P.HasPosRoot,
        ∃ p : unitInterval, ¬Line.Valid p (F (b, g, P)),
        ∃ p₀ : unitInterval, p₀ < 1 ∧
          ∀ p : unitInterval, p₀ < p → p < 1 → ¬Line.Valid p (F (b, g, P))].TFAE

/-- **Undecidable inequalities for the line, with the bias visible.** Let `I ⊆ [0, 1]` be a set of
biases that contains numbers `p < 1` arbitrarily close to `1`, for example `I = [0, 1]`.

* There is a number `D`, which does not depend on `I`, such that for `n + 1 ≥ 10` marked sites the
  integer polynomials `f` of degree at most `D` in the bias and the connection probabilities of
  `a 0` with the other sites, for which `f ≥ 0` holds for all `p ∈ I` and all positions, do not form
  a computably enumerable set. In particular no algorithm recognizes them.
* For `n + 1 ≥ 59` marked sites this is true with `D = 10`. -/
def LineValidityUndecidable : Prop :=
  (∃ D : ℕ, ∀ n : ℕ, 9 ≤ n → ∀ I : Set unitInterval, (∀ ε < 1, ∃ p ∈ I, ε < p ∧ p < 1) →
    (¬REPred fun f : PolyList (Fin (n + 1)) => f.degree ≤ D ∧ ∀ p ∈ I, Line.Valid p f) ∧
      ¬ComputablePred fun f : PolyList (Fin (n + 1)) => f.degree ≤ D ∧ ∀ p ∈ I, Line.Valid p f) ∧
  ∀ n : ℕ, 58 ≤ n → ∀ I : Set unitInterval, (∀ ε < 1, ∃ p ∈ I, ε < p ∧ p < 1) →
    (¬REPred fun f : PolyList (Fin (n + 1)) => f.degree ≤ 10 ∧ ∀ p ∈ I, Line.Valid p f) ∧
      ¬ComputablePred fun f : PolyList (Fin (n + 1)) => f.degree ≤ 10 ∧ ∀ p ∈ I, Line.Valid p f

end Percolation
