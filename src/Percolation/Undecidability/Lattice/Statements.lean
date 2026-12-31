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
# Statements on polynomial inequalities for the two-point function of `ℤ^d`

Outline: `GUIDE.md` §§10.12, 10.17–10.18.

A polynomial inequality for the two-point function is an integer polynomial `G` in the pair
variables `(i, j)`; it is *valid* at the bias `p` if `G` is nonnegative at the numbers
`τ_p(xᵢ, xⱼ)` for all placements `x` of the labels on the lattice `ℤ^d`, `d ≥ 2`. Different labels
may be placed at the same site. The degree of a polynomial is the largest number of factors in its
list of monomials. The algorithms are explicit, but their output is far too large for a computation;
no practical size is claimed.

* `PairPolynomialReduction`: one algorithm turns a polynomial `P` with integer coefficients into
  an inequality that fails at some placement exactly when `0 < p < p_c(ℤ^d)` and `P` has a zero in
  positive integers. The inequality does not depend on `p`; the number of labels and the degree
  depend only on the dimension, the number of unknowns and the degree of `P`.
* `PairValidityUndecidable`: for every set `I` of biases that meets `(0, p_c)`, validity at all
  biases of `I` is not decidable, and the valid inequalities do not form a computably enumerable
  set, already for a fixed number of labels and a fixed degree. One reduction serves all sets `I`.
* `PairInequalityOfProgram`: for every program there is an inequality that fails at a bias `p`
  exactly when `0 < p < p_c` and the program halts. The number of labels and the degree depend only
  on the dimension.

* `FixedBiasPairReduction`: at each fixed positive subcritical bias, a mixed ruler gives
  an explicit degree bound, while packed stations reduce the number of labels.
* `UniformPairReduction`: one polynomial works at every positive subcritical bias. A violation
  anywhere in the closed interval `[0, p_c]` implies solvability.

These are reductions to violations, giving c.e.-hardness without an enumerability assumption.
-/

@[expose] public section

open PosetLaws

namespace Percolation

namespace Lattice

/-- Read a translation-invariant kernel on ordered differences of labelled sites. -/
def pairReadingK {d : ℕ} (K : Site d → ℝ) (x : ℕ → Site d) (e : ℕ × ℕ) : ℝ :=
  K (x e.2 - x e.1)

/-- The two-point function at the pairs of labels of a placement `x : ℕ → ℤ^d`. -/
noncomputable def pairReading {d : ℕ} (p : unitInterval) (x : ℕ → Site d) (e : ℕ × ℕ) : ℝ :=
  twoPoint p (x e.1) (x e.2)

/-- The polynomial `G` in the pair variables uses only pairs `i < j` of the labels `0, …, N - 1`. -/
def UsesLabels (N : ℕ) (G : PolyList (ℕ × ℕ)) : Prop :=
  ∀ t ∈ G, ∀ e ∈ t.2, e.1 < e.2 ∧ e.2 < N

/-- The inequality `G ≥ 0` is valid at the bias `p` on `ℤ^d`: it holds for the two-point function
at all placements of the labels. -/
def Valid (d : ℕ) (p : unitInterval) (G : PolyList (ℕ × ℕ)) : Prop :=
  ∀ x : ℕ → Site d, 0 ≤ G.eval (pairReading p x)

end Lattice

open Percolation.Lattice

/-- **Diophantine equations as inequalities for the two-point function.** There are computable
functions `N`, `D` and one algorithm `G` with the following property. Let `d ≥ 2` and let `P` be an
integer polynomial of degree at most `g` in the unknowns `0, …, b - 1`. Then `G (d, b, g, P)` is an
integer polynomial of degree at most `D (d, b, g)` in the pairs of `N (d, b, g)` labels, and at
every bias `p ∈ [0, 1]` it is negative at some placement on `ℤ^d` exactly when `0 < p < p_c(ℤ^d)`
and `P` has a zero in positive integers. -/
def PairPolynomialReduction : Prop :=
  ∃ (N D : ℕ × ℕ × ℕ → ℕ) (G : ℕ × ℕ × ℕ × PolyList ℕ → PolyList (ℕ × ℕ)),
    Computable N ∧ Computable D ∧ Computable G ∧
    ∀ d b g : ℕ, 2 ≤ d → ∀ P : PolyList ℕ, (∀ t ∈ P, ∀ i ∈ t.2, i < b) → P.degree ≤ g →
      UsesLabels (N (d, b, g)) (G (d, b, g, P)) ∧ (G (d, b, g, P)).degree ≤ D (d, b, g) ∧
      ∀ p : unitInterval, ¬Valid d p (G (d, b, g, P)) ↔
        0 < p ∧ p < criticalBias d ∧ P.HasPosRoot

/-- **Validity of inequalities for the two-point function is undecidable below criticality.** For
every `d ≥ 2` there are a number `N` of labels and a degree `D` such that every computably
enumerable set `W` has one computable reduction `f` to polynomials in the pairs of `N` labels of
degree at most `D` that serves all sets `I` of biases that meet `(0, p_c)`: `j ∈ W` exactly when
`f j ≥ 0` fails at some bias of `I`. Hence for every such `I` the inequalities that are valid at all
biases of `I` do not form a computably enumerable set, and validity is not decidable. Nothing is
claimed for sets `I` that contain only `0` and biases `p ≥ p_c`. -/
def PairValidityUndecidable : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ N D : ℕ,
    (∀ W : ℕ → Prop, REPred W → ∃ f : ℕ → PolyList (ℕ × ℕ), Computable f ∧
      (∀ j, UsesLabels N (f j) ∧ (f j).degree ≤ D) ∧
      ∀ I : Set unitInterval, (∃ p ∈ I, 0 < p ∧ p < criticalBias d) →
        ∀ j, W j ↔ ∃ p ∈ I, ¬Valid d p (f j)) ∧
    ∀ I : Set unitInterval, (∃ p ∈ I, 0 < p ∧ p < criticalBias d) →
      (¬REPred fun G : PolyList (ℕ × ℕ) =>
        UsesLabels N G ∧ G.degree ≤ D ∧ ∀ p ∈ I, Valid d p G) ∧
      ¬ComputablePred fun G : PolyList (ℕ × ℕ) => ∀ p ∈ I, Valid d p G

/-- **Every program as an inequality for the two-point function.** There are functions `N`, `D` and
one algorithm `G` that turns `d ≥ 2` and a program `c` into an integer polynomial of degree at most
`D d` in the pairs of `N d` labels. At every bias `p ∈ [0, 1]` the inequality `G (d, c) ≥ 0` fails
at some placement on `ℤ^d` exactly when `0 < p < p_c(ℤ^d)` and `c` halts on the input `0`. So at
each bias `p` with `0 < p < p_c(ℤ^d)` it is valid exactly when `c` does not halt. -/
def PairInequalityOfProgram : Prop :=
  ∃ (N D : ℕ → ℕ) (G : ℕ × Nat.Partrec.Code → PolyList (ℕ × ℕ)), Computable G ∧
    ∀ (d : ℕ) (c : Nat.Partrec.Code), 2 ≤ d →
      UsesLabels (N d) (G (d, c)) ∧ (G (d, c)).degree ≤ D d ∧
      ∀ p : unitInterval, ¬Valid d p (G (d, c)) ↔ 0 < p ∧ p < criticalBias d ∧ (c.eval 0).Dom

/-- A computable transformation of arbitrary integer equations to the property `V` on pair
polynomials with at most `N` labels and degree at most `D`. -/
def EncodesEquations (N D : ℕ) (V : PolyList (ℕ × ℕ) → Prop) : Prop :=
  ∃ F : PolyList ℕ → PolyList (ℕ × ℕ), Computable F ∧ ∀ P : PolyList ℕ,
    UsesLabels N (F P) ∧ (F P).degree ≤ D ∧ (V (F P) ↔ P.HasPosRoot)

/-- **Small-label reductions at a fixed positive subcritical bias.** The first bound controls
both the number of labels and the degree explicitly. For arbitrary input equations, the second
uses ten labels in the plane, eleven in dimension three and twelve in higher dimensions.
The choice of the computable map may depend on the real bias. -/
def FixedBiasPairReduction : Prop :=
  (∀ (d b g : ℕ) (p : unitInterval), 2 ≤ d → 1 ≤ b → 0 < p → p < criticalBias d →
    ∃ F : PolyList ℕ → PolyList (ℕ × ℕ), Computable F ∧
      ∀ P : PolyList ℕ, (∀ t ∈ P, ∀ i ∈ t.2, i < b) → P.degree ≤ g →
        UsesLabels (b + 4) (F P) ∧ (F P).degree ≤ b + 2 * max g 3 + 4 ∧
          (¬Valid d p (F P) ↔ P.HasPosRoot)) ∧
  ∀ (d : ℕ) (p : unitInterval), 2 ≤ d → 0 < p → p < criticalBias d →
    ∃ D, EncodesEquations (if d = 2 then 10 else if d = 3 then 11 else 12) D fun G => ¬Valid d p G

/-- Number of labels used by the bias-independent reduction for `b` unknowns in dimension `d`. -/
def uniformLabels (d b : ℕ) : ℕ :=
  if d = 2 then 18 + (b + 4) / 2 else 8 * d * (d - 1) + 7 * d + 4 + (b + d + 2) / d

/-- **One small-label reduction for all positive subcritical biases.** A positive integer root
produces a violation at each such bias. Conversely, any violation at or below the critical bias
implies the existence of a root. No implication is asserted above criticality. -/
def UniformPairReduction : Prop :=
  ∃ (D : ℕ × ℕ × ℕ → ℕ) (G : ℕ × ℕ × ℕ × PolyList ℕ → PolyList (ℕ × ℕ)),
    Computable D ∧ Computable G ∧
    ∀ d b g : ℕ, 2 ≤ d → 1 ≤ b → 1 ≤ g → ∀ P : PolyList ℕ,
      (∀ t ∈ P, ∀ i ∈ t.2, i < b) → P.degree ≤ g →
      UsesLabels (uniformLabels d b) (G (d, b, g, P)) ∧ (G (d, b, g, P)).degree ≤ D (d, b, g) ∧
      (∀ p, 0 < p → p < criticalBias d → P.HasPosRoot → ¬Valid d p (G (d, b, g, P))) ∧
      ∀ p ≤ criticalBias d, ¬Valid d p (G (d, b, g, P)) → P.HasPosRoot

end Percolation
