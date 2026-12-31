/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Computability.Reduce
public import Percolation.Undecidability.Defs

/-!
# Statements: equations become inequalities, by explicit algorithms

For each of two classes of laws one algorithm turns an equation `P = 0`, that is, an integer
polynomial `P` of degree at most `g` in the unknowns `0, …, b - 1`, into one inequality, and the
inequality is violated on the class exactly if the equation has a solution in positive integers
(`PolyList.HasPosRoot P`).

* `HubEquationReduction`, `HubQuadraticReduction`: bond networks without an edge between two hidden
  vertices, for `4 b` terminals, and with inequalities `∑ⱼ Lⱼ² ≥ Z²` for
  `b (5 + max 4 g) + g + 25` terminals.
* `SiteEquationReduction`, `SiteQuadraticReduction`: site percolation, that is, all networks with
  roads and ferries, for `313 b + 4` terminals, and with inequalities `∑ⱼ Lⱼ² ≥ Z²` for
  `(314 + 3 q) b + 3 m + 92` terminals, where `g < 2 ^ (q + 1)` and `g + 4098 < 2 ^ m`.
* `HubInequalityOfProgram`, `SiteInequalityOfProgram`: every program as an inequality.

The numbers of terminals and the degrees are explicit functions of `b` and `g`. For the network
classes the answer is the same for all sets of laws between the class and its closure. The
statements are recorded as `def … : Prop`, without proofs.
-/

@[expose] public section

open scoped Percolation.Partitions Percolation.Codes
open PosetLaws

namespace Percolation

/-- **Equations become inequalities for hub networks.** For every `n` one algorithm `F` turns an
integer polynomial `P` of degree at most `g`, `g ≥ 1`, in the unknowns `0, …, b - 1`, where `b ≥ 1`
and `4 b ≤ n`, into an integer polynomial `F (b, g, P)` of degree at most `100 b g + 9652 b + 8` in
the partition probabilities of `n` terminals. This polynomial is negative at some law of a bond
network without an edge between two hidden vertices exactly if `P` has a zero in positive integers,
and the same is true for every set of laws between these laws and their closure. -/
def HubEquationReduction : Prop :=
  ∀ n : ℕ, ∃ F : ℕ × ℕ × PolyList ℕ → PolyList (Setoid (Fin n)), Computable F ∧
    ∀ b g : ℕ, 1 ≤ b → 4 * b ≤ n → 1 ≤ g →
      ∀ P : PolyList ℕ, (∀ t ∈ P, ∀ i ∈ t.2, i < b) → P.degree ≤ g →
        (F (b, g, P)).degree ≤ 100 * b * g + 9652 * b + 8 ∧
        ∀ V : Set (Setoid (Fin n) → ℝ), hubLaws (Fin n) ⊆ V → V ⊆ closure (hubLaws (Fin n)) →
          ((∃ μ ∈ V, (F (b, g, P)).eval μ < 0) ↔ P.HasPosRoot)

/-- **Equations become inequalities `∑ⱼ Lⱼ² ≥ Z²` for hub networks.** For every `n` one algorithm
`F` turns an integer polynomial `P` of degree at most `g`, `g ≥ 1`, in the unknowns `0, …, b - 1`,
where `b (5 + max 4 g) + g + 25 ≤ n`, into a pair `(L, Z)` of a list of integer linear forms and a
linear form with nonnegative coefficients in the partition probabilities of `n` terminals. The
following are equivalent, for every set `V` of laws between the laws of bond networks without an
edge between two hidden vertices and their closure:

* `P` has a zero in positive integers;
* `∑ⱼ Lⱼ² < Z²` at some law of `V`;
* the linear conditions `Z > 0` and `|Lⱼ| ≤ Z` for all `j` hold at some law of `V`. -/
def HubQuadraticReduction : Prop :=
  ∀ n : ℕ, ∃ F : ℕ × ℕ × PolyList ℕ → List (LinForm (Setoid (Fin n))) × LinForm (Setoid (Fin n)),
    Computable F ∧ ∀ b g : ℕ, b * (5 + max 4 g) + g + 25 ≤ n → 1 ≤ g →
      ∀ P : PolyList ℕ, (∀ t ∈ P, ∀ i ∈ t.2, i < b) → P.degree ≤ g →
        (∀ t ∈ (F (b, g, P)).2, 0 ≤ t.2) ∧
        ∀ V : Set (Setoid (Fin n) → ℝ), hubLaws (Fin n) ⊆ V → V ⊆ closure (hubLaws (Fin n)) →
          [P.HasPosRoot,
            ∃ μ ∈ V, oneNegSquare (F (b, g, P)) μ < 0,
            ∃ μ ∈ V, 0 < (F (b, g, P)).2.eval μ ∧
              ∀ L ∈ (F (b, g, P)).1, |L.eval μ| ≤ (F (b, g, P)).2.eval μ].TFAE

/-- **Equations become inequalities for all networks.** For every `n` one algorithm `F` turns an
integer polynomial `P` of degree at most `g`, `g ≥ 1`, in the unknowns `0, …, b - 1`, where
`313 b + 4 ≤ n`, into an integer polynomial `F (b, g, P)` of degree at most
`2 ^ 31 (g + 4098) + 2 b (g + 1) + 322` in the partition probabilities of `n` terminals. This
polynomial is negative at some law of site percolation exactly if `P` has a zero in positive
integers, and the same is true for every set of laws between the laws of site percolation and their
closure. (The laws of site percolation are the laws of all networks with roads and ferries.) -/
def SiteEquationReduction : Prop :=
  ∀ n : ℕ, ∃ F : ℕ × ℕ × PolyList ℕ → PolyList (Setoid (Fin n)), Computable F ∧
    ∀ b g : ℕ, 313 * b + 4 ≤ n → 1 ≤ g →
      ∀ P : PolyList ℕ, (∀ t ∈ P, ∀ i ∈ t.2, i < b) → P.degree ≤ g →
        (F (b, g, P)).degree ≤ 2 ^ 31 * (g + 4098) + 2 * b * (g + 1) + 322 ∧
        ∀ V : Set (Setoid (Fin n) → ℝ), siteLaws (Fin n) ⊆ V → V ⊆ closure (siteLaws (Fin n)) →
          ((∃ μ ∈ V, (F (b, g, P)).eval μ < 0) ↔ P.HasPosRoot)

/-- **Equations become inequalities `∑ⱼ Lⱼ² ≥ Z²` for all networks.** For every `n` one algorithm
`F` turns an integer polynomial `P` of degree at most `g`, `g ≥ 1`, in the unknowns `0, …, b - 1`,
and numbers `q ≥ 7`, `m` with `g < 2 ^ (q + 1)`, `g + 4098 < 2 ^ m` and
`(314 + 3 q) b + 3 m + 92 ≤ n` into a pair `(L, Z)` of a list of integer linear forms and a linear
form with nonnegative coefficients in the partition probabilities of `n` terminals. The following
are equivalent, for every set `V` of laws between the laws of site percolation and their closure:

* `P` has a zero in positive integers;
* `∑ⱼ Lⱼ² < Z²` at some law of `V`;
* the linear conditions `Z > 0` and `|Lⱼ| ≤ Z` for all `j` hold at some law of `V`. -/
def SiteQuadraticReduction : Prop :=
  ∀ n : ℕ, ∃ F : (ℕ × ℕ) × ℕ × ℕ × PolyList ℕ →
      List (LinForm (Setoid (Fin n))) × LinForm (Setoid (Fin n)),
    Computable F ∧ ∀ q m b g : ℕ, 7 ≤ q → g < 2 ^ (q + 1) → g + 4098 < 2 ^ m →
      (314 + 3 * q) * b + 3 * m + 92 ≤ n → 1 ≤ g →
        ∀ P : PolyList ℕ, (∀ t ∈ P, ∀ i ∈ t.2, i < b) → P.degree ≤ g →
          (∀ t ∈ (F ((q, m), b, g, P)).2, 0 ≤ t.2) ∧
          ∀ V : Set (Setoid (Fin n) → ℝ), siteLaws (Fin n) ⊆ V → V ⊆ closure (siteLaws (Fin n)) →
            [P.HasPosRoot,
              ∃ μ ∈ V, oneNegSquare (F ((q, m), b, g, P)) μ < 0,
              ∃ μ ∈ V, 0 < (F ((q, m), b, g, P)).2.eval μ ∧
                ∀ L ∈ (F ((q, m), b, g, P)).1,
                  |L.eval μ| ≤ (F ((q, m), b, g, P)).2.eval μ].TFAE

/-- **Every program as an inequality for hub networks.** One algorithm turns a program `c` into an
integer polynomial of degree at most `583024` in the partition probabilities of `232` terminals that
is nonnegative at the laws of all bond networks without an edge between two hidden vertices exactly
if `c` does not halt on the input `0`. Another algorithm turns `c` into a pair `(L, Z)` of a list of
integer linear forms and a linear form with nonnegative coefficients in the partition probabilities
of `551` terminals, such that `∑ⱼ Lⱼ² ≥ Z²` holds at all these laws exactly if `c` does not halt on
the input `0`. -/
def HubInequalityOfProgram : Prop :=
  (∃ F : Nat.Partrec.Code → PolyList (Setoid (Fin 232)), Computable F ∧ ∀ c,
    (F c).degree ≤ 583024 ∧ ((∀ μ ∈ hubLaws (Fin 232), 0 ≤ (F c).eval μ) ↔ ¬(c.eval 0).Dom)) ∧
  ∃ F : Nat.Partrec.Code → List (LinForm (Setoid (Fin 551))) × LinForm (Setoid (Fin 551)),
    Computable F ∧ ∀ c, (∀ t ∈ (F c).2, 0 ≤ t.2) ∧
      ((∀ μ ∈ hubLaws (Fin 551), 0 ≤ oneNegSquare (F c) μ) ↔ ¬(c.eval 0).Dom)

/-- **Every program as an inequality for all networks.** One algorithm turns a program `c` into an
integer polynomial of degree at most `2 ^ 31 * 4102 + 902` in the partition probabilities of `18158`
terminals that is nonnegative at the laws of site percolation on all graphs exactly if `c` does not
halt on the input `0`. Another algorithm turns `c` into a pair `(L, Z)` of a list of integer linear
forms and a linear form with nonnegative coefficients in the partition probabilities of `5256`
terminals, such that `∑ⱼ Lⱼ² ≥ Z²` holds at all these laws exactly if `c` does not halt on the
input `0`. -/
def SiteInequalityOfProgram : Prop :=
  (∃ F : Nat.Partrec.Code → PolyList (Setoid (Fin 18158)), Computable F ∧ ∀ c,
    (F c).degree ≤ 2 ^ 31 * 4102 + 902 ∧
      ((∀ μ ∈ siteLaws (Fin 18158), 0 ≤ (F c).eval μ) ↔ ¬(c.eval 0).Dom)) ∧
  ∃ F : Nat.Partrec.Code → List (LinForm (Setoid (Fin 5256))) × LinForm (Setoid (Fin 5256)),
    Computable F ∧ ∀ c, (∀ t ∈ (F c).2, 0 ≤ t.2) ∧
      ((∀ μ ∈ siteLaws (Fin 5256), 0 ≤ oneNegSquare (F c) μ) ↔ ¬(c.eval 0).Dom)

end Percolation
