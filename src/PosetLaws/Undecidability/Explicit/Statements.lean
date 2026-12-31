/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.Defs
public import PosetLaws.Undecidability.Moments.Statements
public import Mathlib.Computability.Reduce

/-!
# Statements: equations become inequalities

One algorithm turns an integer polynomial `P`, with any number of unknowns and of any degree, into
one inequality for the laws of a class, and the inequality fails on the class exactly if `P` has a
zero in positive integers. There is such an algorithm for each of the following classes.

* `CubeEquationReduction`: the image laws of independent bits on a cube of `m ≥ 34` bits. The
  inequality is `∑ Lⱼ(μ)² ≥ Z(μ)²` with integer linear forms `Lⱼ`, `Z` in the masses of `μ`.
* `MomentEquationReduction`: the moments of `n ≥ 34` increasing functions with values in `[0, 1]`.
  The inequality is a homogeneous quadratic one.
* `IncidenceTwoEquationReduction` and `PartitionEquationReduction`: the moments of increasing
  nonnegative functions. In the inequalities for `n ≥ 68` functions every function occurs twice in
  every monomial; in those for `m ≥ 136` functions it occurs once, so they are inequalities between
  products of moments over partitions of the set of the functions, like Sahi's inequalities.

The numbers of bits and of functions do not depend on `P`; only the coefficients do. It follows that
for each class the violated inequalities form a computably enumerable set to which every computably
enumerable set reduces (`CubeViolationComplete`, `MomentViolationComplete`,
`IncidenceTwoViolationComplete`, `PartitionViolationComplete`), and that every program can be
written as an inequality, which holds exactly if the program does not halt
(`CubeInequalityOfProgram`, `PartitionInequalityOfProgram`).

The book *Monotone Functions of Independent Bits* explains the idea. The statements are recorded as
`def … : Prop`, without proofs.
-/

@[expose] public section

namespace PosetLaws.Undecidability

/-! ### Image laws on cubes -/

/-- **Equations become inequalities for image laws.** For every `m ≥ 34` one algorithm `F` turns an
integer polynomial `P` into integer linear forms `(L₁, …, L_N; Z)` in the masses of a law on
`{0,1}^m`, with nonnegative coefficients in `Z`, such that the following are equivalent:

* `P` has a zero in positive integers;
* `∑ Lⱼ(μ)² < Z(μ)²` for some image law `μ` of independent bits under an increasing map;
* `∑ Lⱼ(μ)² < Z(μ)²` for some `μ` in the closure of the set of these laws. -/
def CubeEquationReduction : Prop :=
  ∀ m, 34 ≤ m → ∃ F : PolyList ℕ → List (LinForm (Cube m)) × LinForm (Cube m), Computable F ∧
    ∀ P : PolyList ℕ, (∀ t ∈ (F P).2, 0 ≤ t.2) ∧
      [P.HasPosRoot,
        ∃ μ ∈ finiteImageLaws (Cube m), oneNegSquare (F P) μ < 0,
        ∃ μ ∈ closure (finiteImageLaws (Cube m)), oneNegSquare (F P) μ < 0].TFAE

/-- **The violated inequalities for image laws are complete.** For every `m ≥ 34` the instances
`(L₁, …, L_N; Z)`, with nonnegative coefficients in `Z`, for which `∑ Lⱼ(μ)² ≥ Z(μ)²` fails for some
image law on `{0,1}^m` form a computably enumerable set, and every computably enumerable predicate
reduces to it. -/
def CubeViolationComplete : Prop :=
  ∀ m, 34 ≤ m →
    REPred (fun e : List (LinForm (Cube m)) × LinForm (Cube m) => (∀ t ∈ e.2, 0 ≤ t.2) ∧ ¬QuadValid m e) ∧
      ∀ (α : Type) [Primcodable α] (p : α → Prop), REPred p →
        p ≤₀ fun e : List (LinForm (Cube m)) × LinForm (Cube m) => (∀ t ∈ e.2, 0 ≤ t.2) ∧ ¬QuadValid m e

/-- **Every program as an inequality for image laws.** For every `m ≥ 34` one algorithm turns a
program `c` into integer linear forms `(L₁, …, L_N; Z)`, with nonnegative coefficients in `Z`, such
that `∑ Lⱼ(μ)² ≥ Z(μ)²` holds for all image laws on `{0,1}^m` exactly if `c` does not halt on the
input `0`. -/
def CubeInequalityOfProgram : Prop :=
  ∀ m, 34 ≤ m → ∃ F : Nat.Partrec.Code → List (LinForm (Cube m)) × LinForm (Cube m), Computable F ∧
    ∀ c : Nat.Partrec.Code, (∀ t ∈ (F c).2, 0 ≤ t.2) ∧ (QuadValid m (F c) ↔ ¬(c.eval 0).Dom)

/-! ### Moments of increasing functions -/

/-- **Equations become quadratic inequalities for moments.** For every `n ≥ 34` one algorithm turns
an integer polynomial `P` into a homogeneous quadratic polynomial in the moments
`k_S = E ∏_{i ∈ S} fᵢ`, `S ⊆ [n]`, which takes a negative value at some increasing functions
`f₁, …, fₙ` with values in `[0, 1]` exactly if `P` has a zero in positive integers. The same is true
for increasing indicators, and for the closure of the set of moment vectors. -/
def MomentEquationReduction : Prop :=
  ∀ n, 34 ≤ n → ∃ F : PolyList ℕ → MomentPoly n, Computable F ∧
    ∀ P : PolyList ℕ, (F P).IsHomogeneous 2 ∧
      [P.HasPosRoot, ¬(F P).Valid (boundedMomentSet n), ¬(F P).Valid (indicatorMomentSet n),
        ¬(F P).Valid (closure (boundedMomentSet n))].TFAE

/-- **Equations become inequalities of incidence degree two.** For every `n ≥ 68` one algorithm
turns an integer polynomial `P` into a polynomial in the moments of `n` functions, in which every
function occurs in exactly two factors of every monomial, and which takes a negative value at some
increasing nonnegative functions exactly if `P` has a zero in positive integers. By
`IncidenceTwoValidityDomains` the class of functions can be replaced by functions with values in
`[0, 1]`, by indicators, by functions of mean one, and by closures. -/
def IncidenceTwoEquationReduction : Prop :=
  ∀ n, 68 ≤ n → ∃ F : PolyList ℕ → MomentPoly n, Computable F ∧
    ∀ P : PolyList ℕ, (F P).HasIncidenceDegree 2 ∧
      (P.HasPosRoot ↔ ¬(F P).Valid (momentSet n))

/-- **Equations become partition inequalities.** For every `m ≥ 136` one algorithm turns an integer
polynomial `P` into a partition polynomial `∑_π c_π ∏_{A ∈ π} k_A` in the moments of `m` functions,
which takes a negative value at some increasing nonnegative functions exactly if `P` has a zero in
positive integers. By `PartitionValidityDomains` the class of functions can be replaced by functions
with values in `[0, 1]`, by indicators, by functions of mean one, and by closures. -/
def PartitionEquationReduction : Prop :=
  ∀ m, 136 ≤ m → ∃ F : PolyList ℕ → MomentPoly m, Computable F ∧
    ∀ P : PolyList ℕ, (F P).IsPartition ∧ (P.HasPosRoot ↔ ¬(F P).Valid (momentSet m))

/-- **The violated quadratic inequalities for moments are complete**, for every `n ≥ 34`: they form
a computably enumerable set, and every computably enumerable predicate reduces to it. -/
def MomentViolationComplete : Prop :=
  ∀ n, 34 ≤ n →
    REPred (fun P : MomentPoly n => P.IsHomogeneous 2 ∧ ¬P.Valid (boundedMomentSet n)) ∧
      ∀ (α : Type) [Primcodable α] (p : α → Prop), REPred p →
        p ≤₀ fun P : MomentPoly n => P.IsHomogeneous 2 ∧ ¬P.Valid (boundedMomentSet n)

/-- **The violated inequalities of incidence degree two are complete**, for every `n ≥ 68`. -/
def IncidenceTwoViolationComplete : Prop :=
  ∀ n, 68 ≤ n →
    REPred (fun P : MomentPoly n => P.HasIncidenceDegree 2 ∧ ¬P.Valid (momentSet n)) ∧
      ∀ (α : Type) [Primcodable α] (p : α → Prop), REPred p →
        p ≤₀ fun P : MomentPoly n => P.HasIncidenceDegree 2 ∧ ¬P.Valid (momentSet n)

/-- **The violated partition inequalities are complete**, for every `m ≥ 136`. -/
def PartitionViolationComplete : Prop :=
  ∀ m, 136 ≤ m →
    REPred (fun P : MomentPoly m => P.IsPartition ∧ ¬P.Valid (momentSet m)) ∧
      ∀ (α : Type) [Primcodable α] (p : α → Prop), REPred p →
        p ≤₀ fun P : MomentPoly m => P.IsPartition ∧ ¬P.Valid (momentSet m)

/-- **Every program as a partition inequality.** For every `m ≥ 136` one algorithm turns a program
`c` into a partition polynomial in the moments of `m` functions which is nonnegative for all
increasing nonnegative functions exactly if `c` does not halt on the input `0`. -/
def PartitionInequalityOfProgram : Prop :=
  ∀ m, 136 ≤ m → ∃ F : Nat.Partrec.Code → MomentPoly m, Computable F ∧
    ∀ c : Nat.Partrec.Code, (F c).IsPartition ∧ ((F c).Valid (momentSet m) ↔ ¬(c.eval 0).Dom)

end PosetLaws.Undecidability
