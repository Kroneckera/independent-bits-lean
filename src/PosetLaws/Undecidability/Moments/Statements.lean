/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Statements

/-!
# Statements of the moment inequalities

  Statements of the undecidability of validity for integer polynomial inequalities in the
  squarefree moments of increasing functions, and for Sahi-type partition polynomials in
  particular (GUIDE.md §10).

  **Setting.** The functions `f₁, …, fₙ` are increasing real functions on one Boolean cube
  `Cube N` (coordinatewise order, `false < true`, any `N`, `N = 0` included), which carries the
  product of `N` independent Bernoulli bits with arbitrary biases `p : Fin N → unitInterval`; no
  independence between the functions is assumed. Their squarefree moment vector is
  `k_S = E ∏_{i ∈ S} fᵢ`, `S ⊆ [n]` given by its indicator `S : Cube n` (`momentVec`), so
  `k_∅ = 1`. `momentSetIn V n` is the set of these vectors for functions with values in `V`:
  * `M_n` (`momentSet`): nonnegative functions, `V = [0, ∞)`;
  * `C_n` (`boundedMomentSet`): `V = [0, 1]`;
  * increasing indicators (`indicatorMomentSet`): `V = {0, 1}`;
  * mean one (`meanOneMomentSet`): the points of `M_n` with `k_{i} = 1` for every `i`.

  Closures are taken in `Cube n → ℝ` (the Euclidean topology).

  **Instances.** An instance is an integer polynomial in the moment coordinates, given as syntax
  (`MomentPoly n`: a list of monomials `(c, [S₁, …, S_r])`, each standing for
  `c · k_{S₁} ⋯ k_{S_r}`, with Mathlib's `Primcodable` structure, so that "computable" makes
  sense). It is valid on a set `K` of moment vectors (`PolyList.Valid`) if its value is
  nonnegative at every point of `K`. The classes of instances are syntactic and decidable:
  * homogeneous of degree `d` (`PolyList.IsHomogeneous d`): every monomial has `d` factors, the
    empty moment `k_∅` counted as a variable;
  * incidence degree `r` (`PolyList.HasIncidenceDegree r`): every index lies in exactly `r`
    factors of every monomial, counted with multiplicity;
  * partition polynomials (`PolyList.IsPartition`): the factors of every monomial are the blocks
    of a partition of `[m]` into nonempty blocks, so the polynomial is
    `∑_π c_π ∏_{A ∈ π} k_A` over the set partitions `π` of `[m]`. Sahi's
    `E₃ = 2k₁₂₃ - k₁k₂₃ - k₂k₁₃ - k₃k₁₂ + k₁k₂k₃` is one, of incidence degree one.

  **Sizes.** The sizes come from the theorem on 34 bits of GUIDE.md §6: bounded homogeneous
  quadratics at `n = 34`, through `C_n = J F(B_n)`; `2n = 68` functions for incidence degree two;
  and `2n` bounded slots, hence `4n = 136` functions, for partition polynomials. For incidence
  degree two and for partition polynomials the larger sizes follow by padding every monomial with
  singleton blocks.

  Statements:
  * `MomentQuadraticValidityNotRE`: for every `n ≥ 34` the
    homogeneous quadratics valid on `C_n` do not form a computably enumerable set.
  * `IncidenceTwoValidityNotRE`: for every `n ≥ 68` the
    polynomials of incidence degree two valid on `M_n` do not form a computably enumerable set.
  * `IncidenceTwoValidityDomains`: for polynomials of incidence
    degree two, validity is the same on `M_n`, `C_n`, the increasing indicators, the mean-one
    functions and the closures of the first three moment sets.
  * `PartitionValidityNotRE`: for every `m ≥ 136` the partition
    polynomials valid on `M_m` do not form a computably enumerable set.
  * `PartitionValidityUndecidable`: for every `m ≥ 136` validity on `M_m`
    is undecidable, its valid instances are not computably enumerable, and it stays undecidable
    among partition polynomials.
  * `MomentViolationRE`: for every `n` the instances invalid on `M_n` form a computably enumerable
    set.
  * `PartitionValidityDomains`: for partition polynomials, validity is the
    same on `M_m`, `C_m`, the increasing indicators, the mean-one functions and the closures of
    the first three moment sets.
  * `PartitionNoCompleteCertificates`: for every `m ≥ 136` no
    computably enumerable certificate relation that is sound on partition polynomials proves all
    the valid ones.
-/

@[expose] public section

namespace PosetLaws

namespace Undecidability

/-! ### Moment vectors and moment sets -/

/-- The squarefree moment vector of `n` functions `f i : Cube N → ℝ` under the product of `N`
independent Bernoulli bits with biases `p` (bit `j` is `true` with probability `p j`): at
`S : Cube n`, the indicator of a subset of `Fin n`, it is the expectation `E ∏_{i ∈ S} f i`. -/
def momentVec {N n : ℕ} (p : Fin N → unitInterval) (f : Fin n → Cube N → ℝ) (S : Cube n) :
    ℝ :=
  ∑ x : Cube N, (∏ j, if x j then (p j : ℝ) else 1 - (p j : ℝ)) *
    ∏ i, if S i then f i x else 1

/-- The moment vectors of `n` increasing functions with values in `V`, on any finite product of
independent Bernoulli bits with any biases. -/
def momentSetIn (V : Set ℝ) (n : ℕ) : Set (Cube n → ℝ) :=
  {k | ∃ (N : ℕ) (p : Fin N → unitInterval) (f : Fin n → Cube N → ℝ),
    (∀ i, Monotone (f i)) ∧ (∀ i x, f i x ∈ V) ∧ k = momentVec p f}

/-- `M_n`: the moment vectors of `n` increasing nonnegative functions. -/
abbrev momentSet (n : ℕ) : Set (Cube n → ℝ) :=
  momentSetIn (Set.Ici 0) n

/-- `C_n`: the moment vectors of `n` increasing functions with values in `[0, 1]`. -/
abbrev boundedMomentSet (n : ℕ) : Set (Cube n → ℝ) :=
  momentSetIn (Set.Icc 0 1) n

/-- The moment vectors of `n` increasing indicator functions. -/
abbrev indicatorMomentSet (n : ℕ) : Set (Cube n → ℝ) :=
  momentSetIn {0, 1} n

/-- The indicator `{i}` of a singleton, as a point of `Cube n`. -/
def Cube.single {n : ℕ} (i : Fin n) : Cube n :=
  fun j => decide (j = i)

/-- The moment vectors of `n` increasing nonnegative functions of mean one: the points of `M_n`
with `k_{i} = 1` for every `i`. -/
def meanOneMomentSet (n : ℕ) : Set (Cube n → ℝ) :=
  {k | k ∈ momentSet n ∧ ∀ i, k (Cube.single i) = 1}

/-! ### Polynomials in the moment coordinates -/

/-- An integer polynomial in the squarefree moment coordinates `k_S`, `S : Cube n`, given as
syntax: a list of monomials `(c, [S₁, …, S_r])`, each standing for `c · k_{S₁} ⋯ k_{S_r}`. A
monomial with no factors is the constant `c`. The empty moment `k_∅` counts as a variable, also for
the degree (`PolyList.IsHomogeneous`). -/
abbrev MomentPoly (n : ℕ) : Type :=
  PolyList (Cube n)

end Undecidability

namespace PolyList

open Undecidability (Cube)

/-- A moment polynomial is valid on a set `K` of moment vectors: its value is nonnegative at
every point of `K`. -/
def Valid {n : ℕ} (P : PolyList (Cube n)) (K : Set (Cube n → ℝ)) : Prop :=
  ∀ k ∈ K, 0 ≤ P.eval k

/-- A moment polynomial has incidence degree `r` at every index: every index `i` lies in exactly
`r` factors `k_S` of every monomial (`i ∈ S`), counted with multiplicity. -/
def HasIncidenceDegree {n : ℕ} (r : ℕ) (P : PolyList (Cube n)) : Prop :=
  ∀ t ∈ P, ∀ i, t.2.countP (· i) = r

/-- A partition polynomial: in every monomial the factors are nonempty and every index lies in
exactly one of them, so they are the blocks of a set partition of `Fin n`. -/
def IsPartition {n : ℕ} (P : PolyList (Cube n)) : Prop :=
  ∀ t ∈ P, (∀ S ∈ t.2, ∃ i, S i = true) ∧ ∀ i, t.2.countP (· i) = 1

end PolyList

namespace Undecidability

/-! ### Undecidability of validity -/

/-- **Valid homogeneous quadratics on bounded moments are not computably enumerable**, for every
`n ≥ 34`: the integer polynomials `∑_{S,T} c_{ST} k_S k_T`
nonnegative on `C_n` do not form a computably enumerable set. In particular their validity on
`C_n` is undecidable. -/
def MomentQuadraticValidityNotRE : Prop :=
  ∀ n, 34 ≤ n → ¬REPred fun P : MomentPoly n => P.IsHomogeneous 2 ∧ P.Valid (boundedMomentSet n)

/-- **Valid polynomials of incidence degree two are not computably enumerable**, for every
`n ≥ 68`: the integer moment polynomials in which every index lies
in exactly two factors of every monomial and which are nonnegative on `M_n` do not form a
computably enumerable set. -/
def IncidenceTwoValidityNotRE : Prop :=
  ∀ n, 68 ≤ n → ¬REPred fun P : MomentPoly n =>
    P.HasIncidenceDegree 2 ∧ P.Valid (momentSet n)

/-- **The testing domains for incidence degree two**: for a
polynomial of incidence degree two, validity is the same on `M_n`, on `C_n`, on increasing
indicators, on functions of mean one, and on the closures of the moment sets of the first three. -/
def IncidenceTwoValidityDomains : Prop :=
  ∀ n (P : MomentPoly n), P.HasIncidenceDegree 2 →
    (P.Valid (momentSet n) ↔ P.Valid (boundedMomentSet n)) ∧
    (P.Valid (momentSet n) ↔ P.Valid (indicatorMomentSet n)) ∧
    (P.Valid (momentSet n) ↔ P.Valid (meanOneMomentSet n)) ∧
    (P.Valid (momentSet n) ↔ P.Valid (closure (momentSet n))) ∧
    (P.Valid (momentSet n) ↔ P.Valid (closure (boundedMomentSet n))) ∧
    (P.Valid (momentSet n) ↔ P.Valid (closure (indicatorMomentSet n)))

/-- **Valid partition polynomials are not computably enumerable**, for every `m ≥ 136`:
the integer partition polynomials `∑_π c_π ∏_{A ∈ π} k_A` nonnegative on `M_m` do
not form a computably enumerable set. Undecidability itself is `PartitionValidityUndecidable`. -/
def PartitionValidityNotRE : Prop :=
  ∀ m, 136 ≤ m → ¬REPred fun P : MomentPoly m => P.IsPartition ∧ P.Valid (momentSet m)

/-- **Validity of moment polynomials is undecidable** for every `m ≥ 136`: no
algorithm decides validity on `M_m` of integer moment polynomials, the valid ones are not
computably enumerable, and validity stays undecidable among partition polynomials. -/
def PartitionValidityUndecidable : Prop :=
  ∀ m, 136 ≤ m →
    ¬ComputablePred (fun P : MomentPoly m => P.Valid (momentSet m)) ∧
      ¬REPred (fun P : MomentPoly m => P.Valid (momentSet m)) ∧
      ¬ComputablePred fun P : MomentPoly m => P.IsPartition ∧ P.Valid (momentSet m)

/-- **The invalid instances form a computably enumerable set**, for every `n` and every integer
moment polynomial, not only partition polynomials. -/
def MomentViolationRE : Prop :=
  ∀ n, REPred fun P : MomentPoly n => ¬P.Valid (momentSet n)

/-- **The testing domains**: for a partition polynomial, validity is the same
on `M_m` (unrestricted nonnegative functions), on `C_m` (`[0, 1]`-valued functions), on
increasing indicators, on functions of mean one, and on the closures of the moment sets of the
first three. -/
def PartitionValidityDomains : Prop :=
  ∀ m (P : MomentPoly m), P.IsPartition →
    (P.Valid (momentSet m) ↔ P.Valid (boundedMomentSet m)) ∧
    (P.Valid (momentSet m) ↔ P.Valid (indicatorMomentSet m)) ∧
    (P.Valid (momentSet m) ↔ P.Valid (meanOneMomentSet m)) ∧
    (P.Valid (momentSet m) ↔ P.Valid (closure (momentSet m))) ∧
    (P.Valid (momentSet m) ↔ P.Valid (closure (boundedMomentSet m))) ∧
    (P.Valid (momentSet m) ↔ P.Valid (closure (indicatorMomentSet m)))

/-- **No effective certificate system proves all valid partition polynomials**, for every
`m ≥ 136`: for any type `C` of certificates with a `Primcodable`
structure and any computably enumerable relation `proves P c` that is sound on partition
polynomials (it proves only valid ones), some valid partition polynomial has no certificate. -/
def PartitionNoCompleteCertificates : Prop :=
  ∀ m, 136 ≤ m → ∀ (C : Type) [Primcodable C] (proves : MomentPoly m → C → Prop),
    REPred (fun x : MomentPoly m × C => proves x.1 x.2) →
    (∀ P c, P.IsPartition → proves P c → P.Valid (momentSet m)) →
    ∃ P : MomentPoly m, P.IsPartition ∧ P.Valid (momentSet m) ∧ ∀ c, ¬proves P c

end Undecidability

end PosetLaws
