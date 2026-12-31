/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.ImageLaws
public import PosetLaws.Laws.Association
public import PosetLaws.Laws.TwoRows
public import PosetLaws.Undecidability.Statements
public import PosetLaws.Undecidability.Compactness.Statements
public import PosetLaws.Undecidability.Compactness.SupportStatements
public import PosetLaws.Undecidability.Membership.Statements
public import PosetLaws.Undecidability.Decision.Statements
public import PosetLaws.Undecidability.Explicit.Statements
public import PosetLaws.Undecidability.Moments.Statements
public import PosetLaws.Undecidability.Wildness.Statements
public import PosetLaws.Sahi.Statements
public import PosetLaws.Sahi.Orders.Functional
public import PosetLaws.Laws.DoubleDiamond.Masses
public import PosetLaws.Laws.Reading
public import PosetLaws.Mk.Cubic.Profiles
public import PosetLaws.Mk.Equality.DisjointJoin
public import PosetLaws.Syntax.PolyList
public import PosetLaws.Tools.LinearAlgebra.HalfSpaceSystem
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic.TFAE

/-!
# The statements checked by Comparator

The theorems that the tool Comparator checks (`comparator-poset-laws.json`), with `sorry` in place of
their proofs:

* image laws on the stars: the classification for three colors, with the number of bits, and a cubic
  inequality, its rank split, ladder and equality cases for every number of colors;
* image laws on finite posets: when association is enough, the double diamond and many bits;
* half-space systems and the bounded-degree reduction to nine unknowns;
* the undecidability of quadratic validity and the enumeration of its violations, computable
  compactness and its supports, membership and real feasibility, moment inequalities, fixed
  quadratics that read computable functions, and the algorithms that turn equations into
  inequalities;
* Sahi's functional of order three and of every order.

This file imports only modules without the proofs of these theorems:
* `PosetLaws/ImageLaws` (image laws and the stars; it imports only Mathlib);
* `PosetLaws/Laws/Association` (associated laws and covariances), `PosetLaws/Laws/TwoRows` (posets
  with two rows, and the double diamond through `Laws/Patterns`);
* the modules `Statements` of `PosetLaws/Undecidability` and of its folders `Compactness` (with
  `SupportStatements`), `Membership`, `Decision`, `Explicit`, `Moments`, `Wildness`;
* `Mk/Cubic/Profiles`, `Mk/Equality/DisjointJoin`, `Laws/Reading`, `Laws/DoubleDiamond/Masses`,
  `Tools/LinearAlgebra/HalfSpaceSystem`, and `Syntax/PolyList`;
* `PosetLaws/Sahi/Statements`, and `PosetLaws/Sahi/Orders/Functional` (Sahi's functionals).

The definitions in the statements are the trust base. Besides Mathlib and the modules above they are
in:
* `PosetLaws/Syntax/Defs`: integer polynomials, linear forms and the quadratics `∑ L² - Z²` as
  syntax, with their values (only Mathlib);
* `PosetLaws/Laws/{Covariance, Mean, TotalVariation}` and `PosetLaws/Sahi/Functional`: the
  covariance of two sets, the mean for a mass vector, the total variation distance, Sahi's
  functional of order three;
* `PosetLaws/Tools/Computability/PolySystem` with `Mrdp.Computability.PolyExpr` of `Mrdp`:
  systems of polynomial conditions as syntax;
* `Wildness/Setting` with `CapCompiler/Defs`, `Mrdp.Data.Nat.CantorPair` of `Mrdp`, and the
  definitions of names of real numbers, certified intervals, polygons and prefix machines of
  ComputableAnalysis (`Oracle.Prefix`, `Real.Name`, `Real.ContinuousOn`);
* `BernoulliCube.Basic` and `BernoulliCube.Event` of `BernoulliCube`: the weight of a Bernoulli
  product and the probability of an event.

Tarski's theorem (`Tarski`) enters only the proofs. Nothing imports this file, and `lake build`
does not build it. -/

@[expose] public section

namespace PosetLaws.M3

/-- Every finite image law on the three-color star, and only such a law, belongs to the region. -/
theorem finiteImageLaws_three : finiteImageLaws (Mk 3) = Mk.regionI 3 := by
  sorry

/-- Passing to limits adds no laws to the three-color region. -/
theorem closure_finiteImageLaws_three :
    closure (finiteImageLaws (Mk 3)) = Mk.regionI 3 := by
  sorry

/-- All ladder inequalities hold for three colors. -/
theorem Q_nonneg_three (n : ℕ) (hn : 2 ≤ n) {ν : Mk 3 → ℝ}
    (hν : ν ∈ finiteImageLaws (Mk 3)) : 0 ≤ Mk.Q n ν := by
  sorry

/-- Four bits suffice for the three-color region. -/
theorem finiteImageLawsDim_three_four :
    finiteImageLawsDim (Mk 3) 4 = Mk.regionI 3 := by
  sorry

end PosetLaws.M3

namespace PosetLaws.Mk

variable {k : ℕ}

/-- The cubic is bounded by the sum of the pole masses times the pair surplus. -/
theorem e_three_le_add_mul_H_of_mem_closure {ν : Mk k → ℝ}
    (hν : ν ∈ closure (finiteImageLaws (Mk k))) :
    Mk.e 3 ν ≤ (ν .bot + ν .top) * Mk.H ν := by
  sorry

end PosetLaws.Mk

namespace PosetLaws.Laws

variable {P : Type*} [Fintype P] [DecidableEq P] [PartialOrder P] [MeasurableSpace P]

variable (P) in
/-- The finite posets on which association characterizes the image laws. -/
theorem tfae_associated_isImageLaw : List.TFAE [
    ∀ ν ∈ simplex P, IsAssociated ν → ν ∈ finiteImageLaws P,
    ∀ ν ∈ simplex P, IsAssociated ν → ν ∈ closure (finiteImageLaws P),
    IsEmpty (Mk 3 ↪o P) ∧ IsEmpty (DoubleDiamond ↪o P),
    ∀ u v : P, HasTwoRows (Set.Icc u v)] := by
  sorry

end PosetLaws.Laws

namespace PosetLaws.ManyBits

open Finset PosetLaws.Laws PosetLaws.Undecidability

/-- Full support and strict association do not give a bound on the number of bits. -/
theorem exists_generic_cube {m : ℕ} (hm : 12 ≤ m) (N : ℕ) :
    ∃ ν ∈ finiteImageLaws (Cube m), ν ∉ finiteImageLawsDim (Cube m) N ∧ (∀ q, 0 < ν q) ∧
      ∀ A B : Finset (Cube m), IsUpperSet (A : Set (Cube m)) → IsUpperSet (B : Set (Cube m)) →
        A.Nonempty → A ≠ univ → B.Nonempty → B ≠ univ → 0 < setCov ν A B := by
  sorry

end PosetLaws.ManyBits

namespace PosetLaws.Undecidability

/-- Quadratic validity is not computably enumerable in the stated range. -/
theorem quadraticValidityNotRE : QuadraticValidityNotRE := by sorry

/-- Quadratic validity is undecidable in the stated range. -/
theorem quadraticValidityUndecidable : QuadraticValidityUndecidable := by sorry

/-- The same quadratic tests hold on the finite laws and on their closure. -/
theorem quadraticValidityFinite : QuadraticValidityFinite := by sorry

/-- The violated quadratic tests form a computably enumerable set. -/
theorem quadraticViolationRE : QuadraticViolationRE := by sorry

/-- Reduce equations in positive integers to violations on cube laws. -/
theorem cubeEquationReduction : CubeEquationReduction := by sorry

/-- Reduce equations in positive integers to violations by partition polynomials. -/
theorem partitionEquationReduction : PartitionEquationReduction := by sorry

/-- A mixture of fair-bit laws with controlled approximation error. -/
theorem fairBudget : FairBudget := by sorry

/-- Total variation approximation by a single fair-bit law. -/
theorem fairBudgetTV : FairBudgetTV := by sorry

/-- Computable compactness of the closure for each fixed poset. -/
theorem closureComputablyCompact : ClosureComputablyCompact := by sorry

/-- Rational nonmembership in the closure is computably enumerable. -/
theorem rationalNonmemberRE : RationalNonmemberRE := by sorry

/-- Computable compactness uniformly in the finite poset. -/
theorem closureComputablyCompactUniform : ClosureComputablyCompactUniform := by sorry

/-- Enumerate rational nonmembers uniformly in the finite poset. -/
theorem rationalNonmemberREUniform : RationalNonmemberREUniform := by sorry

/-- Restricting to a face of the simplex restricts the output poset. -/
theorem closureFace : ClosureFace := by sorry

/-- Fair-bit approximation with a budget depending on the support. -/
theorem fairBudgetTVSupport : FairBudgetTVSupport := by sorry

/-- Real feasibility of the polynomial systems is computably enumerable. -/
theorem realFeasibilityRE : RealFeasibilityRE := by sorry

/-- Enumerate finite image laws among rational inputs uniformly in the poset. -/
theorem finiteMembershipREUniform : FiniteMembershipREUniform := by sorry

/-- Enumerate finite image laws among rational inputs for a fixed poset. -/
theorem finiteMembershipRE : FiniteMembershipRE := by sorry

/-- Real feasibility of the polynomial systems is decidable. -/
theorem realFeasibilityDecidable : RealFeasibilityDecidable := by sorry

/-- Decide membership with the bit count and finite poset as inputs. -/
theorem finiteMembershipDimDecidableUniform : FiniteMembershipDimDecidableUniform := by sorry

/-- Decide membership for a fixed poset and a specified number of bits. -/
theorem finiteMembershipDimDecidable : FiniteMembershipDimDecidable := by sorry

/-- Quadratic moment validity is not computably enumerable in the stated range. -/
theorem momentQuadraticValidityNotRE : MomentQuadraticValidityNotRE := by sorry

/-- Incidence-two validity is not computably enumerable in the stated range. -/
theorem incidenceTwoValidityNotRE : IncidenceTwoValidityNotRE := by sorry

/-- Equivalent testing domains for incidence-two polynomials. -/
theorem incidenceTwoValidityDomains : IncidenceTwoValidityDomains := by sorry

/-- Partition validity is not computably enumerable in the stated range. -/
theorem partitionValidityNotRE : PartitionValidityNotRE := by sorry

/-- Partition validity is undecidable in the stated range. -/
theorem partitionValidityUndecidable : PartitionValidityUndecidable := by sorry

/-- Violations of moment inequalities are computably enumerable. -/
theorem momentViolationRE : MomentViolationRE := by sorry

/-- Equivalent testing domains for partition polynomials. -/
theorem partitionValidityDomains : PartitionValidityDomains := by sorry

/-- Sound enumerable certificates for partition validity cannot be complete. -/
theorem partitionNoCompleteCertificates : PartitionNoCompleteCertificates := by sorry

/-- Dilated excesses of a quadratic encode computable information. -/
theorem dilatedExcessReading : DilatedExcessReading := by sorry

/-- A fixed quadratic reads effectively open sets and partial computable functions. -/
theorem fixedQuadraticReader : FixedQuadraticReader := by sorry

/-- A fixed quadratic reader on the cube of 55 bits. -/
theorem fixedQuadraticReaderFiftyFive : FixedQuadraticReaderFiftyFive := by sorry

end PosetLaws.Undecidability

namespace PosetLaws.Sahi

/-- The interpolated third-order bound for nonnegative increasing functions. -/
theorem sahiIntervalFun : SahiIntervalFun := by sorry

/-- The interpolated third-order bound for increasing events. -/
theorem sahiInterval : SahiInterval := by sorry

section Pattern

open Finset BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}

/-- Third-order nonnegativity when one membership pattern is absent. -/
theorem sahiThree_indicator_nonneg_of_pattern (hp : IsBias p) {A : Fin 3 → Set (ι → Bool)}
    (hA : ∀ i, IsUpperSet (A i)) (s : Fin 3 → Bool)
    (h : bernProb p {x | ∀ i, x ∈ A i ↔ s i = true} = 0) :
    0 ≤ sahiThree (bernWeight p) ((A 0).indicator 1) ((A 1).indicator 1)
      ((A 2).indicator 1) := by
  sorry

end Pattern

section ClosedFamilies

open Finset MeasureTheory ProbabilityTheory

variable {ι : Type*} [DecidableEq ι] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {m : ι → MeasurableSpace Ω} {K : Finset ι → Set Ω}

/-- Nonnegativity of the partition sum for a random closed family. -/
theorem sahiSum_nonneg_of_closed [IsProbabilityMeasure P] (hm : ∀ j, m j ≤ mΩ) (hi : iIndep m P)
    (hK : ∀ B, MeasurableSet[⨆ j ∈ B, m j] (K B))
    (hc : ∀ A B : Finset ι, A.Nonempty → B.Nonempty → Disjoint A B → K A ∩ K B ⊆ K (A ∪ B))
    {a : Finset ι → ℝ} {S : Finset ι} (hS : S.Nonempty)
    (ha : ∀ B ⊆ S, B.Nonempty → a B = P.real (K B)) : 0 ≤ sahiSum a S := by
  sorry

end ClosedFamilies

end PosetLaws.Sahi

namespace PosetLaws.PolyList

/-- Positive-integer solvability is computably enumerable. -/
theorem rePred_hasPosRoot : REPred HasPosRoot := by sorry

/-- There is one computable reduction with a single degree bound. -/
theorem exists_computable_nine_unknowns :
    ∃ (g : ℕ) (F : PolyList ℕ → PolyList ℕ), Computable F ∧ ∀ P : PolyList ℕ,
      (F P).UsesOnly {i | i < 9} ∧ (F P).degree ≤ g ∧ ((F P).HasPosRoot ↔ P.HasPosRoot) := by
  sorry

end PosetLaws.PolyList

namespace PosetLaws.Tools

universe u

/-- Existence of a half-space system over an arbitrary field. -/
theorem exists_isHalfSpaceSystem_of_field (K : Type u) [Field K] (ι : Type*) [Finite ι] :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L) (_ : FiniteDimensional K L)
      (B : LinearMap.BilinForm K L) (F : ι → Submodule K L) (d : ℕ),
      0 < d ∧ IsHalfSpaceSystem B F d := by
  sorry

/-- The finite binary system used by the cubic proof. -/
theorem exists_isHalfSpaceSystem (ι : Type*) [Finite ι] :
    ∃ (L : Type) (_ : AddCommGroup L) (_ : Module (ZMod 2) L) (_ : Finite L)
      (B : LinearMap.BilinForm (ZMod 2) L) (F : ι → Submodule (ZMod 2) L) (d : ℕ),
      0 < d ∧ IsHalfSpaceSystem B F d := by
  sorry

end PosetLaws.Tools

namespace PosetLaws.DoubleDiamond

/-- The opposite half pays for each covariance, with strict inequality at full support. -/
theorem bot_mul_top_le {ν : DoubleDiamond → ℝ} (hν : ν ∈ closure (finiteImageLaws DoubleDiamond)) :
    ν .bot * ν .top ≤ upperMass ν * lowerCov ν + lowerMass ν * upperCov ν ∧
      ((∀ v, 0 < ν v) → ν .bot * ν .top < upperMass ν * lowerCov ν + lowerMass ν * upperCov ν) := by
  sorry

end PosetLaws.DoubleDiamond

namespace PosetLaws.Mk

open Finset BernoulliCube PosetLaws.Laws

variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A single coefficient map gives the cubic estimate for all choices of the biases. -/
theorem exists_rankSplit_cubic {f : (ι → Bool) → Mk k} (hf : Monotone f) :
    ∃ r : (ι → ℕ) → ℝ, (∀ μ, 0 ≤ r μ ∧ r μ ≤ pairH (fun S => f (onesPoint S)) μ) ∧
      ∀ p, IsBias p → e 3 (readingLaw p f) ≤
        readingLaw p f .top * evalPair p r +
          readingLaw p f .bot * (H (readingLaw p f) - evalPair p r) := by
  sorry

/-- The sharp cubic inequality for all stars. -/
theorem e_three_le_max_mul_H_of_mem_closure {ν : Mk k → ℝ}
    (hν : ν ∈ closure (finiteImageLaws (Mk k))) : e 3 ν ≤ max (ν .bot) (ν .top) * H ν := by
  sorry

/-- The cubic remainder in every degree. -/
theorem cubicLadder_remainder_of_mem_closure {ν : Mk k → ℝ} (n : ℕ)
    (hν : ν ∈ closure (finiteImageLaws (Mk k))) :
    min (ν .bot) (ν .top) ^ (n + 1) * H ν + u n (ν .bot) (ν .top) * e 3 ν ≤
      u (n + 1) (ν .bot) (ν .top) * H ν := by
  sorry

/-- The equality cases on a finite cube with full support. -/
theorem e_three_eq_max_mul_H_iff {f : (ι → Bool) → Mk k} {p : ι → ℝ} (hp : FullSupport p)
    (hf : Monotone f) :
    e 3 (readingLaw p f) =
        max (readingLaw p f .bot) (readingLaw p f .top) * H (readingLaw p f) ↔
      #(presentColors f) ≤ 3 ∧
        (IsDisjointJoin f ∧ readingLaw p f .top ≤ readingLaw p f .bot ∨
          IsDisjointMeet f ∧ readingLaw p f .bot ≤ readingLaw p f .top) := by
  sorry

/-- The cubic identity for disjoint joins with at most three colors. -/
theorem IsDisjointJoin.e_three_eq {f : (ι → Bool) → Mk k} (hf : IsDisjointJoin f)
    (h3 : #(presentColors f) ≤ 3) (p : ι → ℝ) :
    e 3 (readingLaw p f) = readingLaw p f .bot * H (readingLaw p f) := by
  sorry

/-- Equality forces at most three colors of positive mass. -/
theorem card_support_le_three_of_e_three_eq {ν : Mk k → ℝ} (hν : ν ∈ finiteImageLaws (Mk k))
    (h : e 3 ν = max (ν .bot) (ν .top) * H ν) : #{i | ν (.atom i) ≠ 0} ≤ 3 := by
  sorry

/-- Four positive colors force strictness. -/
theorem e_three_lt_max_mul_H_of_four_le_card_support {ν : Mk k → ℝ}
    (hν : ν ∈ finiteImageLaws (Mk k)) (h4 : 4 ≤ #{i | ν (.atom i) ≠ 0}) :
    e 3 ν < max (ν .bot) (ν .top) * H ν := by
  sorry

end PosetLaws.Mk

namespace PosetLaws.Sahi

open Finset BernoulliCube PosetLaws.Laws

section Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {f g h : (ι → Bool) → ℝ}

/-- A lower bound by one covariance. -/
theorem neg_third_mul_cov_le_sahiThree (hp : IsBias p) (hf : Monotone f) (hg : Monotone g)
    (hh : Monotone h) (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) (hh0 : 0 ≤ h) :
    -(1 / 3 : ℝ) * bernExp p f * bernCov p g h ≤ sahiThree (bernWeight p) f g h := by
  sorry

/-- The power functional of four functions from one third to one. -/
theorem sahiPower_four_nonneg {q : ℝ} (hp : IsBias p) (hq : q ∈ Set.Icc (1 / 3 : ℝ) 1)
    {f : Fin 4 → (ι → Bool) → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf : ∀ i, Monotone (f i)) :
    0 ≤ sahiPower q (bernWeight p) f := by
  sorry

/-- The indicator form of the four-function estimate. -/
theorem sahiPower_four_indicator_nonneg {q : ℝ} (hp : IsBias p) (hq : q ∈ Set.Icc (1 / 3 : ℝ) 1)
    {A : Fin 4 → Set (ι → Bool)} (hA : ∀ i, IsUpperSet (A i)) :
    0 ≤ sahiPower q (bernWeight p) fun i => (A i).indicator 1 := by
  sorry

end Cube

/-- Association and the inequalities for triples of up-sets need not imply any higher order. -/
theorem exists_associated_sahiThree_nonneg_sahi_neg :
    ∃ ν ∈ simplex (Mk 4), IsAssociated ν ∧
      (∀ A B C : Set (Mk 4), IsUpperSet A → IsUpperSet B → IsUpperSet C →
        0 ≤ sahiThree ν (A.indicator 1) (B.indicator 1) (C.indicator 1)) ∧
      ∀ n, 4 ≤ n → ∃ A : Fin n → Set (Mk 4), (∀ i, IsUpperSet (A i)) ∧
        sahi ν (fun i => (A i).indicator 1) < 0 := by
  sorry

/-- With lower-order positivity, enlargement at fixed intersection decreases the functional. -/
theorem sahi_indicator_anti {ι P : Type*} [Fintype ι] [DecidableEq ι] [Fintype P] [Preorder P]
    {ν : P → ℝ} (hν : ν ∈ simplex P)
    (hlt : ∀ S : Finset ι, S.Nonempty → S ≠ univ → ∀ A : ι → Set P, (∀ j, IsUpperSet (A j)) →
      0 ≤ sahiSum (fun B => mean ν (∏ j ∈ B, (A j).indicator 1)) S)
    {A B : ι → Set P} (hA : ∀ j, IsUpperSet (A j)) (hB : ∀ j, IsUpperSet (B j))
    (hAB : ∀ j, A j ⊆ B j) (hinter : ⋂ j, B j ⊆ ⋂ j, A j) :
    sahi ν (fun j => (B j).indicator 1) ≤ sahi ν fun j => (A j).indicator 1 := by
  sorry

end PosetLaws.Sahi
