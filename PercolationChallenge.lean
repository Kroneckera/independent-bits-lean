/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Real.Name
public import Percolation.Bunkbed.Defs
public import Percolation.DisjointOccurrence.Statements
public import Percolation.FourPoint.Statements
public import Percolation.Giant.Statements
public import Percolation.Influence.Statements
public import Percolation.Lattice.Statements
public import Percolation.Network.OfSimpleGraph
public import Percolation.Statements
public import Percolation.ThreePoint.Body.Defs
public import Percolation.ThreePoint.Statements
public import Percolation.Undecidability.Bond.Statements
public import Percolation.Undecidability.Definability.SetFormula
public import Percolation.Undecidability.Lattice.Statements
public import Percolation.Undecidability.Line.Statements
public import Percolation.Undecidability.Pair.Statements
public import Percolation.Undecidability.Reduction.Statements
public import Percolation.Undecidability.Site.Statements
public import Percolation.Undecidability.Statements

/-!
# Comparator challenge file for `Percolation`

States the headline theorems with `sorry` in place of their proofs. Most of them prove a proposition
`def … : Prop` of a module `Statements`; these modules contain no proofs of headline theorems. The
other headlines are written out here, and for them the file imports the modules of the
definitions that occur in them. The definitions, from `Percolation`, `PosetLaws`, `BernoulliCube`,
`ComputableAnalysis`, `Tarski` and Mathlib, are the trust base. Not built by default
(excluded from `defaultTargets`), and named `PercolationChallenge` so it never collides with
`PosetLawsChallenge` or `MrdpChallenge` on `LEAN_PATH`.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

universe u v

/-! ### Clusters in finite networks -/

theorem kozmaNitzan : KozmaNitzan := by sorry
theorem covarianceTransfer : CovarianceTransfer := by sorry
theorem externalRepresentation : ExternalRepresentation := by sorry
theorem clusterNormalForm : ClusterNormalForm := by sorry
theorem bhkTwoSet : BHKTwoSet := by sorry
theorem bhkRepulsion : BHKRepulsion := by sorry
theorem covarianceCap : CovarianceCap := by sorry
theorem regenerationContraction : RegenerationContraction := by sorry
theorem hyperedgePathComparison : HyperedgePathComparison.{u, v} := by sorry

/-! ### Bunk beds -/

theorem bunkbed_conjecture_false :
    ∃ (G : SimpleGraph (Fin 7222)) (_ : Fintype G.edgeSet) (T : Finset (Fin 7222))
      (u v : Fin 7222), G.Connected ∧ #G.edgeFinset = 14442 ∧ #T = 3 ∧
        (edgeNetwork G).bunkbedProb T (fun _ => 1 / 2) (u, false) (v, false) <
          (edgeNetwork G).bunkbedProb T (fun _ => 1 / 2) (u, false) (v, true) := by sorry

theorem Network.bunkbedProb_le_of_card_le_two {V E : Type*} [DecidableEq V] (G : Network V E)
    (T : Finset V) [Fintype E] [DecidableEq E] [Finite V] (hT : #T ≤ 2) {p : E → ℝ}
    (hp : IsBias p) (u v : V) :
    G.bunkbedProb T p (u, false) (v, true) ≤ G.bunkbedProb T p (u, false) (v, false) := by sorry

/-! ### Disjoint occurrence -/

theorem reimer : Reimer := by sorry
theorem gladkovConjecture : GladkovConjecture := by sorry
theorem rankTailLogConcave : RankTailLogConcave := by sorry
theorem evenClustersHafnian : EvenClustersHafnian := by sorry
theorem boxPowLoomisWhitney : BoxPowLoomisWhitney := by sorry
theorem boxPowRootMonotoneFails : BoxPowRootMonotoneFails := by sorry

/-! ### Three terminals -/

theorem isolationGoldenRatio : IsolationGoldenRatio := by sorry
theorem weightedIsolation : WeightedIsolation := by sorry
theorem reverseHarrisConstants : ReverseHarrisConstants := by sorry
theorem rootCovariance : RootCovariance := by sorry
theorem starRatio : StarRatio := by sorry
theorem entropyBound : EntropyBound := by sorry
theorem entropyConstantBounds : EntropyConstantBounds := by sorry
theorem siteLawsThree : SiteLawsThree := by sorry

theorem floor_and_roof : ∃ f g : (Fin 3 → ℝ) → ℝ,
    ContinuousOn f bodyBase ∧ ContinuousOn g bodyBase ∧
    bondClosure (Fin 3) = {μ | ∃ P ∈ bodyBase, ∃ w ∈ Set.Icc (f P) (g P), μ = lawOver P w} ∧
    (∀ P ∈ bodyBase \ openBodyBase, f P = starHeight P ∧ g P = starHeight P) ∧
    (∀ P ∈ openBodyBase, f P = min (starHeight P) (triangleHeight P) ∧
      max (starHeight P) (triangleHeight P) < g P ∧ ∀ i, g P < P i) ∧
    ∀ P ∈ openBodyBase, ∀ w ∈ Set.Ico (f P) (g P), lawOver P w ∈ bondLaws (Fin 3) := by sorry

theorem bondLawsClosedIff : BondLawsClosedIff := by sorry
theorem hyperedgeRankStrict : HyperedgeRankStrict := by sorry
theorem siteLawsEqImageLawsIff : SiteLawsEqImageLawsIff := by sorry

/-! ### The largest clusters -/

theorem topMassVariance : TopMassVariance.{u, v} := by sorry
theorem cappedMergerConcentration : CappedMergerConcentration.{u, v} := by sorry
theorem giantTightness : GiantTightness.{u, v} := by sorry
theorem annealedFourPoint : AnnealedFourPoint.{u, v} := by sorry
theorem aldousConjectureFails : AldousConjectureFails := by sorry
theorem aldousCorrected : AldousCorrected := by sorry
theorem crossingRateSecondMoment : CrossingRateSecondMoment.{u, v} := by sorry
theorem mergerPoincare : MergerPoincare.{u, v} := by sorry

/-! ### Influences and the four-point inequality -/

theorem influencePowerSaving : InfluencePowerSaving.{u, v} := by sorry
theorem explicitInfluenceBound : ExplicitInfluenceBound.{u, v} := by sorry
theorem bondInfluenceNorm : BondInfluenceNorm.{u, v} := by sorry
theorem bondInfluenceLowerBound : BondInfluenceLowerBound := by sorry
theorem fourPointPowerRate : FourPointPowerRate := by sorry
theorem fourPointRateLowerBound : FourPointRateLowerBound := by sorry
theorem hyperedgeFourPointFails : HyperedgeFourPointFails := by sorry

/-! ### Percolation on the lattice -/

theorem sharpPhaseTransition : SharpPhaseTransition := by sorry
theorem continuousPhaseTransition : ContinuousPhaseTransition := by sorry

theorem Lattice.computableRealOn_criticalBias :
    ComputableRealOn (fun d : ℕ => (criticalBias d : ℝ)) {d | 2 ≤ d} := by sorry

theorem nearestNeighbourMaximum : NearestNeighbourMaximum := by sorry
theorem uniformSubcriticalEstimates : UniformSubcriticalEstimates := by sorry
theorem ornsteinZernikeAxis : OrnsteinZernikeAxis := by sorry
theorem ornsteinZernikeAllDirections : OrnsteinZernikeAllDirections := by sorry
theorem phaseByPairInequalities : PhaseByPairInequalities := by sorry

/-! ### Computability, undecidability, and definability -/

theorem lawSpacesComputablyCompact : LawSpacesComputablyCompact := by sorry
theorem hubPolynomialComplete : HubPolynomialComplete := by sorry
theorem hubEquationReduction : HubEquationReduction := by sorry
theorem hubQuadraticUndecidable : HubQuadraticUndecidable := by sorry
theorem hubQuadraticReduction : HubQuadraticReduction := by sorry
theorem sitePolynomialComplete : SitePolynomialComplete := by sorry
theorem siteEquationReduction : SiteEquationReduction := by sorry
theorem siteQuadraticUndecidable : SiteQuadraticUndecidable := by sorry
theorem siteQuadraticReduction : SiteQuadraticReduction := by sorry
theorem bondPolynomialComplete : BondPolynomialComplete := by sorry
theorem bondEquationReduction : BondEquationReduction := by sorry
theorem bondFaceEquationReduction : BondFaceEquationReduction := by sorry

theorem isDefinableFrom_intCast {T : Type*} [Finite T] {V : Set (Setoid T → ℝ)}
    (hT : 4 ≤ Nat.card T) (h₁ : hubLaws T ⊆ V) (h₂ : V ⊆ closure (hubLaws T)) :
    IsDefinableFrom V (Set.range ((↑) : ℤ → ℝ)) := by sorry

theorem bondIntegersDefinable : BondIntegersDefinable.{u} := by sorry
theorem siteIntegersDefinable : SiteIntegersDefinable.{u} := by sorry
theorem bondLawsNotSemialgebraic : BondLawsNotSemialgebraic.{u} := by sorry
theorem siteLawsNotSemialgebraic : SiteLawsNotSemialgebraic.{u} := by sorry
theorem bondPairLawsNotSemialgebraic : BondPairLawsNotSemialgebraic.{u} := by sorry

/-! ### Undecidability on the lattice -/

theorem pairPolynomialReduction : PairPolynomialReduction := by sorry
theorem pairValidityUndecidable : PairValidityUndecidable := by sorry
theorem pairValidityDecidable : PairValidityDecidable := by sorry
theorem pairInequalityOfProgram : PairInequalityOfProgram := by sorry
theorem lineEquationReduction : LineEquationReduction := by sorry
theorem fixedBiasPairReduction : FixedBiasPairReduction := by sorry
theorem uniformPairReduction : UniformPairReduction := by sorry
theorem bondPairEquationReduction : BondPairEquationReduction := by sorry
theorem bondPairPolynomialComplete : BondPairPolynomialComplete := by sorry
theorem bondPairQuadraticReduction : BondPairQuadraticReduction := by sorry
theorem bondPairQuadraticUndecidable : BondPairQuadraticUndecidable := by sorry
theorem sitePairEquationReduction : SitePairEquationReduction := by sorry
theorem sitePairPolynomialComplete : SitePairPolynomialComplete := by sorry
theorem sitePairQuadraticUndecidable : SitePairQuadraticUndecidable := by sorry

end Percolation
