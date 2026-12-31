/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.Aldous.Counterexample
public import Percolation.Giant.Aldous.Sequences
public import Percolation.Giant.Annealed
public import Percolation.Giant.CappedTail
public import Percolation.Giant.CrossingRate
public import Percolation.Giant.Examples
public import Percolation.Giant.Merger.LargestCluster
public import Percolation.Giant.Statements
public import Percolation.Giant.Tightness
public import Percolation.Giant.TopMass

/-!
# Proofs of the statements on the largest clusters

Outline: `GUIDE.md` §8.8.

The concentration estimates hold for every product law. The crossing-rate bound is
stated at all nonnegative thresholds, and the four-point estimate allows signed matrices.
-/

@[expose] public section

open BernoulliCube

namespace Percolation

universe u v

/-! ### Capped mergers and the mass of the largest clusters -/

/-- A function with capped mergers has variance at most `11 a` and an exponential tail at the
scale `√a`. -/
theorem cappedMergerConcentration : CappedMergerConcentration.{u, v} :=
  fun _ hG _ hp _ hw _ ha _ hF =>
    ⟨hF.bernCov_le hG hp hw ha, hF.bernProb_le hG hp hw ha⟩

/-- The variance of the mass of the `k` largest clusters is small when `E L_{k+1}` is small, and a
fair star attains the order `E L_{k+1}`. -/
theorem topMassVariance : TopMassVariance.{u, v} :=
  ⟨fun _ hG _ hp _ hw k => hG.bernCov_topMass_le hp hw k,
    fun {_} hk {_} ht hkt => Network.exists_star_le_bernCov_topMass hk ht hkt⟩

/-! ### Tails of the largest cluster and random terminals -/

/-- The largest cluster is tight: a submultiplicative tail and the lower tail. -/
theorem giantTightness : GiantTightness.{u, v} :=
  fun G hG _ hp _ hw =>
    ⟨fun hs k => G.bernProb_nthMass_one_ge_le_pow hG hp hw hs k,
      fun hδ => G.bernProb_nthMass_one_lt_le hG hp hw hδ⟩

/-- The truncated second moment of the rates between distinct clusters. -/
theorem crossingRateSecondMoment : CrossingRateSecondMoment.{u, v} :=
  fun _ hG _ hr _ hs => hG.bernExp_sum_sq_crossingRate_le hr hs

/-- Poincaré inequality for bond mergers, with the obstruction at rank three. -/
theorem mergerPoincare : MergerPoincare.{u, v} :=
  ⟨fun hG _ hp F => hG.bernCov_le_mergerEnergy hp F, exists_hyperedge_mergerPoincare_fails⟩

/-- Four-point comparison on matrices and the optimality of exponent one. -/
theorem annealedFourPoint : AnnealedFourPoint.{u, v} :=
  ⟨fun _ hG _ hp m => hG.sum_mul_mul_bernCov_conn_le hp m,
    fun hα C => exists_not_annealedFourPoint_rpow_gt_one hα C⟩

/-! ### Aldous's conjecture -/

/-- One sequence of trees violates Aldous's Conjecture 3.2 at all levels at once. -/
theorem aldousConjectureFails : AldousConjectureFails :=
  exists_aldous_counterexample_all_levels

/-- The corrected form of Aldous's Conjecture 3.2. -/
theorem aldousCorrected : AldousCorrected :=
  fun hκ h2 _ hm hm1 _ hs hsub =>
    tendsto_variance_hittingTime_of_tendsto_meanFraction hκ h2 hm hm1 hs hsub

end Percolation
