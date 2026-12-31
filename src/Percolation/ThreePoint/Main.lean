/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.HyperedgeRank
public import Percolation.ThreePoint.Budget.EntropyTwo
public import Percolation.ThreePoint.ClosureGap.Main
public import Percolation.ThreePoint.Isolation.Exponent
public import Percolation.ThreePoint.Laws.SiteLaws
public import Percolation.ThreePoint.Layers.Slope
public import Percolation.ThreePoint.ReverseHarris.Basic
public import Percolation.ThreePoint.ReverseHarris.Many
public import Percolation.ThreePoint.ReverseHarris.Sharp
public import Percolation.ThreePoint.RootCovariance.Basic
public import Percolation.ThreePoint.StarRatio.Basic
public import Percolation.ThreePoint.Statements

/-!
# Proofs of the statements on three terminals

Outline: `GUIDE.md` §7.9.

Assembles the proofs of every proposition in `Percolation.ThreePoint.Statements`, with names and
types matching `PercolationChallenge.lean` and `comparator.json`. The star ratio is proved in
`Percolation.ThreePoint.StarRatio.Basic` as `Percolation.starRatio`; every other statement is closed
here from the theorems that prove its parts.
-/

@[expose] public section

namespace Percolation

/-! ### Isolation and reverse Harris inequalities -/

/-- Isolation with the exponent `φ ^ 2`, the square of the golden ratio, for any number of
terminals. -/
theorem isolationGoldenRatio : IsolationGoldenRatio :=
  fun hμ => isolProb_goldenRatio hμ

/-- The weighted isolation inequality. -/
theorem weightedIsolation : WeightedIsolation :=
  fun hμ _ _ _ => isolProb_weighted hμ

/-- The reverse Harris constants: `3 / 2` for two far terminals, `4` for any number, and no
constant below `2 - 1 / m` for `m` far terminals. -/
theorem reverseHarrisConstants : ReverseHarrisConstants :=
  ⟨fun G hG _ hp => G.reverseHarris hG hp, fun G hG _ hp => G.reverseHarrisMany hG hp,
    fun hm _ hC => exists_mem_bondLaws_reverseHarris_gt hm hC⟩

/-! ### The root covariance and entropy bounds -/

/-- The root covariance is at most `3 p q δ`. -/
theorem rootCovariance : RootCovariance :=
  fun G hG _ hp a b c => G.bernCov_sq_le_three_mul hG hp a b c

/-- The entropy bound for the root covariance: `0 ≤ v ≤ 4 δ log (t / δ)` in networks and
`0 ≤ v ≤ 4 δ log (1 / δ)` on the closed law space. -/
theorem entropyBound : EntropyBound :=
  ⟨fun G hG _ hp a b c => G.bernCov_conn_le_four_mul_log hp hG a b c,
    fun hμ _ _ _ hij hik hjk =>
      ⟨rootCov_nonneg hμ hij hik hjk, rootCov_le_four_negMulLog hμ hij hik hjk⟩⟩

/-- The entropy constant `Λ` lies in `[1, 2]`. -/
theorem entropyConstantBounds : EntropyConstantBounds :=
  ⟨entropySlope, one_le_entropySlope, entropySlope_le_two,
    fun _ hμ _ => rootCov_le_entropySlope hμ, tendsto_entropyEnvelope⟩

/-- The entropy constant `Λ` exists and lies in `[1 / 4, 4]`; by `entropyConstantBounds` even in
`[1, 2]`. -/
theorem entropyConstant : EntropyConstant :=
  entropyConstantBounds.imp fun _ ⟨h1, h2, h⟩ => ⟨by linarith, by linarith, h⟩

/-! ### The laws of three terminals -/

/-- The laws of site percolation on three terminals form the cubic region. -/
theorem siteLawsThree : SiteLawsThree :=
  siteLaws_fin_three

/-! ### Finite networks, limits, and the hierarchy of law spaces -/

/-- The finite bond laws form a closed set only for at most two terminals. -/
theorem bondLawsClosedIff : BondLawsClosedIff :=
  fun T _ => isClosed_bondLaws_iff T

/-- The hierarchy of hyperedge sizes is strict. -/
theorem hyperedgeRankStrict : HyperedgeRankStrict :=
  fun T _ _ hk hkT => closure_rankLaws_ssubset T hk hkT

/-- Site laws and image laws have the same closure exactly up to three terminals. -/
theorem siteLawsEqImageLawsIff : SiteLawsEqImageLawsIff :=
  fun T _ => closure_siteLaws_eq_iff T

end Percolation
