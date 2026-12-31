/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.Residuals
public import Percolation.Undecidability.Chain.Witness.ExactPair
public import Percolation.Undecidability.Chain.Witness.MiddleLimit
public import Percolation.Undecidability.Chain.Witness.LossLimit
public import Percolation.Undecidability.Chain.Witness.ScreenLimit

/-!
# Simultaneous control of the base tests

For a sufficiently small screen scale the limits of every group of residuals are
strictly below the requested tolerance. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

/-- All seven families of residuals eventually satisfy their common tolerance. -/
theorem baseResidualList_eventually_lt {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k)
    {δ : ℝ} (hδ : 0 < δ)
    (hq_pair : (2 ^ (k + 4) / (k : ℝ) ^ 2) * q ^ 2 < δ)
    (hq_scr : 2 * q < δ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ e ∈ baseResidualList (spokePathLaw r q cfg), |e| < δ := by
  obtain ⟨hA0, -, hmassA, -⟩ := ratioRho_and_scaleH_spokePathLaw_approx hq0 hq1 cfg
  have hrho_zero := ratio_tendsto_zero hq0 hq1 cfg
  have h0 : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      |ratioRho (spokePathLaw r q cfg) /
        (massA (spokePathLaw r q cfg)) ^ 100| < δ := by
    have ht : Tendsto (fun r => ratioRho (spokePathLaw r q cfg) /
        (massA (spokePathLaw r q cfg)) ^ 100) (𝓝[>] 0) (𝓝 0) := by
      have h := hrho_zero.div (hmassA.pow 100) (pow_ne_zero 100 hA0.ne')
      rw [zero_div] at h
      exact h
    filter_upwards [Metric.tendsto_nhds.1 ht δ hδ] with r hr'
    simpa only [Real.dist_eq, sub_zero] using hr'
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i : Fin 4,
      |probeHitProb (spokePathLaw r q cfg) (weakProbe i) /
        scaleH (spokePathLaw r q cfg) - 1| < δ :=
    Filter.eventually_all.2 fun i => by
      filter_upwards [Metric.tendsto_nhds.1
        (auxU_first4_tendsto hq0 hq1 cfg i).1 δ hδ] with r hr'
      simpa only [Real.dist_eq, sub_zero] using hr'
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p : Fin 6 × Fin 6, p.1 < p.2 →
      |exactPairProb (spokePathLaw r q cfg) p.1 p.2 /
        ((ratioRho (spokePathLaw r q cfg)) ^ 2 *
         (scaleH (spokePathLaw r q cfg)) ^ (weakWeight p.1 + weakWeight p.2))| < δ :=
    Filter.eventually_all.2 fun p => by
      by_cases hlt : p.1 < p.2
      · filter_upwards [exactPairProb_spokePathLaw_bound hq0 hq1 cfg hlt.ne] with r hr' _
        exact hr'.trans_lt hq_pair
      · exact Filter.Eventually.of_forall fun _ h => absurd h hlt
  have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i : Fin 4,
      |(orientedRow (spokePathLaw r q cfg) {i} ∅ +
        orientedRow (spokePathLaw r q cfg) ∅ {i} -
        probeHitProb (spokePathLaw r q cfg) (weakProbe i) /
          scaleH (spokePathLaw r q cfg)) ^ 2 /
        ratioRho (spokePathLaw r q cfg)| < δ :=
    Filter.eventually_all.2 fun i => by
      filter_upwards [Metric.tendsto_nhds.1
        (single_sat_and_auxU_last4_tendsto hq0 hq1 cfg i).1 δ hδ] with r hr'
      simpa only [Real.dist_eq, sub_zero] using hr'
  have h4 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p : Fin 4 × Fin 4, p.1 < p.2 →
      |orientedRow (spokePathLaw r q cfg) {p.1, p.2} ∅ +
        orientedRow (spokePathLaw r q cfg) {p.1} {p.2} +
        orientedRow (spokePathLaw r q cfg) {p.2} {p.1} +
        orientedRow (spokePathLaw r q cfg) ∅ {p.1, p.2} - 1| < δ :=
    Filter.eventually_all.2 fun p => by
      by_cases hlt : p.1 < p.2
      · filter_upwards [Metric.tendsto_nhds.1
          (pair_sum_spokePathLaw_tendsto hq0 hq1 cfg hlt.ne)
          δ hδ] with r hr' _
        simpa only [Real.dist_eq, sub_zero] using hr'
      · exact Filter.Eventually.of_forall fun _ h => absurd h hlt
  have h5 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p : Fin 4 × Fin 4, p.1 < p.2 →
      |leftRow (spokePathLaw r q cfg) {p.1, p.2} -
        leftRow (spokePathLaw r q cfg) {p.1} *
          leftRow (spokePathLaw r q cfg) {p.2} -
        middleRow (spokePathLaw r q cfg) {p.1, p.2}| < δ :=
    Filter.eventually_all.2 fun p => by
      by_cases hlt : p.1 < p.2
      · filter_upwards [Metric.tendsto_nhds.1
          (pair_cov_spokePathLaw_tendsto hq0 hq1 cfg hlt.ne)
          δ hδ] with r hr' _
        simpa only [Real.dist_eq, sub_zero] using hr'
      · exact Filter.Eventually.of_forall fun _ h => absurd h hlt
  have h6 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i : Fin 4,
      |weakLoss (spokePathLaw r q cfg) i -
        screenRow (spokePathLaw r q cfg) i ∅ ∅| < δ :=
    Filter.eventually_all.2 fun i => by
      have hdiff :=
        (weakLoss_spokePathLaw_tendsto hq0 hq1 cfg i).sub
        (screenRow_empty_tendsto hq0 hq1 cfg i)
      have hlim_le := weakLoss_sub_screenRow_limit_bound hq0 hq1 cfg i
      exact hdiff.abs.eventually (Iio_mem_nhds (hlim_le.trans_lt hq_scr))
  filter_upwards [h0, h1, h2, h3, h4, h5, h6] with r hr0 hr1 hr2 hr3 hr4 hr5 hr6 e he
  simp only [baseResidualList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, Finset.mem_toList, Finset.mem_univ, Finset.mem_filter, true_and] at he
  rcases he with (((((rfl | ⟨i, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨i, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨p, hp,
      rfl⟩) | ⟨i, rfl⟩
  · exact hr0
  · exact hr1 i
  · exact hr2 p hp.2
  · exact hr3 i
  · exact hr4 p hp.2
  · exact hr5 p hp.2
  · exact hr6 i

end Percolation.BondChain.Spokes
