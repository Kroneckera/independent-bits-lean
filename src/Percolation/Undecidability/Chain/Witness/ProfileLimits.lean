/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.Weights

/-!
# Perturbation of the uniform-grid statistics

Finite sums and products of the shifted cumulative masses converge simultaneously
for all probe indices and subsets. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

/-- A small perturbation preserves all required discrete profile statistics simultaneously. -/
theorem witnessShiftProf_discrete_eventually_near {k : ℕ}
    (cfg : SpokeParams k) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (∀ B : Finset (Fin 4),
        |(∑ z : Fin k, ∏ i ∈ B, witnessShiftProf r cfg i z) / (k : ℝ) -
          (∑ z : Fin k, ∏ i ∈ B, cfg.prof i z) / (k : ℝ)| < η) ∧
      (∀ i j l : Fin 4,
        |(∑ s : Fin k, ∑ t : Fin k, if s < t then
            (witnessShiftProf r cfg i t - witnessShiftProf r cfg i s) *
            (witnessShiftProf r cfg j t - witnessShiftProf r cfg j s) *
            (witnessShiftProf r cfg l t - witnessShiftProf r cfg l s)
          else 0) / (k : ℝ) ^ 2 -
          (∑ s : Fin k, ∑ t : Fin k, if s < t then
            (cfg.prof i t - cfg.prof i s) * (cfg.prof j t - cfg.prof j s)
                * (cfg.prof l t - cfg.prof l s)
          else 0) / (k : ℝ) ^ 2| < η) ∧
      (∀ j i l : Fin 4,
        |(-(∑ s : Fin k, ∑ t : Fin k, if s < t then
            (witnessShiftProf r cfg i s - witnessShiftProf r cfg l s) *
            (witnessShiftProf r cfg i t - witnessShiftProf r cfg l t) *
            (witnessShiftProf r cfg j t - witnessShiftProf r cfg j s)
          else 0) / (k : ℝ) ^ 2) -
          (-(∑ s : Fin k, ∑ t : Fin k, if s < t then
            (cfg.prof i s - cfg.prof l s) * (cfg.prof i t - cfg.prof l t)
                * (cfg.prof j t - cfg.prof j s)
          else 0) / (k : ℝ) ^ 2)| < η) ∧
      (∀ j : Fin 4, ∀ B : Finset (Fin 4),
        |(∑ s : Fin k, ∑ t : Fin k, if s < t then
            (witnessShiftProf r cfg j t - witnessShiftProf r cfg j s) *
            ∏ i ∈ B, witnessShiftProf r cfg i t
          else 0) / (k : ℝ) ^ 2 -
          (∑ s : Fin k, ∑ t : Fin k, if s < t then
            (cfg.prof j t - cfg.prof j s) * ∏ i ∈ B, cfg.prof i t
          else 0) / (k : ℝ) ^ 2| < η) := by
  have hx (i : Fin 4) (z : Fin k) :
      Tendsto (fun r => witnessShiftProf r cfg i z) (𝓝[>] 0) (𝓝 (cfg.prof i z)) := by
    unfold witnessShiftProf
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((witnessShiftD_tendsto_zero (k := k) (u := cfg.u ⟨i.val +
          4, by omega⟩)).const_mul 2)).mul_const
      (cfg.prof i z)).add
      ((witnessShiftD_tendsto_zero (k := k) (u := cfg.u ⟨i.val + 4, by omega⟩)).const_mul 2)
    simpa only [mul_zero, sub_zero, one_mul, add_zero] using h1
  have hB : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ B : Finset (Fin 4),
      |(∑ z : Fin k, ∏ i ∈ B, witnessShiftProf r cfg i z) / (k : ℝ) -
        (∑ z : Fin k, ∏ i ∈ B, cfg.prof i z) / (k : ℝ)| < η :=
    Filter.eventually_all.2 fun B => by
      have ht := (tendsto_finsetSum Finset.univ fun z _ =>
        tendsto_finsetProd B fun i _ => hx i z).div_const (k : ℝ)
      filter_upwards [Metric.tendsto_nhds.1 ht η hη] with r hr'
      simpa only [Real.dist_eq] using hr'
  have hM : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i j l : Fin 4,
      |(∑ s : Fin k, ∑ t : Fin k, if s < t then
          (witnessShiftProf r cfg i t - witnessShiftProf r cfg i s) *
          (witnessShiftProf r cfg j t - witnessShiftProf r cfg j s) *
          (witnessShiftProf r cfg l t - witnessShiftProf r cfg l s)
        else 0) / (k : ℝ) ^ 2 -
        (∑ s : Fin k, ∑ t : Fin k, if s < t then
          (cfg.prof i t - cfg.prof i s) * (cfg.prof j t - cfg.prof j s)
              * (cfg.prof l t - cfg.prof l s)
        else 0) / (k : ℝ) ^ 2| < η :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      Filter.eventually_all.2 fun l => by
      have ht : Tendsto (fun r => (∑ s : Fin k, ∑ t : Fin k, if s < t then
            (witnessShiftProf r cfg i t - witnessShiftProf r cfg i s) *
            (witnessShiftProf r cfg j t - witnessShiftProf r cfg j s) *
            (witnessShiftProf r cfg l t - witnessShiftProf r cfg l s)
          else 0) / (k : ℝ) ^ 2) (𝓝[>] 0)
          (𝓝 ((∑ s : Fin k, ∑ t : Fin k, if s < t then
            (cfg.prof i t - cfg.prof i s) * (cfg.prof j t - cfg.prof j s)
                * (cfg.prof l t - cfg.prof l s)
          else 0) / (k : ℝ) ^ 2)) :=
        (tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun s _ =>
          tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun t _ => by
            by_cases hlt : s < t
            · simp only [hlt, ↓reduceIte]
              exact (((hx i t).sub (hx i s)).mul ((hx j t).sub (hx j s))).mul
                ((hx l t).sub (hx l s))
            · simp only [hlt, ↓reduceIte]; exact tendsto_const_nhds).div_const ((k : ℝ) ^ 2)
      filter_upwards [Metric.tendsto_nhds.1 ht η hη] with r hr'
      simpa only [Real.dist_eq] using hr'
  have hK : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j i l : Fin 4,
      |(-(∑ s : Fin k, ∑ t : Fin k, if s < t then
          (witnessShiftProf r cfg i s - witnessShiftProf r cfg l s) *
          (witnessShiftProf r cfg i t - witnessShiftProf r cfg l t) *
          (witnessShiftProf r cfg j t - witnessShiftProf r cfg j s)
        else 0) / (k : ℝ) ^ 2) -
        (-(∑ s : Fin k, ∑ t : Fin k, if s < t then
          (cfg.prof i s - cfg.prof l s) * (cfg.prof i t - cfg.prof l t)
              * (cfg.prof j t - cfg.prof j s)
        else 0) / (k : ℝ) ^ 2)| < η :=
    Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun i =>
      Filter.eventually_all.2 fun l => by
      have ht : Tendsto (fun r => -(∑ s : Fin k, ∑ t : Fin k, if s < t then
            (witnessShiftProf r cfg i s - witnessShiftProf r cfg l s) *
            (witnessShiftProf r cfg i t - witnessShiftProf r cfg l t) *
            (witnessShiftProf r cfg j t - witnessShiftProf r cfg j s)
          else 0) / (k : ℝ) ^ 2) (𝓝[>] 0)
          (𝓝 (-(∑ s : Fin k, ∑ t : Fin k, if s < t then
            (cfg.prof i s - cfg.prof l s) * (cfg.prof i t - cfg.prof l t)
                * (cfg.prof j t - cfg.prof j s)
          else 0) / (k : ℝ) ^ 2)) :=
        ((tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun s _ =>
          tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun t _ => by
            by_cases hlt : s < t
            · simp only [hlt, ↓reduceIte]
              exact (((hx i s).sub (hx l s)).mul ((hx i t).sub (hx l t))).mul
                ((hx j t).sub (hx j s))
            · simp only [hlt, ↓reduceIte]; exact tendsto_const_nhds).neg).div_const ((k : ℝ) ^ 2)
      filter_upwards [Metric.tendsto_nhds.1 ht η hη] with r hr'
      simpa only [Real.dist_eq] using hr'
  have hR : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j : Fin 4, ∀ B : Finset (Fin 4),
      |(∑ s : Fin k, ∑ t : Fin k, if s < t then
          (witnessShiftProf r cfg j t - witnessShiftProf r cfg j s) *
          ∏ i ∈ B, witnessShiftProf r cfg i t
        else 0) / (k : ℝ) ^ 2 -
        (∑ s : Fin k, ∑ t : Fin k, if s < t then
          (cfg.prof j t - cfg.prof j s) * ∏ i ∈ B, cfg.prof i t
        else 0) / (k : ℝ) ^ 2| < η :=
    Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun B => by
      have ht : Tendsto (fun r => (∑ s : Fin k, ∑ t : Fin k, if s < t then
            (witnessShiftProf r cfg j t - witnessShiftProf r cfg j s) *
            ∏ i ∈ B, witnessShiftProf r cfg i t
          else 0) / (k : ℝ) ^ 2) (𝓝[>] 0)
          (𝓝 ((∑ s : Fin k, ∑ t : Fin k, if s < t then
            (cfg.prof j t - cfg.prof j s) * ∏ i ∈ B, cfg.prof i t
          else 0) / (k : ℝ) ^ 2)) :=
        (tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun s _ =>
          tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun t _ => by
            by_cases hlt : s < t
            · simp only [hlt, ↓reduceIte]
              exact ((hx j t).sub (hx j s)).mul (tendsto_finsetProd B fun i _ => hx i t)
            · simp only [hlt, ↓reduceIte]; exact tendsto_const_nhds).div_const ((k : ℝ) ^ 2)
      filter_upwards [Metric.tendsto_nhds.1 ht η hη] with r hr'
      simpa only [Real.dist_eq] using hr'
  filter_upwards [hB, hM, hK, hR] with r h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end Percolation.BondChain.Spokes
