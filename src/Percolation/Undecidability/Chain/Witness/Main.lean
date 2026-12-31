/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.Approximation
public import Percolation.Undecidability.Chain.Witness.ProfileLimits
public import Percolation.Undecidability.Chain.Witness.ChainAverages
public import Percolation.Undecidability.Chain.Witness.Collapse
public import Percolation.Undecidability.Chain.Screens.Main

/-!
# Simultaneous witnesses on the eight-terminal face

First choose the screen scale, then the common break probability. The alternating
chain turns uniform averages on its break sites into the prescribed discrete moments.
See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain

open Spokes

private theorem exists_spokePath_witness_params {k : ℕ} (hk : 0 < k)
    {y₀w y₀s C_w C_s vStar ε : ℝ} (hy₀w : 0 < y₀w) (hy₀s : 0 < y₀s)
    (hCw : 0 < C_w) (hv : vStar ∈ Set.Icc (0 : ℝ) 1) (hε : 0 < ε) :
    ∃ y q : ℝ, 0 < y ∧ y < 1 ∧ y ≤ y₀w ∧ y ≤ y₀s ∧ y ^ 2 < ε ∧
      C_w * Real.sqrt y ≤ ε / 4 ∧ C_s * Real.sqrt y ≤ ε / 4 ∧
      0 < q ∧ q ≤ 1 / 2 ∧ q ≤ ε / 4 ∧ 2 * q < y ^ 2 ∧
      (2 ^ (k + 4) / (k : ℝ) ^ 2) * q ^ 2 < y ^ 2 ∧
      |(vStar + (1 - vStar) * q) / (1 + q) - vStar| ≤ q := by
  let C_max : ℝ := max C_w C_s
  have hCmax : 0 < C_max := lt_of_lt_of_le hCw (le_max_left _ _)
  let y : ℝ := min (min (1 / 2) (min y₀w y₀s)) (min (ε / 2) ((ε / (4 * C_max)) ^ 2))
  have hy0 : 0 < y := by positivity
  have hy_half : y ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hy1 : y < 1 := by linarith only [hy_half]
  have hy_w : y ≤ y₀w := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hy_s : y ≤ y₀s := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hy_eps : y ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hysq_lt_eps : y ^ 2 < ε :=
    ((pow_le_pow_of_le_one hy0.le hy1.le (by norm_num : 1 ≤
        2)).trans_eq (pow_one y)).trans_lt
      (by linarith only [hy_eps, hε])
  have hCmax_sqrt : C_max * Real.sqrt y ≤ ε / 4 := by
    have h1 : y ≤ (ε / (4 * C_max)) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : Real.sqrt y ≤ ε / (4 * C_max) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ε / (4 * C_max))]
      exact Real.sqrt_le_sqrt h1
    calc C_max * Real.sqrt y ≤ C_max * (ε / (4 * C_max)) := mul_le_mul_of_nonneg_left h2 hCmax.le
      _ = ε / 4 := by field_simp [hCmax.ne']
  have hCw_sqrt : C_w * Real.sqrt y ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg y)).trans hCmax_sqrt
  have hCs_sqrt : C_s * Real.sqrt y ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg y)).trans hCmax_sqrt
  let q : ℝ := min (min (1 / 2) (ε / 4)) (min (y ^ 2 / 4) (y / (2 ^ (k + 4) : ℝ)))
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hq_eps : q ≤ ε / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hq_scr : 2 * q < y ^ 2 := by
    have h1 : q ≤ y ^ 2 / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hysq : 0 < y ^ 2 := sq_pos_of_pos hy0
    linarith only [h1, hysq]
  have hq_pair : (2 ^ (k + 4) / (k : ℝ) ^ 2) * q ^ 2 < y ^ 2 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hksq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hk1 2
    have h1 : q ≤ y / (2 ^ (k + 4) : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : (2 ^ (k + 4) : ℝ) * q ≤ y := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < (2 ^ (k + 4) : ℝ))).1 h1
    have h3 : q ≤ y ^ 2 / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hysq : 0 < y ^ 2 := sq_pos_of_pos hy0
    have hy3 : y * (y ^ 2 / 4) < y ^ 2 := by
      calc y * (y ^ 2 / 4) ≤ 1 * (y ^ 2 / 4) :=
            mul_le_mul_of_nonneg_right hy1.le (by positivity)
        _ < y ^ 2 := by linarith only [hysq]
    calc (2 ^ (k + 4) / (k : ℝ) ^ 2) * q ^ 2
        ≤ (2 ^ (k + 4) : ℝ) * q ^ 2 := by gcongr; exact div_le_self (by positivity) hksq
      _ = ((2 ^ (k + 4) : ℝ) * q) * q := by ring
      _ ≤ y * (y ^ 2 / 4) := mul_le_mul h2 h3 hq0.le hy0.le
      _ < y ^ 2 := hy3
  have hv_lim : |(vStar + (1 - vStar) * q) / (1 + q) - vStar| ≤ q := by
    have hq1_pos : (0 : ℝ) < 1 + q := by positivity
    have heq : (vStar + (1 - vStar) * q) / (1 + q) - vStar = (1 - 2 * vStar) * q / (1 + q) := by
      field_simp [hq1_pos.ne']; ring
    rw [heq, abs_div, abs_mul, abs_of_pos hq0, abs_of_pos hq1_pos]
    have h1 : |1 - 2 * vStar| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith only [hv.1, hv.2]
    calc |1 - 2 * vStar| * q / (1 + q) ≤ 1 * q / 1 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h1 hq0.le) zero_lt_one
            (le_add_of_nonneg_right hq0.le)
      _ = q := by ring
  exact ⟨y, q, hy0, hy1, hy_w, hy_s, hysq_lt_eps, hCw_sqrt, hCs_sqrt,
    hq0, hq1, hq_eps, hq_scr, hq_pair, hv_lim⟩

/-- A finite bond law approximating all the profile readings and all nine scalar targets
at once, with vanishing forbidden mass and positive reference masses. -/
theorem exists_spokePath_witness {k : ℕ} (hk : 0 < k)
    (prof : Fin 4 → Fin k → ℝ)
    (h_rng : ∀ i z, prof i z ∈ Set.Icc (0 : ℝ) 1)
    (h_mono : ∀ i, Monotone (prof i))
    (h_mean : ∀ i, (∑ z : Fin k, prof i z) / (k : ℝ) = 1 / 2)
    (uStar : Fin 8 → ℝ) (hu : ∀ idx, uStar idx ∈ Set.Icc (0 : ℝ) 1)
    (vStar : ℝ) (hv : vStar ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ μ ∈ bondLaws (Fin 8),
      0 < massO μ ∧ 0 < massA μ ∧ massZ μ = 0 ∧
      (∀ e ∈ baseResidualList μ, |e| < ε) ∧
      (∀ B : Finset (Fin 4), B.Nonempty →
        |leftRow μ B - (∑ z : Fin k, ∏ i ∈ B, prof i z) / (k : ℝ)| < ε) ∧
      (∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
        |middleRow μ {i, j, l} -
          (∑ s : Fin k, ∑ t : Fin k, if s < t then
            (prof i t - prof i s) * (prof j t - prof j s) * (prof l t - prof l s)
          else 0) / (k : ℝ) ^ 2| < ε) ∧
      (∀ i : Fin 4,
        |weakLoss μ i -
          (∑ s : Fin k, ∑ t : Fin k, if s < t then prof i t - prof i s else 0) / (k : ℝ) ^ 2| < ε) ∧
      (∀ j i l : Fin 4, j ≠ i → j ≠ l → i ≠ l →
        |contrastRow μ j i l -
          (-(∑ s : Fin k, ∑ t : Fin k, if s < t then
            (prof i s - prof l s) * (prof i t - prof l t) * (prof j t - prof j s)
          else 0) / (k : ℝ) ^ 2)| < ε) ∧
      (∀ j : Fin 4, ∀ B : Finset (Fin 4), j ∉ B →
        |screenRow μ j B ∅ -
          (∑ s : Fin k, ∑ t : Fin k, if s < t then
            (prof j t - prof j s) * ∏ i ∈ B, prof i t
          else 0) / (k : ℝ) ^ 2| < ε) ∧
      (∀ idx : Fin 8, |auxU μ idx - uStar idx| < ε) ∧
      |auxV μ - vStar| < ε := by
  let cfg : SpokeParams k := ⟨hk, prof, h_rng, h_mono, h_mean, uStar, hu, vStar, hv⟩
  obtain ⟨y₀w, C_w, hy₀w, hCw, hneutral⟩ := weak_rows_neutral
  obtain ⟨y₀s, C_s, hy₀s, hCs, hscreen⟩ := screen_rows_contrast_and_weighted
  obtain ⟨y, q, hy0, hy1, hy_w, hy_s, hysq_lt_eps, hCw_sqrt, hCs_sqrt,
    hq0, hq1, hq_eps, hq_scr, hq_pair, hv_lim⟩ :=
    exists_spokePath_witness_params hk hy₀w hy₀s hCw hv hε
  obtain ⟨_, hpos, _, _, _⟩ :=
    ratioRho_and_scaleH_spokePathLaw_approx hq0 hq1 cfg
  have hL_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i : Fin 4,
      |weakLoss (spokePathLaw r q cfg) i -
        (∑ s : Fin k, ∑ t : Fin k, if s < t then prof i t - prof i s else 0) / (k : ℝ) ^ 2| < ε :=
    Filter.eventually_all.2 fun i => by
      filter_upwards [Metric.tendsto_nhds.1
        (weakLoss_spokePathLaw_tendsto hq0 hq1 cfg i)
        ε hε] with r hr'
      simpa only [Real.dist_eq] using hr'
  have hU_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ idx : Fin 8,
      |auxU (spokePathLaw r q cfg) idx - uStar idx| < ε :=
    Filter.eventually_all.2 fun idx => by
      by_cases hlt : idx.val < 4
      · have heq : (⟨idx.val, by omega⟩ : Fin 8) = idx := Fin.ext rfl
        have ht := (auxU_first4_tendsto hq0 hq1 cfg ⟨idx.val,
            hlt⟩).2
        rw [heq] at ht
        filter_upwards [Metric.tendsto_nhds.1 ht ε hε] with r hr'
        simpa only [Real.dist_eq] using hr'
      · have heq : (⟨(⟨idx.val - 4, by omega⟩ : Fin 4).val + 4, by omega⟩ : Fin 8) = idx :=
          Fin.ext (by dsimp only; omega)
        have ht := (single_sat_and_auxU_last4_tendsto hq0 hq1 cfg ⟨idx.val - 4, by omega⟩).2
        rw [heq] at ht
        filter_upwards [Metric.tendsto_nhds.1 ht ε hε] with r hr'
        simpa only [Real.dist_eq] using hr'
  have hV_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      |auxV (spokePathLaw r q cfg) - vStar| < ε := by
    filter_upwards [Metric.tendsto_nhds.1
      (auxV_spokePathLaw_tendsto hq0 hq1 cfg)
      (ε / 2) (half_pos hε)] with r hr'
    rw [Real.dist_eq] at hr'
    have htri := abs_add_le
      (auxV (spokePathLaw r q cfg) - (vStar + (1 - vStar) * q) / (1 + q))
      ((vStar + (1 - vStar) * q) / (1 + q) - vStar)
    rw [sub_add_sub_cancel] at htri
    exact htri.trans_lt ((add_lt_add_of_lt_of_le hr' (hv_lim.trans hq_eps)).trans
      (by linarith only [hε]))
  have hall :=
    (((((spokeOnlyBias_mem_Ico_eventually hq0 hq1 cfg).and
    hpos).and (baseResidualList_eventually_lt hq0 hq1 cfg
      (sq_pos_of_pos hy0) hq_pair hq_scr)).and
    (witnessShiftProf_discrete_eventually_near cfg (half_pos hε))).and
    (hL_ev.and (hU_ev.and hV_ev)))
  obtain ⟨r, ⟨⟨⟨⟨⟨hr, _, _, _, hp⟩, ⟨hA_pos, hO_pos⟩⟩, hD⟩, ⟨hB_n, hM_n, hK_n, hR_n⟩⟩,
    ⟨hL, hU, hV⟩⟩⟩ := hall.exists
  let μ := spokePathLaw r q cfg
  let C := witnessChain r q cfg hr hp
  have hμ : μ ∈ bondLaws (Fin 8) :=
    Network.termLaw_mem_bondLaws (spokePathNetwork k) (isBond_spokePathNetwork k)
      (spokePathTerm k) (spokePathBias_isBias hr hp)
  have hZ : massZ μ = 0 := massZ_spokePathLaw_eq_zero r q cfg
  have hC : chainLawEight C = μ := witnessChain_chainLawEight
  obtain ⟨hW, hLR⟩ := weakHyp_of_baseResidualList_le hy0 hy1 hO_pos hA_pos hZ
    fun e he => (hD e he).le
  obtain ⟨-, -, -, -, -, -, hH_c, -, hM_c⟩ := hneutral hC hW hy_w
  have hS_c := fun j => hscreen hC hW hy_s j (hLR j)
  have hh_pos : 0 < scaleH μ := scaleH_pos hA_pos hO_pos
  have hprof_eq (i : Fin 4) (z : Fin k) :
      normProfile C (scaleH μ) i (⟨2 * z.val + 1, by omega⟩ : Fin (2 * k + 1)) =
        witnessShiftProf r cfg i z :=
    witnessChain_normProfile_odd (cfg := cfg) (hr := hr) (hp := hp) hh_pos i z
  have htri_lt : ∀ {a b c : ℝ}, |a - b| ≤ ε / 4 → |b - c| < ε / 2 → |a - c| < ε :=
    fun {a b c} h1 h2 => by
      have ht := abs_add_le (a - b) (b - c)
      rw [sub_add_sub_cancel] at ht
      linarith only [ht, h1, h2, hε]
  refine ⟨μ, hμ, hO_pos, hA_pos, hZ, fun e he => (hD e he).trans hysq_lt_eps,
    ?_, ?_, hL, ?_, ?_, hU, hV⟩
  · intro B hB
    have h1 := (hH_c B hB).trans hCw_sqrt
    have havg : chainAvg C (fun s => ∏ i ∈ B, normProfile C (scaleH μ) i s) =
        (∑ z : Fin k, ∏ i ∈ B, witnessShiftProf r cfg i z) / (k : ℝ) :=
      (witnessChain_avg (cfg := cfg) (hr := hr) (hp := hp)
        (fun s => ∏ i ∈ B, normProfile C (scaleH μ) i s)).trans (by simp only [hprof_eq])
    rw [havg] at h1
    exact htri_lt h1 (hB_n B)
  · intro i j l hij hil hjl
    have h1 := (hM_c i j l hij hil hjl).trans hCw_sqrt
    have havg : chainOrdAvg C (fun s t =>
        (normProfile C (scaleH μ) i t - normProfile C (scaleH μ) i s) *
        (normProfile C (scaleH μ) j t - normProfile C (scaleH μ) j s) *
        (normProfile C (scaleH μ) l t - normProfile C (scaleH μ) l s)) =
        (∑ s : Fin k, ∑ t : Fin k, if s < t then
          (witnessShiftProf r cfg i t - witnessShiftProf r cfg i s) *
          (witnessShiftProf r cfg j t - witnessShiftProf r cfg j s) *
          (witnessShiftProf r cfg l t - witnessShiftProf r cfg l s)
        else 0) / (k : ℝ) ^ 2 :=
      (witnessChain_ordAvg (cfg := cfg) (hr := hr) (hp := hp) (fun s t =>
          (normProfile C (scaleH μ) i t - normProfile C (scaleH μ) i s) *
          (normProfile C (scaleH μ) j t - normProfile C (scaleH μ) j s) *
          (normProfile C (scaleH μ) l t -
              normProfile C (scaleH μ) l s))).trans (by simp only [hprof_eq])
    rw [havg] at h1
    exact htri_lt h1 (hM_n i j l)
  · intro j i l hji hjl hil
    have h1 := ((hS_c j).1 i l hji.symm hjl.symm hil).trans hCs_sqrt
    have havg : chainOrdAvg C (fun s t =>
        (normProfile C (scaleH μ) i s - normProfile C (scaleH μ) l s) *
        (normProfile C (scaleH μ) i t - normProfile C (scaleH μ) l t) *
        (normProfile C (scaleH μ) j t - normProfile C (scaleH μ) j s)) =
        (∑ s : Fin k, ∑ t : Fin k, if s < t then
          (witnessShiftProf r cfg i s - witnessShiftProf r cfg l s) *
          (witnessShiftProf r cfg i t - witnessShiftProf r cfg l t) *
          (witnessShiftProf r cfg j t - witnessShiftProf r cfg j s)
        else 0) / (k : ℝ) ^ 2 :=
      (witnessChain_ordAvg (cfg := cfg) (hr := hr) (hp := hp) (fun s t =>
          (normProfile C (scaleH μ) i s - normProfile C (scaleH μ) l s) *
          (normProfile C (scaleH μ) i t - normProfile C (scaleH μ) l t) *
          (normProfile C (scaleH μ) j t -
              normProfile C (scaleH μ) j s))).trans (by simp only [hprof_eq])
    rw [havg, ← neg_div] at h1
    exact htri_lt h1 (hK_n j i l)
  · intro j B hjB
    have h1 := ((hS_c j).2 B hjB).trans hCs_sqrt
    have havg : chainOrdAvg C (fun s t =>
        (normProfile C (scaleH μ) j t - normProfile C (scaleH μ) j s) *
        ∏ i ∈ B, normProfile C (scaleH μ) i t) =
        (∑ s : Fin k, ∑ t : Fin k, if s < t then
          (witnessShiftProf r cfg j t - witnessShiftProf r cfg j s) *
          ∏ i ∈ B, witnessShiftProf r cfg i t
        else 0) / (k : ℝ) ^ 2 :=
      (witnessChain_ordAvg (cfg := cfg) (hr := hr) (hp := hp) (fun s t =>
          (normProfile C (scaleH μ) j t - normProfile C (scaleH μ) j s) *
          ∏ i ∈ B, normProfile C (scaleH μ) i t)).trans (by simp only [hprof_eq])
    rw [havg] at h1
    exact htri_lt h1 (hR_n j B)

end Percolation.BondChain
