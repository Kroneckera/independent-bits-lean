/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.OrientedLimit
public import Percolation.Undecidability.Chain.Witness.ProbeLimits

/-!
# The orientation readings and pair sum

Adding the two orientations saturates the single-probe bound. Taking their difference
recovers the remaining four scalar parameters. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

/-- The two singleton orientations saturate the activity and recover the last four targets. -/
theorem single_sat_and_auxU_last4_tendsto {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k) (i : Fin 4) :
    Tendsto (fun r =>
        (orientedRow (spokePathLaw r q cfg) {i} ∅ +
          orientedRow (spokePathLaw r q cfg) ∅ {i} -
          probeHitProb (spokePathLaw r q cfg) (weakProbe i) /
            scaleH (spokePathLaw r q cfg)) ^ 2 /
          ratioRho (spokePathLaw r q cfg)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r => auxU (spokePathLaw r q cfg) ⟨i.val + 4, by omega⟩)
      (𝓝[>] 0) (𝓝 (cfg.u ⟨i.val + 4, by omega⟩)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  obtain ⟨_, hpos, _, C_rho, hrho⟩ :=
    ratioRho_and_scaleH_spokePathLaw_approx hq0 hq1 cfg
  obtain ⟨C_p, hp_ap⟩ := probeHitProb_weak_approx hq0 hq1 cfg i
  obtain ⟨C_L, hL_ap⟩ := orientedRow_spokePathLaw_approx hq0 hq1 cfg
      (Finset.disjoint_empty_right {i})
  obtain ⟨C_R, hR_ap⟩ := orientedRow_spokePathLaw_approx hq0 hq1 cfg
      (Finset.disjoint_empty_left {i})
  have hmean_xt (r : ℝ) :
      (∑ z : Fin k, witnessShiftProf r cfg i z) / (k : ℝ) =
        1 / 2 + witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r) := by
    simp only [witnessShiftProf, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_div, mul_div_assoc, cfg.mean i]
    have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
    field_simp [hkne]; ring
  have hmean_1xt (r : ℝ) :
      (∑ z : Fin k, (1 - witnessShiftProf r cfg i z)) / (k : ℝ) =
        1 / 2 - witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, sub_div, div_self hkpos.ne', hmean_xt r]
    ring
  have hL_simp : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      |orientedRow (spokePathLaw r q cfg) {i} ∅ -
        (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) *
          (1 / 2 + witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r))| ≤ C_L * r := by
    filter_upwards [hL_ap] with r hr'
    simp only [Finset.prod_singleton, Finset.prod_empty, mul_one, ← Finset.mul_sum,
      mul_div_assoc, hmean_xt r] at hr'
    exact hr'
  have hR_simp : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      |orientedRow (spokePathLaw r q cfg) ∅ {i} -
        (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) *
          (1 / 2 - witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r))| ≤ C_R * r := by
    filter_upwards [hR_ap] with r hr'
    simp only [Finset.prod_singleton, Finset.prod_empty, one_mul, ← Finset.mul_sum,
      mul_div_assoc, hmean_1xt r] at hr'
    exact hr'
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hrho_lim : Tendsto (fun r => ratioRho (spokePathLaw r q cfg) / ((k : ℝ) * r))
      (𝓝[>] 0) (𝓝 1) := by
    have hdiff :
        Tendsto (fun r => ratioRho (spokePathLaw r q cfg) / ((k : ℝ) * r) - 1)
        (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hid.const_mul C_rho)
      filter_upwards [hrho] with r ⟨h1, _⟩; exact h1
    simpa only [sub_add_cancel, zero_add] using hdiff.add (tendsto_const_nhds (x := (1 : ℝ)))
  constructor
  · let C_tot := |C_L| + |C_R| + |C_p|
    refine squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using hid.const_mul (2 * C_tot ^ 2 /
        (k : ℝ)))
    · filter_upwards [hpos] with r ⟨hA_pos, hO_pos⟩
      exact div_nonneg (sq_nonneg _) (ratioRho_pos hA_pos hO_pos).le
    · filter_upwards [self_mem_nhdsWithin, hpos, hL_simp, hR_simp, hp_ap,
        hrho_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
        with r hr0 ⟨hA_pos, hO_pos⟩ hL' hR' hp' hrho12
      have hr0' : 0 < r := hr0
      have hrho_ge : ((k : ℝ) * r) / 2 ≤ ratioRho (spokePathLaw r q cfg) := by
        have h1 := (lt_div_iff₀ (mul_pos hkpos hr0')).1 hrho12
        linarith only [h1]
      have hsum_err : |orientedRow (spokePathLaw r q cfg) {i} ∅ +
          orientedRow (spokePathLaw r q cfg) ∅ {i} -
          probeHitProb (spokePathLaw r q cfg) (weakProbe i) /
            scaleH (spokePathLaw r q cfg)| ≤ C_tot * r := by
        have heq : orientedRow (spokePathLaw r q cfg) {i} ∅ +
            orientedRow (spokePathLaw r q cfg) ∅ {i} -
            probeHitProb (spokePathLaw r q cfg) (weakProbe i) /
              scaleH (spokePathLaw r q cfg) =
            (orientedRow (spokePathLaw r q cfg) {i} ∅ -
              (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) *
                (1 / 2 + witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r))) +
            (orientedRow (spokePathLaw r q cfg) ∅ {i} -
              (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) *
                (1 / 2 - witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r))) -
            (probeHitProb (spokePathLaw r q cfg) (weakProbe i) /
              scaleH (spokePathLaw r q cfg) -
              (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r))) := by ring
        rw [heq]
        have htri := abs_add_le
          (orientedRow (spokePathLaw r q cfg) {i} ∅ -
            (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) *
              (1 / 2 + witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r)))
          (orientedRow (spokePathLaw r q cfg) ∅ {i} -
            (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) *
              (1 / 2 - witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r)))
        have htri2 : |(orientedRow (spokePathLaw r q cfg) {i} ∅ -
              (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) *
                (1 / 2 + witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r))) +
            (orientedRow (spokePathLaw r q cfg) ∅ {i} -
              (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) *
                (1 / 2 - witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r))) -
            (probeHitProb (spokePathLaw r q cfg) (weakProbe i) /
              scaleH (spokePathLaw r q cfg) -
              (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)))| ≤
            |(orientedRow (spokePathLaw r q cfg) {i} ∅ -
              (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) *
                (1 / 2 + witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r))) +
            (orientedRow (spokePathLaw r q cfg) ∅ {i} -
              (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) *
                (1 / 2 - witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r)))| +
            |probeHitProb (spokePathLaw r q cfg) (weakProbe i) /
              scaleH (spokePathLaw r q cfg) -
              (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r))| := by
          simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le _ (0 : ℝ) _
        have h1 : C_L * r ≤ |C_L| * r := mul_le_mul_of_nonneg_right (le_abs_self _) hr0'.le
        have h2 : C_R * r ≤ |C_R| * r := mul_le_mul_of_nonneg_right (le_abs_self _) hr0'.le
        have h3 : C_p * r ≤ |C_p| * r := mul_le_mul_of_nonneg_right (le_abs_self _) hr0'.le
        dsimp only [C_tot]; linarith only [hL', hR', hp', htri, htri2, h1, h2, h3]
      have hsq : (orientedRow (spokePathLaw r q cfg) {i} ∅ +
          orientedRow (spokePathLaw r q cfg) ∅ {i} -
          probeHitProb (spokePathLaw r q cfg) (weakProbe i) /
            scaleH (spokePathLaw r q cfg)) ^ 2 ≤ (C_tot * r) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hsum_err 2
      calc _ ≤ (C_tot * r) ^ 2 / (((k : ℝ) * r) / 2) :=
            div_le_div₀ (by positivity) hsq (by positivity) hrho_ge
        _ = 2 * C_tot ^ 2 / (k : ℝ) * r := by field_simp [hkpos.ne', hr0'.ne']
  · have hb_lim : Tendsto (fun r => 1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r))
        (𝓝[>] 0) (𝓝 1) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add
          (witnessShiftD_tendsto_zero (k := k) (u := cfg.u ⟨i.val, by omega⟩))
    have hdiff_ap : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        |(orientedRow (spokePathLaw r q cfg) {i} ∅ -
            orientedRow (spokePathLaw r q cfg) ∅ {i}) -
          2 * (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) *
            witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r)| ≤ (|C_L| + |C_R|) * r := by
      filter_upwards [self_mem_nhdsWithin, hL_simp, hR_simp] with r hr0 hL' hR'
      have hr0' : 0 < r := hr0
      have heq : (orientedRow (spokePathLaw r q cfg) {i} ∅ -
            orientedRow (spokePathLaw r q cfg) ∅ {i}) -
          2 * (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) *
            witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r) =
          (orientedRow (spokePathLaw r q cfg) {i} ∅ -
            (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) *
              (1 / 2 + witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r))) -
          (orientedRow (spokePathLaw r q cfg) ∅ {i} -
            (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) *
              (1 / 2 - witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r))) := by ring
      rw [heq]
      have htri : ∀ a b : ℝ, |a - b| ≤ |a| + |b| := fun a b => by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le a 0 b
      have h1 : C_L * r ≤ |C_L| * r := mul_le_mul_of_nonneg_right (le_abs_self _) hr0'.le
      have h2 : C_R * r ≤ |C_R| * r := mul_le_mul_of_nonneg_right (le_abs_self _) hr0'.le
      exact (htri _ _).trans (by linarith only [hL', hR', h1, h2])
    have hratio := witnessShiftD_ratio_tendsto cfg.hk (cfg.hu ⟨i.val + 4, by omega⟩) zero_lt_two
      (f := fun r => orientedRow (spokePathLaw r q cfg) {i} ∅ -
        orientedRow (spokePathLaw r q cfg) ∅ {i})
      hrho_lim ⟨_, hb_lim, |C_L| + |C_R|, hdiff_ap⟩
    refine hratio.congr fun r => ?_
    have hnot4 : ¬(i.val + 4 < 4) := by omega
    have hsub4 : (⟨i.val + 4 - 4, by omega⟩ : Fin 4) = i := Fin.ext (by dsimp only; omega)
    simp only [auxU, hnot4, ↓reduceDIte, hsub4]
    norm_num

/-- An oriented row converges to the mixed left and right moment on the cuts. -/
theorem orientedRow_tendsto_limit {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k)
    {L R : Finset (Fin 4)} (hdisj : Disjoint L R) :
    Tendsto (fun r => orientedRow (spokePathLaw r q cfg) L R) (𝓝[>] 0)
      (𝓝 ((∑ z : Fin k, (∏ i ∈ L, cfg.prof i z) * (∏ j ∈ R, (1 - cfg.prof j z))) / (k : ℝ))) := by
  obtain ⟨C, hC⟩ :=
    orientedRow_spokePathLaw_approx hq0 hq1 cfg hdisj
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hmain : Tendsto (fun r =>
      (∑ z : Fin k,
        (∏ i ∈ L, (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) *
          witnessShiftProf r cfg i z) *
        (∏ j ∈ R, (1 + witnessShiftD (cfg.u ⟨j.val, by omega⟩) ((k : ℝ) * r)) *
          (1 - witnessShiftProf r cfg j z))) / (k : ℝ))
      (𝓝[>] 0) (𝓝 ((∑ z : Fin k, (∏ i ∈ L, cfg.prof i z) * (∏ j ∈ R, (1 - cfg.prof j z)))
          / (k : ℝ))) := by
    refine (tendsto_finsetSum Finset.univ fun z _ => ?_).div_const (k : ℝ)
    refine (tendsto_finsetProd L fun i _ => ?_).mul (tendsto_finsetProd R fun j _ => ?_)
    · have hb : Tendsto (fun r => 1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r))
          (𝓝[>] 0) (𝓝 1) := by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := (1 : ℝ))).add (witnessShiftD_tendsto_zero (k := k))
      have hxt : Tendsto (fun r => witnessShiftProf r cfg i z) (𝓝[>] 0) (𝓝 (cfg.prof i z)) := by
        unfold witnessShiftProf
        have hη := witnessShiftD_tendsto_zero (k := k) (u := cfg.u ⟨i.val + 4, by omega⟩)
        have h1 : Tendsto (fun r =>
            (1 - 2 * witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r)) *
            cfg.prof i z + 2 * witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r))
            (𝓝[>] 0) (𝓝 ((1 - 2 * 0) * cfg.prof i z + 2 * 0)) :=
          (((tendsto_const_nhds.sub (hη.const_mul 2)).mul_const
              (cfg.prof i z)).add (hη.const_mul 2))
        simpa only [mul_zero, sub_zero, one_mul, add_zero] using h1
      simpa only [one_mul] using hb.mul hxt
    · have hb : Tendsto (fun r => 1 + witnessShiftD (cfg.u ⟨j.val, by omega⟩) ((k : ℝ) * r))
          (𝓝[>] 0) (𝓝 1) := by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := (1 : ℝ))).add (witnessShiftD_tendsto_zero (k := k))
      have hxt : Tendsto (fun r =>
          1 - witnessShiftProf r cfg j z) (𝓝[>] 0) (𝓝 (1 - cfg.prof j z)) := by
        unfold witnessShiftProf
        have hη := witnessShiftD_tendsto_zero (k := k) (u := cfg.u ⟨j.val + 4, by omega⟩)
        have h1 : Tendsto (fun r =>
            (1 - 2 * witnessShiftD (cfg.u ⟨j.val + 4, by omega⟩) ((k : ℝ) * r)) *
            cfg.prof j z + 2 * witnessShiftD (cfg.u ⟨j.val + 4, by omega⟩) ((k : ℝ) * r))
            (𝓝[>] 0) (𝓝 ((1 - 2 * 0) * cfg.prof j z + 2 * 0)) :=
          (((tendsto_const_nhds.sub (hη.const_mul 2)).mul_const
              (cfg.prof j z)).add (hη.const_mul 2))
        exact tendsto_const_nhds.sub (by simpa only [mul_zero, sub_zero, one_mul,
            add_zero] using h1)
      simpa only [one_mul] using hb.mul hxt
  have herr : Tendsto (fun r => orientedRow (spokePathLaw r q cfg) L R -
      (∑ z : Fin k,
        (∏ i ∈ L, (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) *
          witnessShiftProf r cfg i z) *
        (∏ j ∈ R, (1 + witnessShiftD (cfg.u ⟨j.val, by omega⟩) ((k : ℝ) * r)) *
          (1 - witnessShiftProf r cfg j z))) / (k : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hid.const_mul |C|)
    filter_upwards [self_mem_nhdsWithin, hC] with r hr0 hCr
    have hr0' : 0 < r := hr0
    exact hCr.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hr0'.le)
  simpa only [sub_add_cancel, zero_add] using herr.add hmain

/-- The four pair orientations have limiting sum one. -/
theorem pair_sum_spokePathLaw_tendsto {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k) {i j : Fin 4} (hij : i ≠ j) :
    Tendsto (fun r =>
        orientedRow (spokePathLaw r q cfg) {i, j} ∅ +
        orientedRow (spokePathLaw r q cfg) {i} {j} +
        orientedRow (spokePathLaw r q cfg) {j} {i} +
        orientedRow (spokePathLaw r q cfg) ∅ {i, j} - 1) (𝓝[>] 0) (𝓝 0) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  have h1 := orientedRow_tendsto_limit hq0 hq1 cfg
    (Finset.disjoint_empty_right {i, j})
  have h2 := orientedRow_tendsto_limit hq0 hq1 cfg
    (Finset.disjoint_singleton.2 hij)
  have h3 := orientedRow_tendsto_limit hq0 hq1 cfg
    (Finset.disjoint_singleton.2 hij.symm)
  have h4 := orientedRow_tendsto_limit hq0 hq1 cfg
    (Finset.disjoint_empty_left {i, j})
  have hsum := (((h1.add h2).add h3).add h4).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hval : (∑ z : Fin k, (∏ a ∈ ({i, j} : Finset (Fin 4)), cfg.prof a z) *
      (∏ b ∈ (∅ : Finset (Fin 4)), (1 - cfg.prof b z))) / (k : ℝ) +
      (∑ z : Fin k, (∏ a ∈ ({i} : Finset (Fin 4)), cfg.prof a z) *
          (∏ b ∈ ({j} : Finset (Fin 4)), (1 - cfg.prof b z))) / (k : ℝ) +
      (∑ z : Fin k, (∏ a ∈ ({j} : Finset (Fin 4)), cfg.prof a z) *
          (∏ b ∈ ({i} : Finset (Fin 4)), (1 - cfg.prof b z))) / (k : ℝ) +
      (∑ z : Fin k, (∏ a ∈ (∅ : Finset (Fin 4)), cfg.prof a z) *
          (∏ b ∈ ({i, j} : Finset (Fin 4)), (1 - cfg.prof b z))) / (k : ℝ) - 1 = 0 := by
    simp only [Finset.prod_pair hij, Finset.prod_singleton, Finset.prod_empty, mul_one, one_mul,
      ← add_div, ← Finset.sum_add_distrib]
    have h1z : ∀ z : Fin k, cfg.prof i z * cfg.prof j z + cfg.prof i z * (1 - cfg.prof j z) +
        cfg.prof j z * (1 - cfg.prof i z)
            + (1 - cfg.prof i z) * (1 - cfg.prof j z) = 1 := fun z => by ring
    simp_rw [h1z]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      div_self hkpos.ne', sub_self]
  rwa [hval] at hsum

end Percolation.BondChain.Spokes
