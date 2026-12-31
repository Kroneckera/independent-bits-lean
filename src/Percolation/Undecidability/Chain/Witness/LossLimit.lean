/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.LossErrors
public import Percolation.Undecidability.Chain.Witness.MiddleEvent

/-!
# Convergence of the neutral loss

After division by the two reference scales the two-break contribution gives the
uniform ordered average of the profile increments. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

open scoped Classical in
private theorem weakLoss_num_bounds {k : ℕ} {r q : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (cfg : SpokeParams k)
    (hd1 : ∀ i : Fin 4, witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r) ≤ 1)
    (hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1)
    (i : Fin 4) :
    let main2 := (1 - r) ^ (k - 2) * r ^ 2 * witnessAllMissProd r q cfg *
      ∑ z₁ : Fin k, ∑ z₂ : Fin k,
        if z₁ < z₂ then
          bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
            {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) =>
                z₁.val < w.val ∧ w.val ≤ z₂.val),
                sp w = true) ∧
              ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) => z₁.val < w.val ∧ w.val ≤ z₂.val),
                sp w = false} / witnessWeakMissProd r q cfg i
        else 0
    main2 ≤ massO (spokePathLaw r q cfg) -
      witnessWeakMissProd r q cfg i *
        sepOtherProb (spokePathLaw r q cfg) i ∧
    massO (spokePathLaw r q cfg) -
      witnessWeakMissProd r q cfg i *
        sepOtherProb (spokePathLaw r q cfg) i - main2 ≤
      (2 ^ k : ℝ) * r * (4 * (((k : ℝ) * r) ^ 4) ^ 2) +
      (2 ^ k : ℝ) * r ^ 3 * (2 * ((k : ℝ) * r) ^ 4) := by
  intro main2
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  have hh0_pos : 0 < ((k : ℝ) * r) ^ 4 := pow_pos (mul_pos hkpos hr.1) 4
  have hbias : IsBias (spokeOnlyBias r q cfg) :=
    fun pw => ⟨(hp pw.1 pw.2).1, (hp pw.1 pw.2).2.le⟩
  have hQw_pos : 0 < witnessWeakMissProd r q cfg i :=
    Finset.prod_pos fun w _ => sub_pos.2 (hp (weakProbe i) w).2
  have hQw_le1 : witnessWeakMissProd r q cfg i ≤ 1 :=
    Finset.prod_le_one₀ (fun w _ => sub_nonneg.2 (hp (weakProbe i) w).2.le)
      (fun w _ => by linarith only [(hp (weakProbe i) w).1])
  let q_i := fun w : Fin (k + 1) => spokeOnlyBias r q cfg (weakProbe i, w)
  let q_rest := fun pw : {p : Fin 6 // p ≠ weakProbe i} × Fin (k + 1) =>
    spokeOnlyBias r q cfg (pw.1.val, pw.2)
  have hq_rest_bias : IsBias q_rest := fun pw => hbias (pw.1.val, pw.2)
  have hq_i_bias : IsBias q_i := fun w => hbias (weakProbe i, w)
  let α_b (b : Fin k → Bool) : ℝ :=
    ∑ sr ∈ Finset.univ.filter (fun sr =>
        spokePathPart k b (combineSpoke (weakProbe i) (fun _ => false) sr) ∈
          sepOtherEvent (weakProbe i)),
      bernWeight q_rest sr *
        bernProb q_i {si | (∃ w, si w = true) ∧
          spokePathPart k b (combineSpoke (weakProbe i) si sr) = ⊥}
  let β_b (b : Fin k → Bool) : ℝ :=
    ∑ sr ∈ Finset.univ.filter (fun sr =>
        spokePathPart k b (combineSpoke (weakProbe i) (fun _ => false) sr) ∈
          sepOtherEvent (weakProbe i)),
      bernWeight q_rest sr * (witnessWeakMissProd r q cfg i *
        bernProb q_i {si | (∃ w, si w = true) ∧
          spokePathPart k b (combineSpoke (weakProbe i) si sr) ∉ sepOtherEvent (weakProbe i)})
  have hdecomp : massO (spokePathLaw r q cfg) -
      witnessWeakMissProd r q cfg i *
        sepOtherProb (spokePathLaw r q cfg) i =
      (∑ b : Fin k → Bool, bernWeight (fun _ : Fin k => 1 - r) b * α_b b) +
      (∑ b : Fin k → Bool, bernWeight (fun _ : Fin k => 1 - r) b * β_b b) := by
    have hsingO : massO (spokePathLaw r q cfg) =
        lawProb (spokePathLaw r q cfg) {(⊥ : Setoid (Fin 8))} := by
      rw [massO, lawProb_singleton]
    rw [hsingO, sepOtherProb, lawProb_spokePathLaw_eq_sum_spine, lawProb_spokePathLaw_eq_sum_spine,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hsub : bernWeight (fun _ : Fin k => 1 - r) b *
          bernProb (spokeOnlyBias r q cfg)
            {s | spokePathPart k b (fun p w => s (p, w)) ∈ ({⊥} : Set _)} -
        witnessWeakMissProd r q cfg i *
          (bernWeight (fun _ : Fin k => 1 - r) b *
            bernProb (spokeOnlyBias r q cfg)
              {s | spokePathPart k b (fun p w => s (p, w)) ∈ sepOtherEvent (weakProbe i)}) =
        bernWeight (fun _ : Fin k => 1 - r) b *
          (bernProb (spokeOnlyBias r q cfg)
            {s | spokePathPart k b (fun p w => s (p, w)) = ⊥} -
           witnessWeakMissProd r q cfg i *
            bernProb (spokeOnlyBias r q cfg)
              {s | spokePathPart k b (fun p w => s (p, w)) ∈ sepOtherEvent (weakProbe i)}) := by
      simp only [Set.mem_singleton_iff]; ring
    rw [hsub, ← mul_add]
    congr 1
    have h1 := spokePath_bot_sub_Q_sepOther_eq b i (spokeOnlyBias r q cfg)
    dsimp only [α_b, β_b, witnessWeakMissProd] at h1 ⊢
    rw [← Finset.sum_add_distrib]
    refine h1.trans (Finset.sum_congr rfl fun sr _ => by ring)
  have hα_nn (b : Fin k → Bool) : 0 ≤ α_b b :=
    Finset.sum_nonneg fun sr _ =>
      mul_nonneg (bernWeight_nonneg hq_rest_bias sr) (bernProb_nonneg hq_i_bias _)
  have hβ_nn (b : Fin k → Bool) : 0 ≤ β_b b :=
    Finset.sum_nonneg fun sr _ => mul_nonneg (bernWeight_nonneg hq_rest_bias sr)
      (mul_nonneg hQw_pos.le (bernProb_nonneg hq_i_bias _))
  have hα_le1 (b : Fin k → Bool) (hnb : numBreaks b ≤ 1) : α_b b = 0 :=
    Finset.sum_eq_zero fun sr _ => by
      have hempty : {si : Fin (k + 1) → Bool | (∃ w, si w = true) ∧
          spokePathPart k b (combineSpoke (weakProbe i) si sr) = ⊥} = ∅ := by
        ext si; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨w, hw⟩, hbot⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hnb with h0 | h1
        · rw [(spokePath_numBreaks_eq_zero_iff b).1 h0] at hbot
          exact spokePath_not_bot_of_allOpen _ hbot
        · obtain ⟨z, rfl⟩ := (spokePath_numBreaks_eq_one_iff b).1 h1
          have hall := (spokePath_bot_iff_of_oneBreak z _).1 hbot (weakProbe i) w
          simp [combineSpoke, hw] at hall
      rw [hempty, bernProb_empty, mul_zero]
  have hα_split : ∑ b : Fin k → Bool, bernWeight (fun _ : Fin k => 1 - r) b * α_b b =
      main2 + ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => 3 ≤ numBreaks b),
        bernWeight (fun _ : Fin k => 1 - r) b * α_b b := by
    rw [sum_univ_split_le1_2_3,
      Finset.sum_eq_zero fun b hb => by rw [hα_le1 b (Finset.mem_filter.1 hb).2, mul_zero],
      zero_add, weakLoss_alpha_twoBreaks_eq cfg hp i]
  have hsum_rest_one : ∑ sr : ({p : Fin 6 // p ≠ weakProbe i} × Fin (k + 1)) → Bool,
      bernWeight q_rest sr = 1 := sum_bernWeight q_rest
  have hsum_qi : ∑ w : Fin (k + 1), q_i w ≤ 2 * ((k : ℝ) * r) ^ 4 := by
    simp_rw [q_i, spokeOnlyBias_weak_eq]
    rw [← Finset.mul_sum, sum_witnessSpokeWeight cfg.hk, mul_one]
    have hbi2 : 1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r) ≤ 2 := by
        linarith only [hd1 i]
    exact (mul_le_mul_of_nonneg_left hbi2 hh0_pos.le).trans_eq (by ring)
  constructor
  · rw [hdecomp, hα_split]
    have h1 : 0 ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => 3 ≤ numBreaks b),
        bernWeight (fun _ : Fin k => 1 - r) b * α_b b :=
      Finset.sum_nonneg fun b _ => mul_nonneg
        (bernWeight_nonneg (fun _ => ⟨sub_nonneg.mpr hr.2.le, sub_le_self _ hr.1.le⟩) b) (hα_nn b)
    have h2 : 0 ≤ ∑ b : Fin k → Bool, bernWeight (fun _ : Fin k => 1 - r) b * β_b b :=
      Finset.sum_nonneg fun b _ => mul_nonneg
        (bernWeight_nonneg (fun _ => ⟨sub_nonneg.mpr hr.2.le, sub_le_self _ hr.1.le⟩) b) (hβ_nn b)
    linarith only [h1, h2]
  · rw [hdecomp, hα_split]
    have hα3_le : ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => 3 ≤ numBreaks b),
        bernWeight (fun _ : Fin k => 1 - r) b * α_b b ≤
        (2 ^ k : ℝ) * r ^ 3 * (2 * ((k : ℝ) * r) ^ 4) := by
      refine sum_spine_tail_le hr.1.le hr.2.le 3 _ (fun b _ => ?_) (by positivity)
      calc α_b b ≤ ∑ sr ∈ Finset.univ.filter (fun sr =>
              spokePathPart k b (combineSpoke (weakProbe i) (fun _ => false) sr) ∈
                sepOtherEvent (weakProbe i)),
            bernWeight q_rest sr * (2 * ((k : ℝ) * r) ^ 4) := by
            refine Finset.sum_le_sum fun sr _ => mul_le_mul_of_nonneg_left ?_
              (bernWeight_nonneg hq_rest_bias sr)
            have hsub : {si | (∃ w, si w = true) ∧
                spokePathPart k b (combineSpoke (weakProbe i) si sr) = ⊥} ⊆
                {si | ∃ w ∈ (Finset.univ : Finset (Fin (k + 1))), si w = true} :=
              fun si ⟨⟨w, hw⟩, _⟩ => ⟨w, Finset.mem_univ w, hw⟩
            refine (bernProb_mono hq_i_bias hsub).trans ?_
            rw [hit_prob]
            exact (spoke_union_bound Finset.univ (fun w _ => (hq_i_bias w).1)
              (fun w _ => (hq_i_bias w).2)).trans hsum_qi
        _ ≤ ∑ sr : ({p : Fin 6 // p ≠ weakProbe i} × Fin (k + 1)) → Bool,
              bernWeight q_rest sr * (2 * ((k : ℝ) * r) ^ 4) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun sr _ _ =>
              mul_nonneg (bernWeight_nonneg hq_rest_bias sr) (by positivity)
        _ = 2 * ((k : ℝ) * r) ^ 4 := by rw [← Finset.sum_mul, hsum_rest_one, one_mul]
    have hβ_le : ∑ b : Fin k → Bool, bernWeight (fun _ : Fin k => 1 - r) b * β_b b ≤
        (2 ^ k : ℝ) * r * (4 * (((k : ℝ) * r) ^ 4) ^ 2) :=
      weakLoss_beta_le hr cfg hd1 hp i
    linarith only [hα3_le, hβ_le]

private theorem weakLoss_main_sub_tendsto {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k) (i : Fin 4) :
    let termM (r : ℝ) (z₁ z₂ : Fin k) : ℝ :=
      if z₁ < z₂ then
        bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
          {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => z₁.val < w.val ∧ w.val ≤ z₂.val),
              sp w = true) ∧
            ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) => z₁.val < w.val ∧ w.val ≤ z₂.val),
              sp w = false} /
          (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg i)
      else 0
    Tendsto (fun r =>
      (massO (spokePathLaw r q cfg) -
        witnessWeakMissProd r q cfg i *
          sepOtherProb (spokePathLaw r q cfg) i) /
      (sepOtherProb (spokePathLaw r q cfg) i *
        ratioRho (spokePathLaw r q cfg) *
        scaleH (spokePathLaw r q cfg)) -
      ((1 - r) ^ (k - 2) * witnessAllMissProd r q cfg) /
        ((sepOtherProb (spokePathLaw r q cfg) i / ((k : ℝ) * r)) *
         (ratioRho (spokePathLaw r q cfg) / ((k : ℝ) * r))) *
      (((k : ℝ) * r) ^ 4 / scaleH (spokePathLaw r q cfg)) *
      ((∑ z₁ : Fin k, ∑ z₂ : Fin k, termM r z₁ z₂) / (k : ℝ) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  intro termM
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  let A0 := witnessScreenMissProd k q cfg.v 0 * witnessScreenMissProd k q cfg.v 1
  obtain ⟨hA0, hpos, hrho_lim, hh_lim, _, _⟩ :=
    spokePath_scale_tendsto hq0 hq1 cfg
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hsep_lim := sepOtherProb_div_kr_tendsto hq0 hq1 cfg i
  have hsum_sc (r : ℝ) (hr0 : 0 < r) :
      ((k : ℝ) * r) ^ 4 * ∑ z₁ : Fin k, ∑ z₂ : Fin k, termM r z₁ z₂ =
      ∑ z₁ : Fin k, ∑ z₂ : Fin k, if z₁ < z₂ then
        bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
          {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) =>
              z₁.val < w.val ∧ w.val ≤ z₂.val), sp w = true) ∧
            ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) =>
              z₁.val < w.val ∧ w.val ≤ z₂.val), sp w = false} /
          witnessWeakMissProd r q cfg i else 0 := by
    have hh0_pos : 0 < ((k : ℝ) * r) ^ 4 := pow_pos (mul_pos hkpos hr0) 4
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    by_cases hlt : z₁ < z₂
    · simp only [termM, hlt, ↓reduceIte]
      rw [div_mul_eq_div_div_swap, mul_div_cancel₀ _ hh0_pos.ne']
    · simp only [termM, hlt, ↓reduceIte, mul_zero]
  have h2eq (r : ℝ) (hr0 : 0 < r) (hE_pos : 0 <
      sepOtherProb (spokePathLaw r q cfg) i)
      (hrho_pos : 0 < ratioRho (spokePathLaw r q cfg))
      (hh_pos : 0 < scaleH (spokePathLaw r q cfg)) :
      (1 - r) ^ (k - 2) * witnessAllMissProd r q cfg /
        (sepOtherProb (spokePathLaw r q cfg) i / ((k : ℝ) * r) *
          (ratioRho (spokePathLaw r q cfg) / ((k : ℝ) * r))) *
        (((k : ℝ) * r) ^ 4 / scaleH (spokePathLaw r q cfg)) *
        ((∑ z₁ : Fin k, ∑ z₂ : Fin k, termM r z₁ z₂) / (k : ℝ) ^ 2) =
        ((1 - r) ^ (k - 2) * r ^ 2 * witnessAllMissProd r q cfg *
          (((k : ℝ) * r) ^ 4 * ∑ z₁ : Fin k, ∑ z₂ : Fin k, termM r z₁ z₂)) /
        (sepOtherProb (spokePathLaw r q cfg) i *
          ratioRho (spokePathLaw r q cfg) *
          scaleH (spokePathLaw r q cfg)) := by
    field_simp [hkpos.ne', hr0.ne', hE_pos.ne', hrho_pos.ne', hh_pos.ne']
  let C_rem : ℝ := ((2 ^ k : ℝ) * 4 * (k : ℝ) ^ 4 + (2 ^ k : ℝ) * 2) /
    ((A0 / 2) * (1 / 2) * (1 / 2) * (k : ℝ) ^ 2)
  refine squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using hid.const_mul C_rem)
  · filter_upwards [spokeOnlyBias_mem_Ico_eventually hq0 hq1 cfg,
      hpos] with r ⟨hr, hd1, _, _, hp⟩ ⟨hA_pos, hO_pos⟩
    have hE_pos : 0 < sepOtherProb (spokePathLaw r q cfg) i :=
      lt_of_lt_of_le hO_pos (massO_le_sepOtherProb (fun π => by
        rw [spokePathLaw, Network.termLaw]; exact bernProb_nonneg (spokePathBias_isBias hr hp) _) i)
    have hrho_pos := ratioRho_pos hA_pos hO_pos
    have hh_pos := scaleH_pos hA_pos hO_pos
    rw [h2eq r hr.1 hE_pos hrho_pos hh_pos, hsum_sc r hr.1, ← sub_div]
    exact div_nonneg (sub_nonneg.2 (weakLoss_num_bounds hr cfg hd1 hp i).1)
      (by positivity)
  · filter_upwards [spokeOnlyBias_mem_Ico_eventually hq0 hq1 cfg,
      hpos, hsep_lim.eventually (Ioi_mem_nhds (half_lt_self hA0)),
      hrho_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hh_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with r ⟨hr, hd1, _, _, hp⟩ ⟨hA_pos, hO_pos⟩ hE_gt hrho_gt hh_gt
    have hr0' : 0 < r := hr.1
    have hkr_pos : 0 < (k : ℝ) * r := mul_pos hkpos hr.1
    have hh0_pos : 0 < ((k : ℝ) * r) ^ 4 := pow_pos hkr_pos 4
    have hE_pos : 0 < sepOtherProb (spokePathLaw r q cfg) i :=
      lt_of_lt_of_le hO_pos (massO_le_sepOtherProb (fun π => by
        rw [spokePathLaw, Network.termLaw]; exact bernProb_nonneg (spokePathBias_isBias hr hp) _) i)
    have hrho_pos := ratioRho_pos hA_pos hO_pos
    have hh_pos := scaleH_pos hA_pos hO_pos
    rw [h2eq r hr.1 hE_pos hrho_pos hh_pos, hsum_sc r hr.1, ← sub_div]
    have hnum_le := (weakLoss_num_bounds hr cfg hd1 hp i).2
    have hE_ge : (A0 / 2) * ((k : ℝ) * r) ≤ sepOtherProb (spokePathLaw r q cfg) i :=
      (lt_div_iff₀ hkr_pos).1 hE_gt |>.le
    have hrho_ge : (1 / 2 : ℝ) * ((k : ℝ) * r) ≤ ratioRho (spokePathLaw r q cfg) :=
      (lt_div_iff₀ hkr_pos).1 hrho_gt |>.le
    have hh_ge : (1 / 2 : ℝ) * ((k : ℝ) * r) ^ 4 ≤ scaleH (spokePathLaw r q cfg) :=
      (lt_div_iff₀ hh0_pos).1 hh_gt |>.le
    have hden_ge : ((A0 / 2) * ((k : ℝ) * r)) * ((1 / 2 : ℝ) * ((k : ℝ) * r)) *
        ((1 / 2 : ℝ) * ((k : ℝ) * r) ^ 4) ≤
        sepOtherProb (spokePathLaw r q cfg) i *
        ratioRho (spokePathLaw r q cfg) *
        scaleH (spokePathLaw r q cfg) :=
      mul_le_mul (mul_le_mul hE_ge hrho_ge (by positivity) hE_pos.le) hh_ge
        (by positivity) (by positivity)
    have hr4_le : r ^ 4 ≤ r ^ 2 := pow_le_pow_of_le_one hr.1.le hr.2.le (by norm_num)
    have hnum_le' : (2 ^ k : ℝ) * r * (4 * (((k : ℝ) * r) ^ 4) ^ 2) +
        (2 ^ k : ℝ) * r ^ 3 * (2 * ((k : ℝ) * r) ^ 4) ≤
        ((2 ^ k : ℝ) * 4 * (k : ℝ) ^ 4 + (2 ^ k : ℝ) * 2) * r ^ 3 * ((k : ℝ) * r) ^ 4 := by
      have heq1 : (2 ^ k : ℝ) * r * (4 * (((k : ℝ) * r) ^ 4) ^ 2) =
          (2 ^ k : ℝ) * 4 * (k : ℝ) ^ 4 * (r ^ 4 * r) * ((k : ℝ) * r) ^ 4 := by ring
      rw [heq1]
      have h1 : (2 ^ k : ℝ) * 4 * (k : ℝ) ^ 4 * (r ^ 4 * r) * ((k : ℝ) * r) ^ 4 ≤
          (2 ^ k : ℝ) * 4 * (k : ℝ) ^ 4 * (r ^ 2 * r) * ((k : ℝ) * r) ^ 4 := by gcongr
      linarith only [h1]
    calc _ ≤ (((2 ^ k : ℝ) * 4 * (k : ℝ) ^ 4 + (2 ^ k : ℝ) * 2) * r ^ 3 * ((k : ℝ) * r) ^ 4) /
          (((A0 / 2) * ((k : ℝ) * r)) * ((1 / 2 : ℝ) * ((k : ℝ) * r)) *
            ((1 / 2 : ℝ) * ((k : ℝ) * r) ^ 4)) :=
        div_le_div₀ (by positivity) (hnum_le.trans hnum_le') (by positivity) hden_ge
      _ = C_rem * r := by
        dsimp only [C_rem]
        field_simp [hkpos.ne', hr.1.ne', hA0.ne', hh0_pos.ne']

/-- The neutral loss converges to the ordered mean increment. -/
theorem weakLoss_spokePathLaw_tendsto {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k) (i : Fin 4) :
    Tendsto (fun r => weakLoss (spokePathLaw r q cfg) i) (𝓝[>] 0)
      (𝓝 ((∑ s : Fin k, ∑ t : Fin k, if s < t then cfg.prof i t - cfg.prof i s
          else 0) / (k : ℝ) ^ 2)) := by
  let A0 := witnessScreenMissProd k q cfg.v 0 * witnessScreenMissProd k q cfg.v 1
  obtain ⟨hA0, hpos, hrho_lim, hh_lim, _, hQall_lim⟩ :=
    spokePath_scale_tendsto hq0 hq1 cfg
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hsep_lim := sepOtherProb_div_kr_tendsto hq0 hq1 cfg i
  have hdQ_lim :=
    probeMiss_sub_weakMiss_div_tendsto hq0 hq1 cfg i
  let termM (r : ℝ) (z₁ z₂ : Fin k) : ℝ :=
    if z₁ < z₂ then
      bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
        {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => z₁.val < w.val ∧ w.val ≤ z₂.val),
            sp w = true) ∧
          ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) => z₁.val < w.val ∧ w.val ≤ z₂.val),
            sp w = false} /
        (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg i)
    else 0
  have hsumM_lim : Tendsto (fun r => (∑ z₁ : Fin k, ∑ z₂ : Fin k, termM r z₁ z₂) / (k : ℝ) ^ 2)
      (𝓝[>] 0) (𝓝 ((∑ s : Fin k, ∑ t : Fin k, if s < t then cfg.prof i t - cfg.prof i s else 0) /
          (k : ℝ) ^ 2)) := by
    refine (tendsto_finsetSum Finset.univ fun z₁ _ =>
      tendsto_finsetSum Finset.univ fun z₂ _ => ?_).div_const ((k : ℝ) ^ 2)
    by_cases hlt : z₁ < z₂
    · simp only [termM, hlt, ↓reduceIte]
      exact bernProb_weak_hit_only_mid_tendsto hq0 hq1 cfg i hlt
    · simp only [termM, hlt, ↓reduceIte]; exact tendsto_const_nhds
  have hpref_lim : Tendsto (fun r =>
      ((1 - r) ^ (k - 2) * witnessAllMissProd r q cfg) /
        ((sepOtherProb (spokePathLaw r q cfg) i / ((k : ℝ) * r)) *
         (ratioRho (spokePathLaw r q cfg) / ((k : ℝ) * r))) *
      (((k : ℝ) * r) ^ 4 / scaleH (spokePathLaw r q cfg)))
      (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun r : ℝ => (1 - r) ^ (k - 2)) (𝓝[>] 0) (𝓝 1) := by
      simpa only [sub_zero, one_pow] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hid).pow (k - 2)
    have h2 : Tendsto (fun r => ((1 - r) ^ (k - 2) * witnessAllMissProd r q cfg) /
        ((sepOtherProb (spokePathLaw r q cfg) i / ((k : ℝ) * r)) *
         (ratioRho (spokePathLaw r q cfg) / ((k : ℝ) * r)))) (𝓝[>] 0) (𝓝 1) := by
      have h := (h1.mul hQall_lim).div (hsep_lim.mul hrho_lim) (by positivity)
      rw [one_mul, mul_one, div_self hA0.ne'] at h; exact h
    have h3 : Tendsto (fun r => ((k : ℝ) * r) ^ 4 / scaleH (spokePathLaw r q cfg))
        (𝓝[>] 0) (𝓝 1) := by
      have h := hh_lim.inv₀ one_ne_zero; rw [inv_one] at h
      exact h.congr fun r => by rw [inv_div]
    simpa only [one_mul] using h2.mul h3
  have hmain_sub_lim :=
    weakLoss_main_sub_tendsto hq0 hq1 cfg i
  have hfinal := (hmain_sub_lim.add (hpref_lim.mul hsumM_lim)).sub hdQ_lim
  simp only [zero_add, one_mul, sub_zero] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [spokeOnlyBias_mem_Ico_eventually hq0 hq1 cfg,
    hpos] with r ⟨hr, _, _, _, hp⟩ ⟨hA_pos, hO_pos⟩
  have hE_pos : 0 < sepOtherProb (spokePathLaw r q cfg) i :=
    lt_of_lt_of_le hO_pos (massO_le_sepOtherProb (fun π => by
      rw [spokePathLaw, Network.termLaw]; exact bernProb_nonneg (spokePathBias_isBias hr hp) _) i)
  rw [weakLoss_eq_sub_probeMiss hE_pos]
  have hrho_pos := ratioRho_pos hA_pos hO_pos
  have hh_pos := scaleH_pos hA_pos hO_pos
  dsimp only [termM]
  field_simp [hE_pos.ne', hrho_pos.ne', hh_pos.ne']
  ring

end Percolation.BondChain.Spokes
