/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.ForwardEvent
public import Percolation.Undecidability.Chain.Witness.MiddleEvent

/-!
# Forward screen contribution

The middle interval contributes an independent miss ratio at each screen. The
remaining layers are negligible after normalization. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

private theorem bernProb_screen_hit_only_mid_eq {k : ℕ} {r q : ℝ} (hq0 : 0 < q)
    (cfg : SpokeParams k)
    (sc : Fin 2) {z₁ z₂ : Fin k} :
    let M := Finset.univ.filter fun w : Fin (k + 1) => z₁.val < w.val ∧ w.val ≤ z₂.val
    bernProb (fun w => spokeOnlyBias r q cfg (screenProbe sc, w))
      {sp | (∃ w ∈ M, sp w = true) ∧ ∀ w ∉ M, sp w = false} =
      witnessScreenMissProd k q cfg.v sc * ((q ^ (z₂.val - z₁.val))⁻¹ - 1) := by
  intro M
  rw [hit_only_prob]
  simp_rw [spokeOnlyBias_screen_eq]
  have hM_card : M.card = z₂.val - z₁.val := by
    have heq : M = (Finset.Ioc z₁.val z₂.val).attach.map
        ⟨fun x => ⟨x.val, by have := Finset.mem_Ioc.1 x.property; omega⟩,
          fun x y h => Subtype.ext (congrArg Fin.val h)⟩ := by
      ext w
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
        true_and, Subtype.exists, Finset.mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ => ⟨w.val, ⟨h1, h2⟩, Fin.eta w _⟩, fun ⟨_, ⟨h1, h2⟩, h⟩ => by
          subst h; exact ⟨h1, h2⟩⟩
    rw [heq, Finset.card_map, Finset.card_attach, Nat.card_Ioc]
  have hM_prod : ∏ w ∈ M, witnessScreenMiss (k := k) q cfg.v sc w = q ^ (z₂.val - z₁.val) := by
    calc ∏ w ∈ M, witnessScreenMiss (k := k) q cfg.v sc w
        = ∏ _w ∈ M, q := Finset.prod_congr rfl fun w hw => by
            have hgt : z₁.val < w.val := (Finset.mem_filter.1 hw).2.1
            have h0 : w.val ≠ 0 := by omega
            simp [witnessScreenMiss, h0]
      _ = q ^ (z₂.val - z₁.val) := by rw [Finset.prod_const, hM_card]
  have hsplit : witnessScreenMissProd k q cfg.v sc =
      (∏ w ∈ M, witnessScreenMiss (k := k) q cfg.v sc w) *
      (∏ w ∈ Mᶜ, witnessScreenMiss (k := k) q cfg.v sc w) :=
    (Finset.prod_mul_prod_compl M _).symm
  rw [hM_prod] at hsplit ⊢
  have hqne : q ^ (z₂.val - z₁.val) ≠ 0 := pow_ne_zero _ hq0.ne'
  have hMc : ∏ w ∈ Mᶜ, witnessScreenMiss (k := k) q cfg.v sc w =
      witnessScreenMissProd k q cfg.v sc * (q ^ (z₂.val - z₁.val))⁻¹ := by
    rw [hsplit]; field_simp [hqne]
  rw [hMc]; field_simp [hqne]

private theorem screenForward_empty_twoBreaks_eq {k : ℕ} {r q : ℝ}
    (hq0 : 0 < q)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (cfg : SpokeParams k)
    (hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1) (j : Fin 4) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => numBreaks b = 2),
      bernWeight (fun _ : Fin k => 1 - r) b * bernProb (spokeOnlyBias r q cfg)
        {s | spokePathPart k b (fun p w => s (p, w)) ∈ screenForwardEvent j ∅ ∅} =
      (1 - r) ^ (k - 2) * r ^ 2 * witnessAllMissProd r q cfg *
        ((k : ℝ) * r) ^ 4 * ∑ z₁ : Fin k, ∑ z₂ : Fin k,
          if z₁ < z₂ then
            (bernProb (fun w => spokeOnlyBias r q cfg (weakProbe j, w))
                {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) =>
                    z₁.val < w.val ∧ w.val ≤ z₂.val), sp w = true) ∧
                  ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) =>
                    z₁.val < w.val ∧ w.val ≤ z₂.val), sp w = false} /
                (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg j)) *
              ((q ^ (z₂.val - z₁.val))⁻¹ - 1) ^ 2
          else 0 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  have hh0_pos : 0 < ((k : ℝ) * r) ^ 4 := pow_pos (mul_pos hkpos hr.1) 4
  let termW (z₁ z₂ : Fin k) : ℝ :=
    if z₁ < z₂ then
      (bernProb (fun w => spokeOnlyBias r q cfg (weakProbe j, w))
          {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) =>
              z₁.val < w.val ∧ w.val ≤ z₂.val), sp w = true) ∧
            ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) =>
              z₁.val < w.val ∧ w.val ≤ z₂.val), sp w = false} /
          (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg j)) *
        ((q ^ (z₂.val - z₁.val))⁻¹ - 1) ^ 2
    else 0
  have hsum_tW : ∑ z₁ : Fin k, ∑ z₂ : Fin k, termW z₁ z₂ =
      ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2), termW p.1 p.2 := by
    rw [← Finset.sum_product', Finset.univ_product_univ]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp' => ?_
    have hnot : ¬p.1 < p.2 := fun h => hp' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    dsimp only [termW]; exact ite_eq_right_iff.2 fun h => absurd h hnot
  change _ = (1 - r) ^ (k - 2) * r ^ 2 * witnessAllMissProd r q cfg *
    ((k : ℝ) * r) ^ 4 * ∑ z₁ : Fin k, ∑ z₂ : Fin k, termW z₁ z₂
  rw [sum_spine_numBreaks_eq_two, hsum_tW, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp' => ?_
  have hlt : p.1 < p.2 := (Finset.mem_filter.1 hp').2
  rw [bernWeight_spine_eq, numBreaks_spineTwoBreaks hlt]
  let P : Fin 6 → (Fin (k + 1) → Bool) → Prop := fun q' sp =>
    if q' = weakProbe j ∨ q' = screenProbe 0 ∨ q' = screenProbe 1 then
      (∃ w : Fin (k + 1), p.1.val < w.val ∧ w.val ≤ p.2.val ∧ sp w = true) ∧
      ∀ w : Fin (k + 1), ¬(p.1.val < w.val ∧ w.val ≤ p.2.val) → sp w = false
    else ∀ w : Fin (k + 1), sp w = false
  have hset : {s : Fin 6 × Fin (k + 1) → Bool |
      spokePathPart k (spineTwoBreaks p.1 p.2) (fun q' w => s (q', w)) ∈ screenForwardEvent j ∅ ∅} =
      {s | ∀ q' : Fin 6, P q' (fun w => s (q', w))} := by
    ext s; exact spokePath_screenForward_empty_twoBreaks_iff hlt (fun q' w => s (q', w)) j
  rw [hset, spoke_block_prob, prod_fin6_split]
  have hQw_pos : 0 < witnessWeakMissProd r q cfg j :=
    Finset.prod_pos fun w _ => sub_pos.2 (hp (weakProbe j) w).2
  have hwk : (∏ i : Fin 4, bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
      {sp | P (weakProbe i) sp}) =
      (∏ i : Fin 4, witnessWeakMissProd r q cfg i) * (((k : ℝ) * r) ^ 4 *
        (bernProb (fun w => spokeOnlyBias r q cfg (weakProbe j, w))
          {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) =>
              p.1.val < w.val ∧ w.val ≤ p.2.val), sp w = true) ∧
            ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) =>
              p.1.val < w.val ∧ w.val ≤ p.2.val), sp w = false} /
          (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg j))) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun i => witnessWeakMissProd r q cfg i)
        (Finset.mem_univ j)]
    have hj_eq : bernProb (fun w => spokeOnlyBias r q cfg (weakProbe j, w))
        {sp | P (weakProbe j) sp} =
        witnessWeakMissProd r q cfg j * (((k : ℝ) * r) ^ 4 *
          (bernProb (fun w => spokeOnlyBias r q cfg (weakProbe j, w))
            {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) =>
                p.1.val < w.val ∧ w.val ≤ p.2.val), sp w = true) ∧
              ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) =>
                p.1.val < w.val ∧ w.val ≤ p.2.val), sp w = false} /
            (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg j))) := by
      have hs : {sp : Fin (k + 1) → Bool | P (weakProbe j) sp} =
          {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) =>
              p.1.val < w.val ∧ w.val ≤ p.2.val), sp w = true) ∧
            ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) =>
              p.1.val < w.val ∧ w.val ≤ p.2.val), sp w = false} := by
        ext sp
        simp only [Set.mem_ofPred_eq, P, true_or, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨fun ⟨⟨w, h1, h2, hw⟩, hall⟩ => ⟨⟨w, ⟨h1, h2⟩, hw⟩, hall⟩,
          fun ⟨⟨w, ⟨h1, h2⟩, hw⟩, hall⟩ => ⟨⟨w, h1, h2, hw⟩, hall⟩⟩
      rw [hs, ← mul_assoc, mul_comm (witnessWeakMissProd _ _ _ _),
        mul_div_cancel₀ _ (mul_ne_zero hh0_pos.ne' hQw_pos.ne')]
    have hrest : (∏ i ∈ Finset.univ.erase j,
        bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
          {sp | P (weakProbe i) sp}) =
        ∏ i ∈ Finset.univ.erase j, witnessWeakMissProd r q cfg i :=
      Finset.prod_congr rfl fun i hi => by
        have hne : i ≠ j := (Finset.mem_erase.1 hi).1
        have hnot : ¬(weakProbe i = weakProbe j ∨ weakProbe i = screenProbe 0 ∨
            weakProbe i = screenProbe 1) := by
          rintro (h | h | h)
          · exact hne (Fin.ext (by have := congrArg Fin.val h; simpa [weakProbe] using this))
          · have := congrArg Fin.val h; simp [weakProbe, screenProbe] at this; omega
          · have := congrArg Fin.val h; simp [weakProbe, screenProbe] at this; omega
        have hs : {sp : Fin (k + 1) → Bool | P (weakProbe i) sp} =
            {sp | ∀ w ∈ (Finset.univ : Finset (Fin (k + 1))), sp w = false} := by
              ext sp; simp [P, hnot]
        rw [hs, bernProb_forall_mem_false, witnessWeakMissProd]
    rw [hj_eq, hrest]; ring
  have hsc : (∏ sc : Fin 2, bernProb (fun w =>
      spokeOnlyBias r q cfg (screenProbe sc, w))
      {sp | P (screenProbe sc) sp}) =
      (witnessScreenMissProd k q cfg.v 0 * witnessScreenMissProd k q cfg.v 1) *
        ((q ^ (p.2.val - p.1.val))⁻¹ - 1) ^ 2 := by
    have hsc_one (sc : Fin 2) :
        bernProb (fun w => spokeOnlyBias r q cfg (screenProbe sc, w))
          {sp | P (screenProbe sc) sp} =
        witnessScreenMissProd k q cfg.v sc * ((q ^ (p.2.val - p.1.val))⁻¹ - 1) := by
      have hcond_sc : screenProbe sc = weakProbe j ∨ screenProbe sc = screenProbe 0 ∨
          screenProbe sc = screenProbe 1 := by
        fin_cases sc
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have hs : {sp : Fin (k + 1) → Bool | P (screenProbe sc) sp} =
          {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) =>
              p.1.val < w.val ∧ w.val ≤ p.2.val), sp w = true) ∧
            ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) =>
              p.1.val < w.val ∧ w.val ≤ p.2.val), sp w = false} := by
        ext sp
        simp only [Set.mem_ofPred_eq, P, hcond_sc, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨fun ⟨⟨w, h1, h2, hw⟩, hall⟩ => ⟨⟨w, ⟨h1, h2⟩, hw⟩, hall⟩,
          fun ⟨⟨w, ⟨h1, h2⟩, hw⟩, hall⟩ => ⟨⟨w, h1, h2, hw⟩, hall⟩⟩
      rw [hs]
      exact bernProb_screen_hit_only_mid_eq hq0 cfg sc
    rw [Fin.prod_univ_two, hsc_one 0, hsc_one 1]; ring
  rw [hwk, hsc, witnessAllMissProd_eq]
  simp only [termW, hlt, ↓reduceIte]; ring

private theorem screenForward_empty_tail3_tendsto {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k) (j : Fin 4) :
    Tendsto (fun r =>
      (∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => 3 ≤ numBreaks b),
        bernWeight (fun _ : Fin k => 1 - r) b *
          bernProb (spokeOnlyBias r q cfg)
            {s | spokePathPart k b (fun p w => s (p, w)) ∈ screenForwardEvent j ∅ ∅}) /
        (massO (spokePathLaw r q cfg) *
         ratioRho (spokePathLaw r q cfg) *
         scaleH (spokePathLaw r q cfg))) (𝓝[>] 0) (𝓝 0) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  let A0 := witnessScreenMissProd k q cfg.v 0 * witnessScreenMissProd k q cfg.v 1
  obtain ⟨hA0, hpos, hrho_lim, hh_lim, hmassO_lim, _⟩ :=
    spokePath_scale_tendsto hq0 hq1 cfg
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  let C3 : ℝ := (2 ^ k : ℝ) * 2 / ((A0 / 2) * (1 / 2) * (1 / 2) * (k : ℝ) ^ 2)
  refine squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using hid.const_mul C3)
  · filter_upwards [spokeOnlyBias_mem_Ico_eventually hq0 hq1 cfg,
      hpos] with r ⟨hr, _, _, _, hp⟩ ⟨hA_pos, hO_pos⟩
    have hbias : IsBias (spokeOnlyBias r q cfg) :=
      fun pw => ⟨(hp pw.1 pw.2).1, (hp pw.1 pw.2).2.le⟩
    exact div_nonneg (Finset.sum_nonneg fun b _ => mul_nonneg
      (bernWeight_nonneg (fun _ => ⟨sub_nonneg.mpr hr.2.le, sub_le_self _ hr.1.le⟩) b)
      (bernProb_nonneg hbias _))
      (mul_pos (mul_pos hO_pos (ratioRho_pos hA_pos hO_pos)) (scaleH_pos hA_pos hO_pos)).le
  · filter_upwards [spokeOnlyBias_mem_Ico_eventually hq0 hq1 cfg,
      hpos, hmassO_lim.eventually (Ioi_mem_nhds (half_lt_self hA0)),
      hrho_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hh_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with r ⟨hr, hd1, _, _, hp⟩ ⟨hA_pos, hO_pos⟩ hO_gt hrho_gt hh_gt
    have hbias : IsBias (spokeOnlyBias r q cfg) :=
      fun pw => ⟨(hp pw.1 pw.2).1, (hp pw.1 pw.2).2.le⟩
    have hr0' : 0 < r := hr.1
    have hkr_pos : 0 < (k : ℝ) * r := mul_pos hkpos hr.1
    have hh0_pos : 0 < ((k : ℝ) * r) ^ 4 := pow_pos hkr_pos 4
    have hnum : ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => 3 ≤ numBreaks b),
        bernWeight (fun _ : Fin k => 1 - r) b * bernProb (spokeOnlyBias r q cfg)
          {s | spokePathPart k b (fun p w => s (p, w)) ∈ screenForwardEvent j ∅ ∅} ≤
        (2 ^ k : ℝ) * r ^ 3 * (2 * ((k : ℝ) * r) ^ 4) := by
      refine sum_spine_tail_le hr.1.le hr.2.le 3 _ (fun b _ => ?_) (by positivity)
      have hreq := required_spokes_le hbias b (screenForwardEvent j ∅ ∅) {weakProbe j}
        (fun π hπ p hp' => by
          rw [Finset.mem_singleton] at hp'; subst hp'
          simp only [screenForwardEvent, Finset.disjoint_empty_left, ↓reduceIte,
            Set.mem_ofPred_eq] at hπ
          intro hsing
          have hrel : π (weakIdx j) screenC := hπ.2.1.1 _ (by simp) _ (by simp)
          have hne : screenC ≠ weakIdx j := fun h => by
            have := congrArg Fin.val h; simp [screenC, weakIdx] at this; omega
          exact hne (hsing screenC hrel))
      refine hreq.trans ?_
      rw [Finset.prod_singleton]
      simp_rw [spokeOnlyBias_weak_eq]
      rw [← Finset.mul_sum, sum_witnessSpokeWeight cfg.hk, mul_one]
      have hbj2 : 1 + witnessShiftD (cfg.u ⟨j.val, by omega⟩) ((k : ℝ) * r) ≤ 2 := by
        linarith only [hd1 j]
      exact (mul_le_mul_of_nonneg_left hbj2 hh0_pos.le).trans_eq (by ring)
    have hO_ge : (A0 / 2) * ((k : ℝ) * r) ≤ massO (spokePathLaw r q cfg) :=
      (lt_div_iff₀ hkr_pos).1 hO_gt |>.le
    have hrho_ge : (1 / 2 : ℝ) * ((k : ℝ) * r) ≤ ratioRho (spokePathLaw r q cfg) :=
      (lt_div_iff₀ hkr_pos).1 hrho_gt |>.le
    have hh_ge : (1 / 2 : ℝ) * ((k : ℝ) * r) ^ 4 ≤ scaleH (spokePathLaw r q cfg) :=
      (lt_div_iff₀ hh0_pos).1 hh_gt |>.le
    have hden_ge : ((A0 / 2) * ((k : ℝ) * r)) * ((1 / 2 : ℝ) * ((k : ℝ) * r)) *
        ((1 / 2 : ℝ) * ((k : ℝ) * r) ^ 4) ≤
        massO (spokePathLaw r q cfg) *
        ratioRho (spokePathLaw r q cfg) *
        scaleH (spokePathLaw r q cfg) :=
      mul_le_mul (mul_le_mul hO_ge hrho_ge (by positivity) hO_pos.le) hh_ge
        (by positivity) (mul_nonneg hO_pos.le (ratioRho_pos hA_pos hO_pos).le)
    calc _ ≤ ((2 ^ k : ℝ) * r ^ 3 * (2 * ((k : ℝ) * r) ^ 4)) /
          (((A0 / 2) * ((k : ℝ) * r)) * ((1 / 2 : ℝ) * ((k : ℝ) * r)) *
            ((1 / 2 : ℝ) * ((k : ℝ) * r) ^ 4)) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden_ge
      _ = C3 * r := by dsimp only [C3]; field_simp [hkpos.ne', hr.1.ne', hA0.ne', hh0_pos.ne']

/-- The forward triple limit weights each profile increment by two screen odds. -/
theorem screenForward_empty_tendsto {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k) (j : Fin 4) :
    Tendsto (fun r => screenForward (spokePathLaw r q cfg) j ∅ ∅) (𝓝[>] 0)
      (𝓝 ((∑ z₁ : Fin k, ∑ z₂ : Fin k,
        if z₁ < z₂ then (cfg.prof j z₂ - cfg.prof j z₁) * ((q ^ (z₂.val - z₁.val))⁻¹ - 1) ^ 2
            else 0) /
        (k : ℝ) ^ 2)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  let A0 := witnessScreenMissProd k q cfg.v 0 * witnessScreenMissProd k q cfg.v 1
  obtain ⟨hA0, hpos, hrho_lim, hh_lim, hmassO_lim, hQall_lim⟩ :=
    spokePath_scale_tendsto hq0 hq1 cfg
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  let termW (r : ℝ) (z₁ z₂ : Fin k) : ℝ :=
    if z₁ < z₂ then
      (bernProb (fun w => spokeOnlyBias r q cfg (weakProbe j, w))
          {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => z₁.val < w.val ∧ w.val ≤ z₂.val),
              sp w = true) ∧
            ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) => z₁.val < w.val ∧ w.val ≤ z₂.val),
              sp w = false} /
          (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg j)) *
        ((q ^ (z₂.val - z₁.val))⁻¹ - 1) ^ 2
    else 0
  have hsumW_lim : Tendsto (fun r => (∑ z₁ : Fin k, ∑ z₂ : Fin k, termW r z₁ z₂) / (k : ℝ) ^ 2)
      (𝓝[>] 0) (𝓝 ((∑ z₁ : Fin k, ∑ z₂ : Fin k,
        if z₁ < z₂ then (cfg.prof j z₂ - cfg.prof j z₁) * ((q ^ (z₂.val - z₁.val))⁻¹ - 1) ^ 2
            else 0) /
        (k : ℝ) ^ 2)) := by
    refine (tendsto_finsetSum Finset.univ fun z₁ _ =>
      tendsto_finsetSum Finset.univ fun z₂ _ => ?_).div_const ((k : ℝ) ^ 2)
    by_cases hlt : z₁ < z₂
    · simp only [termW, hlt, ↓reduceIte]
      exact (bernProb_weak_hit_only_mid_tendsto hq0 hq1 cfg j
        hlt).mul_const _
    · simp only [termW, hlt, ↓reduceIte]; exact tendsto_const_nhds
  have hpref_lim : Tendsto (fun r =>
      ((1 - r) ^ (k - 2) * witnessAllMissProd r q cfg) /
        ((massO (spokePathLaw r q cfg) / ((k : ℝ) * r)) *
         (ratioRho (spokePathLaw r q cfg) / ((k : ℝ) * r))) *
      (((k : ℝ) * r) ^ 4 / scaleH (spokePathLaw r q cfg))) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun r : ℝ => (1 - r) ^ (k - 2)) (𝓝[>] 0) (𝓝 1) := by
      simpa only [sub_zero, one_pow] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hid).pow (k - 2)
    have h2 : Tendsto (fun r => ((1 - r) ^ (k - 2) * witnessAllMissProd r q cfg) /
        ((massO (spokePathLaw r q cfg) / ((k : ℝ) * r)) *
         (ratioRho (spokePathLaw r q cfg) / ((k : ℝ) * r)))) (𝓝[>] 0) (𝓝 1) := by
      have h := (h1.mul hQall_lim).div (hmassO_lim.mul hrho_lim) (by positivity)
      rw [one_mul, mul_one, div_self hA0.ne'] at h; exact h
    have h3 : Tendsto (fun r => ((k : ℝ) * r) ^ 4 / scaleH (spokePathLaw r q cfg))
        (𝓝[>] 0) (𝓝 1) := by
      have h := hh_lim.inv₀ one_ne_zero; rw [inv_one] at h
      exact h.congr fun r => by rw [inv_div]
    simpa only [one_mul] using h2.mul h3
  let tail3 (r : ℝ) : ℝ :=
    (∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => 3 ≤ numBreaks b),
      bernWeight (fun _ : Fin k => 1 - r) b *
        bernProb (spokeOnlyBias r q cfg)
          {s | spokePathPart k b (fun p w => s (p, w)) ∈ screenForwardEvent j ∅ ∅}) /
      (massO (spokePathLaw r q cfg) *
       ratioRho (spokePathLaw r q cfg) *
       scaleH (spokePathLaw r q cfg))
  have htail : Tendsto tail3 (𝓝[>] 0) (𝓝 0) :=
    screenForward_empty_tail3_tendsto hq0 hq1 cfg j
  have hcomb := (hpref_lim.mul hsumW_lim).add htail
  simp only [one_mul, add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [spokeOnlyBias_mem_Ico_eventually hq0 hq1 cfg,
    hpos] with r ⟨hr, _, _, _, hp⟩ ⟨hA_pos, hO_pos⟩
  have hrho_pos := ratioRho_pos hA_pos hO_pos
  have hh_pos := scaleH_pos hA_pos hO_pos
  rw [screenForward, Finset.card_empty, zero_add, zero_add, pow_one,
    lawProb_spokePathLaw_eq_sum_spine, sum_univ_split_le1_2_3]
  have hle1 : ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => numBreaks b ≤ 1),
      bernWeight (fun _ : Fin k => 1 - r) b * bernProb (spokeOnlyBias r q cfg)
        {s | spokePathPart k b (fun p w => s (p, w)) ∈ screenForwardEvent j ∅ ∅} = 0 :=
    Finset.sum_eq_zero fun b hb => by
      have hnb := (Finset.mem_filter.1 hb).2
      have hempty : {s : Fin 6 × Fin (k + 1) → Bool |
          spokePathPart k b (fun p w => s (p, w)) ∈ screenForwardEvent j ∅ ∅} = ∅ := by
        ext s; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hmem; have := spokePath_screenForward_twoBreaks b (fun p w => s (p, w)) j hmem; omega
      rw [hempty, bernProb_empty, mul_zero]
  rw [hle1, zero_add, screenForward_empty_twoBreaks_eq hq0 hr cfg hp j, add_div]
  dsimp only [tail3, termW]; congr 1
  generalize (∑ z₁ : Fin k, ∑ z₂ : Fin k, if z₁ < z₂ then
      (bernProb (fun w => spokeOnlyBias r q cfg (weakProbe j, w))
          {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) =>
              z₁.val < w.val ∧ w.val ≤ z₂.val), sp w = true) ∧
            ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) =>
              z₁.val < w.val ∧ w.val ≤ z₂.val), sp w = false} /
          (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg j)) *
        ((q ^ (z₂.val - z₁.val))⁻¹ - 1) ^ 2
    else 0) = S
  field_simp [hkpos.ne', hr.1.ne', hO_pos.ne', hrho_pos.ne', hh_pos.ne']

end Percolation.BondChain.Spokes
