/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.MiddleEvent
public import Percolation.Undecidability.Chain.Witness.Calibration

/-!
# The pair covariance residual

The ordered sum of products of profile differences is the covariance under the
uniform distribution on the cuts. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

private theorem cov_sum_eq_ordered_diff {k : ℕ} (hk : 0 < k) (f g : Fin k → ℝ) :
    (∑ z : Fin k, f z * g z) / (k : ℝ) -
      ((∑ z : Fin k, f z) / (k : ℝ)) * ((∑ z : Fin k, g z) / (k : ℝ)) =
      (∑ s : Fin k, ∑ t : Fin k, if s < t then (f t - f s) * (g t - g s) else 0) / (k : ℝ) ^ 2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have h2ord : 2 * (∑ s : Fin k, ∑ t : Fin k, if s < t then (f t - f s) * (g t - g s) else 0) =
      ∑ s : Fin k, ∑ t : Fin k, (f t - f s) * (g t - g s) := by
    have hsplit : ∀ s t : Fin k, (f t - f s) * (g t - g s) =
        (if s < t then (f t - f s) * (g t - g s) else 0) +
        (if t < s then (f t - f s) * (g t - g s) else 0) := fun s t => by
      rcases lt_trichotomy s t with h | rfl | h
      · have h2 : ¬t < s := not_lt.2 h.le; simp [h, h2]
      · simp
      · have h2 : ¬s < t := not_lt.2 h.le; simp [h, h2]
    rw [Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => hsplit s t]
    simp_rw [Finset.sum_add_distrib]
    have hsymm : (∑ s : Fin k, ∑ t : Fin k, if t < s then (f t - f s) * (g t - g s) else 0) =
        ∑ s : Fin k, ∑ t : Fin k, if s < t then (f t - f s) * (g t - g s) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> ring
    rw [hsymm]; ring
  have hexp : ∑ s : Fin k, ∑ t : Fin k, (f t - f s) * (g t - g s) =
      2 * (k : ℝ) * (∑ z : Fin k, f z * g z) - 2 * (∑ z : Fin k, f z) * (∑ z : Fin k, g z) := by
    have hterm : ∀ s t : Fin k, (f t - f s) * (g t - g s) =
        f t * g t - f t * g s - f s * g t + f s * g s := fun s t => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.mul_sum]
    ring
  have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
  field_simp [hkne]
  linarith only [h2ord, hexp]

private theorem middleRow_pair_twoBreaks_eq {k : ℕ} {r q : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (cfg : SpokeParams k)
    (hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1)
    {i j : Fin 4} (hij : i ≠ j) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => numBreaks b = 2),
      bernWeight (fun _ : Fin k => 1 - r) b *
        bernProb (spokeOnlyBias r q cfg)
          {s | spokePathPart k b (fun p w => s (p, w)) ∈ middleEvent {i, j}} =
      (1 - r) ^ (k - 2) * r ^ 2 * witnessAllMissProd r q cfg *
        (((k : ℝ) * r) ^ 4) ^ 2 *
        ∑ z₁ : Fin k, ∑ z₂ : Fin k,
          if z₁ < z₂ then
            (bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
                {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) =>
                    z₁.val < w.val ∧ w.val ≤ z₂.val), sp w = true) ∧
                  ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) =>
                    z₁.val < w.val ∧ w.val ≤ z₂.val), sp w = false} /
                (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg i)) *
            (bernProb (fun w => spokeOnlyBias r q cfg (weakProbe j, w))
                {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) =>
                    z₁.val < w.val ∧ w.val ≤ z₂.val), sp w = true) ∧
                  ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) =>
                    z₁.val < w.val ∧ w.val ≤ z₂.val), sp w = false} /
                (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg j))
          else 0 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  have hh0_pos : 0 < ((k : ℝ) * r) ^ 4 := pow_pos (mul_pos hkpos hr.1) 4
  let term2 (z₁ z₂ : Fin k) : ℝ :=
    if z₁ < z₂ then
      (bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
          {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) =>
              z₁.val < w.val ∧ w.val ≤ z₂.val), sp w = true) ∧
            ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) =>
              z₁.val < w.val ∧ w.val ≤ z₂.val), sp w = false} /
          (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg i)) *
      (bernProb (fun w => spokeOnlyBias r q cfg (weakProbe j, w))
          {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) =>
              z₁.val < w.val ∧ w.val ≤ z₂.val), sp w = true) ∧
            ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) =>
              z₁.val < w.val ∧ w.val ≤ z₂.val), sp w = false} /
          (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg j))
    else 0
  have hsum_t2 : ∑ z₁ : Fin k, ∑ z₂ : Fin k, term2 z₁ z₂ =
      ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2), term2 p.1 p.2 := by
    rw [← Finset.sum_product', Finset.univ_product_univ]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp' => ?_
    have hnot : ¬p.1 < p.2 := fun h => hp' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    dsimp only [term2]; exact ite_eq_right_iff.2 fun h => absurd h hnot
  change _ = (1 - r) ^ (k - 2) * r ^ 2 * witnessAllMissProd r q cfg *
    (((k : ℝ) * r) ^ 4) ^ 2 * ∑ z₁ : Fin k, ∑ z₂ : Fin k, term2 z₁ z₂
  rw [sum_spine_numBreaks_eq_two, hsum_t2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp' => ?_
  have hlt : p.1 < p.2 := (Finset.mem_filter.1 hp').2
  rw [bernWeight_spine_eq, numBreaks_spineTwoBreaks hlt]
  let P : Fin 6 → (Fin (k + 1) → Bool) → Prop := fun q' sp =>
    if q' = weakProbe i ∨ q' = weakProbe j then
      (∃ w : Fin (k + 1), p.1.val < w.val ∧ w.val ≤ p.2.val ∧ sp w = true) ∧
      ∀ w : Fin (k + 1), ¬(p.1.val < w.val ∧ w.val ≤ p.2.val) → sp w = false
    else ∀ w : Fin (k + 1), sp w = false
  have hset : {s : Fin 6 × Fin (k + 1) → Bool |
      spokePathPart k (spineTwoBreaks p.1 p.2) (fun q' w => s (q', w)) ∈ middleEvent {i, j}} =
      {s | ∀ q' : Fin 6, P q' (fun w => s (q', w))} := by
    ext s; exact spokePath_middleEvent_pair_twoBreaks_iff hlt (fun q' w => s (q', w)) hij
  rw [hset, spoke_block_prob, prod_fin6_split]
  have hsc_eq : ∏ sc : Fin 2,
      bernProb (fun w => spokeOnlyBias r q cfg (screenProbe sc, w))
        {sp | P (screenProbe sc) sp} =
      witnessScreenMissProd k q cfg.v 0 * witnessScreenMissProd k q cfg.v 1 := by
    rw [Fin.prod_univ_two]
    have hsc_one (sc : Fin 2) :
        bernProb (fun w => spokeOnlyBias r q cfg (screenProbe sc, w))
          {sp | P (screenProbe sc) sp} = witnessScreenMissProd k q cfg.v sc := by
      have hne : ¬(screenProbe sc = weakProbe i ∨ screenProbe sc = weakProbe j) := by
        rintro (h | h) <;>
          (have := congrArg Fin.val h; simp [screenProbe, weakProbe] at this; omega)
      have hs : {sp : Fin (k + 1) → Bool | P (screenProbe sc) sp} =
          {sp | ∀ w ∈ (Finset.univ : Finset (Fin (k + 1))), sp w = false} := by
        ext sp; simp [P, hne]
      rw [hs, bernProb_forall_mem_false, witnessScreenMissProd]
      exact Finset.prod_congr rfl fun w _ => spokeOnlyBias_screen_eq r q cfg sc w
    rw [hsc_one 0, hsc_one 1]
  have hweak_fac (q' : Fin 4) :
      bernProb (fun w => spokeOnlyBias r q cfg (weakProbe q', w))
        {sp | P (weakProbe q') sp} =
      witnessWeakMissProd r q cfg q' *
        (if q' = i ∨ q' = j then ((k : ℝ) * r) ^ 4 *
            (bernProb (fun w => spokeOnlyBias r q cfg (weakProbe q', w))
              {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) =>
                  p.1.val < w.val ∧ w.val ≤ p.2.val), sp w = true) ∧
                ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) =>
                  p.1.val < w.val ∧ w.val ≤ p.2.val), sp w = false} /
              (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg q'))
          else 1) := by
    have hQw_pos : 0 < witnessWeakMissProd r q cfg q' :=
      Finset.prod_pos fun w _ => sub_pos.2 (hp (weakProbe q') w).2
    by_cases hq' : q' = i ∨ q' = j
    · have hpw : weakProbe q' = weakProbe i ∨ weakProbe q' = weakProbe j :=
        hq'.imp (congrArg weakProbe) (congrArg weakProbe)
      simp only [hq', ↓reduceIte]
      have hs : {sp : Fin (k + 1) → Bool | P (weakProbe q') sp} =
          {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) =>
              p.1.val < w.val ∧ w.val ≤ p.2.val), sp w = true) ∧
            ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) =>
              p.1.val < w.val ∧ w.val ≤ p.2.val), sp w = false} := by
        ext sp
        simp only [Set.mem_ofPred_eq, P, hpw, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨fun ⟨⟨w, h1, h2, hw⟩, hall⟩ => ⟨⟨w, ⟨h1, h2⟩, hw⟩, hall⟩,
          fun ⟨⟨w, ⟨h1, h2⟩, hw⟩, hall⟩ => ⟨⟨w, h1, h2, hw⟩, hall⟩⟩
      rw [hs, ← mul_assoc, mul_comm (witnessWeakMissProd _ _ _ _),
        mul_div_cancel₀ _ (mul_ne_zero hh0_pos.ne' hQw_pos.ne')]
    · have hpw : ¬(weakProbe q' = weakProbe i ∨ weakProbe q' = weakProbe j) := by
        rintro (h | h)
        · exact hq' (Or.inl (Fin.ext (by have := congrArg Fin.val h; simpa [weakProbe] using this)))
        · exact hq' (Or.inr (Fin.ext (by have := congrArg Fin.val h; simpa [weakProbe] using this)))
      simp only [hq', ↓reduceIte, mul_one]
      have hs : {sp : Fin (k + 1) → Bool | P (weakProbe q') sp} =
          {sp | ∀ w ∈ (Finset.univ : Finset (Fin (k + 1))), sp w = false} := by
        ext sp; simp [P, hpw]
      rw [hs, bernProb_forall_mem_false, witnessWeakMissProd]
  rw [hsc_eq, witnessAllMissProd_eq]
  simp_rw [hweak_fac]
  rw [Finset.prod_mul_distrib]
  let g : Fin 4 → ℝ := fun q' =>
    if q' = i ∨ q' = j then ((k : ℝ) * r) ^ 4 *
        (bernProb (fun w => spokeOnlyBias r q cfg (weakProbe q', w))
          {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) =>
              p.1.val < w.val ∧ w.val ≤ p.2.val), sp w = true) ∧
            ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) =>
              p.1.val < w.val ∧ w.val ≤ p.2.val), sp w = false} /
          (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg q'))
      else 1
  have hg_prod : ∏ q' : Fin 4, g q' = (((k : ℝ) * r) ^ 4) ^ 2 * term2 p.1 p.2 := by
    rw [← Finset.prod_mul_prod_compl ({i, j} : Finset (Fin 4))]
    have hcomp : ∏ q' ∈ ({i, j} : Finset (Fin 4))ᶜ, g q' = 1 :=
      Finset.prod_eq_one fun q' hq' => by
        have hni : ¬(q' = i ∨ q' = j) := by simpa using hq'
        simp [g, hni]
    rw [hcomp, mul_one, Finset.prod_pair hij]
    simp only [g, term2, true_or, or_true, hlt, ↓reduceIte]
    ring
  change (1 - r) ^ (k - 2) * r ^ 2 *
      (((∏ q' : Fin 4, witnessWeakMissProd r q cfg q') * ∏ q' : Fin 4, g q') *
        (witnessScreenMissProd k q cfg.v 0 * witnessScreenMissProd k q cfg.v 1)) = _
  rw [hg_prod]; ring

private theorem middleRow_pair_tail3_tendsto {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k) {i j : Fin 4} (hij : i ≠ j) :
    Tendsto (fun r =>
      (∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => 3 ≤ numBreaks b),
        bernWeight (fun _ : Fin k => 1 - r) b *
          bernProb (spokeOnlyBias r q cfg)
            {s | spokePathPart k b (fun p w => s (p, w)) ∈ middleEvent {i, j}}) /
        (massO (spokePathLaw r q cfg) *
         ratioRho (spokePathLaw r q cfg) *
         scaleH (spokePathLaw r q cfg) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  let A0 := witnessScreenMissProd k q cfg.v 0 * witnessScreenMissProd k q cfg.v 1
  obtain ⟨hA0, hpos, hrho_lim, hh_lim, hmassO_lim, _⟩ :=
    spokePath_scale_tendsto hq0 hq1 cfg
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  let C3 : ℝ := (2 ^ k : ℝ) * 4 / ((A0 / 2) * (1 / 2) * (1 / 2) ^ 2 * (k : ℝ) ^ 2)
  refine squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using hid.const_mul C3)
  · filter_upwards [spokeOnlyBias_mem_Ico_eventually hq0 hq1 cfg,
      hpos] with r ⟨hr, _, _, _, hp⟩ ⟨hA_pos, hO_pos⟩
    have hbias : IsBias (spokeOnlyBias r q cfg) :=
      fun pw => ⟨(hp pw.1 pw.2).1, (hp pw.1 pw.2).2.le⟩
    exact div_nonneg (Finset.sum_nonneg fun b _ => mul_nonneg
      (bernWeight_nonneg (fun _ => ⟨sub_nonneg.mpr hr.2.le, sub_le_self _ hr.1.le⟩) b)
      (bernProb_nonneg hbias _))
      (mul_pos (mul_pos hO_pos (ratioRho_pos hA_pos hO_pos))
        (sq_pos_of_pos (scaleH_pos hA_pos hO_pos))).le
  · filter_upwards [spokeOnlyBias_mem_Ico_eventually hq0 hq1 cfg,
      hpos, hmassO_lim.eventually (Ioi_mem_nhds (half_lt_self hA0)),
      hrho_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hh_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with r ⟨hr, hd1, _, _, hp⟩ ⟨hA_pos, hO_pos⟩ hO_gt hrho_gt hh_gt
    have hbias : IsBias (spokeOnlyBias r q cfg) :=
      fun pw => ⟨(hp pw.1 pw.2).1, (hp pw.1 pw.2).2.le⟩
    have hkr_pos : 0 < (k : ℝ) * r := mul_pos hkpos hr.1
    have hh0_pos : 0 < ((k : ℝ) * r) ^ 4 := pow_pos hkr_pos 4
    have hnum_le : ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => 3 ≤ numBreaks b),
        bernWeight (fun _ : Fin k => 1 - r) b *
          bernProb (spokeOnlyBias r q cfg)
            {s | spokePathPart k b (fun p w => s (p, w)) ∈ middleEvent {i, j}} ≤
        (2 ^ k : ℝ) * r ^ 3 * (2 * ((k : ℝ) * r) ^ 4) ^ 2 := by
      refine sum_spine_tail_le hr.1.le hr.2.le 3 _ (fun b _ => ?_) (by positivity)
      have hreq := required_spokes_le hbias b (middleEvent {i, j})
        {weakProbe i, weakProbe j} (fun π hπ p hp' => by
          have hrel : π (weakIdx i) (weakIdx j) :=
            hπ.1.1 (weakIdx i) (Finset.mem_image_of_mem _ (by simp))
              (weakIdx j) (Finset.mem_image_of_mem _ (by simp))
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
          rcases hp' with rfl | rfl
          · intro hsing; exact hij (weakIdx_injective (hsing (weakIdx j) hrel).symm)
          · intro hsing; exact hij (weakIdx_injective (hsing (weakIdx i) (π.symm hrel))))
      refine hreq.trans ?_
      have hwij : weakProbe i ≠ weakProbe j := fun h => hij (Fin.ext (by
        have := congrArg Fin.val h; simpa [weakProbe] using this))
      rw [Finset.prod_pair hwij, sq]
      have hwsum (q' : Fin 4) : ∑ w : Fin (k + 1),
          spokeOnlyBias r q cfg (weakProbe q', w) ≤ 2 * ((k : ℝ) * r) ^ 4 := by
        simp_rw [spokeOnlyBias_weak_eq]
        rw [← Finset.mul_sum, sum_witnessSpokeWeight cfg.hk, mul_one]
        have hbi : 1 + witnessShiftD (cfg.u ⟨q'.val, by omega⟩) ((k : ℝ) * r) ≤ 2 := by
          linarith only [hd1 q']
        exact (mul_le_mul_of_nonneg_left hbi hh0_pos.le).trans_eq (by ring)
      exact mul_le_mul (hwsum i) (hwsum j)
        (Finset.sum_nonneg fun w _ => (hp (weakProbe j) w).1) (by positivity)
    have hO_ge : (A0 / 2) * ((k : ℝ) * r) ≤ massO (spokePathLaw r q cfg) :=
      (lt_div_iff₀ hkr_pos).1 hO_gt |>.le
    have hrho_ge : (1 / 2 : ℝ) * ((k : ℝ) * r) ≤ ratioRho (spokePathLaw r q cfg) :=
      (lt_div_iff₀ hkr_pos).1 hrho_gt |>.le
    have hh_ge : (1 / 2 : ℝ) * ((k : ℝ) * r) ^ 4 ≤ scaleH (spokePathLaw r q cfg) :=
      (lt_div_iff₀ hh0_pos).1 hh_gt |>.le
    have hden_ge : ((A0 / 2) * ((k : ℝ) * r)) * ((1 / 2 : ℝ) * ((k : ℝ) * r)) *
        ((1 / 2 : ℝ) * ((k : ℝ) * r) ^ 4) ^ 2 ≤
        massO (spokePathLaw r q cfg) *
        ratioRho (spokePathLaw r q cfg) *
        scaleH (spokePathLaw r q cfg) ^ 2 := by
      have hrho_pos := ratioRho_pos hA_pos hO_pos
      have hh_pos := scaleH_pos hA_pos hO_pos
      exact mul_le_mul (mul_le_mul hO_ge hrho_ge (by positivity) hO_pos.le)
        (pow_le_pow_left₀ (by positivity) hh_ge 2) (by positivity) (by positivity)
    have hr0' : 0 < r := hr.1
    have hden_pos : 0 < ((A0 / 2) * ((k : ℝ) * r)) * ((1 / 2 : ℝ) * ((k : ℝ) * r)) *
        ((1 / 2 : ℝ) * ((k : ℝ) * r) ^ 4) ^ 2 := by positivity
    calc _ ≤ ((2 ^ k : ℝ) * r ^ 3 * (2 * ((k : ℝ) * r) ^ 4) ^ 2) /
          (((A0 / 2) * ((k : ℝ) * r)) * ((1 / 2 : ℝ) * ((k : ℝ) * r)) *
            ((1 / 2 : ℝ) * ((k : ℝ) * r) ^ 4) ^ 2) :=
          div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
      _ = C3 * r := by
          dsimp only [C3]
          field_simp [hkpos.ne', hr.1.ne', hA0.ne']
          ring

private theorem middleRow_pair_hpref_lim {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k) :
    Tendsto (fun r =>
      ((1 - r) ^ (k - 2) * witnessAllMissProd r q cfg) /
        ((massO (spokePathLaw r q cfg) / ((k : ℝ) * r)) *
         (ratioRho (spokePathLaw r q cfg) / ((k : ℝ) * r))) *
      (((k : ℝ) * r) ^ 4 / scaleH (spokePathLaw r q cfg)) ^ 2)
      (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨hA0, _, hrho_lim, hh_lim, hmassO_lim, hQall_lim⟩ :=
    spokePath_scale_tendsto hq0 hq1 cfg
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h1 : Tendsto (fun r : ℝ => (1 - r) ^ (k - 2)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_zero, one_pow] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hid).pow (k - 2)
  have h2 : Tendsto (fun r => ((1 - r) ^ (k - 2) * witnessAllMissProd r q cfg) /
      ((massO (spokePathLaw r q cfg) / ((k : ℝ) * r)) *
       (ratioRho (spokePathLaw r q cfg) / ((k : ℝ) * r))))
      (𝓝[>] 0) (𝓝 1) := by
    have h := (h1.mul hQall_lim).div (hmassO_lim.mul hrho_lim) (by positivity)
    rw [one_mul, mul_one, div_self hA0.ne'] at h; exact h
  have h3 : Tendsto (fun r =>
      (((k : ℝ) * r) ^ 4 / scaleH (spokePathLaw r q cfg)) ^ 2)
      (𝓝[>] 0) (𝓝 1) := by
    have h := (hh_lim.inv₀ one_ne_zero).pow 2
    simp only [inv_one, one_pow] at h
    exact h.congr fun r => by rw [inv_div]
  simpa only [one_mul] using h2.mul h3

private theorem middleRow_pair_tendsto {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k) {i j : Fin 4} (hij : i ≠ j) :
    Tendsto (fun r => middleRow (spokePathLaw r q cfg) {i, j}) (𝓝[>] 0)
      (𝓝 ((∑ z₁ : Fin k, ∑ z₂ : Fin k,
        if z₁ < z₂ then (cfg.prof i z₂ - cfg.prof i z₁) * (cfg.prof j z₂ - cfg.prof j z₁) else 0) /
        (k : ℝ) ^ 2)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  obtain ⟨_, hpos, _, _, _, _⟩ :=
    spokePath_scale_tendsto hq0 hq1 cfg
  let term2 (r : ℝ) (z₁ z₂ : Fin k) : ℝ :=
    if z₁ < z₂ then
      (bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
          {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => z₁.val < w.val ∧ w.val ≤ z₂.val),
              sp w = true) ∧
            ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) => z₁.val < w.val ∧ w.val ≤ z₂.val),
              sp w = false} /
          (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg i)) *
      (bernProb (fun w => spokeOnlyBias r q cfg (weakProbe j, w))
          {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => z₁.val < w.val ∧ w.val ≤ z₂.val),
              sp w = true) ∧
            ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) => z₁.val < w.val ∧ w.val ≤ z₂.val),
              sp w = false} /
          (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg j))
    else 0
  have hsum2_lim : Tendsto (fun r => (∑ z₁ : Fin k, ∑ z₂ : Fin k, term2 r z₁ z₂) / (k : ℝ) ^ 2)
      (𝓝[>] 0) (𝓝 ((∑ z₁ : Fin k, ∑ z₂ : Fin k,
        if z₁ < z₂ then (cfg.prof i z₂ - cfg.prof i z₁) * (cfg.prof j z₂ - cfg.prof j z₁) else 0) /
        (k : ℝ) ^ 2)) := by
    refine (tendsto_finsetSum Finset.univ fun z₁ _ =>
      tendsto_finsetSum Finset.univ fun z₂ _ => ?_).div_const ((k : ℝ) ^ 2)
    by_cases hlt : z₁ < z₂
    · simp only [term2, hlt, ↓reduceIte]
      exact (bernProb_weak_hit_only_mid_tendsto hq0 hq1 cfg i
        hlt).mul
        (bernProb_weak_hit_only_mid_tendsto hq0 hq1 cfg j hlt)
    · simp only [term2, hlt, ↓reduceIte]; exact tendsto_const_nhds
  have hpref_lim :=
    middleRow_pair_hpref_lim hq0 hq1 cfg
  let tail3 (r : ℝ) : ℝ :=
    (∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => 3 ≤ numBreaks b),
      bernWeight (fun _ : Fin k => 1 - r) b *
        bernProb (spokeOnlyBias r q cfg)
          {s | spokePathPart k b (fun p w => s (p, w)) ∈ middleEvent {i, j}}) /
      (massO (spokePathLaw r q cfg) *
       ratioRho (spokePathLaw r q cfg) *
       scaleH (spokePathLaw r q cfg) ^ 2)
  have htail_lim : Tendsto tail3 (𝓝[>] 0) (𝓝 0) :=
    middleRow_pair_tail3_tendsto hq0 hq1 cfg hij
  have hcomb := (hpref_lim.mul hsum2_lim).add htail_lim
  simp only [one_mul, add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [spokeOnlyBias_mem_Ico_eventually hq0 hq1 cfg,
    hpos] with r ⟨hr, _, _, _, hp⟩ ⟨hA_pos, hO_pos⟩
  have hrho_pos := ratioRho_pos hA_pos hO_pos
  have hh_pos := scaleH_pos hA_pos hO_pos
  rw [middleRow, Finset.card_pair hij, lawProb_spokePathLaw_eq_sum_spine, sum_univ_split_le1_2_3]
  have hle1 : ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => numBreaks b ≤ 1),
      bernWeight (fun _ : Fin k => 1 - r) b *
        bernProb (spokeOnlyBias r q cfg)
          {s | spokePathPart k b (fun p w => s (p, w)) ∈ middleEvent {i, j}} = 0 :=
    Finset.sum_eq_zero fun b hb => by
      have hnb : numBreaks b ≤ 1 := (Finset.mem_filter.1 hb).2
      have hempty : {s : Fin 6 × Fin (k + 1) → Bool |
          spokePathPart k b (fun p w => s (p, w)) ∈ middleEvent {i, j}} = ∅ := by
        ext s; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hmem
        have hex : spokePathPart k b (fun p w => s (p, w)) ∈
            exactPairEvent (weakProbe i) (weakProbe j) := by
          simpa [exactPairEvent, Finset.image_insert] using hmem.1
        have hwij : weakProbe i ≠ weakProbe j := fun h => hij (Fin.ext (by
          have := congrArg Fin.val h; simpa [weakProbe] using this))
        have := spokePath_exactPair_twoBreaks b (fun p w => s (p, w)) hwij hex
        omega
      rw [hempty, bernProb_empty, mul_zero]
  rw [hle1, zero_add, middleRow_pair_twoBreaks_eq hr cfg hp hij, add_div]
  dsimp only [tail3, term2]
  congr 1
  generalize (∑ z₁ : Fin k, ∑ z₂ : Fin k, if z₁ < z₂ then
      (bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
          {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) =>
              z₁.val < w.val ∧ w.val ≤ z₂.val), sp w = true) ∧
            ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) =>
              z₁.val < w.val ∧ w.val ≤ z₂.val), sp w = false} /
          (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg i)) *
      (bernProb (fun w => spokeOnlyBias r q cfg (weakProbe j, w))
          {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) =>
              z₁.val < w.val ∧ w.val ≤ z₂.val), sp w = true) ∧
            ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) =>
              z₁.val < w.val ∧ w.val ≤ z₂.val), sp w = false} /
          (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg j))
    else 0) = S
  field_simp [hkpos.ne', hr.1.ne', hO_pos.ne', hrho_pos.ne', hh_pos.ne']

/-- The middle-pair reading cancels the limiting covariance of the left readings. -/
theorem pair_cov_spokePathLaw_tendsto {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k) {i j : Fin 4} (hij : i ≠ j) :
    Tendsto (fun r =>
      leftRow (spokePathLaw r q cfg) {i, j} -
        leftRow (spokePathLaw r q cfg) {i} *
          leftRow (spokePathLaw r q cfg) {j} -
        middleRow (spokePathLaw r q cfg) {i, j}) (𝓝[>] 0) (𝓝 0) := by
  have hij_lim := orientedRow_tendsto_limit hq0 hq1 cfg
    (Finset.disjoint_empty_right {i, j})
  have hi_lim := orientedRow_tendsto_limit hq0 hq1 cfg
    (Finset.disjoint_empty_right {i})
  have hj_lim := orientedRow_tendsto_limit hq0 hq1 cfg
    (Finset.disjoint_empty_right {j})
  have hm_lim := middleRow_pair_tendsto hq0 hq1 cfg hij
  simp only [Finset.prod_pair hij, Finset.prod_singleton, Finset.prod_empty, mul_one]
    at hij_lim hi_lim hj_lim
  have hcomb := (hij_lim.sub (hi_lim.mul hj_lim)).sub hm_lim
  rw [cov_sum_eq_ordered_diff cfg.hk (cfg.prof i) (cfg.prof j), sub_self] at hcomb
  exact hcomb

end Percolation.BondChain.Spokes
