/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteStars.ArmDeltas

/-!
# One-arm merger with a muted prefix

Outside a controlled four-view exceptional event, activating an arm after muting a prefix has
exactly the prescribed merger effect on the exterior partition. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteStars

variable {h lL lR N : ℕ} {T V E : Type*}

/-- Bad four-view event for arm `j` (failure of active-mark hits or single-view preservation). -/
private def singleArmBadEv [DecidableEq T] (sd : StarData h lL lR T)
    (ce : ContactExperiment (2 * h) sd.probeL sd.halfRate) (j : Fin h)
    (hne : sd.idxM j ≠ sd.idxH j) (z : ce.Env)
    (σR : {u : ce.SiteIdx z // u.fst ≠ sd.idxM j ∧ u.fst ≠ sd.idxH j} → Bool)
    (WM : Finset (Fin (ce.numSites z (sd.idxM j))))
    (WH : Finset (Fin (ce.numSites z (sd.idxH j)))) : Prop :=
  let pa : sd.probeL := ⟨sd.armRoot j, by
    unfold StarData.armRoot StarData.probeL StarData.extSet; split_ifs <;> simp⟩
  let pb : sd.probeL := ⟨(sd.arm j).endpt, by
    unfold StarData.probeL StarData.extSet; simp [sd.arm_endpt_mem j]⟩
  let pu : sd.probeL := ⟨sd.u j, by unfold StarData.probeL; simp⟩
  ¬((ce.obs z (putTwo z hne σR WM ∅)).snd (.inr (sd.idxM j)) (.inl pa) ∧
    (ce.obs z (putTwo z hne σR WM ∅)).snd (.inr (sd.idxM j)) (.inl pu) ∧
    (ce.obs z (putTwo z hne σR ∅ WH)).snd (.inr (sd.idxH j)) (.inl pb) ∧
    (ce.obs z (putTwo z hne σR ∅ WH)).snd (.inr (sd.idxH j)) (.inl pu) ∧
    (∀ v : sd.extSet,
      (ce.obs z (putTwo z hne σR WM ∅)).snd (.inl pa) (.inl ⟨v.val, mem_union_left _ v.property⟩) →
      (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pa) (.inl ⟨v.val, mem_union_left _ v.property⟩)) ∧
    (∀ v : sd.extSet,
      (ce.obs z (putTwo z hne σR ∅ WH)).snd (.inl pb) (.inl ⟨v.val, mem_union_left _ v.property⟩) →
      (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pb) (.inl ⟨v.val, mem_union_left _ v.property⟩)))

open Classical in
/-- Union bound `fourViewExp (if singleArmBadEv) ≤ 20 N ε^4`. -/
private lemma single_arm_badEv_le [DecidableEq T]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (ce : ContactExperiment (2 * h) sd.probeL sd.halfRate)
    (hcond : ContactStarCond sd ce ε) (j : Fin h) (hne : sd.idxM j ≠ sd.idxH j) :
    fourViewExp ce (sd.idxM j) (sd.idxH j)
      (fun z σR WM WH => if singleArmBadEv sd ce j hne z σR WM WH then (1 : ℝ) else 0) ≤
      20 * (N : ℝ) * ε ^ 4 := by
  set iM := sd.idxM j; set iH := sd.idxH j
  set pa : sd.probeL := ⟨sd.armRoot j, by
    unfold StarData.armRoot StarData.probeL StarData.extSet; split_ifs <;> simp⟩
  set pb : sd.probeL := ⟨(sd.arm j).endpt, by
    unfold StarData.probeL StarData.extSet; simp [sd.arm_endpt_mem j]⟩
  set pu : sd.probeL := ⟨sd.u j, by unfold StarData.probeL; simp⟩
  have htM : 0 ≤ sd.halfRate iM := (hp.isBias_halfRate iM).1
  have htH : 0 ≤ sd.halfRate iH := (hp.isBias_halfRate iH).1
  obtain ⟨hmissMa, hmissMu, hmissHb, hmissHu⟩ := single_arm_miss_bounds sd hp ce hcond j hne
  have hΔ_bound := single_arm_deltas_le sd hp ce hcond j hne
  have hc00_10 : ∀ (z : ce.Env) (σR : {u : ce.SiteIdx z // u.fst ≠ iM ∧ u.fst ≠ iH} → Bool) WM,
      putTwo z hne σR ∅ ∅ ≤ putTwo z hne σR WM ∅ := fun z σR WM ⟨i, s⟩ => by
    by_cases hi : i = iM
    · subst hi; simp [putTwo_iM]
    · by_cases hiH : i = iH
      · subst hiH; simp [putTwo_iH]
      · simp [putTwo_other z hne _ _ _ i s hi hiH]
  have hc00_01 : ∀ (z : ce.Env) (σR : {u : ce.SiteIdx z // u.fst ≠ iM ∧ u.fst ≠ iH} → Bool) WH,
      putTwo z hne σR ∅ ∅ ≤ putTwo z hne σR ∅ WH := fun z σR WH ⟨i, s⟩ => by
    by_cases hi : i = iH
    · subst hi; simp [putTwo_iH]
    · by_cases hiM : i = iM
      · subst hiM; simp [putTwo_iM]
      · simp [putTwo_other z hne _ _ _ i s hiM hi]
  have hpw : ∀ z σR WM WH,
      (if singleArmBadEv sd ce j hne z σR WM WH then (1 : ℝ) else 0) ≤
      (if ¬(ce.obs z (putTwo z hne σR WM ∅)).snd (.inr iM) (.inl pa) then 1 else 0) +
      (if ¬(ce.obs z (putTwo z hne σR WM ∅)).snd (.inr iM) (.inl pu) then 1 else 0) +
      (if ¬(ce.obs z (putTwo z hne σR ∅ WH)).snd (.inr iH) (.inl pb) then 1 else 0) +
      (if ¬(ce.obs z (putTwo z hne σR ∅ WH)).snd (.inr iH) (.inl pu) then 1 else 0) +
      (∑ v : sd.extSet,
        ((if (ce.obs z (putTwo z hne σR WM ∅)).snd (.inl pa)
          (.inl ⟨v.val, mem_union_left _ v.property⟩)
          then 1 else 0) -
         (if (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pa)
           (.inl ⟨v.val, mem_union_left _ v.property⟩)
          then 1 else 0))) +
      (∑ v : sd.extSet,
        ((if (ce.obs z (putTwo z hne σR ∅ WH)).snd (.inl pb)
          (.inl ⟨v.val, mem_union_left _ v.property⟩)
          then 1 else 0) -
         (if (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pb)
           (.inl ⟨v.val, mem_union_left _ v.property⟩)
          then 1 else 0))) := by
    intro z σR WM WH
    have htA : ∀ v : sd.extSet, (0 : ℝ) ≤
        (if (ce.obs z (putTwo z hne σR WM ∅)).snd (.inl pa)
          (.inl ⟨v.val, mem_union_left _ v.property⟩)
          then 1 else 0) -
        (if (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pa)
          (.inl ⟨v.val, mem_union_left _ v.property⟩)
          then 1 else 0) := fun v => by
      by_cases h0 : (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pa)
        (.inl ⟨v.val, mem_union_left _ v.property⟩)
      · simp [h0, (ce.obs_mono z (hc00_10 z σR WM)).2 h0]
      · simp [h0]; split_ifs <;> norm_num
    have htB : ∀ v : sd.extSet, (0 : ℝ) ≤
        (if (ce.obs z (putTwo z hne σR ∅ WH)).snd (.inl pb)
          (.inl ⟨v.val, mem_union_left _ v.property⟩)
          then 1 else 0) -
        (if (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pb)
          (.inl ⟨v.val, mem_union_left _ v.property⟩)
          then 1 else 0) := fun v => by
      by_cases h0 : (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pb)
        (.inl ⟨v.val, mem_union_left _ v.property⟩)
      · simp [h0, (ce.obs_mono z (hc00_01 z σR WH)).2 h0]
      · simp [h0]; split_ifs <;> norm_num
    have hsA : (0 : ℝ) ≤ ∑ v : sd.extSet, _ := sum_nonneg fun v _ => htA v
    have hsB : (0 : ℝ) ≤ ∑ v : sd.extSet, _ := sum_nonneg fun v _ => htB v
    have h1 : (0 : ℝ) ≤ if ¬(ce.obs z (putTwo z hne σR WM ∅)).snd (.inr iM) (.inl pa)
        then 1 else 0 := by split_ifs <;> norm_num
    have h2 : (0 : ℝ) ≤ if ¬(ce.obs z (putTwo z hne σR WM ∅)).snd (.inr iM) (.inl pu)
        then 1 else 0 := by split_ifs <;> norm_num
    have h3 : (0 : ℝ) ≤ if ¬(ce.obs z (putTwo z hne σR ∅ WH)).snd (.inr iH) (.inl pb)
        then 1 else 0 := by split_ifs <;> norm_num
    have h4 : (0 : ℝ) ≤ if ¬(ce.obs z (putTwo z hne σR ∅ WH)).snd (.inr iH) (.inl pu)
        then 1 else 0 := by split_ifs <;> norm_num
    by_cases hb : singleArmBadEv sd ce j hne z σR WM WH
    · rw [ite_eq_left hb]
      simp only [singleArmBadEv, not_and_or, not_forall, exists_prop] at hb
      rcases hb with c1 | c2 | c3 | c4 | ⟨v, c1, c0⟩ | ⟨v, c1, c0⟩
      · rw [ite_eq_left c1]; linarith only [h2, h3, h4, hsA, hsB]
      · rw [ite_eq_left c2]; linarith only [h1, h3, h4, hsA, hsB]
      · rw [ite_eq_left c3]; linarith only [h1, h2, h4, hsA, hsB]
      · rw [ite_eq_left c4]; linarith only [h1, h2, h3, hsA, hsB]
      · have hv1 := single_le_sum (fun v' _ => htA v') (mem_univ v)
        have hc1 : (ce.obs z (putTwo z hne σR WM ∅)).snd (.inl pa)
            (.inl ⟨v.val, mem_union_left _ v.property⟩) := c1
        have hc0 : ¬(ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pa)
            (.inl ⟨v.val, mem_union_left _ v.property⟩) := c0
        rw [ite_eq_left hc1, ite_eq_right hc0, sub_zero] at hv1
        linarith only [h1, h2, h3, h4, hv1, hsB]
      · have hv1 := single_le_sum (fun v' _ => htB v') (mem_univ v)
        have hc1 : (ce.obs z (putTwo z hne σR ∅ WH)).snd (.inl pb)
            (.inl ⟨v.val, mem_union_left _ v.property⟩) := c1
        have hc0 : ¬(ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pb)
            (.inl ⟨v.val, mem_union_left _ v.property⟩) := c0
        rw [ite_eq_left hc1, ite_eq_right hc0, sub_zero] at hv1
        linarith only [h1, h2, h3, h4, hsA, hv1]
    · rw [ite_eq_right hb]; linarith only [h1, h2, h3, h4, hsA, hsB]
  have hEF := fourViewExp_mono ce htM htH fun z σR WM WH _ _ => hpw z σR WM WH
  simp only [fourViewExp_add, fourViewExp_sum, fourViewExp_sub] at hEF
  have hsA : ∑ v : sd.extSet, (fourViewExp ce iM iH (fun z σR WM _ =>
      if (ce.obs z (putTwo z hne σR WM ∅)).snd (.inl pa) (.inl ⟨v.val, mem_union_left _ v.property⟩)
      then (1 : ℝ) else 0) - fourViewExp ce iM iH (fun z σR _ _ =>
      if (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pa) (.inl ⟨v.val, mem_union_left _ v.property⟩)
      then (1 : ℝ) else 0)) ≤ (sd.extSet.card : ℝ) * (3 * ε ^ 4) :=
    (sum_le_sum fun v _ => (hΔ_bound v).1).trans (by simp)
  have hsB : ∑ v : sd.extSet, (fourViewExp ce iM iH (fun z σR _ WH =>
      if (ce.obs z (putTwo z hne σR ∅ WH)).snd (.inl pb) (.inl ⟨v.val, mem_union_left _ v.property⟩)
      then (1 : ℝ) else 0) - fourViewExp ce iM iH (fun z σR _ _ =>
      if (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pb) (.inl ⟨v.val, mem_union_left _ v.property⟩)
      then (1 : ℝ) else 0)) ≤ (sd.extSet.card : ℝ) * (3 * ε ^ 4) :=
    (sum_le_sum fun v _ => (hΔ_bound v).2).trans (by simp)
  have hcard := hp.extSet_card_le_N
  have hN := hp.N_ge_100
  nlinarith only [hEF, hmissMa, hmissMu, hmissHb, hmissHu, hsA, hsB, hcard, hN,
    pow_nonneg hp.eps_pos.le 4]

open Classical in
/-- Outside `singleArmBadEv`, all four views match `mergedExtConn`. -/
private lemma single_arm_fourView_le_bad [DecidableEq T]
    (sd : StarData h lL lR T) (ce : ContactExperiment (2 * h) sd.probeL sd.halfRate)
    (j : Fin h) (hne : sd.idxM j ≠ sd.idxH j)
    (htM : 0 ≤ sd.halfRate (sd.idxM j)) (htH : 0 ≤ sd.halfRate (sd.idxH j)) :
    let iM := sd.idxM j
    let iH := sd.idxH j
    let extOf (o : PortObs (2 * h) sd.probeL) : Setoid sd.extSet :=
      o.snd.comap fun v : sd.extSet => .inl ⟨v.val, mem_union_left _ v.property⟩
    let err (z : ce.Env) (σ : ce.SiteIdx z → Bool) : ℝ :=
      if extOf (ce.obs z σ) ≠
          mergedExtConn sd (extOf (ce.obs z (fun u =>
            if u.fst = iM ∨ u.fst = iH then false else σ u)))
            (fun k => decide (k = j ∧ (ce.obs z σ).fst iM = true ∧ (ce.obs z σ).fst iH = true))
      then 1 else 0
    let bad := fun z σR WM WH => if singleArmBadEv sd ce j hne z σR WM WH then (1 : ℝ) else 0
    fourViewExp ce iM iH (fun z σR _ _ => err z (putTwo z hne σR ∅ ∅)) ≤
      fourViewExp ce iM iH bad ∧
    fourViewExp ce iM iH (fun z σR WM _ => err z (putTwo z hne σR WM ∅)) ≤
      fourViewExp ce iM iH bad ∧
    fourViewExp ce iM iH (fun z σR _ WH => err z (putTwo z hne σR ∅ WH)) ≤
      fourViewExp ce iM iH bad ∧
    fourViewExp ce iM iH (fun z σR WM WH => err z (putTwo z hne σR WM WH)) ≤
      fourViewExp ce iM iH bad := by
  dsimp only
  let iM := sd.idxM j; let iH := sd.idxH j
  let extOf : PortObs (2 * h) sd.probeL → Setoid sd.extSet :=
    fun o => o.snd.comap fun v : sd.extSet => .inl ⟨v.val, mem_union_left _ v.property⟩
  set pa : sd.probeL := ⟨sd.armRoot j, by
    unfold StarData.armRoot StarData.probeL StarData.extSet; split_ifs <;> simp⟩
  set pb : sd.probeL := ⟨(sd.arm j).endpt, by
    unfold StarData.probeL StarData.extSet; simp [sd.arm_endpt_mem j]⟩
  have hc00_10 : ∀ (z : ce.Env) (σR : {u : ce.SiteIdx z // u.fst ≠ iM ∧ u.fst ≠ iH} → Bool) WM,
      putTwo z hne σR ∅ ∅ ≤ putTwo z hne σR WM ∅ := fun z σR WM ⟨i, s⟩ => by
    by_cases hi : i = sd.idxM j
    · subst hi; simp [putTwo_iM]
    · by_cases hiH : i = sd.idxH j
      · subst hiH; simp [putTwo_iH]
      · simp [putTwo_other z hne _ _ _ i s hi hiH]
  have hc00_01 : ∀ (z : ce.Env) (σR : {u : ce.SiteIdx z // u.fst ≠ iM ∧ u.fst ≠ iH} → Bool) WH,
      putTwo z hne σR ∅ ∅ ≤ putTwo z hne σR ∅ WH := fun z σR WH ⟨i, s⟩ => by
    by_cases hi : i = sd.idxH j
    · subst hi; simp [putTwo_iH]
    · by_cases hiM : i = sd.idxM j
      · subst hiM; simp [putTwo_iM]
      · simp [putTwo_other z hne _ _ _ i s hiM hi]
  have hmute_put : ∀ z σR WM WH,
      (fun u : ce.SiteIdx z =>
        if u.fst = sd.idxM j ∨ u.fst = sd.idxH j then false else putTwo z hne σR WM WH u) =
        putTwo z hne σR ∅ ∅ := fun z σR WM WH => funext fun ⟨i, s⟩ => by
    by_cases hM : i = sd.idxM j
    · subst hM; simp [putTwo_iM]
    · by_cases hH : i = sd.idxH j
      · subst hH; simp [putTwo_iH]
      · simp [putTwo_other z hne _ _ _ i s hM hH, hM, hH]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fourViewExp_mono ce htM htH fun z σR WM WH _ _ => by
      rw [hmute_put z σR ∅ ∅,
        show (fun k => decide (k = j ∧ (ce.obs z (putTwo z hne σR ∅ ∅)).fst (sd.idxM j) = true ∧
          (ce.obs z (putTwo z hne σR ∅ ∅)).fst (sd.idxH j) = true)) = fun _ => false from
          funext fun k => by simp [obs_guard_putTwo_iM], mergedExtConn_false]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]; split_ifs <;> norm_num
  · exact fourViewExp_mono ce htM htH fun z σR WM WH _ _ => by
      rw [hmute_put z σR WM ∅,
        show (fun k => decide (k = j ∧ (ce.obs z (putTwo z hne σR WM ∅)).fst (sd.idxM j) = true ∧
          (ce.obs z (putTwo z hne σR WM ∅)).fst (sd.idxH j) = true)) = fun _ => false from
          funext fun k => by simp [obs_guard_putTwo_iH], mergedExtConn_false]
      by_cases hb : singleArmBadEv sd ce j hne z σR WM WH
      · rw [ite_eq_left hb]; split_ifs <;> norm_num
      · rw [ite_eq_right hb]; unfold singleArmBadEv at hb; push Not at hb
        obtain ⟨hMa, _, _, _, hpresA, _⟩ := hb
        have hEq : extOf (ce.obs z (putTwo z hne σR WM ∅)) =
            extOf (ce.obs z (putTwo z hne σR ∅ ∅)) := by
          ext v₁ v₂; constructor
          · intro hc
            rcases siteConn_single_add_le ce z (σ₀ := putTwo z hne σR ∅ ∅)
              (σ₁ := putTwo z hne σR WM ∅) (i₀ := sd.idxM j) (a := pa)
              (fun ⟨i, s⟩ hu => by
                by_cases hiH : i = sd.idxH j
                · subst hiH; simp [putTwo_iH]
                · simp [putTwo_other z hne _ _ _ i s hu hiH])
              (fun s => by simp [putTwo_iM]) hMa
              (.inl (.inl ⟨v₁.val, mem_union_left _ v₁.property⟩))
              (.inl (.inl ⟨v₂.val, mem_union_left _ v₂.property⟩)) hc with h0 | ⟨h1, h2⟩
            · exact h0
            · exact (ce.obs z (putTwo z hne σR ∅ ∅)).snd.trans'
                ((ce.obs z (putTwo z hne σR ∅ ∅)).snd.symm' (hpresA v₁ ((ce.obs z _).snd.symm' h1)))
                (hpresA v₂ ((ce.obs z _).snd.symm' h2))
          · intro hc; exact (ce.obs_mono z (hc00_10 z σR WM)).2 hc
        dsimp only [extOf] at hEq
        simp [hEq]
  · exact fourViewExp_mono ce htM htH fun z σR WM WH _ _ => by
      rw [hmute_put z σR ∅ WH,
        show (fun k => decide (k = j ∧ (ce.obs z (putTwo z hne σR ∅ WH)).fst (sd.idxM j) = true ∧
          (ce.obs z (putTwo z hne σR ∅ WH)).fst (sd.idxH j) = true)) = fun _ => false from
          funext fun k => by simp [obs_guard_putTwo_iM], mergedExtConn_false]
      by_cases hb : singleArmBadEv sd ce j hne z σR WM WH
      · rw [ite_eq_left hb]; split_ifs <;> norm_num
      · rw [ite_eq_right hb]; unfold singleArmBadEv at hb; push Not at hb
        obtain ⟨_, _, hHb, _, _, hpresB⟩ := hb
        have hEq : extOf (ce.obs z (putTwo z hne σR ∅ WH)) =
            extOf (ce.obs z (putTwo z hne σR ∅ ∅)) := by
          ext v₁ v₂; constructor
          · intro hc
            rcases siteConn_single_add_le ce z (σ₀ := putTwo z hne σR ∅ ∅)
              (σ₁ := putTwo z hne σR ∅ WH) (i₀ := sd.idxH j) (a := pb)
              (fun ⟨i, s⟩ hu => by
                by_cases hiM : i = sd.idxM j
                · subst hiM; simp [putTwo_iM]
                · simp [putTwo_other z hne _ _ _ i s hiM hu])
              (fun s => by simp [putTwo_iH]) hHb
              (.inl (.inl ⟨v₁.val, mem_union_left _ v₁.property⟩))
              (.inl (.inl ⟨v₂.val, mem_union_left _ v₂.property⟩)) hc with h0 | ⟨h1, h2⟩
            · exact h0
            · exact (ce.obs z (putTwo z hne σR ∅ ∅)).snd.trans'
                ((ce.obs z (putTwo z hne σR ∅ ∅)).snd.symm' (hpresB v₁ ((ce.obs z _).snd.symm' h1)))
                (hpresB v₂ ((ce.obs z _).snd.symm' h2))
          · intro hc; exact (ce.obs_mono z (hc00_01 z σR WH)).2 hc
        dsimp only [extOf] at hEq
        simp [hEq]
  · exact fourViewExp_mono ce htM htH fun z σR WM WH hWM hWH => by
      rw [hmute_put z σR WM WH,
        show (fun k => decide (k = j ∧ (ce.obs z (putTwo z hne σR WM WH)).fst (sd.idxM j) = true ∧
          (ce.obs z (putTwo z hne σR WM WH)).fst (sd.idxH j) = true)) = fun k => decide (k = j) from
          funext fun k => by simp [obs_guard_putTwo_iM, obs_guard_putTwo_iH, hWM, hWH]]
      by_cases hb : singleArmBadEv sd ce j hne z σR WM WH
      · rw [ite_eq_left hb]; split_ifs <;> norm_num
      · rw [ite_eq_right hb]; unfold singleArmBadEv at hb; push Not at hb
        obtain ⟨hMa, hMu, hHb, hHu, hpresA, hpresB⟩ := hb
        have hEq := double_view_eq_merged sd ce z j
          (σ00 := putTwo z hne σR ∅ ∅) (σ10 := putTwo z hne σR WM ∅)
          (σ01 := putTwo z hne σR ∅ WH) (σ11 := putTwo z hne σR WM WH)
          (fun s => by simp [putTwo_iM]) (fun s => by simp [putTwo_iH])
          (fun ⟨i, s⟩ hu => by
            by_cases hiH : i = sd.idxH j
            · subst hiH; simp [putTwo_iH]
            · simp [putTwo_other z hne _ _ _ i s hu hiH])
          (fun ⟨i, s⟩ hu => by
            by_cases hiM : i = sd.idxM j
            · subst hiM; simp [putTwo_iM]
            · simp [putTwo_other z hne _ _ _ i s hiM hu])
          (fun s => by simp [putTwo_iM]) (fun s => by simp [putTwo_iH])
          (fun ⟨i, s⟩ h1 h2 => by simp [putTwo_other z hne _ _ _ i s h1 h2])
          hMa hMu hHb hHu hpresA hpresB
        simp [hEq]

open Classical in
/-- **Single-arm merger under muted prefix**:
in a contact experiment `ce` satisfying `ContactStarCond`, for any arm `j` and muted arm set `F`
(`j ∉ F`), conditioned on all half-ports of `F` being off, the single insertions of `M_j` and
`H_j` preserve `sd.extSet` connections and the double insertion performs only the merger of
`armRoot j` and `endpt j`, except on probability at most `20 N ε ^ 4` (over all `(z, σ)` with
`F` muted). -/
theorem stars_single_arm_merger [DecidableEq T]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (ce : ContactExperiment (2 * h) sd.probeL sd.halfRate)
    (hcond : ContactStarCond sd ce ε) (j : Fin h) (F : Finset (Fin h)) (hjF : j ∉ F) :
    let mutSet : Finset (Fin (2 * h)) := armHalfPorts sd F
    let extOf (y : PortObs (2 * h) sd.probeL) : Setoid sd.extSet :=
      y.snd.comap fun v : sd.extSet => .inl ⟨v.val, mem_union_left _ v.property⟩
    ce.envExp (fun z => bernExp (ce.siteBias z) fun σ =>
      if (∀ i ∈ mutSet, (ce.obs z σ).fst i = false) ∧
          extOf (ce.obs z σ) ≠
            mergedExtConn sd (extOf (ce.obs z (fun u =>
              if u.fst = sd.idxM j ∨ u.fst = sd.idxH j then false else σ u)))
              (fun k => decide (k = j ∧ (ce.obs z σ).fst (sd.idxM j) = true ∧
                (ce.obs z σ).fst (sd.idxH j) = true))
      then (1 : ℝ) else 0) ≤ 20 * (N : ℝ) * ε ^ 4 := by
  have _ := hjF
  dsimp only
  set iM := sd.idxM j; set iH := sd.idxH j
  set x := (sd.arm j).rateX; set y := (sd.arm j).rateY
  set extOf : PortObs (2 * h) sd.probeL → Setoid sd.extSet :=
    fun o => o.snd.comap fun v : sd.extSet => .inl ⟨v.val, mem_union_left _ v.property⟩
  have hne : iM ≠ iH := fun hEq => by
    have := congrArg Fin.val hEq; dsimp [iM, iH, StarData.idxM, StarData.idxH] at this; omega
  have hx_pos : 0 < x := lt_of_lt_of_le (pow_pos hp.r_pos 2) (hp.rates_mem j).1.1
  have hy_pos : 0 < y := lt_of_lt_of_le (pow_pos hp.r_pos 2) (hp.rates_mem j).2.1
  have hx_le : x ≤ 1 / 8 := (hp.rates_mem j).1.2.trans hp.N_mul_r_le_eighth
  have hy_le : y ≤ 1 / 8 := (hp.rates_mem j).2.2.trans hp.N_mul_r_le_eighth
  have htM : 0 < sd.halfRate iM := by simpa only [iM, StarData.halfRate_idxM] using hx_pos
  have htH : 0 < sd.halfRate iH := by simpa only [iH, StarData.halfRate_idxH] using hy_pos
  have hdrop :
      ce.envExp (fun z => bernExp (ce.siteBias z) fun σ =>
        if (∀ i ∈ armHalfPorts sd F, (ce.obs z σ).fst i = false) ∧
            extOf (ce.obs z σ) ≠
              mergedExtConn sd (extOf (ce.obs z (fun u =>
                if u.fst = iM ∨ u.fst = iH then false else σ u)))
                (fun k => decide (k = j ∧ (ce.obs z σ).fst iM = true ∧
                  (ce.obs z σ).fst iH = true))
        then (1 : ℝ) else 0) ≤
      ce.envExp (fun z => bernExp (ce.siteBias z) fun σ =>
        if extOf (ce.obs z σ) ≠
            mergedExtConn sd (extOf (ce.obs z (fun u =>
              if u.fst = iM ∨ u.fst = iH then false else σ u)))
              (fun k => decide (k = j ∧ (ce.obs z σ).fst iM = true ∧
                (ce.obs z σ).fst iH = true))
        then (1 : ℝ) else 0) :=
    ce.envExp_mono fun z => bernExp_mono (ce.isBias_siteBias z) fun σ => by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd h1.2 h2
      · exact zero_le_one
      · exact le_rfl
  refine hdrop.trans ?_
  have hbad_le := single_arm_badEv_le sd hp ce hcond j hne
  obtain ⟨h00, h10, h01, h11⟩ := single_arm_fourView_le_bad sd ce j hne htM.le htH.le
  rw [ce_envExp_bernExp_eq_fourView ce hne htM htH, sd.halfRate_idxM j, sd.halfRate_idxH j]
  let bad := fun z σR WM WH => if singleArmBadEv sd ce j hne z σR WM WH then (1 : ℝ) else 0
  have h1x : 0 ≤ 1 - x := by linarith only [hx_le]
  have h1y : 0 ≤ 1 - y := by linarith only [hy_le]
  have m00 := mul_le_mul_of_nonneg_left h00 (mul_nonneg h1x h1y)
  have m10 := mul_le_mul_of_nonneg_left h10 (mul_nonneg hx_pos.le h1y)
  have m01 := mul_le_mul_of_nonneg_left h01 (mul_nonneg h1x hy_pos.le)
  have m11 := mul_le_mul_of_nonneg_left h11 (mul_nonneg hx_pos.le hy_pos.le)
  have hcomb : (1 - x) * (1 - y) * fourViewExp ce iM iH bad +
      x * (1 - y) * fourViewExp ce iM iH bad +
      (1 - x) * y * fourViewExp ce iM iH bad +
      x * y * fourViewExp ce iM iH bad = fourViewExp ce iM iH bad := by ring
  linarith only [m00, m10, m01, m11, hcomb, hbad_le]

end Percolation.SiteStars
