/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteStars.PassToContacts
public import Percolation.Undecidability.Pair.SiteStars.FourViewIneq

/-!
# Errors from activating one half

The two directional inequalities and their cross terms bound the external connection changes
caused by a single half of an arm. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteStars

variable {h lL lR N : ℕ} {T V E : Type*}

open Classical in
/-- Four-view active-mark miss bounds `≤ ε^4 / 4` for arm `j`. -/
lemma single_arm_miss_bounds [DecidableEq T]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (ce : ContactExperiment (2 * h) sd.probeL sd.halfRate)
    (hcond : ContactStarCond sd ce ε) (j : Fin h)
    (hne : sd.idxM j ≠ sd.idxH j) :
    let iM := sd.idxM j
    let iH := sd.idxH j
    let pa : sd.probeL := ⟨sd.armRoot j, by
      unfold StarData.armRoot StarData.probeL StarData.extSet; split_ifs <;> simp⟩
    let pb : sd.probeL := ⟨(sd.arm j).endpt, by
      unfold StarData.probeL StarData.extSet; simp [sd.arm_endpt_mem j]⟩
    let pu : sd.probeL := ⟨sd.u j, by unfold StarData.probeL; simp⟩
    fourViewExp ce iM iH (fun z σR WM _ =>
      if ¬(ce.obs z (putTwo z hne σR WM ∅)).snd (.inr iM) (.inl pa) then (1 : ℝ) else 0) ≤
        ε ^ 4 / 4 ∧
    fourViewExp ce iM iH (fun z σR WM _ =>
      if ¬(ce.obs z (putTwo z hne σR WM ∅)).snd (.inr iM) (.inl pu) then (1 : ℝ) else 0) ≤
        ε ^ 4 / 4 ∧
    fourViewExp ce iM iH (fun z σR _ WH =>
      if ¬(ce.obs z (putTwo z hne σR ∅ WH)).snd (.inr iH) (.inl pb) then (1 : ℝ) else 0) ≤
        ε ^ 4 / 4 ∧
    fourViewExp ce iM iH (fun z σR _ WH =>
      if ¬(ce.obs z (putTwo z hne σR ∅ WH)).snd (.inr iH) (.inl pu) then (1 : ℝ) else 0) ≤
        ε ^ 4 / 4 := by
  dsimp only
  set iM := sd.idxM j; set iH := sd.idxH j
  set x := (sd.arm j).rateX; set y := (sd.arm j).rateY
  set pa : sd.probeL := ⟨sd.armRoot j, by
    unfold StarData.armRoot StarData.probeL StarData.extSet; split_ifs <;> simp⟩
  set pb : sd.probeL := ⟨(sd.arm j).endpt, by
    unfold StarData.probeL StarData.extSet; simp [sd.arm_endpt_mem j]⟩
  set pu : sd.probeL := ⟨sd.u j, by unfold StarData.probeL; simp⟩
  have hx_mem : x ∈ Set.Icc (r ^ 2) ((N : ℝ) * r) := (hp.rates_mem j).1
  have hy_mem : y ∈ Set.Icc (r ^ 2) ((N : ℝ) * r) := (hp.rates_mem j).2
  have hx_pos : 0 < x := lt_of_lt_of_le (pow_pos hp.r_pos 2) hx_mem.1
  have hy_pos : 0 < y := lt_of_lt_of_le (pow_pos hp.r_pos 2) hy_mem.1
  have hx_le : x ≤ 1 / 8 := hx_mem.2.trans hp.N_mul_r_le_eighth
  have hy_le : y ≤ 1 / 8 := hy_mem.2.trans hp.N_mul_r_le_eighth
  have htM : 0 < sd.halfRate iM := by simpa only [iM, StarData.halfRate_idxM] using hx_pos
  have htH : 0 < sd.halfRate iH := by simpa only [iH, StarData.halfRate_idxH] using hy_pos
  have hrM : sd.halfRate iM = x := sd.halfRate_idxM j
  have hrH : sd.halfRate iH = y := sd.halfRate_idxH j
  have hxy_ge : r ^ 2 / 2 ≤ x * (1 - y) := by nlinarith only [hx_mem.1, hy_le, sq_nonneg r]
  have hyx_ge : r ^ 2 / 2 ≤ y * (1 - x) := by nlinarith only [hy_mem.1, hx_le, sq_nonneg r]
  have he2_le : 1000 * ε ^ 2 ≤ r ^ 2 := by
    have h1 := hp.mul_N4_eps_le_r_sq
    have hN : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ (by linarith only [hp.N_ge_100])
    have he2 : ε ^ 2 ≤ ε := by simpa only [pow_one] using hp.eps_pow_le (show 1 ≤ 2 by norm_num)
    nlinarith only [h1, hN, he2, hp.eps_pos]
  have h6e6_le_a : 6 * ε ^ 6 ≤ (r ^ 2 / 2) * (ε ^ 4 / 4) := by
    rw [show ε ^ 6 = ε ^ 2 * ε ^ 4 by ring]
    nlinarith only [he2_le, pow_nonneg hp.eps_pos.le 4]
  obtain ⟨hMa_ce, hMu_ce, hHb_ce, hHu_ce⟩ := hcond.1 j
  have hhtM1 : sd.halfRate iM ≤ 1 := hrM ▸ hx_le.trans (by norm_num)
  have hhtH1 : sd.halfRate iH ≤ 1 := hrH ▸ hy_le.trans (by norm_num)
  have hmissM : ∀ l : sd.probeL,
      ce.exp (fun o => if o.fst iM = true ∧ ¬o.snd (.inr iM) (.inl l) then 1 else 0) ≤ 6 * ε ^ 6 →
      fourViewExp ce iM iH (fun z σR WM _ =>
        if ¬(ce.obs z (putTwo z hne σR WM ∅)).snd (.inr iM) (.inl l) then (1 : ℝ) else 0) ≤
          ε ^ 4 / 4 :=
    fun l hce => by
      have h1 := fourViewExp_miss_M_le ce hne htM htH hhtM1 hhtH1 l hce
      rw [hrM, hrH] at h1
      have hnn := fourViewExp_nonneg ce htM.le htH.le (iM := iM) (iH := iH)
        (F := fun z σR WM _ =>
          if ¬(ce.obs z (putTwo z hne σR WM ∅)).snd (.inr iM) (.inl l) then (1 : ℝ) else 0)
        fun _ _ _ _ _ _ => by split_ifs <;> norm_num
      nlinarith only [h1, hxy_ge, h6e6_le_a, hnn, pow_pos hp.r_pos 2]
  have hmissH : ∀ l : sd.probeL,
      ce.exp (fun o => if o.fst iH = true ∧ ¬o.snd (.inr iH) (.inl l) then 1 else 0) ≤ 6 * ε ^ 6 →
      fourViewExp ce iM iH (fun z σR _ WH =>
        if ¬(ce.obs z (putTwo z hne σR ∅ WH)).snd (.inr iH) (.inl l) then (1 : ℝ) else 0) ≤
          ε ^ 4 / 4 :=
    fun l hce => by
      have h1 := fourViewExp_miss_H_le ce hne htM htH hhtM1 hhtH1 l hce
      rw [hrM, hrH] at h1
      have hnn := fourViewExp_nonneg ce htM.le htH.le (iM := iM) (iH := iH)
        (F := fun z σR _ WH =>
          if ¬(ce.obs z (putTwo z hne σR ∅ WH)).snd (.inr iH) (.inl l) then (1 : ℝ) else 0)
        fun _ _ _ _ _ _ => by split_ifs <;> norm_num
      nlinarith only [h1, hyx_ge, h6e6_le_a, hnn, pow_pos hp.r_pos 2]
  exact ⟨hmissM pa hMa_ce, hmissM pu hMu_ce, hmissH pb hHb_ce, hmissH pu hHu_ce⟩

open Classical in
/-- Directional four-view inequalities `(3)` for arm `j` and every `v : sd.extSet`. -/
private lemma single_arm_ineq3 [DecidableEq T]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (ce : ContactExperiment (2 * h) sd.probeL sd.halfRate)
    (hcond : ContactStarCond sd ce ε) (j : Fin h)
    (hne : sd.idxM j ≠ sd.idxH j) (v : sd.extSet) :
    let iM := sd.idxM j
    let iH := sd.idxH j
    let pa : sd.probeL := ⟨sd.armRoot j, by
      unfold StarData.armRoot StarData.probeL StarData.extSet; split_ifs <;> simp⟩
    let pb : sd.probeL := ⟨(sd.arm j).endpt, by
      unfold StarData.probeL StarData.extSet; simp [sd.arm_endpt_mem j]⟩
    let pv : sd.probeL := ⟨v.val, mem_union_left _ v.property⟩
    (fourViewExp ce iM iH (fun z σR WM _ =>
        if (ce.obs z (putTwo z hne σR WM ∅)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0) -
      fourViewExp ce iM iH (fun z σR _ _ =>
        if (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0)) ≤
      (sd.arm j).rateY *
        (fourViewExp ce iM iH (fun z σR _ WH =>
          if (ce.obs z (putTwo z hne σR ∅ WH)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0) -
        fourViewExp ce iM iH (fun z σR _ _ =>
          if (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0)) +
      ε ^ 4 ∧
    (fourViewExp ce iM iH (fun z σR _ WH =>
        if (ce.obs z (putTwo z hne σR ∅ WH)).snd (.inl pb) (.inl pv) then (1 : ℝ) else 0) -
      fourViewExp ce iM iH (fun z σR _ _ =>
        if (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pb) (.inl pv) then (1 : ℝ) else 0)) ≤
      (sd.arm j).rateX *
        (fourViewExp ce iM iH (fun z σR WM _ =>
          if (ce.obs z (putTwo z hne σR WM ∅)).snd (.inl pb) (.inl pv) then (1 : ℝ) else 0) -
        fourViewExp ce iM iH (fun z σR _ _ =>
          if (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pb) (.inl pv) then (1 : ℝ) else 0)) +
      ε ^ 4 := by
  dsimp only
  let iM := sd.idxM j; let iH := sd.idxH j
  set x := (sd.arm j).rateX; set y := (sd.arm j).rateY
  set pa : sd.probeL := ⟨sd.armRoot j, by
    unfold StarData.armRoot StarData.probeL StarData.extSet; split_ifs <;> simp⟩
  set pb : sd.probeL := ⟨(sd.arm j).endpt, by
    unfold StarData.probeL StarData.extSet; simp [sd.arm_endpt_mem j]⟩
  set pu : sd.probeL := ⟨sd.u j, by unfold StarData.probeL; simp⟩
  set pv : sd.probeL := ⟨v.val, mem_union_left _ v.property⟩
  have hx_mem : x ∈ Set.Icc (r ^ 2) ((N : ℝ) * r) := (hp.rates_mem j).1
  have hy_mem : y ∈ Set.Icc (r ^ 2) ((N : ℝ) * r) := (hp.rates_mem j).2
  have hx_pos : 0 < x := lt_of_lt_of_le (pow_pos hp.r_pos 2) hx_mem.1
  have hy_pos : 0 < y := lt_of_lt_of_le (pow_pos hp.r_pos 2) hy_mem.1
  have hx_le : x ≤ 1 / 8 := hx_mem.2.trans hp.N_mul_r_le_eighth
  have hy_le : y ≤ 1 / 8 := hy_mem.2.trans hp.N_mul_r_le_eighth
  have htM : 0 < sd.halfRate iM := by simpa only [iM, StarData.halfRate_idxM] using hx_pos
  have htH : 0 < sd.halfRate iH := by simpa only [iH, StarData.halfRate_idxH] using hy_pos
  have hrM : sd.halfRate iM = x := sd.halfRate_idxM j
  have hrH : sd.halfRate iH = y := sd.halfRate_idxH j
  have h1xy_ge : r ^ 2 / 2 ≤ (1 - x) * x * (1 - y) := by
    have h3 : (7 / 8 : ℝ) * (7 / 8) ≤ (1 - x) * (1 - y) := by nlinarith only [hx_le, hy_le]
    nlinarith only [h3, hx_mem.1, sq_nonneg r]
  have h1yx_ge : r ^ 2 / 2 ≤ (1 - y) * y * (1 - x) := by
    have h3 : (7 / 8 : ℝ) * (7 / 8) ≤ (1 - y) * (1 - x) := by nlinarith only [hx_le, hy_le]
    nlinarith only [h3, hy_mem.1, sq_nonneg r]
  have he2_le : 1000 * ε ^ 2 ≤ r ^ 2 := by
    have h1 := hp.mul_N4_eps_le_r_sq
    have hN : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ (by linarith only [hp.N_ge_100])
    have he2 : ε ^ 2 ≤ ε := by simpa only [pow_one] using hp.eps_pow_le (show 1 ≤ 2 by norm_num)
    nlinarith only [h1, hN, he2, hp.eps_pos]
  have h34e6_le_a : 34 * ε ^ 6 ≤ (r ^ 2 / 2) * ε ^ 4 := by
    rw [show ε ^ 6 = ε ^ 2 * ε ^ 4 by ring]
    nlinarith only [he2_le, pow_nonneg hp.eps_pos.le 4]
  obtain ⟨hMa_ce, hMu_ce, hHb_ce, hHu_ce⟩ := hcond.1 j
  obtain ⟨h1L, h1R⟩ := hcond.2 j v
  have hL := fourView_ineq3_dir ce hne hp.r_pos hp.eps_pos htM htH (hrM ▸ hx_le) (hrH ▸ hy_le)
    (by rwa [hrM, hrH]) h34e6_le_a pa pu pv hMa_ce hMu_ce hHu_ce (by rwa [hrM, hrH])
  rw [hrH] at hL
  have hR := fourView_ineq3_dir ce hne.symm hp.r_pos hp.eps_pos htH htM (hrH ▸ hy_le)
    (hrM ▸ hx_le) (by rwa [hrM, hrH]) h34e6_le_a pb pu pv hHb_ce hHu_ce hMu_ce (by rwa [hrM, hrH])
  dsimp only at hR
  rw [hrM,
    fourViewExp_swap ce hne (fun z σ => if (ce.obs z σ).snd (.inl pb) (.inl pv) then (1 : ℝ) else 0)
      (fun _ _ => ∅) (fun _ _ => ∅),
    fourViewExp_swap ce hne (fun z σ => if (ce.obs z σ).snd (.inl pb) (.inl pv) then (1 : ℝ) else 0)
      (fun _ _ => ∅) (fun _ W => W),
    fourViewExp_swap ce hne (fun z σ => if (ce.obs z σ).snd (.inl pb) (.inl pv) then (1 : ℝ) else 0)
      (fun _ W => W) (fun _ _ => ∅)] at hR
  exact ⟨hL, hR⟩

open Classical in
/-- Per-arm four-view endpoint increments `A10 v - A00 v ≤ 3 ε^4` and
`B01 v - B00 v ≤ 3 ε^4`. -/
lemma single_arm_deltas_le [DecidableEq T]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (ce : ContactExperiment (2 * h) sd.probeL sd.halfRate)
    (hcond : ContactStarCond sd ce ε) (j : Fin h)
    (hne : sd.idxM j ≠ sd.idxH j) :
    let iM := sd.idxM j
    let iH := sd.idxH j
    let pa : sd.probeL := ⟨sd.armRoot j, by
      unfold StarData.armRoot StarData.probeL StarData.extSet; split_ifs <;> simp⟩
    let pb : sd.probeL := ⟨(sd.arm j).endpt, by
      unfold StarData.probeL StarData.extSet; simp [sd.arm_endpt_mem j]⟩
    ∀ v : sd.extSet,
      (fourViewExp ce iM iH (fun z σR WM _ =>
          if (ce.obs z (putTwo z hne σR WM ∅)).snd (.inl pa)
            (.inl ⟨v.val, mem_union_left _ v.property⟩)
          then (1 : ℝ) else 0) -
        fourViewExp ce iM iH (fun z σR _ _ =>
          if (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pa)
            (.inl ⟨v.val, mem_union_left _ v.property⟩)
          then (1 : ℝ) else 0)) ≤ 3 * ε ^ 4 ∧
      (fourViewExp ce iM iH (fun z σR _ WH =>
          if (ce.obs z (putTwo z hne σR ∅ WH)).snd (.inl pb)
            (.inl ⟨v.val, mem_union_left _ v.property⟩)
          then (1 : ℝ) else 0) -
        fourViewExp ce iM iH (fun z σR _ _ =>
          if (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pb)
            (.inl ⟨v.val, mem_union_left _ v.property⟩)
          then (1 : ℝ) else 0)) ≤ 3 * ε ^ 4 := by
  dsimp only
  let iM := sd.idxM j; let iH := sd.idxH j
  set x := (sd.arm j).rateX; set y := (sd.arm j).rateY
  set α := ε ^ 4
  set pa : sd.probeL := ⟨sd.armRoot j, by
    unfold StarData.armRoot StarData.probeL StarData.extSet; split_ifs <;> simp⟩
  set pb : sd.probeL := ⟨(sd.arm j).endpt, by
    unfold StarData.probeL StarData.extSet; simp [sd.arm_endpt_mem j]⟩
  have hx_pos : 0 < x := lt_of_lt_of_le (pow_pos hp.r_pos 2) (hp.rates_mem j).1.1
  have hy_pos : 0 < y := lt_of_lt_of_le (pow_pos hp.r_pos 2) (hp.rates_mem j).2.1
  have hx_le : x ≤ 1 / 8 := (hp.rates_mem j).1.2.trans hp.N_mul_r_le_eighth
  have hy_le : y ≤ 1 / 8 := (hp.rates_mem j).2.2.trans hp.N_mul_r_le_eighth
  have htM : 0 ≤ sd.halfRate iM := (hp.isBias_halfRate iM).1
  have htH : 0 ≤ sd.halfRate iH := (hp.isBias_halfRate iH).1
  obtain ⟨hmissMa, _, hmissHb, _⟩ := single_arm_miss_bounds sd hp ce hcond j hne
  let A00 (v : sd.extSet) : ℝ := fourViewExp ce iM iH fun z σR _ _ =>
    if (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pa) (.inl ⟨v.val, mem_union_left _ v.property⟩)
    then 1 else 0
  let A10 (v : sd.extSet) : ℝ := fourViewExp ce iM iH fun z σR WM _ =>
    if (ce.obs z (putTwo z hne σR WM ∅)).snd (.inl pa) (.inl ⟨v.val, mem_union_left _ v.property⟩)
    then 1 else 0
  let A01 (v : sd.extSet) : ℝ := fourViewExp ce iM iH fun z σR _ WH =>
    if (ce.obs z (putTwo z hne σR ∅ WH)).snd (.inl pa) (.inl ⟨v.val, mem_union_left _ v.property⟩)
    then 1 else 0
  let B00 (v : sd.extSet) : ℝ := fourViewExp ce iM iH fun z σR _ _ =>
    if (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pb) (.inl ⟨v.val, mem_union_left _ v.property⟩)
    then 1 else 0
  let B10 (v : sd.extSet) : ℝ := fourViewExp ce iM iH fun z σR WM _ =>
    if (ce.obs z (putTwo z hne σR WM ∅)).snd (.inl pb) (.inl ⟨v.val, mem_union_left _ v.property⟩)
    then 1 else 0
  let B01 (v : sd.extSet) : ℝ := fourViewExp ce iM iH fun z σR _ WH =>
    if (ce.obs z (putTwo z hne σR ∅ WH)).snd (.inl pb) (.inl ⟨v.val, mem_union_left _ v.property⟩)
    then 1 else 0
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
  have hΔ1A_nn : ∀ v, 0 ≤ A10 v - A00 v := fun v => sub_nonneg.2 <|
    fourViewExp_mono ce htM htH fun z σR WM _ _ _ => by
      by_cases h0 : (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pa)
        (.inl ⟨v.val, mem_union_left _ v.property⟩)
      · simp [h0, (ce.obs_mono z (hc00_10 z σR WM)).2 h0]
      · simp [h0]; split_ifs <;> norm_num
  have hΔ2A_nn : ∀ v, 0 ≤ A01 v - A00 v := fun v => sub_nonneg.2 <|
    fourViewExp_mono ce htM htH fun z σR _ WH _ _ => by
      by_cases h0 : (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pa)
        (.inl ⟨v.val, mem_union_left _ v.property⟩)
      · simp [h0, (ce.obs_mono z (hc00_01 z σR WH)).2 h0]
      · simp [h0]; split_ifs <;> norm_num
  have hΔ2B_nn : ∀ v, 0 ≤ B01 v - B00 v := fun v => sub_nonneg.2 <|
    fourViewExp_mono ce htM htH fun z σR _ WH _ _ => by
      by_cases h0 : (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pb)
        (.inl ⟨v.val, mem_union_left _ v.property⟩)
      · simp [h0, (ce.obs_mono z (hc00_01 z σR WH)).2 h0]
      · simp [h0]; split_ifs <;> norm_num
  have hineq3 : ∀ v : sd.extSet,
      (A10 v - A00 v) ≤ y * (A01 v - A00 v) + α ∧ (B01 v - B00 v) ≤ x * (B10 v - B00 v) + α :=
    fun v => single_arm_ineq3 sd hp ce hcond j hne v
  set ea : sd.extSet :=
    ⟨sd.armRoot j, by unfold StarData.armRoot StarData.extSet; split_ifs <;> simp⟩
  set eb : sd.extSet := ⟨(sd.arm j).endpt, mem_union_left _ (sd.arm_endpt_mem j)⟩
  have hAb_eq : A00 eb = B00 ea ∧ A10 eb = B10 ea ∧ A01 eb = B01 ea :=
    ⟨fourViewExp_congr ce fun z σR _ _ _ _ =>
        if_congr ⟨fun h => (ce.obs z _).snd.symm' h, fun h => (ce.obs z _).snd.symm' h⟩ rfl rfl,
     fourViewExp_congr ce fun z σR WM _ _ _ =>
        if_congr ⟨fun h => (ce.obs z _).snd.symm' h, fun h => (ce.obs z _).snd.symm' h⟩ rfl rfl,
     fourViewExp_congr ce fun z σR _ WH _ _ =>
        if_congr ⟨fun h => (ce.obs z _).snd.symm' h, fun h => (ce.obs z _).snd.symm' h⟩ rfl rfl⟩
  have hΔAb : (A10 eb - A00 eb) ≤ 2 * α ∧ (A01 eb - A00 eb) ≤ 2 * α := by
    have h1 := (hineq3 eb).1; have h2 := (hineq3 ea).2
    rw [← hAb_eq.1, ← hAb_eq.2.1, ← hAb_eq.2.2] at h2
    have hn1 := hΔ1A_nn eb; have hn2 := hΔ2A_nn eb
    exact ⟨by nlinarith only [h1, h2, hn1, hn2, hx_pos, hx_le, hy_pos, hy_le,
        pow_nonneg hp.eps_pos.le 4],
      by nlinarith only [h1, h2, hn1, hn2, hx_pos, hx_le, hy_pos, hy_le,
        pow_nonneg hp.eps_pos.le 4]⟩
  intro v
  obtain ⟨h3L, h3R⟩ := hineq3 v
  have hcM : B10 v - B00 v ≤ (A10 v - A00 v) + 3 * α := by
    have h := fourView_cross_M_le ce hne htM htH pa pb ⟨v.val, mem_union_left _ v.property⟩
    linarith only [h, hmissMa, hΔAb.1, pow_nonneg hp.eps_pos.le 4]
  have hcH : A01 v - A00 v ≤ (B01 v - B00 v) + 3 * α := by
    have h := fourView_cross_H_le ce hne htM htH pa pb ⟨v.val, mem_union_left _ v.property⟩
    linarith only [h, hmissHb, hΔAb.2, pow_nonneg hp.eps_pos.le 4]
  have hnA := hΔ1A_nn v; have hnB := hΔ2B_nn v
  exact ⟨by nlinarith only [h3L, h3R, hcM, hcH, hnA, hnB, hx_pos, hx_le, hy_pos, hy_le,
      pow_nonneg hp.eps_pos.le 4],
    by nlinarith only [h3L, h3R, hcM, hcH, hnA, hnB, hx_pos, hx_le, hy_pos, hy_le,
      pow_nonneg hp.eps_pos.le 4]⟩

end Percolation.SiteStars
