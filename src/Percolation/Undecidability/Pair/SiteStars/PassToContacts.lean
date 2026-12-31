/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteStars.MonitorSets

/-!
# Passing the star tests to contacts

The contact approximation is adjusted to the nominal half-rates. The resulting experiment
retains the directional arm tests and the bounds on missed endpoints. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteStars

section

variable {h lL lR : ℕ} {T : Type*} [DecidableEq T]

open Classical in
/-- Per-arm residual conditions in a contact experiment
`ce : ContactExperiment (2 * h) sd.probeL sd.halfRate`: active marks meet both intended ends up to
`6 ε^6` and `(1)` holds in both directions up to `10 ε^6`. -/
def ContactStarCond (sd : StarData h lL lR T)
    (ce : ContactExperiment (2 * h) sd.probeL sd.halfRate) (ε : ℝ) : Prop :=
  (∀ j : Fin h,
    ce.exp (fun y => if y.fst (sd.idxM j) = true ∧
        ¬y.snd (.inr (sd.idxM j)) (.inl ⟨sd.armRoot j, by
          unfold StarData.armRoot StarData.probeL StarData.extSet; split_ifs <;> simp⟩)
        then 1 else 0) ≤ 6 * ε ^ 6 ∧
    ce.exp (fun y => if y.fst (sd.idxM j) = true ∧
        ¬y.snd (.inr (sd.idxM j)) (.inl ⟨sd.u j, by unfold StarData.probeL; simp⟩)
        then 1 else 0) ≤ 6 * ε ^ 6 ∧
    ce.exp (fun y => if y.fst (sd.idxH j) = true ∧
        ¬y.snd (.inr (sd.idxH j)) (.inl ⟨(sd.arm j).endpt, by
          unfold StarData.probeL StarData.extSet; simp [sd.arm_endpt_mem j]⟩)
        then 1 else 0) ≤ 6 * ε ^ 6 ∧
    ce.exp (fun y => if y.fst (sd.idxH j) = true ∧
        ¬y.snd (.inr (sd.idxH j)) (.inl ⟨sd.u j, by unfold StarData.probeL; simp⟩)
        then 1 else 0) ≤ 6 * ε ^ 6) ∧
  (∀ j : Fin h, ∀ v : sd.extSet,
    let pv : sd.probeL := ⟨v.val, mem_union_left _ v.property⟩
    let pu : sd.probeL := ⟨sd.u j, by unfold StarData.probeL; simp⟩
    let pa : sd.probeL := ⟨sd.armRoot j, by
      unfold StarData.armRoot StarData.probeL StarData.extSet; split_ifs <;> simp⟩
    let pb : sd.probeL := ⟨(sd.arm j).endpt, by
      unfold StarData.probeL StarData.extSet; simp [sd.arm_endpt_mem j]⟩
    |(1 - (sd.arm j).rateX) *
        (ce.exp (fun y => if y.snd (.inl pu) (.inl pv) then 1 else 0) -
          ce.exp (fun y => if y.snd (.inr (sd.idxH j)) (.inl pv) then 1 else 0)) -
      (sd.arm j).rateX * (1 - (sd.arm j).rateY) *
        (ce.exp (fun y => if y.snd (.inl pa) (.inl pv) then 1 else 0) -
          ce.exp (fun y => if y.snd (.inr (sd.idxM j)) (.inl pv) then 1 else 0))| ≤ 10 * ε ^ 6 ∧
    |(1 - (sd.arm j).rateY) *
        (ce.exp (fun y => if y.snd (.inl pu) (.inl pv) then 1 else 0) -
          ce.exp (fun y => if y.snd (.inr (sd.idxM j)) (.inl pv) then 1 else 0)) -
      (sd.arm j).rateY * (1 - (sd.arm j).rateX) *
        (ce.exp (fun y => if y.snd (.inl pb) (.inl pv) then 1 else 0) -
          ce.exp (fun y => if y.snd (.inr (sd.idxH j)) (.inl pv) then 1 else 0))| ≤ 10 * ε ^ 6)

end

variable {h lL lR N : ℕ} {T V E : Type*}

/-- Derive the four families of `MonitorTest` bounds from `StarPairTests`. -/
private lemma star_monitor_tests [Finite T] [DecidableEq T] [Fintype E] [DecidableEq E]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (G : Network V E) (f : T → V) {p : E → ℝ} (hp_bias : IsBias p)
    (htests : sd.StarPairTests hp.h_pos (G.termLaw f p) ε) :
    let μ := G.termLaw f p
    (∀ i : Fin (2 * h),
      MonitorTest μ (sd.halfB i) (sd.halfA i) (sd.halfZ i) sd.nonMonSet (4 * ε ^ 60)) ∧
    MonitorTest μ sd.U (sd.AM ⟨0, hp.h_pos⟩) sd.w sd.nonMonSet (4 * ε ^ 60) ∧
    (∀ a : Fin lL, MonitorTest μ (sd.tagL a) sd.c (sd.monL a) sd.nonMonSet (4 * ε ^ 60)) ∧
    (∀ b : Fin lR, MonitorTest μ (sd.tagR b) sd.d (sd.monR b) sd.nonMonSet (4 * ε ^ 60)) := by
  dsimp only
  set μ := G.termLaw f p
  have hε_small : ε ≤ 1 / 1000000 := by
    have := hp.eps_le_r.trans hp.r_le_inv_million; norm_num at this ⊢; linarith only [this]
  have hN4r : (N : ℝ) ^ 4 * r ≤ 1 / 1000000 := by linarith only [hp.mul_N4_r_le]
  have hε60_small : ε ^ 60 ≤ 1 / 16 := by
    have h1 : ε ^ 60 ≤ ε := by simpa only [pow_one] using hp.eps_pow_le (show 1 ≤ 60 by norm_num)
    linarith only [h1, hε_small]
  have hε40_small : ε ^ 40 ≤ 1 / 16 := by
    have h1 : ε ^ 40 ≤ ε := by simpa only [pow_one] using hp.eps_pow_le (show 1 ≤ 40 by norm_num)
    linarith only [h1, hε_small]
  have hε6_small : ε ^ 6 ≤ 1 / 16 := by
    have h1 : ε ^ 6 ≤ ε := by simpa only [pow_one] using hp.eps_pow_le (show 1 ≤ 6 by norm_num)
    linarith only [h1, hε_small]
  have hAv : ∀ x : T, ∀ v ∈ sd.nonMonSet, connProb μ x v ∈ Set.Icc (0 : ℝ) 1 :=
    fun x v _ => connProb_termLaw_mem G f hp_bias x v
  have hsum_le : ∀ S : Finset (Fin h), ∑ j ∈ S, (sd.arm j).rateX ≤ 1 / 8 := fun S => by
    calc ∑ j ∈ S, (sd.arm j).rateX
        ≤ ∑ _j : Fin h, ((N : ℝ) * r) :=
          (sum_le_univ_sum_of_nonneg fun j => (sq_nonneg r).trans (hp.rates_mem j).1.1).trans
            (sum_le_sum fun j _ => (hp.rates_mem j).1.2)
      _ = (h : ℝ) * ((N : ℝ) * r) := by simp
      _ ≤ (N : ℝ) ^ 2 * r := by
          have hhN : (h : ℝ) ≤ N := by linarith only [hp.nine_h_le_N]
          have h1' := mul_le_mul_of_nonneg_right hhN (mul_nonneg (Nat.cast_nonneg N) hp.r_pos.le)
          linarith only [h1']
      _ ≤ 1 / 8 := by
          have hN1 : (1 : ℝ) ≤ N := by linarith only [hp.N_ge_100]
          have hN2 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := by
            have hsq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
            nlinarith only [hsq, sq_nonneg (N : ℝ)]
          have := mul_le_mul_of_nonneg_right hN2 hp.r_pos.le
          linarith only [this, hN4r]
  refine ⟨fun i => ?_, ?_, fun a => ?_, fun b => ?_⟩
  · have hBA_le : connProb μ (sd.halfB i) (sd.halfA i) ≤ 1 / 4 := by
      have h1 := (abs_le.1 (htests.cal_triple i).1).2
      have h2 := hp.halfRate_le_eighth i
      linarith only [h1, h2, hε40_small]
    exact monitorTest_of_monitorResAt hp.eps_pos hε60_small
      (connProb_termLaw_mem G f hp_bias _ _).1 hBA_le (hAv _) (htests.mon_half i)
  · have hm : 0 < 2 * h := by have := hp.h_pos; omega
    have hA0 : sd.halfA ⟨0, hm⟩ = sd.AM ⟨0, hp.h_pos⟩ := by simp [StarData.halfA, hp.h_pos]
    have hUA_le : connProb μ sd.U (sd.AM ⟨0, hp.h_pos⟩) ≤ 1 / 4 := by
      have h1 := (abs_le.1 (htests.cal_triple ⟨0, hm⟩).2.2.2.1).2
      rw [hA0] at h1
      have he10 : ε ^ 10 ≤ 1 / 16 := by
        have h2 : ε ^ 10 ≤ ε := by
          simpa only [pow_one] using hp.eps_pow_le (show 1 ≤ 10 by norm_num)
        linarith only [h2, hε_small]
      linarith only [h1, he10, hε40_small]
    exact monitorTest_of_monitorResAt hp.eps_pos hε60_small
      (connProb_termLaw_mem G f hp_bias _ _).1 hUA_le (hAv _) htests.mon_switch
  · have hTc_le : connProb μ (sd.tagL a) sd.c ≤ 1 / 4 := by
      have h1 := (abs_le.1 (htests.tagL_tests a).1).2
      have hprod : 1 - ∑ j ∈ sd.setL a, (sd.arm j).rateX ≤
          ∏ j ∈ sd.setL a, (1 - (sd.arm j).rateX) :=
        prod_one_sub_ge_one_sub_sum (sd.setL a) (fun j => (sd.arm j).rateX)
          (fun j _ => (sq_nonneg r).trans (hp.rates_mem j).1.1)
          (fun j _ => (hp.rates_mem j).1.2.trans (hp.N_mul_r_le_eighth.trans (by norm_num)))
      linarith only [h1, hprod, hsum_le (sd.setL a), hε6_small]
    exact monitorTest_of_monitorResAt hp.eps_pos hε60_small
      (connProb_termLaw_mem G f hp_bias _ _).1 hTc_le (hAv _) (htests.mon_tagL a)
  · have hTd_le : connProb μ (sd.tagR b) sd.d ≤ 1 / 4 := by
      have h1 := (abs_le.1 (htests.tagR_tests b).1).2
      have hprod : 1 - ∑ j ∈ sd.setR b, (sd.arm j).rateX ≤
          ∏ j ∈ sd.setR b, (1 - (sd.arm j).rateX) :=
        prod_one_sub_ge_one_sub_sum (sd.setR b) (fun j => (sd.arm j).rateX)
          (fun j _ => (sq_nonneg r).trans (hp.rates_mem j).1.1)
          (fun j _ => (hp.rates_mem j).1.2.trans (hp.N_mul_r_le_eighth.trans (by norm_num)))
      linarith only [h1, hprod, hsum_le (sd.setR b), hε6_small]
    exact monitorTest_of_monitorResAt hp.eps_pos hε60_small
      (connProb_termLaw_mem G f hp_bias _ _).1 hTd_le (hAv _) (htests.mon_tagR b)

/-- Parameter inequalities required by `exists_contactExperiment_of_pairTests`. -/
private lemma star_contact_exp_param_bounds [Finite T] [DecidableEq T]
    [Fintype E] [DecidableEq E]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (G : Network V E) (f : T → V) {p : E → ℝ}
    (htests : sd.StarPairTests hp.h_pos (G.termLaw f p) ε) :
    let μ := G.termLaw f p
    let pm := sd.toPortMonitorData
    let hm : 0 < 2 * h := by have := hp.h_pos; omega
    ∑ i : Fin (2 * h), connProb μ (pm.B i) (pm.A i) ≤ 1 / 16 ∧
    10 * ε ^ 40 ≤ connProb μ pm.U (pm.A ⟨0, hm⟩) * (ε ^ 7) ^ 4 /
      (40 * ((4 * (2 * h) + 2 + pm.L.card : ℕ) : ℝ) ^ 2) := by
  dsimp only
  set μ := G.termLaw f p
  set pm := sd.toPortMonitorData
  have hm : 0 < 2 * h := by have := hp.h_pos; omega
  have hε_small : ε ≤ 1 / 1000000 := by
    have := hp.eps_le_r.trans hp.r_le_inv_million; norm_num at this ⊢; linarith only [this]
  have hN4r : (N : ℝ) ^ 4 * r ≤ 1 / 1000000 := by linarith only [hp.mul_N4_r_le]
  have hN4e : (N : ℝ) ^ 4 * ε ≤ 1 / 1000000 := by linarith only [hp.mul_N4_eps_le]
  have hN1 : (1 : ℝ) ≤ N := by linarith only [hp.N_ge_100]
  have hN2 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := by
    have hsq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
    nlinarith only [hsq, sq_nonneg (N : ℝ)]
  refine ⟨?_, ?_⟩
  · have h1 : ∀ i : Fin (2 * h), connProb μ (pm.B i) (pm.A i) ≤ (N : ℝ) * r + ε ^ 40 := fun i => by
      have hc : connProb μ (pm.B i) (pm.A i) - sd.halfRate i ≤ ε ^ 40 :=
        (abs_le.1 (htests.cal_triple i).1).2
      have hr : sd.halfRate i ≤ (N : ℝ) * r := (hp.halfRate_mem i).2
      linarith only [hc, hr]
    calc ∑ i : Fin (2 * h), connProb μ (pm.B i) (pm.A i)
        ≤ ∑ _i : Fin (2 * h), ((N : ℝ) * r + ε ^ 40) := sum_le_sum fun i _ => h1 i
      _ = ((2 * h : ℕ) : ℝ) * ((N : ℝ) * r + ε ^ 40) := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (N : ℝ) * ((N : ℝ) * r + ε ^ 40) := by
          have h2h : ((2 * h : ℕ) : ℝ) ≤ N := by push_cast; linarith only [hp.nine_h_le_N]
          exact mul_le_mul_of_nonneg_right h2h (by positivity [hp.r_pos, hp.eps_pos])
      _ ≤ 1 / 16 := by
          have hNr : (N : ℝ) ^ 2 * r ≤ 1 / 1000000 :=
            (mul_le_mul_of_nonneg_right hN2 hp.r_pos.le).trans hN4r
          have hNe : (N : ℝ) * ε ^ 40 ≤ 1 / 1000000 := by
            have hN14 : (N : ℝ) ≤ (N : ℝ) ^ 4 := by
              have h3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN1
              nlinarith only [h3, Nat.cast_nonneg (α := ℝ) N]
            have he1 : ε ^ 40 ≤ ε := by
              simpa only [pow_one] using hp.eps_pow_le (show 1 ≤ 40 by norm_num)
            exact (mul_le_mul hN14 he1 (pow_nonneg hp.eps_pos.le 40) (by positivity)).trans hN4e
          nlinarith only [hNr, hNe]
  · have hn_real : ((4 * (2 * h) + 2 + pm.L.card : ℕ) : ℝ) ≤ N := hp.probeL_total_le_N
    have hden_pos : 0 < 40 * ((4 * (2 * h) + 2 + pm.L.card : ℕ) : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ hden_pos]
    have hq_ge : ε ^ 10 / 2 ≤ connProb μ pm.U (pm.A ⟨0, hm⟩) := by
      have h1 : -ε ^ 40 ≤ connProb μ pm.U (pm.A ⟨0, hm⟩) - ε ^ 10 :=
        (abs_le.1 (htests.cal_triple ⟨0, hm⟩).2.2.2.1).1
      have he40 : ε ^ 40 ≤ ε ^ 10 / 2 := by
        have h2 : ε ^ 40 = ε ^ 10 * ε ^ 30 := by rw [← pow_add]
        have h3 : ε ^ 30 ≤ ε := by
          simpa only [pow_one] using hp.eps_pow_le (show 1 ≤ 30 by norm_num)
        rw [h2]; nlinarith only [h3, hε_small, pow_nonneg hp.eps_pos.le 10]
      linarith only [h1, he40]
    rw [show (ε ^ 7) ^ 4 = ε ^ 28 by rw [← pow_mul]]
    have hrhs_ge : ε ^ 38 / 2 ≤ connProb μ pm.U (pm.A ⟨0, hm⟩) * ε ^ 28 := by
      rw [show ε ^ 38 / 2 = (ε ^ 10 / 2) * ε ^ 28 by rw [div_mul_eq_mul_div, ← pow_add]]
      exact mul_le_mul_of_nonneg_right hq_ge (pow_nonneg hp.eps_pos.le 28)
    have hsq : ((4 * (2 * h) + 2 + pm.L.card : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hn_real 2
    have hN2e : (N : ℝ) ^ 2 * ε ≤ 1 / 1000000 :=
      (mul_le_mul_of_nonneg_right hN2 hp.eps_pos.le).trans hN4e
    have hlhs_le : 10 * ε ^ 40 * (40 * ((4 * (2 * h) + 2 + pm.L.card : ℕ) : ℝ) ^ 2) ≤
        ε ^ 38 / 2 := by
      have h1 : 10 * ε ^ 40 * (40 * ((4 * (2 * h) + 2 + pm.L.card : ℕ) : ℝ) ^ 2) ≤
          400 * (N : ℝ) ^ 2 * ε ^ 40 := by nlinarith only [hsq, pow_nonneg hp.eps_pos.le 40]
      have h3 : 400 * ((N : ℝ) ^ 2 * ε) * ε ≤ 1 / 2 := by
        nlinarith only [hN2e, hε_small, hp.eps_pos]
      have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hp.eps_pos.le 38)
      have h40_eq : ε ^ 40 = ε ^ 38 * ε * ε := by ring
      rw [h40_eq] at h1; linarith only [h1, h4]
    exact hlhs_le.trans hrhs_ge

/-- Build the nominal-rate contact experiment `ce` within TV `2 ε ^ 6`. -/
private lemma star_build_contact_exp [Finite T] [DecidableEq T] [Finite V]
    [Fintype E] [DecidableEq E]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (G : Network V E) (f : T → V) {p : E → ℝ} (hp_bias : IsBias p)
    (htests : sd.StarPairTests hp.h_pos (G.termLaw f p) ε)
    (hmon_half : ∀ i : Fin (2 * h),
      MonitorTest (G.termLaw f p) (sd.halfB i) (sd.halfA i) (sd.halfZ i) sd.nonMonSet (4 * ε ^ 60))
    (hmon_sw : MonitorTest (G.termLaw f p) sd.U (sd.AM ⟨0, hp.h_pos⟩) sd.w sd.nonMonSet
      (4 * ε ^ 60)) :
    ∃ ce : ContactExperiment (2 * h) sd.probeL sd.halfRate,
      (1 / 2 : ℝ) * ∑ y : PortObs (2 * h) sd.probeL,
        |sd.toPortMonitorData.toPortTriple.obsLaw G f p y - ce.obsLaw y| ≤ 2 * ε ^ 6 := by
  classical
  set μ := G.termLaw f p
  have hm : 0 < 2 * h := by have := hp.h_pos; omega
  set pm := sd.toPortMonitorData
  have hε_small : ε ≤ 1 / 1000000 := by
    have := hp.eps_le_r.trans hp.r_le_inv_million; norm_num at this ⊢; linarith only [this]
  have hN4e : (N : ℝ) ^ 4 * ε ≤ 1 / 1000000 := by linarith only [hp.mul_N4_eps_le]
  have hε40_small : ε ^ 40 ≤ 1 / 16 := by
    have h1 : ε ^ 40 ≤ ε := by simpa only [pow_one] using hp.eps_pow_le (show 1 ≤ 40 by norm_num)
    linarith only [h1, hε_small]
  have hpm_tests := star_toPortMonitorData_pairTests sd hp G f hp_bias htests hmon_sw hmon_half
  have hτ0 : 0 < ε ^ 7 := pow_pos hp.eps_pos 7
  have hτ : ε ^ 7 ≤ 1 / 32 := by
    have h1 : ε ^ 7 ≤ ε := by simpa only [pow_one] using hp.eps_pow_le (show 1 ≤ 7 by norm_num)
    linarith only [h1, hε_small]
  obtain ⟨ht_sum, hδ_le⟩ := star_contact_exp_param_bounds sd hp G f htests
  have hδ0 : 0 < 10 * ε ^ 40 := by positivity [hp.eps_pos]
  let t : Fin (2 * h) → ℝ := fun i => connProb μ (pm.B i) (pm.A i)
  obtain ⟨ce₀, hTV₀, _, _⟩ :=
    SiteTrigger.exists_contactExperiment_of_pairTests hm pm G f hp_bias hτ0 hτ ht_sum hδ0 hδ_le
      hpm_tests
  have ht_mem : ∀ i, t i ∈ Set.Icc (0 : ℝ) (2 / 3) := fun i => by
    have h1 : t i - sd.halfRate i ≤ ε ^ 40 := (abs_le.1 (htests.cal_triple i).1).2
    have h2 := hp.halfRate_le_eighth i
    exact ⟨(connProb_termLaw_mem G f hp_bias _ _).1, by linarith only [h1, h2, hε40_small]⟩
  have hs_mem : ∀ i, sd.halfRate i ∈ Set.Icc (0 : ℝ) (2 / 3) := fun i =>
    ⟨(hp.isBias_halfRate i).1, (hp.halfRate_le_eighth i).trans (by norm_num)⟩
  set ce := ce₀.adjustRates ht_mem hs_mem
  have hTV₀_le : (1 / 2 : ℝ) * ∑ y : PortObs (2 * h) sd.probeL,
      |pm.toPortTriple.obsLaw G f p y - ce₀.obsLaw y| ≤ ε ^ 6 := by
    refine hTV₀.trans ?_
    have h2h : ((2 * h : ℕ) : ℝ) ≤ N := by push_cast; linarith only [hp.nine_h_le_N]
    have hsq : ((2 * h : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h2h 2
    have hN2e : 10000 * (N : ℝ) ^ 2 * ε ≤ 1 / 1000000 := by
      have hsq' : (10000 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hp.N_ge_100]
      have hN2 : 10000 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := by
        nlinarith only [hsq', sq_nonneg (N : ℝ)]
      exact (mul_le_mul_of_nonneg_right hN2 hp.eps_pos.le).trans hN4e
    have h6 : 0 ≤ ε ^ 6 := pow_nonneg hp.eps_pos.le 6
    rw [show ε ^ 7 = ε * ε ^ 6 by rw [pow_succ']]
    have h1 := mul_le_mul_of_nonneg_right hsq (mul_nonneg hp.eps_pos.le h6)
    nlinarith only [h1, hN2e, h6]
  have hTV_adj : (1 / 2 : ℝ) * ∑ y : PortObs (2 * h) sd.probeL,
      |ce₀.obsLaw y - ce.obsLaw y| ≤ ε ^ 6 := by
    refine (tv_adjustRates_le ce₀ ht_mem hs_mem).trans ?_
    calc 3 * ∑ i : Fin (2 * h), |t i - sd.halfRate i|
        ≤ 3 * ∑ _i : Fin (2 * h), ε ^ 40 :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (htests.cal_triple i).1) (by norm_num)
      _ = 3 * ((2 * h : ℕ) : ℝ) * ε ^ 40 := by simp [mul_assoc]
      _ ≤ 3 * (N : ℝ) * ε ^ 40 := by
          have h2h : ((2 * h : ℕ) : ℝ) ≤ N := by push_cast; linarith only [hp.nine_h_le_N]
          have := mul_le_mul_of_nonneg_right h2h (pow_nonneg hp.eps_pos.le 40)
          linarith only [this]
      _ ≤ ε ^ 6 := by
          have h34 : ε ^ 34 ≤ ε := by
            simpa only [pow_one] using hp.eps_pow_le (show 1 ≤ 34 by norm_num)
          have hN1 : (1 : ℝ) ≤ N := by linarith only [hp.N_ge_100]
          have hN14 : (N : ℝ) ≤ (N : ℝ) ^ 4 := by
            have h3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN1
            nlinarith only [h3, Nat.cast_nonneg (α := ℝ) N]
          have hNe : (N : ℝ) * ε ≤ 1 / 1000000 :=
            (mul_le_mul_of_nonneg_right hN14 hp.eps_pos.le).trans hN4e
          have hNe34 := (mul_le_mul_of_nonneg_left h34 (Nat.cast_nonneg N)).trans hNe
          rw [show ε ^ 40 = ε ^ 6 * ε ^ 34 by rw [← pow_add]]
          nlinarith only [hNe34, pow_nonneg hp.eps_pos.le 6]
  refine ⟨ce, ?_⟩
  have htri : ∑ y : PortObs (2 * h) sd.probeL,
        |sd.toPortMonitorData.toPortTriple.obsLaw G f p y - ce.obsLaw y| ≤
      (∑ y : PortObs (2 * h) sd.probeL,
        |sd.toPortMonitorData.toPortTriple.obsLaw G f p y - ce₀.obsLaw y|) +
      (∑ y : PortObs (2 * h) sd.probeL, |ce₀.obsLaw y - ce.obsLaw y|) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun y _ => abs_sub_le _ _ _
  calc (1 / 2 : ℝ) * ∑ y : PortObs (2 * h) sd.probeL,
          |sd.toPortMonitorData.toPortTriple.obsLaw G f p y - ce.obsLaw y|
      ≤ (1 / 2 : ℝ) * ((∑ y : PortObs (2 * h) sd.probeL,
          |sd.toPortMonitorData.toPortTriple.obsLaw G f p y - ce₀.obsLaw y|) +
          (∑ y : PortObs (2 * h) sd.probeL, |ce₀.obsLaw y - ce.obsLaw y|)) :=
        mul_le_mul_of_nonneg_left htri (by norm_num)
    _ = (1 / 2 : ℝ) * (∑ y : PortObs (2 * h) sd.probeL,
          |sd.toPortMonitorData.toPortTriple.obsLaw G f p y - ce₀.obsLaw y|) +
        (1 / 2 : ℝ) * (∑ y : PortObs (2 * h) sd.probeL, |ce₀.obsLaw y - ce.obsLaw y|) :=
        mul_add ..
    _ ≤ ε ^ 6 + ε ^ 6 := add_le_add hTV₀_le hTV_adj
    _ = 2 * ε ^ 6 := by ring

/-- Verify `ContactStarCond sd ce ε` from `hTV ≤ 2 ε ^ 6` and `hleak_half`. -/
private lemma star_contact_star_cond [Finite T] [DecidableEq T] [Fintype E] [DecidableEq E]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (G : Network V E) (f : T → V) {p : E → ℝ} (hp_bias : IsBias p)
    (htests : sd.StarPairTests hp.h_pos (G.termLaw f p) ε)
    (hleak_half : ∀ i : Fin (2 * h), ∀ v ∈ sd.nonMonSet, v ≠ sd.halfA i → v ≠ sd.halfB i →
      lawProb (G.termLaw f p) {π | π (sd.halfB i) v ∧ ¬π (sd.halfB i) (sd.halfA i)} ≤
        4 * ε ^ 60)
    (ce : ContactExperiment (2 * h) sd.probeL sd.halfRate)
    (hTV : (1 / 2 : ℝ) * ∑ y : PortObs (2 * h) sd.probeL,
      |sd.toPortMonitorData.toPortTriple.obsLaw G f p y - ce.obsLaw y| ≤ 2 * ε ^ 6) :
    ContactStarCond sd ce ε := by
  classical
  set μ := G.termLaw f p
  set pm := sd.toPortMonitorData
  refine ⟨fun j => ?_, fun j v => ?_⟩
  · have ha_ne_A : sd.armRoot j ≠ sd.AM j := by
      unfold StarData.armRoot StarData.c StarData.d StarData.AM
      split_ifs <;> exact fun h => by cases sd.loc_injective h
    have ha_ne_B : sd.armRoot j ≠ sd.BM j := by
      unfold StarData.armRoot StarData.c StarData.d StarData.BM
      split_ifs <;> exact fun h => by cases sd.loc_injective h
    have hu_ne_AM : sd.u j ≠ sd.AM j := fun h => by cases sd.loc_injective h
    have hu_ne_BM : sd.u j ≠ sd.BM j := fun h => by cases sd.loc_injective h
    have hb_ne_AH : (sd.arm j).endpt ≠ sd.AH j := fun h =>
      sd.loc_notMem_V _ (h ▸ sd.arm_endpt_mem j)
    have hb_ne_BH : (sd.arm j).endpt ≠ sd.BH j := fun h =>
      sd.loc_notMem_V _ (h ▸ sd.arm_endpt_mem j)
    have hu_ne_AH : sd.u j ≠ sd.AH j := fun h => by cases sd.loc_injective h
    have hu_ne_BH : sd.u j ≠ sd.BH j := fun h => by cases sd.loc_injective h
    obtain ⟨a1, a2, a3, a4, _⟩ := htests.arm_tests j
    have cM := (htests.cal_triple (sd.idxM j)).1
    have cH := (htests.cal_triple (sd.idxH j)).1
    have ha_mem : sd.armRoot j ∈ sd.probeL := by
      unfold StarData.armRoot StarData.probeL StarData.extSet; split_ifs <;> simp
    have hu_mem : sd.u j ∈ sd.probeL := by unfold StarData.probeL; simp
    have hb_mem : (sd.arm j).endpt ∈ sd.probeL := by
      unfold StarData.probeL StarData.extSet; simp [sd.arm_endpt_mem j]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ce_active_miss_le sd hp G f hp_bias ce hTV (sd.idxM j) ⟨sd.armRoot j, ha_mem⟩
        (hleak_half (sd.idxM j) (sd.armRoot j) (probeL_subset_nonMonSet sd ha_mem)
          (by simpa only [StarData.halfA_idxM] using ha_ne_A)
          (by simpa only [StarData.halfB_idxM] using ha_ne_B))
        cM (by simpa only [StarData.halfB_idxM, StarData.halfRate_idxM] using a1)
    · exact ce_active_miss_le sd hp G f hp_bias ce hTV (sd.idxM j) ⟨sd.u j, hu_mem⟩
        (hleak_half (sd.idxM j) (sd.u j) (probeL_subset_nonMonSet sd hu_mem)
          (by simpa only [StarData.halfA_idxM] using hu_ne_AM)
          (by simpa only [StarData.halfB_idxM] using hu_ne_BM))
        cM (by simpa only [StarData.halfB_idxM, StarData.halfRate_idxM] using a2)
    · exact ce_active_miss_le sd hp G f hp_bias ce hTV (sd.idxH j) ⟨(sd.arm j).endpt, hb_mem⟩
        (hleak_half (sd.idxH j) (sd.arm j).endpt (probeL_subset_nonMonSet sd hb_mem)
          (by simpa only [StarData.halfA_idxH] using hb_ne_AH)
          (by simpa only [StarData.halfB_idxH] using hb_ne_BH))
        cH (by simpa only [StarData.halfB_idxH, StarData.halfRate_idxH] using a3)
    · exact ce_active_miss_le sd hp G f hp_bias ce hTV (sd.idxH j) ⟨sd.u j, hu_mem⟩
        (hleak_half (sd.idxH j) (sd.u j) (probeL_subset_nonMonSet sd hu_mem)
          (by simpa only [StarData.halfA_idxH] using hu_ne_AH)
          (by simpa only [StarData.halfB_idxH] using hu_ne_BH))
        cH (by simpa only [StarData.halfB_idxH, StarData.halfRate_idxH] using a4)
  · dsimp only
    set pv : sd.probeL := ⟨v.val, mem_union_left _ v.property⟩
    set pu : sd.probeL := ⟨sd.u j, by unfold StarData.probeL; simp⟩
    set pa : sd.probeL := ⟨sd.armRoot j, by
      unfold StarData.armRoot StarData.probeL StarData.extSet; split_ifs <;> simp⟩
    set pb : sd.probeL := ⟨(sd.arm j).endpt, by
      unfold StarData.probeL StarData.extSet; simp [sd.arm_endpt_mem j]⟩
    have hpair_ll : ∀ (l₁ l₂ : sd.probeL)
        (d : ∀ y : PortObs (2 * h) sd.probeL, Decidable (y.snd (.inl l₁) (.inl l₂))),
        |connProb μ l₁.val l₂.val - ce.exp (fun y => @ite ℝ _ (d y) 1 0)| ≤ 2 * ε ^ 6 :=
      fun l₁ l₂ d => by
        have hEq : connProb μ l₁.val l₂.val =
            bernExp p (fun ω => @ite ℝ _ (d (pm.toPortTriple.obs G f ω)) 1 0) := by
          rw [connProb_termLaw, bernProb_def]
          refine bernExp_congr p fun ω => ?_
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
          by_cases hc : G.conn ω (f l₁.val) (f l₂.val)
          · have hc' : (pm.toPortTriple.obs G f ω).snd (.inl l₁) (.inl l₂) := hc
            rw [ite_eq_left hc]
            cases d (pm.toPortTriple.obs G f ω) with
            | isTrue _ => rfl | isFalse hn => exact absurd hc' hn
          · have hc' : ¬(pm.toPortTriple.obs G f ω).snd (.inl l₁) (.inl l₂) := hc
            rw [ite_eq_right hc]
            cases d (pm.toPortTriple.obs G f ω) with
            | isTrue ht => exact absurd ht hc' | isFalse _ => rfl
        rw [hEq]
        exact (SiteTrigger.abs_exp_obs_sub_ce_exp_le pm.toPortTriple G f p ce
          (φ := fun y => @ite ℝ _ (d y) 1 0)
          (fun y => by split_ifs <;> constructor <;> norm_num)).trans hTV
    have hpair_rl : ∀ (i : Fin (2 * h)) (l : sd.probeL)
        (d : ∀ y : PortObs (2 * h) sd.probeL, Decidable (y.snd (.inr i) (.inl l))),
        |connProb μ (sd.halfB i) l.val - ce.exp (fun y => @ite ℝ _ (d y) 1 0)| ≤ 2 * ε ^ 6 :=
      fun i l d => by
        have hEq : connProb μ (sd.halfB i) l.val =
            bernExp p (fun ω => @ite ℝ _ (d (pm.toPortTriple.obs G f ω)) 1 0) := by
          rw [connProb_termLaw, bernProb_def]
          refine bernExp_congr p fun ω => ?_
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
          by_cases hc : G.conn ω (f (sd.halfB i)) (f l.val)
          · have hc' : (pm.toPortTriple.obs G f ω).snd (.inr i) (.inl l) := hc
            rw [ite_eq_left hc]
            cases d (pm.toPortTriple.obs G f ω) with
            | isTrue _ => rfl | isFalse hn => exact absurd hc' hn
          · have hc' : ¬(pm.toPortTriple.obs G f ω).snd (.inr i) (.inl l) := hc
            rw [ite_eq_right hc]
            cases d (pm.toPortTriple.obs G f ω) with
            | isTrue ht => exact absurd ht hc' | isFalse _ => rfl
        rw [hEq]
        exact (SiteTrigger.abs_exp_obs_sub_ce_exp_le pm.toPortTriple G f p ce
          (φ := fun y => @ite ℝ _ (d y) 1 0)
          (fun y => by split_ifs <;> constructor <;> norm_num)).trans hTV
    obtain ⟨hL_G, hR_G⟩ := (htests.arm_tests j).2.2.2.2 v.val v.property
    have hx : (sd.arm j).rateX ∈ Set.Icc (0 : ℝ) 1 := by
      rw [← StarData.halfRate_idxM sd j]; exact hp.isBias_halfRate (sd.idxM j)
    have hy : (sd.arm j).rateY ∈ Set.Icc (0 : ℝ) 1 := by
      rw [← StarData.halfRate_idxH sd j]; exact hp.isBias_halfRate (sd.idxH j)
    have he6 : 0 ≤ ε ^ 6 := pow_nonneg hp.eps_pos.le 6
    have htransfer : ∀ {x y Gu Ga GM GH Eu Ea EM EH : ℝ},
        x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
        |(1 - x) * (Gu - GH) - x * (1 - y) * (Ga - GM)| ≤ ε ^ 6 →
        |Gu - Eu| ≤ 2 * ε ^ 6 → |GH - EH| ≤ 2 * ε ^ 6 →
        |Ga - Ea| ≤ 2 * ε ^ 6 → |GM - EM| ≤ 2 * ε ^ 6 →
        |(1 - x) * (Eu - EH) - x * (1 - y) * (Ea - EM)| ≤ 10 * ε ^ 6 :=
      fun {x y Gu Ga GM GH Eu Ea EM EH} hx' hy' hG h1 h2 h3 h4 => by
        have h1x : 0 ≤ 1 - x := sub_nonneg.2 hx'.2
        have h1x1 : 1 - x ≤ 1 := by linarith only [hx'.1]
        have hxy : 0 ≤ x * (1 - y) := mul_nonneg hx'.1 (sub_nonneg.2 hy'.2)
        have hxy1 : x * (1 - y) ≤ 1 := by nlinarith only [hx'.1, hx'.2, hy'.1, hy'.2]
        have hm : ∀ {c a b : ℝ}, 0 ≤ c → c ≤ 1 → |a - b| ≤ 2 * ε ^ 6 →
            |c * (a - b)| ≤ 2 * ε ^ 6 := fun {c a b} hc0 hc1 hab => by
          rw [abs_mul, abs_of_nonneg hc0]
          exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans hab
        have k1 := abs_le.1 (hm h1x h1x1 h1)
        have k2 := abs_le.1 (hm h1x h1x1 h2)
        have k3 := abs_le.1 (hm hxy hxy1 h3)
        have k4 := abs_le.1 (hm hxy hxy1 h4)
        have kG := abs_le.1 hG
        have hId : (1 - x) * (Gu - GH) - x * (1 - y) * (Ga - GM) -
            ((1 - x) * (Eu - EH) - x * (1 - y) * (Ea - EM)) =
            (1 - x) * (Gu - Eu) - (1 - x) * (GH - EH) -
              x * (1 - y) * (Ga - Ea) + x * (1 - y) * (GM - EM) := by ring
        exact abs_le.2 ⟨by linarith only [kG.1, k1.2, k2.1, k3.1, k4.2, hId, he6],
          by linarith only [kG.2, k1.1, k2.2, k3.2, k4.1, hId, he6]⟩
    have hdu := hpair_ll pu pv (fun y => Classical.propDecidable _)
    have hda := hpair_ll pa pv (fun y => Classical.propDecidable _)
    have hdb := hpair_ll pb pv (fun y => Classical.propDecidable _)
    have hdM := hpair_rl (sd.idxM j) pv (fun y => Classical.propDecidable _)
    rw [StarData.halfB_idxM] at hdM
    have hdH := hpair_rl (sd.idxH j) pv (fun y => Classical.propDecidable _)
    rw [StarData.halfB_idxH] at hdH
    exact ⟨htransfer hx hy hL_G hdu hdH hda hdM, htransfer hy hx hR_G hdu hdM hdb hdH⟩

/-- **Passing to independent hits with nominal rates**:
from `StarPairTests`, extract the `4 ε ^ 60` monitor leak bounds and a contact experiment `ce`
with exact nominal guard rates `sd.halfRate`, total-variation distance `≤ 2 ε ^ 6`, and
`ContactStarCond sd ce ε`. -/
theorem stars_contact_experiment [Finite T] [DecidableEq T] [Finite V]
    [Fintype E] [DecidableEq E]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (G : Network V E) (f : T → V) {p : E → ℝ} (hp_bias : IsBias p)
    (htests : sd.StarPairTests hp.h_pos (G.termLaw f p) ε) :
    (∀ i : Fin (2 * h), ∀ v ∈ sd.nonMonSet, v ≠ sd.halfA i → v ≠ sd.halfB i →
      lawProb (G.termLaw f p) {π | π (sd.halfB i) v ∧ ¬π (sd.halfB i) (sd.halfA i)} ≤
        4 * ε ^ 60) ∧
    (∀ a : Fin lL, ∀ v ∈ sd.nonMonSet, v ≠ sd.c → v ≠ sd.tagL a →
      lawProb (G.termLaw f p) {π | π (sd.tagL a) v ∧ ¬π (sd.tagL a) sd.c} ≤ 4 * ε ^ 60) ∧
    (∀ b : Fin lR, ∀ v ∈ sd.nonMonSet, v ≠ sd.d → v ≠ sd.tagR b →
      lawProb (G.termLaw f p) {π | π (sd.tagR b) v ∧ ¬π (sd.tagR b) sd.d} ≤ 4 * ε ^ 60) ∧
    ∃ ce : ContactExperiment (2 * h) sd.probeL sd.halfRate,
      (1 / 2 : ℝ) * ∑ y : PortObs (2 * h) sd.probeL,
          |sd.toPortMonitorData.toPortTriple.obsLaw G f p y - ce.obsLaw y| ≤ 2 * ε ^ 6 ∧
      ContactStarCond sd ce ε := by
  have hμ_mem : G.termLaw f p ∈ closure (hyperLaws T) :=
    subset_closure (G.termLaw_mem_hyperLaws f hp_bias)
  obtain ⟨hmon_half, hmon_sw, hmon_tagL, hmon_tagR⟩ :=
    star_monitor_tests sd hp G f hp_bias htests
  have hleak_half : ∀ i : Fin (2 * h), ∀ v ∈ sd.nonMonSet, v ≠ sd.halfA i → v ≠ sd.halfB i →
      lawProb (G.termLaw f p) {π | π (sd.halfB i) v ∧ ¬π (sd.halfB i) (sd.halfA i)} ≤
        4 * ε ^ 60 :=
    fun i v hv hvA hvB => lawProb_leak_le_of_monitorTest hμ_mem (hmon_half i) hv hvA hvB
  have hleak_tagL : ∀ a : Fin lL, ∀ v ∈ sd.nonMonSet, v ≠ sd.c → v ≠ sd.tagL a →
      lawProb (G.termLaw f p) {π | π (sd.tagL a) v ∧ ¬π (sd.tagL a) sd.c} ≤ 4 * ε ^ 60 :=
    fun a v hv hvc hvT => lawProb_leak_le_of_monitorTest hμ_mem (hmon_tagL a) hv hvc hvT
  have hleak_tagR : ∀ b : Fin lR, ∀ v ∈ sd.nonMonSet, v ≠ sd.d → v ≠ sd.tagR b →
      lawProb (G.termLaw f p) {π | π (sd.tagR b) v ∧ ¬π (sd.tagR b) sd.d} ≤ 4 * ε ^ 60 :=
    fun b v hv hvd hvT => lawProb_leak_le_of_monitorTest hμ_mem (hmon_tagR b) hv hvd hvT
  obtain ⟨ce, hTV⟩ := star_build_contact_exp sd hp G f hp_bias htests hmon_half hmon_sw
  exact ⟨hleak_half, hleak_tagL, hleak_tagR, ce, hTV,
    star_contact_star_cond sd hp G f hp_bias htests hleak_half ce hTV⟩

end Percolation.SiteStars
