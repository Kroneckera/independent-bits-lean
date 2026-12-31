/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.MiddleEvent
public import Percolation.Undecidability.Chain.WeakRows.TwoBreakCountRule

/-!
# Middle-pair and middle-triple readings

See `GUIDE.md` §10. After removing the possible one-break pair, the weighted layer error
and the tail remain small under normalization. Averaging the two-break rule gives the
middle rates and one signed correction at each end of the interval.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.NeutralCtx

open scoped Classical in
private lemma middleEvent_comp_err (ctx : NeutralCtx) {B : Finset (Fin 4)} (hB : 2 ≤ B.card) :
    let h := scaleH ctx.μ
    let ρ := ratioRho ctx.μ
    |lawProb ctx.μ (middleEvent B) -
        ∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
          if s < t then twoBreakMidWeight ctx.C s t B else 0| ≤
      2 * ctx.C₃ * h ^ B.card * ρ ^ (11 / 4 : ℝ) +
      (if B.card = 2 then 4 * ctx.y * massO ctx.μ * ρ * h ^ 2 else 0) := by
  intro h ρ
  set E := middleEvent B
  have hE_wc : ∀ r : Fin ctx.C.len → StageOutcome (Fin 6),
      (StageOutcome.projectChain r).map terminalEquiv ∈ E → B.card ≤ recordWeakCount ctx.C r := by
    intro r hrE
    refine recordWeakCount_ge_card_nonsingleton ctx.C r B fun i hi hsing => ?_
    obtain ⟨j, hj, hji⟩ := exists_mem_ne (by omega : 1 < B.card) i
    have hrel_map : ((StageOutcome.projectChain r).map terminalEquiv) (weakIdx i) (weakIdx j) :=
      hrE.1.1 _ (mem_image_of_mem weakIdx hi) _ (mem_image_of_mem weakIdx hj)
    have hrel : StageOutcome.projectChain r (.inr (weakProbe i)) (.inr (weakProbe j)) := by
      exact (map_terminalEquiv_apply _ (.inr (weakProbe i)) (.inr (weakProbe j))).mp hrel_map
    exact hji (weakProbe_injective (Sum.inr.inj (hsing (.inr (weakProbe j)) hrel)))
  have hk0 : (∑ r : Fin ctx.C.len → StageOutcome (Fin 6),
      if (StageOutcome.projectChain r).map terminalEquiv ∈ E then ctx.C.trueLayer 0 r else 0) = 0 :=
        by
    refine sum_eq_zero fun r _ => ?_
    by_cases h0 : (univ.filter fun z : Fin ctx.C.len => (r z).isBroken = true).card = 0
    · have hnot : (StageOutcome.projectChain r).map terminalEquiv ∉ E := fun hE => by
        have hcon := projectChain_zero_breaks_rel_anchors h0
        have hrel_ab : ((StageOutcome.projectChain r).map terminalEquiv) anchorA anchorB :=
          (map_terminalEquiv_apply _ (.inl false) (.inl true)).mpr hcon
        have ha_not : anchorA ∉ B.image weakIdx := fun hm => by
          obtain ⟨i, _, hi⟩ := mem_image.1 hm; exact probeIdx_ne_anchorA (weakProbe i) hi
        have heq := hE.2 anchorA ha_not anchorB hrel_ab
        simp [anchorA, anchorB] at heq
      simp [hnot]
    · simp [SerialChain.trueLayer, h0]
  rw [ctx.middleEvent_comp_eq hB, lawProb_chainLawEight_eq_sum_trueLayer ctx.hC E]
  let f : ℕ → ℝ := fun k => ∑ r : Fin ctx.C.len → StageOutcome (Fin 6),
    if (StageOutcome.projectChain r).map terminalEquiv ∈ E then ctx.C.trueLayer k r else 0
  have hf0 : f 0 = 0 := hk0
  have hsplit_range : ∑ k ∈ range (ctx.C.len + 1), f k =
      f 1 + f 2 + ∑ k ∈ Ico 3 (ctx.C.len + 1), f k := by
    rcases le_or_gt 3 (ctx.C.len + 1) with h3 | hlt
    · rw [← Nat.Ico_zero_eq_range, ← sum_Ico_consecutive f (by omega : 0 ≤ 3) h3]
      have h03 : Ico 0 3 = {0, 1, 2} := by decide
      rw [h03, sum_insert (by decide), sum_pair (by decide), hf0, zero_add]
    · have hlen1 : ctx.C.len = 1 := by have := ctx.C.len_pos; omega
      have hIco : Ico 3 (ctx.C.len + 1) = ∅ := Ico_eq_empty (by omega)
      have hf2 : f 2 = 0 := sum_eq_zero fun r _ => by
        have hne2 : (univ.filter fun z : Fin ctx.C.len => (r z).isBroken = true).card ≠ 2 :=
          fun hc => by
          have hle : (univ.filter fun z : Fin ctx.C.len => (r z).isBroken = true).card ≤ 1 :=
            (card_le_univ _).trans_eq (by rw [Fintype.card_fin, hlen1])
          omega
        simp [SerialChain.trueLayer, hne2]
      rw [hIco, sum_empty, add_zero, hf2, add_zero, hlen1, sum_range_succ,
        sum_range_one, hf0, zero_add]
  change |∑ k ∈ range (ctx.C.len + 1), f k -
    ∑ r, if (StageOutcome.projectChain r).map terminalEquiv ∈ E then ctx.C.compLayer 2 r else 0| ≤ _
  rw [hsplit_range]
  have hf1_nn : 0 ≤ f 1 := sum_nonneg fun r _ => by
    split_ifs <;> [exact trueLayer_nonneg ctx.C 1 r; exact le_rfl]
  have hf1_le : |f 1| ≤ if B.card = 2 then 4 * ctx.y * massO ctx.μ * ρ * h ^ 2 else 0 := by
    rw [abs_of_nonneg hf1_nn]; exact ctx.middleEvent_k1_bound hB
  have herr2 : |f 2 - ∑ r, if (StageOutcome.projectChain r).map terminalEquiv ∈ E then
      ctx.C.compLayer 2 r else 0| ≤ h ^ B.card * (ctx.C₃ * ρ ^ (11 / 4 : ℝ)) := by
    dsimp only [f]; rw [← sum_sub_distrib]
    have hcon : (∑ r, ((if (StageOutcome.projectChain r).map terminalEquiv ∈ E then
          ctx.C.trueLayer 2 r else 0) -
        (if (StageOutcome.projectChain r).map terminalEquiv ∈ E then
          ctx.C.compLayer 2 r else 0))) =
        ∑ r, if r ∈ {r | (StageOutcome.projectChain r).map terminalEquiv ∈ E} then
          (ctx.C.trueLayer 2 - ctx.C.compLayer 2) r else 0 :=
      sum_congr rfl fun r _ => by
        by_cases hr : (StageOutcome.projectChain r).map terminalEquiv ∈ E <;> simp [hr]
    rw [hcon]
    exact (abs_sum_le_pow_mul_chainHNorm ctx.C ctx.h_pos ctx.h_le_one _ _ B.card hE_wc).trans
      (mul_le_mul_of_nonneg_left ctx.bounds.hdiff2 (pow_nonneg ctx.h_pos.le _))
  have htail3 : |∑ k ∈ Ico 3 (ctx.C.len + 1), f k| ≤ h ^ B.card * (ctx.C₃ * ρ ^ 3) := by
    calc _ ≤ ∑ k ∈ Ico 3 (ctx.C.len + 1), |f k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Ico 3 (ctx.C.len + 1), h ^ B.card * chainHNorm ctx.C h (ctx.C.trueLayer k) :=
        sum_le_sum fun k _ => abs_sum_le_pow_mul_chainHNorm ctx.C ctx.h_pos ctx.h_le_one
          (ctx.C.trueLayer k) {r | (StageOutcome.projectChain r).map terminalEquiv ∈ E} B.card hE_wc
      _ = h ^ B.card * ∑ k ∈ Ico 3 (ctx.C.len + 1), chainHNorm ctx.C h (ctx.C.trueLayer k) :=
        (mul_sum _ _ _).symm
      _ ≤ h ^ B.card * ∑ k ∈ Ico 3 (ctx.C.len + 1),
          (chainHNorm ctx.C h (ctx.C.trueLayer k) + chainHNorm ctx.C h (ctx.C.compLayer k)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun k _ =>
          le_add_of_nonneg_right (chainHNorm_nonneg ctx.C ctx.h_pos _)) (pow_nonneg ctx.h_pos.le _)
      _ ≤ h ^ B.card * (ctx.C₃ * ρ ^ 3) :=
        mul_le_mul_of_nonneg_left (ctx.bounds.htail 3 le_rfl) (pow_nonneg ctx.h_pos.le _)
  have hρ3 : ρ ^ 3 ≤ ρ ^ (11 / 4 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ctx.ρ_pos ctx.ρ_le_one
      (by norm_num : (11 / 4 : ℝ) ≤ 3)
  have hrew : f 1 + f 2 + (∑ k ∈ Ico 3 (ctx.C.len + 1), f k) -
      (∑ r, if (StageOutcome.projectChain r).map terminalEquiv ∈ E then ctx.C.compLayer 2 r else 0)
        =
    (f 2 - ∑ r,
      if (StageOutcome.projectChain r).map terminalEquiv ∈ E then ctx.C.compLayer 2 r else 0) +
    (∑ k ∈ Ico 3 (ctx.C.len + 1), f k) + f 1 := by ring
  rw [hrew]
  have ht1 := abs_add_le ((f 2 - ∑ r, if (StageOutcome.projectChain r).map terminalEquiv ∈ E then
      ctx.C.compLayer 2 r else 0) + ∑ k ∈ Ico 3 (ctx.C.len + 1), f k) (f 1)
  have ht2 := abs_add_le (f 2 - ∑ r, if (StageOutcome.projectChain r).map terminalEquiv ∈ E then
      ctx.C.compLayer 2 r else 0) (∑ k ∈ Ico 3 (ctx.C.len + 1), f k)
  have htail3' : |∑ k ∈ Ico 3 (ctx.C.len + 1), f k| ≤ h ^ B.card *
    (ctx.C₃ * ρ ^ (11 / 4 : ℝ)) :=
    htail3.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ3 ctx.bounds.hC₃.le)
      (pow_nonneg ctx.h_pos.le _))
  linarith only [ht1, ht2, herr2, htail3', hf1_le]

private lemma twoBreakMidWeight_eq_zero_of_breakNoHits_zero (ctx : NeutralCtx)
    {s t : Fin ctx.C.len} (hst : s < t) (B : Finset (Fin 4))
    (h0 : (ctx.C.stages s).breakNoHitsProb = 0 ∨ (ctx.C.stages t).breakNoHitsProb = 0) :
    twoBreakMidWeight ctx.C s t B = 0 := by
  rw [twoBreakMidWeight, sum_two_break_records ctx.C hst]
  refine sum_eq_zero fun Ls _ => sum_eq_zero fun Rs _ =>
    sum_eq_zero fun Lt _ => sum_eq_zero fun Rt _ => ?_
  rcases h0 with hs0 | ht0
  · rw [compBreakWeight_eq_zero_of_breakNoHits_eq_zero ctx.C s hs0, zero_mul, zero_mul]
  · rw [compBreakWeight_eq_zero_of_breakNoHits_eq_zero ctx.C t ht0, mul_zero, zero_mul]

/-- Average a uniform two-break counting error, including zero-weight stages. -/
lemma middleRow_S_mid_diff_le (ctx : NeutralCtx) {B : Finset (Fin 4)}
    (G : Fin ctx.C.len → Fin ctx.C.len → ℝ)
    (hrule : ∀ s t, s < t → 0 < (ctx.C.stages s).breakNoHitsProb →
      0 < (ctx.C.stages t).breakNoHitsProb →
      |twoBreakMidWeight ctx.C s t B /
          (ctx.C.aStar * (ctx.C.stages s).alpha * (ctx.C.stages t).alpha * scaleH ctx.μ ^ B.card) -
        G s t| ≤ 1000000000 * scaleH ctx.μ) :
    let h := scaleH ctx.μ; let ρ := ratioRho ctx.μ; let d := B.card
    let S_mid := ∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
      if s < t then twoBreakMidWeight ctx.C s t B else 0
    |S_mid / (massO ctx.μ * ρ * h ^ d) -
      (ctx.C.aStar * ctx.C.sigma ^ 2 / (massO ctx.μ * ρ)) * chainOrdAvg ctx.C G| ≤
      2000000000 * h := by
  intro h ρ d S_mid
  have hh_pos : 0 < h := ctx.h_pos
  have hOρ_pos : 0 < massO ctx.μ * ρ := mul_pos ctx.hW.massO_pos ctx.ρ_pos
  have hhd_pos : 0 < h ^ d := pow_pos hh_pos d
  have hnorm2_le2 : ctx.C.aStar * ctx.C.sigma ^ 2 / (massO ctx.μ * ρ) ≤ 2 := by
    have := (abs_le.1 ctx.bounds.hnorm2).2; linarith only [this, ctx.bounds.hC3_half]
  have hrew : S_mid / (massO ctx.μ * ρ * h ^ d) -
      (ctx.C.aStar * ctx.C.sigma ^ 2 / (massO ctx.μ * ρ)) * chainOrdAvg ctx.C G =
    (∑ s, ∑ t, if s < t then twoBreakMidWeight ctx.C s t B -
        ctx.C.aStar * ctx.C.sigma ^ 2 * h ^ d * stageWeightPi ctx.C s * stageWeightPi ctx.C t *
          G s t else 0) / (massO ctx.μ * ρ * h ^ d) := by
    dsimp only [S_mid, chainOrdAvg]
    have hmul_div : (ctx.C.aStar * ctx.C.sigma ^ 2 / (massO ctx.μ * ρ)) *
        (∑ s, ∑ t, if s < t then stageWeightPi ctx.C s * stageWeightPi ctx.C t * G s t else 0) =
      (∑ s, ∑ t, if s < t then ctx.C.aStar * ctx.C.sigma ^ 2 * h ^ d * stageWeightPi ctx.C s *
        stageWeightPi ctx.C t * G s t else 0) / (massO ctx.μ * ρ * h ^ d) := by
      rw [div_mul_eq_mul_div, ← mul_div_mul_right _ _ hhd_pos.ne']
      congr 1; simp only [mul_sum, sum_mul]
      refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
      by_cases hst : s < t <;> simp [hst]; ring
    rw [hmul_div, ← sub_div, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    by_cases hst : s < t <;> simp [hst]
  rw [hrew, abs_div, abs_of_pos (mul_pos hOρ_pos hhd_pos)]
  have hterm : ∀ s t : Fin ctx.C.len,
      |if s < t then twoBreakMidWeight ctx.C s t B -
          ctx.C.aStar * ctx.C.sigma ^ 2 * h ^ d * stageWeightPi ctx.C s * stageWeightPi ctx.C t *
            G s t else 0| ≤
      ctx.C.aStar * ctx.C.sigma ^ 2 * h ^ d * stageWeightPi ctx.C s * stageWeightPi ctx.C t *
        (1000000000 * h) := fun s t => by
    by_cases hst : s < t
    · simp only [hst, ↓reduceIte]
      by_cases hs : 0 < (ctx.C.stages s).breakNoHitsProb
      · by_cases ht : 0 < (ctx.C.stages t).breakNoHitsProb
        · have hr := hrule s t hst hs ht
          have hW_pos : 0 < ctx.C.aStar * (ctx.C.stages s).alpha * (ctx.C.stages t).alpha * h ^ d :=
            mul_pos (mul_pos (mul_pos ctx.C.aStar_pos
              (div_pos hs (ctx.C.allMissProd_pos s)))
              (div_pos ht (ctx.C.allMissProd_pos t))) hhd_pos
          have hW_eq : ctx.C.aStar * (ctx.C.stages s).alpha * (ctx.C.stages t).alpha * h ^ d =
              ctx.C.aStar * ctx.C.sigma ^ 2 * h ^ d * stageWeightPi ctx.C s *
                stageWeightPi ctx.C t := by
            simp only [stageWeightPi]; field_simp [ctx.bounds.hsigma_pos.ne']
          rw [← hW_eq]
          have hrl := abs_le.1 hr
          have h1 := mul_le_mul_of_nonneg_left hrl.1 hW_pos.le
          have h2 := mul_le_mul_of_nonneg_left hrl.2 hW_pos.le
          rw [mul_sub, mul_div_cancel₀ _ hW_pos.ne'] at h1 h2
          exact abs_le.2 ⟨by linarith only [h1], by linarith only [h2]⟩
        · have ht0 : (ctx.C.stages t).breakNoHitsProb = 0 :=
            le_antisymm (not_lt.1 ht) (bernProb_nonneg (ctx.C.stages t).isBias _)
          have hpi0 : stageWeightPi ctx.C t = 0 := by simp [stageWeightPi, SerialStage.alpha, ht0]
          rw [ctx.twoBreakMidWeight_eq_zero_of_breakNoHits_zero hst B (Or.inr ht0), hpi0]; simp
      · have hs0 : (ctx.C.stages s).breakNoHitsProb = 0 :=
          le_antisymm (not_lt.1 hs) (bernProb_nonneg (ctx.C.stages s).isBias _)
        have hpi0 : stageWeightPi ctx.C s = 0 := by simp [stageWeightPi, SerialStage.alpha, hs0]
        rw [ctx.twoBreakMidWeight_eq_zero_of_breakNoHits_zero hst B (Or.inl hs0), hpi0]; simp
    · simp only [hst, ↓reduceIte, abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ctx.C.aStar_pos.le
        (sq_nonneg _)) hhd_pos.le) (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s))
        (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos t)) (by positivity)
  have hsum_le : |∑ s, ∑ t, if s < t then twoBreakMidWeight ctx.C s t B -
        ctx.C.aStar * ctx.C.sigma ^ 2 * h ^ d * stageWeightPi ctx.C s * stageWeightPi ctx.C t *
          G s t else 0| ≤
      ctx.C.aStar * ctx.C.sigma ^ 2 * h ^ d * (1000000000 * h) := by
    calc _ ≤ ∑ s, ∑ t, |if s < t then twoBreakMidWeight ctx.C s t B -
          ctx.C.aStar * ctx.C.sigma ^ 2 * h ^ d * stageWeightPi ctx.C s * stageWeightPi ctx.C t *
            G s t else 0| :=
          (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
      _ ≤ ∑ s, ∑ t, ctx.C.aStar * ctx.C.sigma ^ 2 * h ^ d * stageWeightPi ctx.C s *
            stageWeightPi ctx.C t * (1000000000 * h) :=
          sum_le_sum fun s _ => sum_le_sum fun t _ => hterm s t
      _ = ctx.C.aStar * ctx.C.sigma ^ 2 * h ^ d * (1000000000 * h) := by
          have h1 : ∀ s, (∑ t, ctx.C.aStar * ctx.C.sigma ^ 2 * h ^ d * stageWeightPi ctx.C s *
              stageWeightPi ctx.C t * (1000000000 * h)) =
            ctx.C.aStar * ctx.C.sigma ^ 2 * h ^ d * stageWeightPi ctx.C s * (1000000000 * h) :=
              fun s => by
            rw [← sum_mul, ← mul_sum, sum_stageWeightPi ctx.C ctx.bounds.hsigma_pos, mul_one]
          simp only [h1, ← sum_mul, ← mul_sum, sum_stageWeightPi ctx.C ctx.bounds.hsigma_pos,
            mul_one]
  calc _ ≤ (ctx.C.aStar * ctx.C.sigma ^ 2 * h ^ d * (1000000000 * h)) / (massO ctx.μ * ρ * h ^ d) :=
        div_le_div_of_nonneg_right hsum_le (mul_pos hOρ_pos hhd_pos).le
    _ = (ctx.C.aStar * ctx.C.sigma ^ 2 / (massO ctx.μ * ρ)) * (1000000000 * h) := by
        field_simp [hOρ_pos.ne', hhd_pos.ne']
    _ ≤ 2 * (1000000000 * h) := mul_le_mul_of_nonneg_right hnorm2_le2 (by positivity)
    _ = 2000000000 * h := by ring

/-- An ordered average is bounded by any nonnegative uniform bound on its support. -/
lemma abs_chainOrdAvg_le (ctx : NeutralCtx) (G : Fin ctx.C.len → Fin ctx.C.len → ℝ)
    (B_G : ℝ) (hBG_nn : 0 ≤ B_G)
    (hG_bd : ∀ s t, s < t → 0 < (ctx.C.stages s).breakNoHitsProb →
      0 < (ctx.C.stages t).breakNoHitsProb → |G s t| ≤ B_G) :
    |chainOrdAvg ctx.C G| ≤ B_G := by
    calc |chainOrdAvg ctx.C G|
        ≤ ∑ s, ∑ t, |if s < t then stageWeightPi ctx.C s * stageWeightPi ctx.C t * G s t else 0| :=
          (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
      _ ≤ ∑ s, ∑ t, stageWeightPi ctx.C s * stageWeightPi ctx.C t * B_G :=
          sum_le_sum fun s _ => sum_le_sum fun t _ => by
            split_ifs with hst
            · rcases (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s).eq_or_lt with hs0 | hs_pos
              · simp [← hs0]
              · rcases (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos t).eq_or_lt with
                ht0 | ht_pos
                · simp [← ht0]
                · rw [abs_mul, abs_mul, abs_of_pos hs_pos, abs_of_pos ht_pos]
                  exact mul_le_mul_of_nonneg_left
                    (hG_bd s t hst ((ctx.breakNoHits_pos_iff_pi_pos s).1 hs_pos)
                      ((ctx.breakNoHits_pos_iff_pi_pos t).1 ht_pos))
                    (mul_nonneg hs_pos.le ht_pos.le)
            · rw [abs_zero]
              exact mul_nonneg (mul_nonneg (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s)
                (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos t)) hBG_nn
      _ = B_G := by
          simp only [← sum_mul, ← mul_sum, sum_stageWeightPi ctx.C ctx.bounds.hsigma_pos,
            one_mul, mul_one]

/-- Helper combining `middleEvent_comp_err` and `comp_two_break_mid_rule` into a `chainOrdAvg`
bound. -/
private lemma middleRow_approx_combine (ctx : NeutralCtx) {B : Finset (Fin 4)} (hB : 2 ≤ B.card)
    (G : Fin ctx.C.len → Fin ctx.C.len → ℝ) (B_G : ℝ) (hBG_nn : 0 ≤ B_G)
    (hG_bd : ∀ s t, s < t → 0 < (ctx.C.stages s).breakNoHitsProb →
      0 < (ctx.C.stages t).breakNoHitsProb → |G s t| ≤ B_G)
    (hrule : ∀ s t, s < t → 0 < (ctx.C.stages s).breakNoHitsProb →
      0 < (ctx.C.stages t).breakNoHitsProb →
      |twoBreakMidWeight ctx.C s t B /
          (ctx.C.aStar * (ctx.C.stages s).alpha * (ctx.C.stages t).alpha * scaleH ctx.μ ^ B.card) -
        G s t| ≤ 1000000000 * scaleH ctx.μ) :
    |middleRow ctx.μ B - chainOrdAvg ctx.C G| ≤
      (2000000000 + (2 + B_G) * ctx.C₃) * (ratioRho ctx.μ) ^ (2 / 3 : ℝ) +
      (if B.card = 2 then 4 * ctx.y else 0) := by
  set h := scaleH ctx.μ; set ρ := ratioRho ctx.μ; set d := B.card
  have hh_pos : 0 < h := ctx.h_pos
  have hOρ_pos : 0 < massO ctx.μ * ρ := mul_pos ctx.hW.massO_pos ctx.ρ_pos
  have hhd_pos : 0 < h ^ d := pow_pos hh_pos d
  have hcomp := ctx.middleEvent_comp_err hB
  set S_mid := ∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
    if s < t then twoBreakMidWeight ctx.C s t B else 0
  have havg_le := ctx.abs_chainOrdAvg_le G B_G hBG_nn hG_bd
  have h1 : |middleRow ctx.μ B - S_mid / (massO ctx.μ * ρ * h ^ d)| ≤
      2 * ctx.C₃ * ρ ^ (2 / 3 : ℝ) + (if d = 2 then 4 * ctx.y else 0) := by
    rw [middleRow, ← sub_div, abs_div, abs_of_pos (mul_pos hOρ_pos hhd_pos)]
    calc _ ≤ (2 * ctx.C₃ * h ^ d * ρ ^ (11 / 4 : ℝ) +
            (if d = 2 then 4 * ctx.y * massO ctx.μ * ρ * h ^ 2 else 0)) /
            (massO ctx.μ * ρ * h ^ d) :=
              div_le_div_of_nonneg_right hcomp (mul_pos hOρ_pos hhd_pos).le
      _ = 2 * ctx.C₃ * (ρ ^ (11 / 4 : ℝ) / (massO ctx.μ * ρ)) +
          (if d = 2 then 4 * ctx.y * massO ctx.μ * ρ * h ^ 2 else 0) / (massO ctx.μ * ρ * h ^ d) :=
            by
          rw [add_div]; congr 1; field_simp [hOρ_pos.ne', hhd_pos.ne']
      _ ≤ 2 * ctx.C₃ * ρ ^ (2 / 3 : ℝ) + (if d = 2 then 4 * ctx.y else 0) := by
          refine add_le_add (mul_le_mul_of_nonneg_left ctx.rpow114_div_massO_rho_le
            (mul_nonneg (by norm_num) ctx.bounds.hC₃.le)) ?_
          by_cases hd2 : d = 2
          · simp only [hd2, ↓reduceIte]
            have h2pos : 0 < massO ctx.μ * ρ * h ^ 2 := mul_pos hOρ_pos (pow_pos hh_pos 2)
            rw [show 4 * ctx.y * massO ctx.μ * ρ * h ^ 2 / (massO ctx.μ * ρ * h ^ 2) = 4 * ctx.y by
              have hrew : 4 * ctx.y * massO ctx.μ * ρ * h ^ 2 = 4 * ctx.y *
                (massO ctx.μ * ρ * h ^ 2) := by ring
              rw [hrew, mul_div_cancel_right₀ _ h2pos.ne']]
          · simp [hd2]
  have h2 : |S_mid / (massO ctx.μ * ρ * h ^ d) -
      (ctx.C.aStar * ctx.C.sigma ^ 2 / (massO ctx.μ * ρ)) * chainOrdAvg ctx.C G| ≤
      2000000000 * ρ ^ (2 / 3 : ℝ) :=
    (ctx.middleRow_S_mid_diff_le G hrule).trans
      (mul_le_mul_of_nonneg_left ctx.h_le_rpow23 (by norm_num))
  have h3 : |(ctx.C.aStar * ctx.C.sigma ^ 2 / (massO ctx.μ * ρ)) * chainOrdAvg ctx.C G -
      chainOrdAvg ctx.C G| ≤ B_G * ctx.C₃ * ρ ^ (2 / 3 : ℝ) := by
    rw [show (ctx.C.aStar * ctx.C.sigma ^ 2 / (massO ctx.μ * ρ)) * chainOrdAvg ctx.C G -
      chainOrdAvg ctx.C G = (ctx.C.aStar * ctx.C.sigma ^ 2 / (massO ctx.μ * ρ) - 1) *
        chainOrdAvg ctx.C G by ring, abs_mul]
    calc _ ≤ (ctx.C₃ * ρ ^ (2 / 3 : ℝ)) * B_G :=
          mul_le_mul ctx.bounds.hnorm2 havg_le (abs_nonneg _)
            (mul_nonneg ctx.bounds.hC₃.le (Real.rpow_nonneg ctx.ρ_pos.le _))
      _ = B_G * ctx.C₃ * ρ ^ (2 / 3 : ℝ) := by ring
  have ht1 := abs_sub_le (middleRow ctx.μ B) (S_mid / (massO ctx.μ * ρ *
    h ^ d)) (chainOrdAvg ctx.C G)
  have ht2 := abs_sub_le (S_mid / (massO ctx.μ * ρ * h ^ d))
    ((ctx.C.aStar * ctx.C.sigma ^ 2 / (massO ctx.μ * ρ)) *
      chainOrdAvg ctx.C G) (chainOrdAvg ctx.C G)
  linarith only [ht1, ht2, h1, h2, h3]

/-- The pair reading is a product of middle rates plus two local covariances. -/
lemma middleRow_pair_approx (ctx : NeutralCtx) {i j : Fin 4} (hij : i ≠ j) :
    let h := scaleH ctx.μ
    |middleRow ctx.μ {i, j} - chainOrdAvg ctx.C (fun s t =>
        midRateB ctx.C h i s t * midRateB ctx.C h j s t +
        localOrientCov ctx.C h s i j true true +
        localOrientCov ctx.C h t i j false false)| ≤
      (2000000000 + 202 * ctx.C₃) * (ratioRho ctx.μ) ^ (2 / 3 : ℝ) + 4 * ctx.y := by
  set h := scaleH ctx.μ
  have hcard : ({i, j} : Finset (Fin 4)).card = 2 := card_pair hij
  have hres := ctx.middleRow_approx_combine (B := {i, j}) (by omega)
    (fun s t => midRateB ctx.C h i s t * midRateB ctx.C h j s t +
      localOrientCov ctx.C h s i j true true + localOrientCov ctx.C h t i j false false)
    200 (by norm_num) (fun s t hst hs ht => ?_) (fun s t hst hs ht => ?_)
  · simp only [hcard, ↓reduceIte] at hres
    exact hres.trans_eq (by ring)
  · have hbs_i := ctx.basic_stage_rates i s hs; have hbt_i := ctx.basic_stage_rates i t ht
    have hbs_j := ctx.basic_stage_rates j s hs; have hbt_j := ctx.basic_stage_rates j t ht
    have hbi_nn : 0 ≤ midRateB ctx.C h i s t := add_nonneg (add_nonneg hbs_i.2.1
      (sum_nonneg fun z _ =>
        div_nonneg (bernProb_nonneg (ctx.C.stages z).isBias _) ctx.h_pos.le)) hbt_i.1
    have hbj_nn : 0 ≤ midRateB ctx.C h j s t := add_nonneg (add_nonneg hbs_j.2.1
      (sum_nonneg fun z _ =>
        div_nonneg (bernProb_nonneg (ctx.C.stages z).isBias _) ctx.h_pos.le)) hbt_j.1
    have hbi_le : midRateB ctx.C h i s t ≤ 2 := by
      rw [midRateB_eq_sub_cumX ctx.C h i hst]
      have hX : cumX ctx.C (scaleH ctx.μ) i t ≤ 2 :=
        hbt_i.2.2.2.2.2.1.trans ((ctx.lambda_bounds i).2.trans (by norm_num))
      dsimp only [h]; linarith only [hX, hbs_i.2.2.2.2.1, hbs_i.2.2.1]
    have hbj_le : midRateB ctx.C h j s t ≤ 2 := by
      rw [midRateB_eq_sub_cumX ctx.C h j hst]
      have hX : cumX ctx.C (scaleH ctx.μ) j t ≤ 2 :=
        hbt_j.2.2.2.2.2.1.trans ((ctx.lambda_bounds j).2.trans (by norm_num))
      dsimp only [h]; linarith only [hX, hbs_j.2.2.2.2.1, hbs_j.2.2.1]
    have hp : |midRateB ctx.C h i s t * midRateB ctx.C h j s t| ≤ 4 := by
      rw [abs_of_nonneg (mul_nonneg hbi_nn hbj_nn)]; nlinarith only [hbi_nn, hbi_le, hbj_nn, hbj_le]
    have hc1 : |localOrientCov ctx.C h s i j true true| ≤ 91 :=
      ctx.abs_localOrientCov_le s hs hij true true
    have hc2 : |localOrientCov ctx.C h t i j false false| ≤ 91 :=
      ctx.abs_localOrientCov_le t ht hij false false
    have t1 := abs_add_le (midRateB ctx.C h i s t * midRateB ctx.C h j s t +
      localOrientCov ctx.C h s i j true true) (localOrientCov ctx.C h t i j false false)
    have t2 := abs_add_le (midRateB ctx.C h i s t * midRateB ctx.C h j s t)
      (localOrientCov ctx.C h s i j true true)
    linarith only [t1, t2, hp, hc1, hc2]
  · simpa only [hcard] using (ctx.comp_two_break_mid_rule hst hs ht).2.1 i j hij

/-- For triples each covariance is multiplied by the remaining middle rate. -/
lemma middleRow_triple_approx (ctx : NeutralCtx) {i j l : Fin 4}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    let h := scaleH ctx.μ
    |middleRow ctx.μ {i, j, l} - chainOrdAvg ctx.C (fun s t =>
        midRateB ctx.C h i s t * midRateB ctx.C h j s t * midRateB ctx.C h l s t +
        midRateB ctx.C h l s t * (localOrientCov ctx.C h s i j true true +
          localOrientCov ctx.C h t i j false false) +
        midRateB ctx.C h j s t * (localOrientCov ctx.C h s i l true true +
          localOrientCov ctx.C h t i l false false) +
        midRateB ctx.C h i s t * (localOrientCov ctx.C h s j l true true +
          localOrientCov ctx.C h t j l false false))| ≤
      (2000000000 + 2002 * ctx.C₃) * (ratioRho ctx.μ) ^ (2 / 3 : ℝ) := by
  set h := scaleH ctx.μ
  have hcard : ({i, j, l} : Finset (Fin 4)).card = 3 := by
    rw [card_insert_of_notMem (by simp [hij, hil]), card_pair hjl]
  have hres := ctx.middleRow_approx_combine (B := {i, j, l}) (by omega)
    (fun s t => midRateB ctx.C h i s t * midRateB ctx.C h j s t * midRateB ctx.C h l s t +
      midRateB ctx.C h l s t * (localOrientCov ctx.C h s i j true true +
        localOrientCov ctx.C h t i j false false) +
      midRateB ctx.C h j s t * (localOrientCov ctx.C h s i l true true +
        localOrientCov ctx.C h t i l false false) +
      midRateB ctx.C h i s t * (localOrientCov ctx.C h s j l true true +
        localOrientCov ctx.C h t j l false false))
    2000 (by norm_num) (fun s t hst hs ht => ?_) (fun s t hst hs ht => ?_)
  · simp only [hcard, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, add_zero] at hres
    exact hres.trans_eq (by ring)
  · have hb : ∀ a : Fin 4, 0 ≤ midRateB ctx.C h a s t ∧ midRateB ctx.C h a s t ≤ 2 := fun a => by
      have hbs := ctx.basic_stage_rates a s hs; have hbt := ctx.basic_stage_rates a t ht
      refine ⟨add_nonneg (add_nonneg hbs.2.1 (sum_nonneg fun z _ =>
        div_nonneg (bernProb_nonneg (ctx.C.stages z).isBias _) ctx.h_pos.le)) hbt.1, ?_⟩
      rw [midRateB_eq_sub_cumX ctx.C h a hst]
      have hX : cumX ctx.C (scaleH ctx.μ) a t ≤ 2 :=
        hbt.2.2.2.2.2.1.trans ((ctx.lambda_bounds a).2.trans (by norm_num))
      dsimp only [h]; linarith only [hX, hbs.2.2.2.2.1, hbs.2.2.1]
    have hbi := hb i; have hbj := hb j; have hbl := hb l
    have hcij : |localOrientCov ctx.C h s i j true true +
      localOrientCov ctx.C h t i j false false| ≤ 182 :=
      (abs_add_le _ _).trans ((add_le_add (ctx.abs_localOrientCov_le s hs hij true true)
        (ctx.abs_localOrientCov_le t ht hij false false)).trans_eq (by norm_num))
    have hcil : |localOrientCov ctx.C h s i l true true +
      localOrientCov ctx.C h t i l false false| ≤ 182 :=
      (abs_add_le _ _).trans ((add_le_add (ctx.abs_localOrientCov_le s hs hil true true)
        (ctx.abs_localOrientCov_le t ht hil false false)).trans_eq (by norm_num))
    have hcjl : |localOrientCov ctx.C h s j l true true +
      localOrientCov ctx.C h t j l false false| ≤ 182 :=
      (abs_add_le _ _).trans ((add_le_add (ctx.abs_localOrientCov_le s hs hjl true true)
        (ctx.abs_localOrientCov_le t ht hjl false false)).trans_eq (by norm_num))
    have hp : |midRateB ctx.C h i s t * midRateB ctx.C h j s t * midRateB ctx.C h l s t| ≤ 8 := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hbi.1 hbj.1) hbl.1)]
      have h1 : midRateB ctx.C h i s t * midRateB ctx.C h j s t ≤ 4 := by
        nlinarith only [hbi.1, hbi.2, hbj.1, hbj.2]
      nlinarith only [h1, hbi.1, hbj.1, hbl.1, hbl.2]
    have h1 : |midRateB ctx.C h l s t * (localOrientCov ctx.C h s i j true true +
        localOrientCov ctx.C h t i j false false)| ≤ 364 := by
      rw [abs_mul, abs_of_nonneg hbl.1]; nlinarith only [hbl.1, hbl.2, hcij]
    have h2 : |midRateB ctx.C h j s t * (localOrientCov ctx.C h s i l true true +
        localOrientCov ctx.C h t i l false false)| ≤ 364 := by
      rw [abs_mul, abs_of_nonneg hbj.1]; nlinarith only [hbj.1, hbj.2, hcil]
    have h3 : |midRateB ctx.C h i s t * (localOrientCov ctx.C h s j l true true +
        localOrientCov ctx.C h t j l false false)| ≤ 364 := by
      rw [abs_mul, abs_of_nonneg hbi.1]; nlinarith only [hbi.1, hbi.2, hcjl]
    have t1 := abs_add_le (midRateB ctx.C h i s t * midRateB ctx.C h j s t *
      midRateB ctx.C h l s t +
      midRateB ctx.C h l s t * (localOrientCov ctx.C h s i j true true +
        localOrientCov ctx.C h t i j false false) +
      midRateB ctx.C h j s t * (localOrientCov ctx.C h s i l true true +
        localOrientCov ctx.C h t i l false false))
      (midRateB ctx.C h i s t * (localOrientCov ctx.C h s j l true true +
        localOrientCov ctx.C h t j l false false))
    have t2 := abs_add_le (midRateB ctx.C h i s t * midRateB ctx.C h j s t *
      midRateB ctx.C h l s t +
      midRateB ctx.C h l s t * (localOrientCov ctx.C h s i j true true +
        localOrientCov ctx.C h t i j false false))
      (midRateB ctx.C h j s t * (localOrientCov ctx.C h s i l true true +
        localOrientCov ctx.C h t i l false false))
    have t3 := abs_add_le (midRateB ctx.C h i s t * midRateB ctx.C h j s t * midRateB ctx.C h l s t)
      (midRateB ctx.C h l s t * (localOrientCov ctx.C h s i j true true +
        localOrientCov ctx.C h t i j false false))
    linarith only [t1, t2, t3, hp, h1, h2, h3]
  · simpa only [hcard] using (ctx.comp_two_break_mid_rule hst hs ht).2.2 i j l hij hil hjl

end Percolation.BondChain.NeutralCtx
