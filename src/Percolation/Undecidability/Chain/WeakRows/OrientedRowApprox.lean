/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.OrientedRow

/-!
# Oriented rows and the mean deficit

See `GUIDE.md` §10. Average the single-break estimates with their normalized break
weights. The calibrated singleton sum then bounds the lost local hit rate.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.NeutralCtx

open scoped Classical in
private lemma orientedRow_combine (ctx : NeutralCtx) {L R : Finset (Fin 4)} (hLR : Disjoint L R)
    (G : Fin ctx.C.len → ℝ) (B_G E_loc : ℝ)
    (hG_bd : ∀ s, 0 < stageWeightPi ctx.C s → |G s| ≤ B_G) (hE_nn : 0 ≤ E_loc) :
    let h := scaleH ctx.μ
    let ρ := ratioRho ctx.μ
    let d := L.card + R.card
    let numW (s : Fin ctx.C.len) : ℝ :=
      ∑ r : Fin ctx.C.len → StageOutcome (Fin 6),
        if (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r ∧
           (∀ i : Fin 4, weakProbe i ∈ leftSegHits r s ↔ i ∈ L) ∧
           (∀ i : Fin 4, weakProbe i ∈ rightSegHits r s ↔ i ∈ R) ∧
           (∀ sc : Fin 2, screenProbe sc ∉ rightSegHits r s ∧ screenProbe sc ∉ leftSegHits r s) then
          ctx.C.compLayer 1 r else 0
    (∑ s, |numW s - ctx.C.aStar * ctx.C.sigma * h ^ d * stageWeightPi ctx.C s * G s|) ≤
      ctx.C.aStar * ctx.C.sigma * h ^ d * E_loc →
    |orientedRow ctx.μ L R - chainAvg ctx.C G| ≤
      2 * E_loc + (2 + B_G) * ctx.C₃ * ρ ^ (2 / 3 : ℝ) := by
  intro h ρ d numW hsum_bd
  have hcomp_err := ctx.orientedEvent_comp_err hLR
  have hnorm_le2 : ctx.C.aStar * ctx.C.sigma / massO ctx.μ ≤ 2 := by
    have := (abs_le.1 ctx.bounds.hnorm1).2; linarith only [this, ctx.bounds.hC3_half]
  have hO_pos : 0 < massO ctx.μ := ctx.hW.massO_pos
  have hhd_pos : 0 < h ^ d := pow_pos ctx.h_pos d
  have havg_le : |chainAvg ctx.C G| ≤ B_G := by
    calc |chainAvg ctx.C G| ≤ ∑ s, |stageWeightPi ctx.C s * G s| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ s, stageWeightPi ctx.C s * B_G := sum_le_sum fun s _ => by
          rcases (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s).eq_or_lt with h0 | hpos
          · simp [← h0]
          · rw [abs_mul, abs_of_pos hpos]; exact mul_le_mul_of_nonneg_left (hG_bd s hpos) hpos.le
      _ = B_G := by rw [← sum_mul, sum_stageWeightPi ctx.C ctx.bounds.hsigma_pos, one_mul]
  have h1 : |orientedRow ctx.μ L R - (∑ s, numW s) / (massO ctx.μ * h ^ d)| ≤
      2 * ctx.C₃ * ρ ^ (2 / 3 : ℝ) := by
    rw [orientedRow, ← sub_div, abs_div, abs_of_pos (mul_pos hO_pos hhd_pos)]
    calc _ ≤ (2 * ctx.C₃ * h ^ d * ρ ^ (7 / 4 : ℝ)) / (massO ctx.μ * h ^ d) :=
          div_le_div_of_nonneg_right hcomp_err (mul_pos hO_pos hhd_pos).le
      _ = 2 * ctx.C₃ * (ρ ^ (7 / 4 : ℝ) / massO ctx.μ) := by field_simp [hhd_pos.ne']
      _ ≤ 2 * ctx.C₃ * ρ ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left ctx.rpow74_div_massO_le
            (mul_nonneg (by norm_num) ctx.bounds.hC₃.le)
  have h2 : |(∑ s, numW s) / (massO ctx.μ * h ^ d) -
      (ctx.C.aStar * ctx.C.sigma / massO ctx.μ) * chainAvg ctx.C G| ≤ 2 * E_loc := by
    have hrew : (∑ s, numW s) / (massO ctx.μ * h ^ d) -
        (ctx.C.aStar * ctx.C.sigma / massO ctx.μ) * chainAvg ctx.C G =
        (∑ s, (numW s - ctx.C.aStar * ctx.C.sigma * h ^ d * stageWeightPi ctx.C s * G s)) /
          (massO ctx.μ * h ^ d) := by
      simp only [chainAvg, sum_sub_distrib]
      field_simp [hO_pos.ne', hhd_pos.ne']
      rw [mul_sum]; congr 1; exact sum_congr rfl fun s _ => by ring
    rw [hrew, abs_div, abs_of_pos (mul_pos hO_pos hhd_pos)]
    calc _ ≤ (∑ s, |numW s - ctx.C.aStar * ctx.C.sigma * h ^ d * stageWeightPi ctx.C s * G s|) /
          (massO ctx.μ * h ^ d) :=
        div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (mul_pos hO_pos hhd_pos).le
      _ ≤ (ctx.C.aStar * ctx.C.sigma * h ^ d * E_loc) / (massO ctx.μ * h ^ d) :=
        div_le_div_of_nonneg_right hsum_bd (mul_pos hO_pos hhd_pos).le
      _ = (ctx.C.aStar * ctx.C.sigma / massO ctx.μ) * E_loc := by field_simp [hhd_pos.ne']
      _ ≤ 2 * E_loc := mul_le_mul_of_nonneg_right hnorm_le2 hE_nn
  have h3 : |(ctx.C.aStar * ctx.C.sigma / massO ctx.μ) * chainAvg ctx.C G - chainAvg ctx.C G| ≤
      B_G * ctx.C₃ * ρ ^ (2 / 3 : ℝ) := by
    rw [show (ctx.C.aStar * ctx.C.sigma / massO ctx.μ) * chainAvg ctx.C G - chainAvg ctx.C G =
      (ctx.C.aStar * ctx.C.sigma / massO ctx.μ - 1) * chainAvg ctx.C G by ring, abs_mul]
    calc _ ≤ (ctx.C₃ * ρ ^ (2 / 3 : ℝ)) * B_G :=
          mul_le_mul ctx.bounds.hnorm1 havg_le (abs_nonneg _)
            (mul_nonneg ctx.bounds.hC₃.le (Real.rpow_nonneg ctx.ρ_pos.le _))
      _ = B_G * ctx.C₃ * ρ ^ (2 / 3 : ℝ) := by ring
  have ht1 := abs_sub_le (orientedRow ctx.μ L R) ((∑ s, numW s) / (massO ctx.μ * h ^ d))
    (chainAvg ctx.C G)
  have ht2 := abs_sub_le ((∑ s, numW s) / (massO ctx.μ * h ^ d))
    ((ctx.C.aStar * ctx.C.sigma / massO ctx.μ) * chainAvg ctx.C G) (chainAvg ctx.C G)
  linarith only [ht1, ht2, h1, h2, h3]

open scoped Classical in
private lemma orientedRow_pair_step (ctx : NeutralCtx) {L R : Finset (Fin 4)} (hLR : Disjoint L R)
    (hd2 : L.card + R.card = 2) (G : Fin ctx.C.len → ℝ)
    (hG_bd : ∀ s, 0 < stageWeightPi ctx.C s → |G s| ≤ 100)
    (hstage : ∀ s, |(∑ r : Fin ctx.C.len → StageOutcome (Fin 6),
        if (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r ∧
           (∀ i : Fin 4, weakProbe i ∈ leftSegHits r s ↔ i ∈ L) ∧
           (∀ i : Fin 4, weakProbe i ∈ rightSegHits r s ↔ i ∈ R) ∧
           (∀ sc : Fin 2, screenProbe sc ∉ rightSegHits r s ∧ screenProbe sc ∉ leftSegHits r s) then
          ctx.C.compLayer 1 r else 0) -
        ctx.C.aStar * ctx.C.sigma * scaleH ctx.μ ^ 2 * stageWeightPi ctx.C s * G s| ≤
      ctx.C.aStar * ctx.C.sigma * scaleH ctx.μ ^ 2 * stageWeightPi ctx.C s *
        (ctx.Ccnt * scaleH ctx.μ)) :
    |orientedRow ctx.μ L R - chainAvg ctx.C G| ≤
      (2 * ctx.Ccnt + 200 * ctx.C₃) * (ratioRho ctx.μ) ^ (2 / 3 : ℝ) := by
  have hsum_bd : ∑ s, |(∑ r : Fin ctx.C.len → StageOutcome (Fin 6),
      if (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r ∧
         (∀ i : Fin 4, weakProbe i ∈ leftSegHits r s ↔ i ∈ L) ∧
         (∀ i : Fin 4, weakProbe i ∈ rightSegHits r s ↔ i ∈ R) ∧
         (∀ sc : Fin 2, screenProbe sc ∉ rightSegHits r s ∧ screenProbe sc ∉ leftSegHits r s) then
        ctx.C.compLayer 1 r else 0) -
      ctx.C.aStar * ctx.C.sigma * scaleH ctx.μ ^ (L.card + R.card) * stageWeightPi ctx.C s * G s| ≤
      ctx.C.aStar * ctx.C.sigma * scaleH ctx.μ ^ (L.card + R.card) * (ctx.Ccnt * scaleH ctx.μ) :=
        by
    rw [hd2]
    calc _ ≤ ∑ s, ctx.C.aStar * ctx.C.sigma * scaleH ctx.μ ^ 2 * stageWeightPi ctx.C s *
          (ctx.Ccnt * scaleH ctx.μ) := sum_le_sum fun s _ => hstage s
      _ = ctx.C.aStar * ctx.C.sigma * scaleH ctx.μ ^ 2 * (∑ s, stageWeightPi ctx.C s) *
          (ctx.Ccnt * scaleH ctx.μ) := by simp only [mul_sum, sum_mul]
      _ = _ := by rw [sum_stageWeightPi ctx.C ctx.bounds.hsigma_pos, mul_one]
  have hres := ctx.orientedRow_combine hLR G 100 (ctx.Ccnt * scaleH ctx.μ) hG_bd
    (mul_nonneg ctx.bounds.hCcnt.le ctx.h_pos.le) hsum_bd
  have h1 : 2 * (ctx.Ccnt * scaleH ctx.μ) ≤ 2 * ctx.Ccnt * (ratioRho ctx.μ) ^ (2 / 3 : ℝ) := by
    have := mul_le_mul_of_nonneg_left ctx.h_le_rpow23 (mul_nonneg (by norm_num : (0 : ℝ) ≤
                                                                      2) ctx.bounds.hCcnt.le)
    linarith only [this]
  have h2 : (2 + 100) * ctx.C₃ * (ratioRho ctx.μ) ^ (2 / 3 : ℝ) ≤
      200 * ctx.C₃ * (ratioRho ctx.μ) ^ (2 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith only [ctx.bounds.hC₃]) (Real.rpow_nonneg ctx.ρ_pos.le _)
  linarith only [hres, h1, h2]

/-- Approximate the oriented rows by cumulative products and signed pair terms. -/
lemma orientedRow_approx (ctx : NeutralCtx) {L R : Finset (Fin 4)} (hLR : Disjoint L R) :
    let h := scaleH ctx.μ
    let ρ := ratioRho ctx.μ
    let covSum (s : Fin ctx.C.len) : ℝ :=
      ∑ i ∈ L, ∑ j ∈ L, (if i < j then |localOrientCov ctx.C h s i j false false| else 0) +
      ∑ i ∈ R, ∑ j ∈ R, (if i < j then |localOrientCov ctx.C h s i j true true| else 0) +
      ∑ i ∈ L, ∑ j ∈ R, |localOrientCov ctx.C h s i j false true|
    let C_o := 2 * ctx.Ccnt + 200 * ctx.C₃
    |orientedRow ctx.μ L R -
        chainAvg ctx.C (fun s => (∏ i ∈ L, cumX ctx.C h i s) * (∏ j ∈ R, cumY ctx.C h j s))| ≤
      C_o * (ρ ^ (2 / 3 : ℝ) + chainAvg ctx.C covSum) ∧
    (∀ i j : Fin 4, i ≠ j → L = {i, j} → R = ∅ →
      |orientedRow ctx.μ L R - chainAvg ctx.C (fun s =>
        cumX ctx.C h i s * cumX ctx.C h j s + localOrientCov ctx.C h s i j false false)| ≤
        C_o * ρ ^ (2 / 3 : ℝ)) ∧
    (∀ i j : Fin 4, i ≠ j → L = {i} → R = {j} →
      |orientedRow ctx.μ L R - chainAvg ctx.C (fun s =>
        cumX ctx.C h i s * cumY ctx.C h j s + localOrientCov ctx.C h s i j false true)| ≤
        C_o * ρ ^ (2 / 3 : ℝ)) ∧
    (∀ i j : Fin 4, i ≠ j → L = ∅ → R = {i, j} →
      |orientedRow ctx.μ L R - chainAvg ctx.C (fun s =>
        cumY ctx.C h i s * cumY ctx.C h j s + localOrientCov ctx.C h s i j true true)| ≤
        C_o * ρ ^ (2 / 3 : ℝ)) := by
  classical
  intro h ρ covSum C_o
  have hcov_nn : 0 ≤ chainAvg ctx.C covSum := sum_nonneg fun s _ =>
    mul_nonneg (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s) (add_nonneg (add_nonneg
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity))
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _))
  have hpair_bd : ∀ (i j : Fin 4) (u v : Bool) (s : Fin ctx.C.len),
      i ≠ j → 0 < stageWeightPi ctx.C s →
      |(if u then cumY ctx.C h i s else cumX ctx.C h i s) *
        (if v then cumY ctx.C h j s else cumX ctx.C h j s) +
        localOrientCov ctx.C h s i j u v| ≤ 100 := fun i j u v s hij hsp => by
    have hs := (ctx.breakNoHits_pos_iff_pi_pos s).1 hsp
    have hbi := ctx.basic_stage_rates i s hs; have hbj := ctx.basic_stage_rates j s hs
    have h1 : 0 ≤ (if u then cumY ctx.C h i s else cumX ctx.C h i s) ∧
        (if u then cumY ctx.C h i s else cumX ctx.C h i s) ≤ 2 := by
      cases u
      · exact ⟨hbi.2.2.2.2.1, hbi.2.2.2.2.2.1.trans ((ctx.lambda_bounds i).2.trans (by norm_num))⟩
      · exact ⟨hbi.2.2.2.2.2.2.1,
          hbi.2.2.2.2.2.2.2.1.trans ((ctx.lambda_bounds i).2.trans (by norm_num))⟩
    have h2 : 0 ≤ (if v then cumY ctx.C h j s else cumX ctx.C h j s) ∧
        (if v then cumY ctx.C h j s else cumX ctx.C h j s) ≤ 2 := by
      cases v
      · exact ⟨hbj.2.2.2.2.1, hbj.2.2.2.2.2.1.trans ((ctx.lambda_bounds j).2.trans (by norm_num))⟩
      · exact ⟨hbj.2.2.2.2.2.2.1,
          hbj.2.2.2.2.2.2.2.1.trans ((ctx.lambda_bounds j).2.trans (by norm_num))⟩
    have hp : |(if u then cumY ctx.C h i s else cumX ctx.C h i s) *
        (if v then cumY ctx.C h j s else cumX ctx.C h j s)| ≤ 4 := by
      rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
      exact (mul_le_mul h1.2 h2.2 h2.1 (by norm_num)).trans (by norm_num)
    exact (abs_add_le _ _).trans ((add_le_add hp (ctx.abs_localOrientCov_le s hs hij u v)).trans
      (by norm_num))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hG_bd : ∀ s, 0 < stageWeightPi ctx.C s →
        |(∏ i ∈ L, cumX ctx.C h i s) * (∏ j ∈ R, cumY ctx.C h j s)| ≤ 16 := fun s hsp => by
      have hs := (ctx.breakNoHits_pos_iff_pi_pos s).1 hsp
      have hX2 : ∀ i ∈ L, |cumX ctx.C h i s| ≤ 2 := fun i _ => by
        have hb := ctx.basic_stage_rates i s hs
        rw [abs_of_nonneg hb.2.2.2.2.1]
        exact hb.2.2.2.2.2.1.trans ((ctx.lambda_bounds i).2.trans (by norm_num))
      have hY2 : ∀ j ∈ R, |cumY ctx.C h j s| ≤ 2 := fun j _ => by
        have hb := ctx.basic_stage_rates j s hs
        rw [abs_of_nonneg hb.2.2.2.2.2.2.1]
        exact hb.2.2.2.2.2.2.2.1.trans ((ctx.lambda_bounds j).2.trans (by norm_num))
      rw [abs_mul, abs_prod, abs_prod]
      have h1 : (∏ i ∈ L, |cumX ctx.C h i s|) ≤ 2 ^ L.card :=
        (prod_le_prod₀ (fun _ _ => abs_nonneg _) hX2).trans_eq (by simp)
      have h2 : (∏ j ∈ R, |cumY ctx.C h j s|) ≤ 2 ^ R.card :=
        (prod_le_prod₀ (fun _ _ => abs_nonneg _) hY2).trans_eq (by simp)
      have hd4 : L.card + R.card ≤ 4 := by
        rw [← card_union_of_disjoint hLR]
        exact (card_le_univ _).trans_eq (Fintype.card_fin 4)
      calc _ ≤ 2 ^ L.card * 2 ^ R.card :=
            mul_le_mul h1 h2 (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ = 2 ^ (L.card + R.card) := (pow_add _ _ _).symm
        _ ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hd4
        _ = 16 := by norm_num
    have hsum_bd : ∑ s, |(∑ r : Fin ctx.C.len → StageOutcome (Fin 6),
        if (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r ∧
           (∀ i : Fin 4, weakProbe i ∈ leftSegHits r s ↔ i ∈ L) ∧
           (∀ i : Fin 4, weakProbe i ∈ rightSegHits r s ↔ i ∈ R) ∧
           (∀ sc : Fin 2, screenProbe sc ∉ rightSegHits r s ∧ screenProbe sc ∉ leftSegHits r s) then
          ctx.C.compLayer 1 r else 0) -
        ctx.C.aStar * ctx.C.sigma * h ^ (L.card + R.card) * stageWeightPi ctx.C s *
          ((∏ i ∈ L, cumX ctx.C h i s) * (∏ j ∈ R, cumY ctx.C h j s))| ≤
        ctx.C.aStar * ctx.C.sigma * h ^ (L.card + R.card) *
          (ctx.Ccnt * (h + chainAvg ctx.C covSum)) := by
      calc _ ≤ ∑ s, ctx.C.aStar * ctx.C.sigma * h ^ (L.card + R.card) * stageWeightPi ctx.C s *
            (ctx.Ccnt * (h + covSum s)) := sum_le_sum fun s _ =>
              (ctx.orientedRow_per_stage hLR s).1
        _ = ctx.C.aStar * ctx.C.sigma * h ^ (L.card + R.card) *
            (ctx.Ccnt * ((∑ s, stageWeightPi ctx.C s) * h + chainAvg ctx.C covSum)) := by
            simp only [chainAvg, mul_sum, sum_mul, ← sum_add_distrib]
            exact sum_congr rfl fun s _ => by ring
        _ = _ := by rw [sum_stageWeightPi ctx.C ctx.bounds.hsigma_pos, one_mul]
    have hres := ctx.orientedRow_combine hLR _ 16 (ctx.Ccnt * (h + chainAvg ctx.C covSum))
      hG_bd (mul_nonneg ctx.bounds.hCcnt.le (add_nonneg ctx.h_pos.le hcov_nn)) hsum_bd
    have h1 : 2 * (ctx.Ccnt * (h + chainAvg ctx.C covSum)) ≤
        2 * ctx.Ccnt * (ρ ^ (2 / 3 : ℝ) + chainAvg ctx.C covSum) := by
      have := mul_le_mul_of_nonneg_left
        (add_le_add ctx.h_le_rpow23 (le_rfl : chainAvg ctx.C covSum ≤ _))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ctx.bounds.hCcnt.le)
      linarith only [this]
    have h2 : (2 + 16) * ctx.C₃ * ρ ^ (2 / 3 : ℝ) ≤
        200 * ctx.C₃ * (ρ ^ (2 / 3 : ℝ) + chainAvg ctx.C covSum) := by
      have hρ_nn := Real.rpow_nonneg ctx.ρ_pos.le (2 / 3 : ℝ)
      have ha : (2 + 16) * ctx.C₃ * ρ ^ (2 / 3 : ℝ) ≤ 200 * ctx.C₃ * ρ ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [ctx.bounds.hC₃]) hρ_nn
      have hb : 0 ≤ 200 * ctx.C₃ * chainAvg ctx.C covSum :=
        mul_nonneg (mul_nonneg (by norm_num) ctx.bounds.hC₃.le) hcov_nn
      linarith only [ha, hb]
    dsimp only [C_o]; linarith only [hres, h1, h2]
  · intro i j hij hL hR
    exact ctx.orientedRow_pair_step hLR (by rw [hL, hR, card_pair hij, card_empty]) _
      (fun s hsp => by simpa using hpair_bd i j false false s hij hsp)
      (fun s => (ctx.orientedRow_per_stage hLR s).2.1 i j hij hL hR)
  · intro i j hij hL hR
    exact ctx.orientedRow_pair_step hLR (by rw [hL, hR, card_singleton,
                                            card_singleton]) _
      (fun s hsp => by simpa using hpair_bd i j false true s hij hsp)
      (fun s => (ctx.orientedRow_per_stage hLR s).2.2.1 i j hij hL hR)
  · intro i j hij hL hR
    exact ctx.orientedRow_pair_step hLR (by rw [hL, hR, card_empty, card_pair hij]) _
      (fun s hsp => by simpa using hpair_bd i j true true s hij hsp)
      (fun s => (ctx.orientedRow_per_stage hLR s).2.2.2 i j hij hL hR)

/-- `⟨e_i⟩ = O(√ρ)` from `single_sat` and `orientedRow_approx`. -/
lemma deficit_avg_le (ctx : NeutralCtx) (i : Fin 4) :
    chainAvg ctx.C (deficitE ctx.C (scaleH ctx.μ) i) ≤
      (1 + ctx.C₁ + 4 * ctx.Ccnt + 400 * ctx.C₃) * Real.sqrt (ratioRho ctx.μ) := by
  set h := scaleH ctx.μ
  set ρ := ratioRho ctx.μ
  have hL := (ctx.orientedRow_approx (L := {i}) (R := ∅) (disjoint_empty_right _)).1
  have hR := (ctx.orientedRow_approx (L := ∅) (R := {i}) (disjoint_empty_left _)).1
  simp only [prod_singleton, prod_empty, mul_one, one_mul, sum_empty,
    sum_singleton, lt_self_iff_false, ↓reduceIte, add_zero] at hL hR
  have hcov0 : chainAvg ctx.C (fun _ => (0 : ℝ)) = 0 := by simp [chainAvg]
  rw [hcov0, add_zero] at hL hR
  have hsum_def : chainAvg ctx.C (deficitE ctx.C h i) =
      chainLambda ctx.C h i - chainAvg ctx.C (cumX ctx.C h i) - chainAvg ctx.C (cumY ctx.C h i) :=
        by
    have hpt : ∀ s, stageWeightPi ctx.C s * deficitE ctx.C h i s =
        stageWeightPi ctx.C s * chainLambda ctx.C h i -
        stageWeightPi ctx.C s * cumX ctx.C h i s -
        stageWeightPi ctx.C s * cumY ctx.C h i s := fun s => by
      rw [deficitE_eq_lambda_sub]; ring
    simp only [chainAvg, hpt, sum_sub_distrib, ← sum_mul,
      sum_stageWeightPi ctx.C ctx.bounds.hsigma_pos, one_mul]
  have hsat := (abs_le.1 (ctx.hW.single_sat i)).1
  have hlam := (abs_le.1 (ctx.bounds.hlam_approx i)).2
  have hL_up := (abs_le.1 hL).2
  have hR_up := (abs_le.1 hR).2
  have hρ74 : ρ ^ (7 / 4 : ℝ) ≤ Real.sqrt ρ :=
    (Real.rpow_le_rpow_of_exponent_ge ctx.ρ_pos ctx.ρ_le_one (by norm_num : (2 / 3 : ℝ) ≤
                                                                 7 / 4)).trans
      ctx.rpow23_le_sqrt_ρ
  have hρ23 := ctx.rpow23_le_sqrt_ρ
  nlinarith only [hsum_def, hsat, hlam, hL_up, hR_up, hρ74, hρ23,
    ctx.bounds.hC₁, ctx.bounds.hC₃, ctx.bounds.hCcnt]

end Percolation.BondChain.NeutralCtx
