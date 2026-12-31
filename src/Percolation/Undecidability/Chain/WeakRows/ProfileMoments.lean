/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.CovarianceBounds
public import PosetLaws.Tools.Algebra.ProductEstimates

/-!
# Recovering the all-left moments and middle triples

See `GUIDE.md` §10. The four total rates are within the calibration error of one.
The product estimate controls their joint normalization, and the covariance and deficit
bounds remove the remaining terms from the middle-triple expansion.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.NeutralCtx

private lemma lambda_product_error (ctx : NeutralCtx) (B : Finset (Fin 4)) :
    |(∏ i ∈ B, chainLambda ctx.C (scaleH ctx.μ) i) - 1| ≤ 15 * (1 + ctx.C₁) * ctx.y := by
  have hb (i : Fin 4) : |chainLambda ctx.C (scaleH ctx.μ) i| ≤ 3 / 2 := by
    obtain ⟨hl, hu⟩ := ctx.lambda_bounds i
    rwa [abs_of_nonneg (le_trans (by norm_num) hl)]
  have hprod := abs_prod_sub_prod_le_of_abs_sub_le B (g := fun _ => 1)
    (fun i _ => hb i) (fun _ _ => by norm_num) (fun i _ => ctx.lambda_approx_one i)
  rw [prod_const_one] at hprod
  have hc := (card_le_univ B).trans_eq (Fintype.card_fin 4)
  have hn : (B.card : ℝ) ≤ 4 := by exact_mod_cast hc
  have hp : (3 / 2 : ℝ) ^ (B.card - 1) ≤ (3 / 2) ^ 3 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hδ := mul_nonneg (add_nonneg zero_le_one ctx.bounds.hC₁.le) ctx.hW.y_pos.le
  rw [mul_assoc 15]
  refine hprod.trans (mul_le_mul_of_nonneg_right ?_ hδ)
  exact (mul_le_mul hn hp (by positivity) (by norm_num)).trans (by norm_num)

private lemma error_le_sqrt (ctx : NeutralCtx) : ctx.y ≤ Real.sqrt ctx.y :=
  Real.le_sqrt_of_sq_le (by
    rw [sq]
    exact mul_le_of_le_one_right ctx.hW.y_pos.le ctx.hW.y_lt_one.le)

/-- `|H_B - ⟨∏_{i ∈ B} x_i⟩| = O(√y)` for every nonempty `B ⊆ Fin 4`. -/
lemma weak_rows_leftRow_bound (ctx : NeutralCtx) (B : Finset (Fin 4)) :
    let h := scaleH ctx.μ
    let K_cov := 2000000200 + 200 * ctx.C₁ + 500 * ctx.Ccnt + 50000 * ctx.C₃
    |leftRow ctx.μ B - chainAvg ctx.C (fun s => ∏ i ∈ B, normProfile ctx.C h i s)| ≤
      (2 * ctx.Ccnt + 200 * ctx.C₃ + (12 * ctx.Ccnt + 1200 * ctx.C₃) * K_cov +
        15 * (1 + ctx.C₁)) * Real.sqrt ctx.y := by
  intro h K_cov
  have hC1_pos : 0 < ctx.C₁ := ctx.bounds.hC₁
  have hC3_pos : 0 < ctx.C₃ := ctx.bounds.hC₃
  have hCc_pos : 0 < ctx.Ccnt := ctx.bounds.hCcnt
  have hy_pos : 0 < ctx.y := ctx.hW.y_pos
  have hKcov_pos : 0 < K_cov := by dsimp only [K_cov]; positivity
  have hL := (ctx.orientedRow_approx (L := B) (R := ∅) (disjoint_empty_right _)).1
  simp only [prod_empty, mul_one, sum_empty, sum_const_zero, add_zero] at hL
  have hL' : |orientedRow ctx.μ B ∅ - chainAvg ctx.C (fun s => ∏ i ∈ B, cumX ctx.C h i s)| ≤
      (2 * ctx.Ccnt + 200 * ctx.C₃) * ((ratioRho ctx.μ) ^ (2 / 3 : ℝ) +
        chainAvg ctx.C (fun s => ∑ i ∈ B, ∑ j ∈ B,
          if i < j then |localOrientCov ctx.C h s i j false false| else 0)) := hL
  have hcov_avg : chainAvg ctx.C (fun s =>
      ∑ i ∈ B, ∑ j ∈ B, if i < j then |localOrientCov ctx.C h s i j false false| else 0) ≤
      6 * K_cov * Real.sqrt ctx.y := by
    have hcomm : chainAvg ctx.C (fun s =>
        ∑ i ∈ B, ∑ j ∈ B, if i < j then |localOrientCov ctx.C h s i j false false| else 0) =
      ∑ i ∈ B, ∑ j ∈ B, if i < j then
        chainAvg ctx.C (fun s => |localOrientCov ctx.C h s i j false false|) else 0 := by
      simp only [chainAvg, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      by_cases hij : i < j <;> simp [hij]
    rw [hcomm]
    have hcard_pairs : (∑ i ∈ (univ : Finset (Fin 4)),
        ∑ j ∈ (univ : Finset (Fin 4)), if i < j then (1 : ℝ) else 0) = 6 := by
      simp only [Fin.sum_univ_four]; norm_num [Fin.lt_def]
    calc _ ≤ ∑ i ∈ B, ∑ j ∈ B, if i < j then K_cov * Real.sqrt ctx.y else 0 :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => by
            split_ifs with hij
            · exact ctx.weak_rows_cov_bounds hij.ne false false
            · exact le_rfl
      _ ≤ ∑ i ∈ (univ : Finset (Fin 4)), ∑ j ∈ (univ : Finset (Fin 4)),
          if i < j then K_cov * Real.sqrt ctx.y else 0 := by
          calc _ ≤ ∑ i ∈ B, ∑ j ∈ (univ : Finset (Fin 4)),
                if i < j then K_cov * Real.sqrt ctx.y else 0 :=
                sum_le_sum fun i _ =>
                  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by
                    split_ifs <;> positivity
            _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
                sum_nonneg fun _ _ => by split_ifs <;> positivity
      _ = (∑ i : Fin 4, ∑ j : Fin 4, if i < j then (1 : ℝ) else 0) * (K_cov * Real.sqrt ctx.y) := by
          simp only [sum_mul]
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
      _ = 6 * K_cov * Real.sqrt ctx.y := by rw [hcard_pairs]; ring
  have hscale : |chainAvg ctx.C (fun s => ∏ i ∈ B, cumX ctx.C h i s) -
      chainAvg ctx.C (fun s => ∏ i ∈ B, normProfile ctx.C h i s)| ≤
      15 * (1 + ctx.C₁) * ctx.y := by
    have hlam_eq : ∀ s : Fin ctx.C.len, (∏ i ∈ B, cumX ctx.C h i s) =
        (∏ i ∈ B, chainLambda ctx.C h i) * (∏ i ∈ B, normProfile ctx.C h i s) := fun s => by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      have hpos : 0 < chainLambda ctx.C h i := by linarith only [(ctx.lambda_bounds i).1]
      rw [normProfile, mul_div_cancel₀ _ hpos.ne']
    have hprod_lam := ctx.lambda_product_error B
    have havg_x_le1 : |chainAvg ctx.C (fun s => ∏ i ∈ B, normProfile ctx.C h i s)| ≤ 1 := by
      calc _ ≤ ∑ s, |stageWeightPi ctx.C s * ∏ i ∈ B, normProfile ctx.C h i s| :=
          abs_sum_le_sum_abs _ _
        _ ≤ ∑ s, stageWeightPi ctx.C s * 1 := sum_le_sum fun s _ => by
            rcases (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s).eq_or_lt with h0 | hpos
            · simp [← h0]
            · have hs := (ctx.breakNoHits_pos_iff_pi_pos s).1 hpos
              have hnn : 0 ≤ ∏ i ∈ B, normProfile ctx.C h i s :=
                prod_nonneg fun i _ => (ctx.basic_stage_rates i s hs).2.2.2.2.2.2.2.2.1
              have hle : (∏ i ∈ B, normProfile ctx.C h i s) ≤ 1 :=
                (prod_le_prod₀
                  (fun i _ => (ctx.basic_stage_rates i s hs).2.2.2.2.2.2.2.2.1)
                  (fun i _ => (ctx.basic_stage_rates i s hs).2.2.2.2.2.2.2.2.2)).trans_eq
                  prod_const_one
              rw [abs_mul, abs_of_pos hpos, abs_of_nonneg hnn]
              exact mul_le_mul_of_nonneg_left hle hpos.le
        _ = 1 := by rw [← sum_mul, sum_stageWeightPi ctx.C ctx.bounds.hsigma_pos, one_mul]
    have hrew : chainAvg ctx.C (fun s => ∏ i ∈ B, cumX ctx.C h i s) -
        chainAvg ctx.C (fun s => ∏ i ∈ B, normProfile ctx.C h i s) =
      ((∏ i ∈ B, chainLambda ctx.C h i) - 1) *
        chainAvg ctx.C (fun s => ∏ i ∈ B, normProfile ctx.C h i s) := by
      simp only [chainAvg, hlam_eq, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun s _ => by ring
    rw [hrew, abs_mul]
    calc _ ≤ (15 * (1 + ctx.C₁) * ctx.y) * 1 :=
        mul_le_mul hprod_lam havg_x_le1 (abs_nonneg _) (by positivity)
      _ = 15 * (1 + ctx.C₁) * ctx.y := mul_one _
  have hy_sq := ctx.error_le_sqrt
  have hρ_sq : (ratioRho ctx.μ) ^ (2 / 3 : ℝ) ≤ Real.sqrt ctx.y :=
    (ctx.rpow23_le_sqrt_ρ.trans ctx.sqrt_ρ_le_y).trans hy_sq
  have ht := abs_sub_le (leftRow ctx.μ B) (chainAvg ctx.C (fun s => ∏ i ∈ B, cumX ctx.C h i s))
    (chainAvg ctx.C (fun s => ∏ i ∈ B, normProfile ctx.C h i s))
  rw [leftRow] at ht ⊢
  have hL_bd : |orientedRow ctx.μ B ∅ - chainAvg ctx.C (fun s => ∏ i ∈ B, cumX ctx.C h i s)| ≤
      (2 * ctx.Ccnt + 200 * ctx.C₃) * (Real.sqrt ctx.y + 6 * K_cov * Real.sqrt ctx.y) :=
    hL'.trans (mul_le_mul_of_nonneg_left (add_le_add hρ_sq hcov_avg) (by positivity))
  have hscale_bd : |chainAvg ctx.C (fun s => ∏ i ∈ B, cumX ctx.C h i s) -
      chainAvg ctx.C (fun s => ∏ i ∈ B, normProfile ctx.C h i s)| ≤
      15 * (1 + ctx.C₁) * Real.sqrt ctx.y :=
    hscale.trans (mul_le_mul_of_nonneg_left hy_sq (by positivity))
  have hrhs : (2 * ctx.Ccnt + 200 * ctx.C₃) * (Real.sqrt ctx.y + 6 * K_cov * Real.sqrt ctx.y) +
      15 * (1 + ctx.C₁) * Real.sqrt ctx.y =
    (2 * ctx.Ccnt + 200 * ctx.C₃ + (12 * ctx.Ccnt + 1200 * ctx.C₃) * K_cov +
      15 * (1 + ctx.C₁)) * Real.sqrt ctx.y := by ring
  linarith only [ht, hL_bd, hscale_bd, hrhs]

private lemma middleTriple_cov_term_le (ctx : NeutralCtx) (a b c : Fin 4) (hbc : b ≠ c) :
    let h := scaleH ctx.μ
    let K_cov := 2000000200 + 200 * ctx.C₁ + 500 * ctx.Ccnt + 50000 * ctx.C₃
    |chainOrdAvg ctx.C (fun s t => midRateB ctx.C h a s t *
      (localOrientCov ctx.C h s b c true true + localOrientCov ctx.C h t b c false false))| ≤
      4 * K_cov * Real.sqrt ctx.y := by
  intro h K_cov
  calc _ ≤ ∑ s, ∑ t, |if s < t then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
        (midRateB ctx.C h a s t *
          (localOrientCov ctx.C h s b c true true +
            localOrientCov ctx.C h t b c false false)) else 0| :=
        (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ s, ∑ t, stageWeightPi ctx.C s * stageWeightPi ctx.C t *
        (2 * (|localOrientCov ctx.C h s b c true true| +
          |localOrientCov ctx.C h t b c false false|)) :=
        sum_le_sum fun s _ => sum_le_sum fun t _ => by
          split_ifs with hst
          · rcases (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s).eq_or_lt with hs0 | hs_pos
            · simp [← hs0]
            · rcases (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos t).eq_or_lt with ht0 | ht_pos
              · simp [← ht0]
              · have hs := (ctx.breakNoHits_pos_iff_pi_pos s).1 hs_pos
                have ht := (ctx.breakNoHits_pos_iff_pi_pos t).1 ht_pos
                have hba := ctx.comp_two_break_mid_Bm_props hst hs ht a
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos hs_pos, abs_of_pos ht_pos,
                  abs_of_nonneg hba.1]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul hba.2.1 (abs_add_le _ _) (abs_nonneg _) (by norm_num))
                  (mul_nonneg hs_pos.le ht_pos.le)
          · rw [abs_zero]
            exact mul_nonneg (mul_nonneg (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s)
              (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos t)) (by positivity)
    _ = 2 * chainAvg ctx.C (fun s => |localOrientCov ctx.C h s b c true true|) +
        2 * chainAvg ctx.C (fun t => |localOrientCov ctx.C h t b c false false|) := by
        have h1 : ∀ s t, stageWeightPi ctx.C s * stageWeightPi ctx.C t *
            (2 * (|localOrientCov ctx.C h s b c true true| +
              |localOrientCov ctx.C h t b c false false|)) =
          (2 * (stageWeightPi ctx.C s * |localOrientCov ctx.C h s b c true true|)) *
            stageWeightPi ctx.C t +
          stageWeightPi ctx.C s *
            (2 * (stageWeightPi ctx.C t * |localOrientCov ctx.C h t b c false false|)) :=
          fun _ _ => by ring
        simp only [h1, sum_add_distrib]
        congr 1
        · dsimp only [chainAvg]; rw [mul_sum]
          exact sum_congr rfl fun s _ => by
            rw [← mul_sum, sum_stageWeightPi ctx.C ctx.bounds.hsigma_pos, mul_one]
        · dsimp only [chainAvg]; rw [mul_sum]
          simp_rw [← mul_sum]
          rw [← sum_mul, sum_stageWeightPi ctx.C ctx.bounds.hsigma_pos, one_mul]
    _ ≤ 4 * K_cov * Real.sqrt ctx.y := by
        have h1 := ctx.weak_rows_cov_bounds hbc true true
        have h2 := ctx.weak_rows_cov_bounds hbc false false
        linarith only [h1, h2]

private lemma middleTriple_def_diff_le (ctx : NeutralCtx) (i j l : Fin 4) :
    let h := scaleH ctx.μ
    |chainOrdAvg ctx.C (fun s t =>
        midRateB ctx.C h i s t * midRateB ctx.C h j s t * midRateB ctx.C h l s t) -
      chainOrdAvg ctx.C (fun s t =>
        (cumX ctx.C h i t - cumX ctx.C h i s) * (cumX ctx.C h j t - cumX ctx.C h j s) *
        (cumX ctx.C h l t - cumX ctx.C h l s))| ≤
      (12 + 12 * ctx.C₁ + 48 * ctx.Ccnt + 4800 * ctx.C₃) * ctx.y := by
  intro h
  have hC1_pos : 0 < ctx.C₁ := ctx.bounds.hC₁
  have hC3_pos : 0 < ctx.C₃ := ctx.bounds.hC₃
  have hCc_pos : 0 < ctx.Ccnt := ctx.bounds.hCcnt
  have hrew : chainOrdAvg ctx.C (fun s t =>
        midRateB ctx.C h i s t * midRateB ctx.C h j s t * midRateB ctx.C h l s t) -
      chainOrdAvg ctx.C (fun s t =>
        (cumX ctx.C h i t - cumX ctx.C h i s) * (cumX ctx.C h j t - cumX ctx.C h j s) *
        (cumX ctx.C h l t - cumX ctx.C h l s)) =
    ∑ s, ∑ t, if s < t then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
      (midRateB ctx.C h i s t * midRateB ctx.C h j s t * midRateB ctx.C h l s t -
        (cumX ctx.C h i t - cumX ctx.C h i s) * (cumX ctx.C h j t - cumX ctx.C h j s) *
        (cumX ctx.C h l t - cumX ctx.C h l s)) else 0 := by
    simp only [chainOrdAvg, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    by_cases hst : s < t <;> simp [hst]; ring
  rw [hrew]
  calc _ ≤ ∑ s, ∑ t, |if s < t then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
        (midRateB ctx.C h i s t * midRateB ctx.C h j s t * midRateB ctx.C h l s t -
          (cumX ctx.C h i t - cumX ctx.C h i s) * (cumX ctx.C h j t - cumX ctx.C h j s) *
          (cumX ctx.C h l t - cumX ctx.C h l s)) else 0| :=
        (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ s, ∑ t, stageWeightPi ctx.C s * stageWeightPi ctx.C t *
        (4 * deficitE ctx.C h i s + 4 * deficitE ctx.C h j s + 4 * deficitE ctx.C h l s) :=
        sum_le_sum fun s _ => sum_le_sum fun t _ => by
          rcases (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s).eq_or_lt with hs0 | hs_pos
          · split_ifs <;> simp [← hs0]
          · have hs := (ctx.breakNoHits_pos_iff_pi_pos s).1 hs_pos
            have hei := (ctx.basic_stage_rates i s hs).2.2.1
            have hej := (ctx.basic_stage_rates j s hs).2.2.1
            have hel := (ctx.basic_stage_rates l s hs).2.2.1
            by_cases hst : s < t
            · rcases (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos t).eq_or_lt with ht0 | ht_pos
              · simp [hst, ← ht0]
              · have ht := (ctx.breakNoHits_pos_iff_pi_pos t).1 ht_pos
                simp only [hst, ↓reduceIte, abs_mul, abs_of_pos hs_pos, abs_of_pos ht_pos]
                refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hs_pos.le ht_pos.le)
                have hbj := ctx.comp_two_break_mid_Bm_props hst hs ht j
                have hbl := ctx.comp_two_break_mid_Bm_props hst hs ht l
                have hdX : ∀ a : Fin 4, 0 ≤ cumX ctx.C h a t - cumX ctx.C h a s ∧
                    cumX ctx.C h a t - cumX ctx.C h a s ≤ 2 := fun a => by
                  have hba := ctx.comp_two_break_mid_Bm_props hst hs ht a
                  have h1 := midRateB_eq_sub_cumX ctx.C h a hst
                  have hbt := ctx.basic_stage_rates a t ht; have hbs := ctx.basic_stage_rates a s hs
                  have hX : cumX ctx.C h a t ≤ 2 := hbt.2.2.2.2.2.1.trans
                    ((ctx.lambda_bounds a).2.trans (by norm_num))
                  exact ⟨by linarith only [h1, hba.1, hbs.2.2.1],
                            by linarith only [hX, hbs.2.2.2.2.1]⟩
                have hdi := hdX i; have hdj := hdX j
                have heq : midRateB ctx.C h i s t * midRateB ctx.C h j s t *
                  midRateB ctx.C h l s t -
                    (cumX ctx.C h i t - cumX ctx.C h i s) * (cumX ctx.C h j t - cumX ctx.C h j s) *
                    (cumX ctx.C h l t - cumX ctx.C h l s) =
                  -(deficitE ctx.C h i s * (midRateB ctx.C h j s t * midRateB ctx.C h l s t) +
                    deficitE ctx.C h j s *
                      ((cumX ctx.C h i t - cumX ctx.C h i s) * midRateB ctx.C h l s t) +
                    deficitE ctx.C h l s * ((cumX ctx.C h i t - cumX ctx.C h i s) *
                      (cumX ctx.C h j t - cumX ctx.C h j s))) := by
                  rw [midRateB_eq_sub_cumX ctx.C h i hst, midRateB_eq_sub_cumX ctx.C h j hst,
                    midRateB_eq_sub_cumX ctx.C h l hst]; ring
                rw [heq, abs_neg, abs_of_nonneg (add_nonneg (add_nonneg
                  (mul_nonneg hei (mul_nonneg hbj.1 hbl.1))
                  (mul_nonneg hej (mul_nonneg hdi.1 hbl.1)))
                  (mul_nonneg hel (mul_nonneg hdi.1 hdj.1)))]
                have hp1 : midRateB ctx.C h j s t * midRateB ctx.C h l s t ≤ 4 :=
                  (mul_le_mul hbj.2.1 hbl.2.1 hbl.1 (by norm_num)).trans (by norm_num)
                have hp2 : (cumX ctx.C h i t - cumX ctx.C h i s) * midRateB ctx.C h l s t ≤ 4 :=
                  (mul_le_mul hdi.2 hbl.2.1 hbl.1 (by norm_num)).trans (by norm_num)
                have hp3 : (cumX ctx.C h i t - cumX ctx.C h i s) *
                  (cumX ctx.C h j t - cumX ctx.C h j s) ≤ 4 :=
                  (mul_le_mul hdi.2 hdj.2 hdj.1 (by norm_num)).trans (by norm_num)
                exact add_le_add (add_le_add
                  ((mul_le_mul_of_nonneg_left hp1 hei).trans_eq (mul_comm _ _))
                  ((mul_le_mul_of_nonneg_left hp2 hej).trans_eq (mul_comm _ _)))
                  ((mul_le_mul_of_nonneg_left hp3 hel).trans_eq (mul_comm _ _))
            · simp only [hst, ↓reduceIte, abs_zero]
              exact mul_nonneg
                (mul_nonneg hs_pos.le (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos t))
                (by linarith only [hei, hej, hel])
    _ = 4 * chainAvg ctx.C (deficitE ctx.C h i) + 4 * chainAvg ctx.C (deficitE ctx.C h j) +
        4 * chainAvg ctx.C (deficitE ctx.C h l) := by
        have h1 : ∀ s, (∑ t, stageWeightPi ctx.C s * stageWeightPi ctx.C t *
            (4 * deficitE ctx.C h i s + 4 * deficitE ctx.C h j s + 4 * deficitE ctx.C h l s)) =
          stageWeightPi ctx.C s * (4 * deficitE ctx.C h i s + 4 * deficitE ctx.C h j s +
            4 * deficitE ctx.C h l s) := fun s => by
          have h2 : ∀ t, stageWeightPi ctx.C s * stageWeightPi ctx.C t *
              (4 * deficitE ctx.C h i s + 4 * deficitE ctx.C h j s + 4 * deficitE ctx.C h l s) =
            stageWeightPi ctx.C t * (stageWeightPi ctx.C s *
              (4 * deficitE ctx.C h i s + 4 * deficitE ctx.C h j s + 4 * deficitE ctx.C h l s)) :=
                fun _ => by ring
          simp only [h2, ← sum_mul, sum_stageWeightPi ctx.C ctx.bounds.hsigma_pos, one_mul]
        rw [sum_congr rfl fun s _ => h1 s]
        simp only [chainAvg, mul_add, sum_add_distrib, mul_sum]
        congr 1
        · congr 1 <;> exact sum_congr rfl fun s _ => by ring
        · exact sum_congr rfl fun s _ => by ring
    _ ≤ (12 + 12 * ctx.C₁ + 48 * ctx.Ccnt + 4800 * ctx.C₃) * ctx.y := by
        have h1 := (ctx.deficit_avg_le i).trans
          (mul_le_mul_of_nonneg_left ctx.sqrt_ρ_le_y (by positivity))
        have h2 := (ctx.deficit_avg_le j).trans
          (mul_le_mul_of_nonneg_left ctx.sqrt_ρ_le_y (by positivity))
        have h3 := (ctx.deficit_avg_le l).trans
          (mul_le_mul_of_nonneg_left ctx.sqrt_ρ_le_y (by positivity))
        linarith only [h1, h2, h3]

private lemma middleTriple_scale_diff_le (ctx : NeutralCtx) {i j l : Fin 4}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    let h := scaleH ctx.μ
    |chainOrdAvg ctx.C (fun s t =>
        (cumX ctx.C h i t - cumX ctx.C h i s) * (cumX ctx.C h j t - cumX ctx.C h j s) *
        (cumX ctx.C h l t - cumX ctx.C h l s)) -
      chainOrdAvg ctx.C (fun s t =>
        (normProfile ctx.C h i t - normProfile ctx.C h i s) *
        (normProfile ctx.C h j t - normProfile ctx.C h j s) *
        (normProfile ctx.C h l t - normProfile ctx.C h l s))| ≤
      15 * (1 + ctx.C₁) * ctx.y := by
  intro h
  have hC1_pos : 0 < ctx.C₁ := ctx.bounds.hC₁
  have hy_pos : 0 < ctx.y := ctx.hW.y_pos
  have hlam_eq : ∀ s t, (cumX ctx.C h i t - cumX ctx.C h i s) *
      (cumX ctx.C h j t - cumX ctx.C h j s) * (cumX ctx.C h l t - cumX ctx.C h l s) =
    (chainLambda ctx.C h i * chainLambda ctx.C h j * chainLambda ctx.C h l) *
      ((normProfile ctx.C h i t - normProfile ctx.C h i s) *
       (normProfile ctx.C h j t - normProfile ctx.C h j s) *
       (normProfile ctx.C h l t - normProfile ctx.C h l s)) := fun s t => by
    have hi_pos : 0 < chainLambda ctx.C h i := by linarith only [(ctx.lambda_bounds i).1]
    have hj_pos : 0 < chainLambda ctx.C h j := by linarith only [(ctx.lambda_bounds j).1]
    have hl_pos : 0 < chainLambda ctx.C h l := by linarith only [(ctx.lambda_bounds l).1]
    simp only [normProfile]; field_simp [hi_pos.ne', hj_pos.ne', hl_pos.ne']
  have hlam3 : |chainLambda ctx.C h i * chainLambda ctx.C h j * chainLambda ctx.C h l - 1| ≤
      15 * (1 + ctx.C₁) * ctx.y := by
    have hp := ctx.lambda_product_error {i, j, l}
    rw [prod_insert (by simp [hij, hil]), prod_pair hjl, ← mul_assoc] at hp
    exact hp
  have hord_le1 : |chainOrdAvg ctx.C (fun s t =>
      (normProfile ctx.C h i t - normProfile ctx.C h i s) *
      (normProfile ctx.C h j t - normProfile ctx.C h j s) *
      (normProfile ctx.C h l t - normProfile ctx.C h l s))| ≤ 1 := by
    refine ctx.abs_chainOrdAvg_le _ 1 zero_le_one fun s t hst hs ht => ?_
    have hd (a : Fin 4) : |normProfile ctx.C h a t - normProfile ctx.C h a s| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (ctx.normProfile_mono a hs ht hst.le))]
      have h1 := (ctx.basic_stage_rates a t ht).2.2.2.2.2.2.2.2
      have h2 := (ctx.basic_stage_rates a s hs).2.2.2.2.2.2.2.2
      exact (sub_le_self _ h2.1).trans h1.2
    rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hd l)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (hd j)).trans (hd i))
  have hrew : chainOrdAvg ctx.C (fun s t =>
        (cumX ctx.C h i t - cumX ctx.C h i s) * (cumX ctx.C h j t - cumX ctx.C h j s) *
        (cumX ctx.C h l t - cumX ctx.C h l s)) -
      chainOrdAvg ctx.C (fun s t =>
        (normProfile ctx.C h i t - normProfile ctx.C h i s) *
        (normProfile ctx.C h j t - normProfile ctx.C h j s) *
        (normProfile ctx.C h l t - normProfile ctx.C h l s)) =
    (chainLambda ctx.C h i * chainLambda ctx.C h j * chainLambda ctx.C h l - 1) *
      chainOrdAvg ctx.C (fun s t =>
        (normProfile ctx.C h i t - normProfile ctx.C h i s) *
        (normProfile ctx.C h j t - normProfile ctx.C h j s) *
        (normProfile ctx.C h l t - normProfile ctx.C h l s)) := by
    simp only [chainOrdAvg, hlam_eq, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    by_cases hst : s < t <;> simp [hst]; ring
  rw [hrew, abs_mul]
  calc _ ≤ (15 * (1 + ctx.C₁) * ctx.y) * 1 :=
      mul_le_mul hlam3 hord_le1 (abs_nonneg _) (by positivity)
    _ = 15 * (1 + ctx.C₁) * ctx.y := mul_one _

/-- `|M_{ijl} - [Δ_i Δ_j Δ_l]| = O(√y)` for distinct `i, j, l : Fin 4`. -/
lemma weak_rows_middleTriple_bound (ctx : NeutralCtx) {i j l : Fin 4}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    let h := scaleH ctx.μ
    let K_cov := 2000000200 + 200 * ctx.C₁ + 500 * ctx.Ccnt + 50000 * ctx.C₃
    |middleRow ctx.μ {i, j, l} - chainOrdAvg ctx.C (fun s t =>
        (normProfile ctx.C h i t - normProfile ctx.C h i s) *
        (normProfile ctx.C h j t - normProfile ctx.C h j s) *
        (normProfile ctx.C h l t - normProfile ctx.C h l s))| ≤
      (2000000030 + 30 * ctx.C₁ + 50 * ctx.Ccnt + 7000 * ctx.C₃ + 12 * K_cov) *
        Real.sqrt ctx.y := by
  intro h K_cov
  have hC1_pos : 0 < ctx.C₁ := ctx.bounds.hC₁
  have hC3_pos : 0 < ctx.C₃ := ctx.bounds.hC₃
  have hCc_pos : 0 < ctx.Ccnt := ctx.bounds.hCcnt
  have hM := ctx.middleRow_triple_approx hij hil hjl
  dsimp only at hM
  have hy_sq := ctx.error_le_sqrt
  have hρ_sq : (ratioRho ctx.μ) ^ (2 / 3 : ℝ) ≤ Real.sqrt ctx.y :=
    (ctx.rpow23_le_sqrt_ρ.trans ctx.sqrt_ρ_le_y).trans hy_sq
  have hlin : chainOrdAvg ctx.C (fun s t =>
        midRateB ctx.C h i s t * midRateB ctx.C h j s t * midRateB ctx.C h l s t +
        midRateB ctx.C h l s t * (localOrientCov ctx.C h s i j true true +
          localOrientCov ctx.C h t i j false false) +
        midRateB ctx.C h j s t * (localOrientCov ctx.C h s i l true true +
          localOrientCov ctx.C h t i l false false) +
        midRateB ctx.C h i s t * (localOrientCov ctx.C h s j l true true +
          localOrientCov ctx.C h t j l false false)) =
      chainOrdAvg ctx.C (fun s t => midRateB ctx.C h i s t * midRateB ctx.C h j s t *
        midRateB ctx.C h l s t) +
      chainOrdAvg ctx.C (fun s t => midRateB ctx.C h l s t *
        (localOrientCov ctx.C h s i j true true + localOrientCov ctx.C h t i j false false)) +
      chainOrdAvg ctx.C (fun s t => midRateB ctx.C h j s t *
        (localOrientCov ctx.C h s i l true true + localOrientCov ctx.C h t i l false false)) +
      chainOrdAvg ctx.C (fun s t => midRateB ctx.C h i s t *
        (localOrientCov ctx.C h s j l true true + localOrientCov ctx.C h t j l false false)) := by
    simp only [chainOrdAvg, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    by_cases hst : s < t <;> simp [hst]; ring
  rw [hlin] at hM
  have hM_sq := hM.trans (mul_le_mul_of_nonneg_left hρ_sq (by positivity))
  have hdef_sq := (ctx.middleTriple_def_diff_le i j l).trans
    (mul_le_mul_of_nonneg_left hy_sq (by positivity))
  have hscale_sq := (ctx.middleTriple_scale_diff_le hij hil hjl).trans
    (mul_le_mul_of_nonneg_left hy_sq (by positivity))
  have hc1 := ctx.middleTriple_cov_term_le l i j hij
  have hc2 := ctx.middleTriple_cov_term_le j i l hil
  have hc3 := ctx.middleTriple_cov_term_le i j l hjl
  have h1 := abs_le.1 hM_sq; have h2 := abs_le.1 hc1; have h3 := abs_le.1 hc2; have h4 :=
    abs_le.1 hc3
  have h5 := abs_le.1 hdef_sq; have h6 := abs_le.1 hscale_sq
  have hrem : 0 ≤ (3 + 3 * ctx.C₁ + 2 * ctx.Ccnt + 198 * ctx.C₃) * Real.sqrt ctx.y :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  dsimp only [K_cov] at hc1 hc2 hc3 h2 h3 h4 ⊢
  rw [abs_le]
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2,
    h6.1, h6.2, hrem]

end Percolation.BondChain.NeutralCtx
