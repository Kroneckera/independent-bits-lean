/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.CovarianceAverages
public import Percolation.Undecidability.Chain.WeakRows.MiddleRow

/-!
# From the diagonal defect to absolute covariances

See `GUIDE.md` §10. The middle-pair reading controls the diagonal sum with squared
weights. Cauchy–Schwarz and the unweighted bound recover the mean absolute left-left
covariance; the row and column estimates then give all four orientations.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.NeutralCtx

private lemma weak_rows_cov_mid_diff_le (ctx : NeutralCtx) (i j : Fin 4) :
    let h := scaleH ctx.μ
    |chainOrdAvg ctx.C (fun s t =>
        (cumX ctx.C h i t - cumX ctx.C h i s) * (cumX ctx.C h j t - cumX ctx.C h j s)) -
      chainOrdAvg ctx.C (fun s t => midRateB ctx.C h i s t * midRateB ctx.C h j s t)| ≤
      (4 + 4 * ctx.C₁ + 16 * ctx.Ccnt + 1600 * ctx.C₃) * ctx.y := by
  intro h
  have hC1_pos : 0 < ctx.C₁ := ctx.bounds.hC₁
  have hC3_pos : 0 < ctx.C₃ := ctx.bounds.hC₃
  have hCc_pos : 0 < ctx.Ccnt := ctx.bounds.hCcnt
  have hrew : chainOrdAvg ctx.C (fun s t =>
        (cumX ctx.C h i t - cumX ctx.C h i s) * (cumX ctx.C h j t - cumX ctx.C h j s)) -
      chainOrdAvg ctx.C (fun s t => midRateB ctx.C h i s t * midRateB ctx.C h j s t) =
    ∑ s, ∑ t, if s < t then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
      ((cumX ctx.C h i t - cumX ctx.C h i s) * (cumX ctx.C h j t - cumX ctx.C h j s) -
        midRateB ctx.C h i s t * midRateB ctx.C h j s t) else 0 := by
    simp only [chainOrdAvg, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    by_cases hst : s < t <;> simp [hst]; ring
  rw [hrew]
  calc _ ≤ ∑ s, ∑ t, |if s < t then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
        ((cumX ctx.C h i t - cumX ctx.C h i s) * (cumX ctx.C h j t - cumX ctx.C h j s) -
          midRateB ctx.C h i s t * midRateB ctx.C h j s t) else 0| :=
        (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ s, ∑ t, stageWeightPi ctx.C s * stageWeightPi ctx.C t *
        (2 * deficitE ctx.C h i s + 2 * deficitE ctx.C h j s) := by
        refine sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
        rcases (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s).eq_or_lt with hs0 | hs_pos
        · split_ifs <;> simp [← hs0]
        · have hs := (ctx.breakNoHits_pos_iff_pi_pos s).1 hs_pos
          have hbs_i := ctx.basic_stage_rates i s hs; have hbs_j := ctx.basic_stage_rates j s hs
          by_cases hst : s < t
          · rcases (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos t).eq_or_lt with ht0 | ht_pos
            · simp [hst, ← ht0]
            · have ht := (ctx.breakNoHits_pos_iff_pi_pos t).1 ht_pos
              have hbt_i := ctx.basic_stage_rates i t ht; have hbt_j := ctx.basic_stage_rates j t ht
              simp only [hst, ↓reduceIte, abs_mul, abs_of_pos hs_pos, abs_of_pos ht_pos]
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hs_pos.le ht_pos.le)
              have hbi := midRateB_eq_sub_cumX ctx.C h i hst
              have hbj := midRateB_eq_sub_cumX ctx.C h j hst
              have hbi_nn : 0 ≤ midRateB ctx.C h i s t := add_nonneg (add_nonneg hbs_i.2.1
                (sum_nonneg fun z _ =>
                  div_nonneg (bernProb_nonneg (ctx.C.stages z).isBias _) ctx.h_pos.le)) hbt_i.1
              have hbi_le : midRateB ctx.C h i s t ≤ 2 := by
                have hX : cumX ctx.C h i t ≤ 2 := hbt_i.2.2.2.2.2.1.trans
                  ((ctx.lambda_bounds i).2.trans (by norm_num))
                linarith only [hbi, hX, hbs_i.2.2.2.2.1, hbs_i.2.2.1]
              have hdXj_nn : 0 ≤ cumX ctx.C h j t - cumX ctx.C h j s := by
                have hbj_nn : 0 ≤ midRateB ctx.C h j s t := add_nonneg (add_nonneg hbs_j.2.1
                  (sum_nonneg fun z _ =>
                    div_nonneg (bernProb_nonneg (ctx.C.stages z).isBias _) ctx.h_pos.le)) hbt_j.1
                linarith only [hbj, hbj_nn, hbs_j.2.2.1]
              have hdXj_le : cumX ctx.C h j t - cumX ctx.C h j s ≤ 2 := by
                have hX : cumX ctx.C h j t ≤ 2 := hbt_j.2.2.2.2.2.1.trans
                  ((ctx.lambda_bounds j).2.trans (by norm_num))
                linarith only [hX, hbs_j.2.2.2.2.1]
              have heq : (cumX ctx.C h i t - cumX ctx.C h i s) *
                (cumX ctx.C h j t - cumX ctx.C h j s) -
                  midRateB ctx.C h i s t * midRateB ctx.C h j s t =
                deficitE ctx.C h i s * (cumX ctx.C h j t - cumX ctx.C h j s) +
                midRateB ctx.C h i s t * deficitE ctx.C h j s := by rw [hbi, hbj]; ring
              rw [heq, abs_of_nonneg (add_nonneg (mul_nonneg hbs_i.2.2.1 hdXj_nn)
                (mul_nonneg hbi_nn hbs_j.2.2.1))]
              nlinarith only [hbs_i.2.2.1, hbs_j.2.2.1, hbi_nn, hbi_le, hdXj_nn, hdXj_le]
          · simp only [hst, ↓reduceIte, abs_zero]
            exact mul_nonneg
              (mul_nonneg hs_pos.le (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos t))
              (by linarith only [hbs_i.2.2.1, hbs_j.2.2.1])
    _ = 2 * chainAvg ctx.C (deficitE ctx.C h i) + 2 * chainAvg ctx.C (deficitE ctx.C h j) := by
        have h1 : ∀ s, (∑ t, stageWeightPi ctx.C s * stageWeightPi ctx.C t *
            (2 * deficitE ctx.C h i s + 2 * deficitE ctx.C h j s)) =
            stageWeightPi ctx.C s * (2 * deficitE ctx.C h i s + 2 * deficitE ctx.C h j s) :=
              fun s => by
          have h2 : ∀ t, stageWeightPi ctx.C s * stageWeightPi ctx.C t *
              (2 * deficitE ctx.C h i s + 2 * deficitE ctx.C h j s) =
            stageWeightPi ctx.C t * (stageWeightPi ctx.C s *
              (2 * deficitE ctx.C h i s + 2 * deficitE ctx.C h j s)) := fun _ => by ring
          simp only [h2, ← sum_mul, sum_stageWeightPi ctx.C ctx.bounds.hsigma_pos, one_mul]
        rw [sum_congr rfl fun s _ => h1 s]
        simp only [chainAvg, mul_add, sum_add_distrib, mul_sum]
        congr 1 <;> exact sum_congr rfl fun s _ => by ring
    _ ≤ (4 + 4 * ctx.C₁ + 16 * ctx.Ccnt + 1600 * ctx.C₃) * ctx.y := by
        have hdi := (ctx.deficit_avg_le i).trans
          (mul_le_mul_of_nonneg_left ctx.sqrt_ρ_le_y (by positivity))
        have hdj := (ctx.deficit_avg_le j).trans
          (mul_le_mul_of_nonneg_left ctx.sqrt_ρ_le_y (by positivity))
        linarith only [hdi, hdj]

private lemma weak_rows_cov_diag_le (ctx : NeutralCtx) {i j : Fin 4} (hij : i ≠ j) :
    let h := scaleH ctx.μ
    (∑ s : Fin ctx.C.len, stageWeightPi ctx.C s ^ 2 *
        localOrientCov ctx.C h s i j false false) ≤
      (2000000100 + 100 * ctx.C₁ + 250 * ctx.Ccnt + 25000 * ctx.C₃) * ctx.y := by
  classical
  intro h
  set ρ := ratioRho ctx.μ
  have hC1_pos : 0 < ctx.C₁ := ctx.bounds.hC₁
  have hC3_pos : 0 < ctx.C₃ := ctx.bounds.hC₃
  have hCc_pos : 0 < ctx.Ccnt := ctx.bounds.hCcnt
  have hy_pos : 0 < ctx.y := ctx.hW.y_pos
  let c (s : Fin ctx.C.len) : ℝ := localOrientCov ctx.C h s i j false false
  have hρy : ρ ^ (2 / 3 : ℝ) ≤ ctx.y := ctx.rpow23_le_sqrt_ρ.trans ctx.sqrt_ρ_le_y
  have hHij := ((ctx.orientedRow_approx (L := {i, j}) (R := ∅) (disjoint_empty_right _)).2.1
    i j hij rfl rfl).trans (mul_le_mul_of_nonneg_left hρy (by positivity))
  have hHi := (ctx.orientedRow_approx (L := {i}) (R := ∅) (disjoint_empty_right _)).1
  have hHj := (ctx.orientedRow_approx (L := {j}) (R := ∅) (disjoint_empty_right _)).1
  simp only [prod_singleton, prod_empty, mul_one, sum_empty,
    sum_singleton, lt_self_iff_false, ↓reduceIte, add_zero] at hHi hHj
  have hcov0 : chainAvg ctx.C (fun _ => (0 : ℝ)) = 0 := by simp [chainAvg]
  rw [hcov0, add_zero] at hHi hHj
  have hHi_y := hHi.trans (mul_le_mul_of_nonneg_left hρy (by positivity))
  have hHj_y := hHj.trans (mul_le_mul_of_nonneg_left hρy (by positivity))
  have hMij := (ctx.middleRow_pair_approx hij).trans
    (add_le_add (mul_le_mul_of_nonneg_left hρy (by positivity)) le_rfl)
  have hrc := ctx.cov_row_col_avg_le hij
  have hHi_le2 : |orientedRow ctx.μ {j} ∅| ≤ 2 := by
    have hnn_L : 0 ≤ orientedRow ctx.μ {j} ∅ := by
      rw [orientedRow]; refine div_nonneg ?_ (mul_pos ctx.hW.massO_pos (pow_pos ctx.h_pos _)).le
      rw [← ctx.hC, lawProb]; exact sum_nonneg fun π _ => by
        rw [Set.indicator_apply]; split_ifs
        · rw [chainLawEight, lawMap_apply]
          exact sum_nonneg fun σ _ => by
            split_ifs
            · exact bernProb_nonneg ctx.C.isBias_toBias _
            · exact le_rfl
        · exact le_rfl
    have hnn_R : 0 ≤ orientedRow ctx.μ ∅ {j} := by
      rw [orientedRow]; refine div_nonneg ?_ (mul_pos ctx.hW.massO_pos (pow_pos ctx.h_pos _)).le
      rw [← ctx.hC, lawProb]; exact sum_nonneg fun π _ => by
        rw [Set.indicator_apply]; split_ifs
        · rw [chainLawEight, lawMap_apply]
          exact sum_nonneg fun σ _ => by
            split_ifs
            · exact bernProb_nonneg ctx.C.isBias_toBias _
            · exact le_rfl
        · exact le_rfl
    have hsat := (abs_le.1 (ctx.hW.single_sat j)).2
    have hact := (abs_le.1 (ctx.hW.weak_activity j)).2
    rw [abs_of_nonneg hnn_L]; linarith only [hnn_R, hsat, hact, ctx.sqrt_ρ_le_y, ctx.bounds.hy16]
  have havgXi_bd : |chainAvg ctx.C (cumX ctx.C h i)| ≤ 2 := by
    calc _ ≤ ∑ s, |stageWeightPi ctx.C s * cumX ctx.C h i s| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ s, stageWeightPi ctx.C s * 2 := sum_le_sum fun s _ => by
          rcases (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s).eq_or_lt with h0 | hpos
          · simp [← h0]
          · have hb := ctx.basic_stage_rates i s ((ctx.breakNoHits_pos_iff_pi_pos s).1 hpos)
            rw [abs_mul, abs_of_pos hpos, abs_of_nonneg hb.2.2.2.2.1]
            exact mul_le_mul_of_nonneg_left
              (hb.2.2.2.2.2.1.trans ((ctx.lambda_bounds i).2.trans (by norm_num))) hpos.le
      _ = 2 := by rw [← sum_mul, sum_stageWeightPi ctx.C ctx.bounds.hsigma_pos, one_mul]
  have hprod_err : |leftRow ctx.μ {i} * leftRow ctx.μ {j} -
      chainAvg ctx.C (cumX ctx.C h i) * chainAvg ctx.C (cumX ctx.C h j)| ≤
      (8 * ctx.Ccnt + 800 * ctx.C₃) * ctx.y := by
    rw [leftRow, leftRow, show orientedRow ctx.μ {i} ∅ * orientedRow ctx.μ {j} ∅ -
        chainAvg ctx.C (cumX ctx.C h i) * chainAvg ctx.C (cumX ctx.C h j) =
      (orientedRow ctx.μ {i} ∅ - chainAvg ctx.C (cumX ctx.C h i)) * orientedRow ctx.μ {j} ∅ +
      chainAvg ctx.C (cumX ctx.C h i) *
        (orientedRow ctx.μ {j} ∅ - chainAvg ctx.C (cumX ctx.C h j)) by ring]
    have ht := abs_add_le
      ((orientedRow ctx.μ {i} ∅ - chainAvg ctx.C (cumX ctx.C h i)) * orientedRow ctx.μ {j} ∅)
      (chainAvg ctx.C (cumX ctx.C h i) *
        (orientedRow ctx.μ {j} ∅ - chainAvg ctx.C (cumX ctx.C h j)))
    have h1 : |(orientedRow ctx.μ {i} ∅ - chainAvg ctx.C (cumX ctx.C h i)) *
      orientedRow ctx.μ {j} ∅| ≤
        (2 * ctx.Ccnt + 200 * ctx.C₃) * ctx.y * 2 := by
      rw [abs_mul]; exact mul_le_mul hHi_y hHi_le2 (abs_nonneg _) (by positivity)
    have h2 : |chainAvg ctx.C (cumX ctx.C h i) *
        (orientedRow ctx.μ {j} ∅ - chainAvg ctx.C (cumX ctx.C h j))| ≤
        2 * ((2 * ctx.Ccnt + 200 * ctx.C₃) * ctx.y) := by
      rw [abs_mul]; exact mul_le_mul havgXi_bd hHj_y (abs_nonneg _) (by norm_num)
    linarith only [ht, h1, h2]
  have hmid_diff := ctx.weak_rows_cov_mid_diff_le i j
  have hRR_diff : |chainOrdAvg ctx.C (fun s t => localOrientCov ctx.C h s i j true true - c s)| ≤
      2 * (25 + 30 * ctx.C₁ + 90 * ctx.Ccnt + 9000 * ctx.C₃) * ctx.y := by
    calc _ ≤ ∑ s, ∑ t, |if s < t then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
          (localOrientCov ctx.C h s i j true true - c s) else 0| :=
          (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
      _ ≤ ∑ s, ∑ t, stageWeightPi ctx.C s * stageWeightPi ctx.C t *
          |localOrientCov ctx.C h s i j true true - c s| :=
          sum_le_sum fun s _ => sum_le_sum fun t _ => by
            split_ifs
            · rw [abs_mul, abs_mul,
              abs_of_nonneg (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s),
                abs_of_nonneg (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos t)]
            · rw [abs_zero]
              exact mul_nonneg (mul_nonneg (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s)
                (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos t)) (abs_nonneg _)
      _ = chainAvg ctx.C (fun s => |localOrientCov ctx.C h s i j true true - c s|) := by
          refine sum_congr rfl fun s _ => ?_
          have h2 : ∀ t, stageWeightPi ctx.C s * stageWeightPi ctx.C t *
              |localOrientCov ctx.C h s i j true true - c s| =
            stageWeightPi ctx.C t * (stageWeightPi ctx.C s *
              |localOrientCov ctx.C h s i j true true - c s|) := fun _ => by ring
          simp only [h2, ← sum_mul, sum_stageWeightPi ctx.C ctx.bounds.hsigma_pos, one_mul]
      _ ≤ 2 * (25 + 30 * ctx.C₁ + 90 * ctx.Ccnt + 9000 * ctx.C₃) * ctx.y := hrc.2.2.2
  have hid : (∑ s : Fin ctx.C.len, stageWeightPi ctx.C s ^ 2 * c s) =
      (leftRow ctx.μ {i, j} - leftRow ctx.μ {i} * leftRow ctx.μ {j} - middleRow ctx.μ {i, j}) -
      (orientedRow ctx.μ {i, j} ∅ - chainAvg ctx.C (fun s =>
        cumX ctx.C h i s * cumX ctx.C h j s + c s)) +
      (leftRow ctx.μ {i} * leftRow ctx.μ {j} -
        chainAvg ctx.C (cumX ctx.C h i) * chainAvg ctx.C (cumX ctx.C h j)) +
      (middleRow ctx.μ {i, j} - chainOrdAvg ctx.C (fun s t =>
        midRateB ctx.C h i s t * midRateB ctx.C h j s t +
        localOrientCov ctx.C h s i j true true + c t)) -
      (chainOrdAvg ctx.C (fun s t =>
        (cumX ctx.C h i t - cumX ctx.C h i s) * (cumX ctx.C h j t - cumX ctx.C h j s)) -
        chainOrdAvg ctx.C (fun s t => midRateB ctx.C h i s t * midRateB ctx.C h j s t)) +
      chainOrdAvg ctx.C (fun s t => localOrientCov ctx.C h s i j true true - c s) := by
    have hcov_id := chainOrdAvg_sub_mul_sub ctx.C ctx.bounds.hsigma_pos
      (cumX ctx.C h i) (cumX ctx.C h j)
    have hdg_id := chainAvg_sub_ordAvg_add ctx.C ctx.bounds.hsigma_pos c
    have hlin1 : chainAvg ctx.C (fun s => cumX ctx.C h i s * cumX ctx.C h j s + c s) =
        chainAvg ctx.C (fun s => cumX ctx.C h i s * cumX ctx.C h j s) + chainAvg ctx.C c := by
      simp only [chainAvg, mul_add, sum_add_distrib]
    have hlin2 : chainOrdAvg ctx.C (fun s t =>
          midRateB ctx.C h i s t * midRateB ctx.C h j s t +
          localOrientCov ctx.C h s i j true true + c t) =
        chainOrdAvg ctx.C (fun s t => midRateB ctx.C h i s t * midRateB ctx.C h j s t) +
        chainOrdAvg ctx.C (fun s t => c s + c t) +
        chainOrdAvg ctx.C (fun s t => localOrientCov ctx.C h s i j true true - c s) := by
      simp only [chainOrdAvg, ← sum_add_distrib]
      refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
      by_cases hst : s < t <;> simp [hst]; ring
    rw [leftRow]; linarith only [hcov_id, hdg_id, hlin1, hlin2]
  change (∑ s : Fin ctx.C.len, stageWeightPi ctx.C s ^ 2 * c s) ≤ _
  rw [hid]
  have h1 := (abs_le.1 (ctx.hW.pair_cov i j hij)).2
  have h2 := (abs_le.1 hHij).1
  have h3 := (abs_le.1 hprod_err).2
  have h4 := (abs_le.1 hMij).2
  have h5 := (abs_le.1 hmid_diff).1
  have h6 := (abs_le.1 hRR_diff).2
  have hrem : 0 ≤ (41 + 36 * ctx.C₁ + 44 * ctx.Ccnt + 4198 * ctx.C₃) * ctx.y := by positivity
  linarith only [h1, h2, h3, h4, h5, h6, hrem]

private lemma weak_rows_cov_LL_avg_le (ctx : NeutralCtx) {i j : Fin 4} (hij : i ≠ j) :
    let h := scaleH ctx.μ
    let K_diag := 2000000100 + 100 * ctx.C₁ + 250 * ctx.Ccnt + 25000 * ctx.C₃
    chainAvg ctx.C (fun s => |localOrientCov ctx.C h s i j false false|) ≤
      (K_diag + 1) * Real.sqrt ctx.y := by
  intro h K_diag
  have hC1_pos : 0 < ctx.C₁ := ctx.bounds.hC₁
  have hC3_pos : 0 < ctx.C₃ := ctx.bounds.hC₃
  have hCc_pos : 0 < ctx.Ccnt := ctx.bounds.hCcnt
  have hy_pos : 0 < ctx.y := ctx.hW.y_pos
  let c (s : Fin ctx.C.len) : ℝ := localOrientCov ctx.C h s i j false false
  set S_pos : Finset (Fin ctx.C.len) := univ.filter fun s => 0 < stageWeightPi ctx.C s
  have hc_nn : ∀ s ∈ S_pos, 0 ≤ c s := fun s hs =>
    ctx.localOrientCov_LL_nonneg s ((ctx.breakNoHits_pos_iff_pi_pos s).1
      (mem_filter.1 hs).2) hij
  have hunw_le : (∑ s ∈ S_pos, c s) ≤ 4 := by
    calc (∑ s ∈ S_pos, c s)
        ≤ ∑ s ∈ S_pos, (stageRateM ctx.C h s i * stageRateM ctx.C h s j +
            (ctx.C.stages s).hitCov (weakProbe i) (weakProbe j) / h ^ 2) :=
          sum_le_sum fun s hs => ctx.localOrientCov_LL_le_prod_add_cov s
            ((ctx.breakNoHits_pos_iff_pi_pos s).1 (mem_filter.1 hs).2) hij
      _ ≤ ∑ s : Fin ctx.C.len, (stageRateM ctx.C h s i * stageRateM ctx.C h s j +
            (ctx.C.stages s).hitCov (weakProbe i) (weakProbe j) / h ^ 2) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s _ _ =>
            add_nonneg (mul_nonneg (div_nonneg (bernProb_nonneg (ctx.C.stages s).isBias _)
              ctx.h_pos.le)
              (div_nonneg (bernProb_nonneg (ctx.C.stages s).isBias _) ctx.h_pos.le))
              (div_nonneg (hitCov_nonneg ctx.C s _ _) (sq_nonneg _))
      _ = (∑ s, stageRateM ctx.C h s i * stageRateM ctx.C h s j) +
          (∑ s, (ctx.C.stages s).hitCov (weakProbe i) (weakProbe j) / h ^ 2) :=
            sum_add_distrib
      _ ≤ chainLambda ctx.C h i * chainLambda ctx.C h j + ctx.C₁ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ) :=
          by
          refine add_le_add ?_ (ctx.sum_hitCov_le hij)
          rw [chainLambda, chainLambda, sum_mul_sum]
          exact sum_le_sum fun s _ =>
            single_le_sum (f := fun t => stageRateM ctx.C h s i * stageRateM ctx.C h t j)
              (fun t _ =>
                mul_nonneg (div_nonneg (bernProb_nonneg (ctx.C.stages s).isBias _) ctx.h_pos.le)
                (div_nonneg (bernProb_nonneg (ctx.C.stages t).isBias _) ctx.h_pos.le))
              (mem_univ s)
      _ ≤ (3 / 2) * (3 / 2) + 1 := add_le_add
          (mul_le_mul (ctx.lambda_bounds i).2 (ctx.lambda_bounds j).2
            (by linarith only [(ctx.lambda_bounds j).1]) (by norm_num)) ctx.bounds.hC1_rho
      _ ≤ 4 := by norm_num
  have hdiag_Spos : (∑ s ∈ S_pos, stageWeightPi ctx.C s ^ 2 * c s) ≤ K_diag * ctx.y := by
    have heq : (∑ s ∈ S_pos, stageWeightPi ctx.C s ^ 2 * c s) =
        ∑ s : Fin ctx.C.len, stageWeightPi ctx.C s ^ 2 * c s := by
      rw [sum_filter]
      refine sum_congr rfl fun s _ => ?_
      by_cases hpos : 0 < stageWeightPi ctx.C s
      · simp [hpos]
      · have h0 : stageWeightPi ctx.C s = 0 :=
          le_antisymm (not_lt.1 hpos) (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s)
        simp [h0]
    rw [heq]; exact ctx.weak_rows_cov_diag_le hij
  have havg_c_eq : chainAvg ctx.C c = ∑ s ∈ S_pos, stageWeightPi ctx.C s * c s := by
    rw [sum_filter]; dsimp only [chainAvg]
    refine sum_congr rfl fun s _ => ?_
    by_cases hpos : 0 < stageWeightPi ctx.C s
    · simp [hpos]
    · have h0 : stageWeightPi ctx.C s = 0 :=
        le_antisymm (not_lt.1 hpos) (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s)
      simp [h0]
  have havg_abs_c : chainAvg ctx.C (fun s => |c s|) = chainAvg ctx.C c := by
    dsimp only [chainAvg]; refine sum_congr rfl fun s _ => ?_
    rcases (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s).eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [abs_of_nonneg (hc_nn s (mem_filter.2 ⟨mem_univ s, hpos⟩))]
  change chainAvg ctx.C (fun s => |c s|) ≤ _
  rw [havg_abs_c]
  have hcs := sum_mul_sq_le_sq_mul_sq S_pos
    (fun s => stageWeightPi ctx.C s * Real.sqrt (c s)) (fun s => Real.sqrt (c s))
  have hL : (∑ s ∈ S_pos, stageWeightPi ctx.C s * Real.sqrt (c s) * Real.sqrt (c s)) =
      chainAvg ctx.C c := by
    rw [havg_c_eq]; refine sum_congr rfl fun s hs => ?_
    rw [mul_assoc, Real.mul_self_sqrt (hc_nn s hs)]
  have hR1 : (∑ s ∈ S_pos, (stageWeightPi ctx.C s * Real.sqrt (c s)) ^ 2) =
      ∑ s ∈ S_pos, stageWeightPi ctx.C s ^ 2 * c s :=
    sum_congr rfl fun s hs => by rw [mul_pow, Real.sq_sqrt (hc_nn s hs)]
  have hR2 : (∑ s ∈ S_pos, Real.sqrt (c s) ^ 2) = ∑ s ∈ S_pos, c s :=
    sum_congr rfl fun s hs => Real.sq_sqrt (hc_nn s hs)
  rw [hL, hR1, hR2] at hcs
  have hKd_nn : 0 ≤ K_diag := by dsimp only [K_diag]; positivity
  have hsq : chainAvg ctx.C c ^ 2 ≤ ((K_diag + 1) * Real.sqrt ctx.y) ^ 2 := by
    have h1 : (∑ s ∈ S_pos, stageWeightPi ctx.C s ^ 2 * c s) * (∑ s ∈ S_pos, c s) ≤
        (K_diag * ctx.y) * 4 :=
      mul_le_mul hdiag_Spos hunw_le (sum_nonneg fun s hs => hc_nn s hs)
        (mul_nonneg hKd_nn hy_pos.le)
    have h2 : ((K_diag + 1) * Real.sqrt ctx.y) ^ 2 = (K_diag + 1) ^ 2 * ctx.y := by
      rw [mul_pow, Real.sq_sqrt hy_pos.le]
    have hsq_K : 4 * K_diag ≤ (K_diag + 1) ^ 2 := by nlinarith only [sq_nonneg (K_diag - 1)]
    have hmul_y : (4 * K_diag) * ctx.y ≤ (K_diag + 1) ^ 2 * ctx.y :=
      mul_le_mul_of_nonneg_right hsq_K hy_pos.le
    rw [h2]; linarith only [hcs, h1, hmul_y]
  exact le_of_sq_le_sq hsq (mul_nonneg (by positivity) (Real.sqrt_nonneg _))

/-- `⟨|c_{ij}^{uv}|⟩ = O(√y)` for all distinct `i, j : Fin 4` and orientations `u, v`.
-/
lemma weak_rows_cov_bounds (ctx : NeutralCtx) {i j : Fin 4} (hij : i ≠ j) (u v : Bool) :
    chainAvg ctx.C (fun s => |localOrientCov ctx.C (scaleH ctx.μ) s i j u v|) ≤
      (2000000200 + 200 * ctx.C₁ + 500 * ctx.Ccnt + 50000 * ctx.C₃) * Real.sqrt ctx.y := by
  set h := scaleH ctx.μ
  have hC1_pos : 0 < ctx.C₁ := ctx.bounds.hC₁
  have hC3_pos : 0 < ctx.C₃ := ctx.bounds.hC₃
  have hCc_pos : 0 < ctx.Ccnt := ctx.bounds.hCcnt
  let c (s : Fin ctx.C.len) : ℝ := localOrientCov ctx.C h s i j false false
  have hy_sq : ctx.y ≤ Real.sqrt ctx.y := by
    have h1 : ctx.y ^ 2 ≤ (Real.sqrt ctx.y) ^ 2 := by
      rw [Real.sq_sqrt ctx.hW.y_pos.le]; nlinarith only [ctx.hW.y_pos, ctx.bounds.hy16]
    exact le_of_sq_le_sq h1 (Real.sqrt_nonneg _)
  have havg_c := ctx.weak_rows_cov_LL_avg_le hij
  dsimp only at havg_c
  have hrc := ctx.cov_row_col_avg_le hij
  dsimp only at hrc
  have hK_rc_nn : 0 ≤ 25 + 30 * ctx.C₁ + 90 * ctx.Ccnt + 9000 * ctx.C₃ := by positivity
  have hsq_nn : 0 ≤ Real.sqrt ctx.y := Real.sqrt_nonneg _
  have hrc1 := hrc.1.trans (mul_le_mul_of_nonneg_left hy_sq hK_rc_nn)
  have hrc3 := hrc.2.2.1.trans (mul_le_mul_of_nonneg_left hy_sq hK_rc_nn)
  have hrc4 := hrc.2.2.2.trans (mul_le_mul_of_nonneg_left hy_sq (by positivity))
  cases u <;> cases v
  · exact havg_c.trans (mul_le_mul_of_nonneg_right (by linarith only [hC1_pos, hC3_pos,
                                                       hCc_pos]) hsq_nn)
  · have htri : chainAvg ctx.C (fun s => |localOrientCov ctx.C h s i j false true|) ≤
        chainAvg ctx.C (fun s => |c s + localOrientCov ctx.C h s i j false true|) +
        chainAvg ctx.C (fun s => |c s|) := by
      simp only [chainAvg, ← sum_add_distrib, ← mul_add]
      refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_
        (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s)
      have heq : localOrientCov ctx.C h s i j false true =
          (c s + localOrientCov ctx.C h s i j false true) - c s := by ring
      conv_lhs => rw [heq]
      exact abs_sub _ _
    have hrem : 0 ≤ (74 + 70 * ctx.C₁ + 160 * ctx.Ccnt + 16000 * ctx.C₃) * Real.sqrt ctx.y := by
      positivity
    linarith only [htri, hrc1, havg_c, hrem]
  · have htri : chainAvg ctx.C (fun s => |localOrientCov ctx.C h s i j true false|) ≤
        chainAvg ctx.C (fun s => |c s + localOrientCov ctx.C h s i j true false|) +
        chainAvg ctx.C (fun s => |c s|) := by
      simp only [chainAvg, ← sum_add_distrib, ← mul_add]
      refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_
        (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s)
      have heq : localOrientCov ctx.C h s i j true false =
          (c s + localOrientCov ctx.C h s i j true false) - c s := by ring
      conv_lhs => rw [heq]
      exact abs_sub _ _
    have hrem : 0 ≤ (74 + 70 * ctx.C₁ + 160 * ctx.Ccnt + 16000 * ctx.C₃) * Real.sqrt ctx.y := by
      positivity
    linarith only [htri, hrc3, havg_c, hrem]
  · have htri : chainAvg ctx.C (fun s => |localOrientCov ctx.C h s i j true true|) ≤
        chainAvg ctx.C (fun s => |localOrientCov ctx.C h s i j true true - c s|) +
        chainAvg ctx.C (fun s => |c s|) := by
      simp only [chainAvg, ← sum_add_distrib, ← mul_add]
      refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_
        (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s)
      have heq : localOrientCov ctx.C h s i j true true =
          (localOrientCov ctx.C h s i j true true - c s) + c s := by ring
      conv_lhs => rw [heq]
      exact abs_add_le _ _
    have hrem : 0 ≤ (49 + 40 * ctx.C₁ + 70 * ctx.Ccnt + 7000 * ctx.C₃) * Real.sqrt ctx.y := by
      positivity
    linarith only [htri, hrc4, havg_c, hrem]

end Percolation.BondChain.NeutralCtx
