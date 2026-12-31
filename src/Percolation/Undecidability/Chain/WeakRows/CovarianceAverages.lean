/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.CovarianceSigns
public import Percolation.Undecidability.Chain.WeakRows.OrientedRowApprox

/-!
# Average row and column errors

See `GUIDE.md` §10. The four calibrated orientations bound the signed sum of the local
covariances. Pointwise row inequalities convert this into absolute row and column bounds.
Splitting a symmetric sum at the diagonal expresses the remaining defect as a weighted sum.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.NeutralCtx

/-- Uniform bound `π_s / breakProb_s ≤ 2 / O` on every positive-weight stage. -/
private lemma stageWeightPi_div_breakProb_le (ctx : NeutralCtx) (s : Fin ctx.C.len)
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) :
    stageWeightPi ctx.C s / (ctx.C.stages s).breakProb ≤ 2 / massO ctx.μ := by
  have hB_le : (ctx.C.stages s).breakNoHitsProb ≤ (ctx.C.stages s).breakProb :=
    bernProb_mono (ctx.C.stages s).isBias fun _ hω => hω.1
  have hbp_pos : 0 < (ctx.C.stages s).breakProb := hs.trans_le hB_le
  have haStar_le : ctx.C.aStar ≤ (ctx.C.stages s).allMissProd := by
    rw [SerialChain.aStar, ← mul_prod_erase univ
      (fun z => (ctx.C.stages z).allMissProd) (mem_univ s)]
    refine mul_le_of_le_one_right (ctx.C.allMissProd_pos s).le ?_
    exact prod_le_one₀ (fun z _ => (ctx.C.allMissProd_pos z).le) fun z _ =>
      prod_le_one₀ (fun p _ => (ctx.C.missProb_pos z p).le) fun p _ =>
        sub_le_self 1 (bernProb_nonneg (ctx.C.stages z).isBias _)
  have hO_half : massO ctx.μ / 2 ≤ ctx.C.aStar * ctx.C.sigma := by
    have h1 := (abs_le.1 ctx.bounds.hnorm1).1
    have hge : (1 / 2 : ℝ) ≤ ctx.C.aStar * ctx.C.sigma / massO ctx.μ := by
      linarith only [h1, ctx.bounds.hC3_half]
    linarith only [(le_div_iff₀ ctx.hW.massO_pos).1 hge]
  have hD_pos : 0 < (ctx.C.stages s).allMissProd := ctx.C.allMissProd_pos s
  have hrew : stageWeightPi ctx.C s / (ctx.C.stages s).breakProb =
      ((ctx.C.stages s).breakNoHitsProb / (ctx.C.stages s).breakProb) /
        ((ctx.C.stages s).allMissProd * ctx.C.sigma) := by
    rw [stageWeightPi, SerialStage.alpha];
    field_simp [hD_pos.ne', ctx.bounds.hsigma_pos.ne', hbp_pos.ne']
  rw [hrew]
  calc _ ≤ 1 / ((ctx.C.stages s).allMissProd * ctx.C.sigma) :=
        div_le_div_of_nonneg_right ((div_le_one hbp_pos).2 hB_le)
          (mul_pos hD_pos ctx.bounds.hsigma_pos).le
    _ ≤ 1 / (ctx.C.aStar * ctx.C.sigma) :=
        one_div_le_one_div_of_le (mul_pos ctx.C.aStar_pos ctx.bounds.hsigma_pos)
          (mul_le_mul_of_nonneg_right haStar_le ctx.bounds.hsigma_pos.le)
    _ ≤ 1 / (massO ctx.μ / 2) :=
        one_div_le_one_div_of_le (half_pos ctx.hW.massO_pos) hO_half
    _ = 2 / massO ctx.μ := by field_simp [ctx.hW.massO_pos.ne']

private lemma cov_sum_avg_abs_le (ctx : NeutralCtx) {a b : Fin 4} (hab : a ≠ b) :
    let h := scaleH ctx.μ
    |chainAvg ctx.C (fun s =>
        localOrientCov ctx.C h s a b false false + localOrientCov ctx.C h s a b false true +
        localOrientCov ctx.C h s a b true false + localOrientCov ctx.C h s a b true true)| ≤
      (11 + 10 * ctx.C₁ + 36 * ctx.Ccnt + 3600 * ctx.C₃) * ctx.y := by
  intro h
  have hC1_pos : 0 < ctx.C₁ := ctx.bounds.hC₁
  have hC3_pos : 0 < ctx.C₃ := ctx.bounds.hC₃
  have hCc_pos : 0 < ctx.Ccnt := ctx.bounds.hCcnt
  have hy_pos : 0 < ctx.y := ctx.hW.y_pos
  have hρy : (ratioRho ctx.μ) ^ (2 / 3 : ℝ) ≤ ctx.y := ctx.rpow23_le_sqrt_ρ.trans ctx.sqrt_ρ_le_y
  have hLL := ((ctx.orientedRow_approx (L := {a, b}) (R := ∅) (disjoint_empty_right _)).2.1
    a b hab rfl rfl).trans (mul_le_mul_of_nonneg_left hρy (by positivity))
  have hLR := ((ctx.orientedRow_approx (L := {a}) (R :=
    {b}) (disjoint_singleton.2 hab)).2.2.1
    a b hab rfl rfl).trans (mul_le_mul_of_nonneg_left hρy (by positivity))
  have hRL0 := ((ctx.orientedRow_approx (L := {b}) (R := {a})
    (disjoint_singleton.2 hab.symm)).2.2.1 b a hab.symm rfl rfl).trans
    (mul_le_mul_of_nonneg_left hρy (by positivity))
  have hRR := ((ctx.orientedRow_approx (L := ∅) (R := {a, b}) (disjoint_empty_left _)).2.2.2
    a b hab rfl rfl).trans (mul_le_mul_of_nonneg_left hρy (by positivity))
  have hRL : |orientedRow ctx.μ {b} {a} - chainAvg ctx.C (fun s =>
      cumY ctx.C h a s * cumX ctx.C h b s + localOrientCov ctx.C h s a b true false)| ≤
      (2 * ctx.Ccnt + 200 * ctx.C₃) * ctx.y := by
    have heq : (fun s => cumX ctx.C h b s * cumY ctx.C h a s +
      localOrientCov ctx.C h s b a false true) =
        (fun s => cumY ctx.C h a s * cumX ctx.C h b s + localOrientCov ctx.C h s a b true false) :=
      funext fun s => by rw [mul_comm, localOrientCov_comm]
    rwa [heq] at hRL0
  have hlam_prod : |chainLambda ctx.C h a * chainLambda ctx.C h b - 1| ≤ 3 * (1 + ctx.C₁) * ctx.y :=
    by
    have hla := ctx.lambda_approx_one a; have hlb := ctx.lambda_approx_one b
    have hb_bd := ctx.lambda_bounds b
    rw [show chainLambda ctx.C h a * chainLambda ctx.C h b - 1 =
      (chainLambda ctx.C h a - 1) * chainLambda ctx.C h b + (chainLambda ctx.C h b - 1) by ring]
    have h1 : |(chainLambda ctx.C h a - 1) * chainLambda ctx.C h b| ≤
        (1 + ctx.C₁) * ctx.y * (3 / 2) := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hb_bd.1] : 0 ≤ chainLambda ctx.C h b)]
      exact mul_le_mul hla hb_bd.2 (by linarith only [hb_bd.1]) (by positivity)
    have ht := abs_add_le ((chainLambda ctx.C h a - 1) *
      chainLambda ctx.C h b) (chainLambda ctx.C h b - 1)
    have hpos : 0 ≤ (1 + ctx.C₁) * ctx.y := by positivity
    linarith only [ht, h1, hlb, hpos]
  have hprod_avg : |chainAvg ctx.C (fun s =>
      cumX ctx.C h a s * cumX ctx.C h b s + cumX ctx.C h a s * cumY ctx.C h b s +
      cumY ctx.C h a s * cumX ctx.C h b s + cumY ctx.C h a s * cumY ctx.C h b s) -
      chainLambda ctx.C h a * chainLambda ctx.C h b| ≤
      (7 + 7 * ctx.C₁ + 28 * ctx.Ccnt + 2800 * ctx.C₃) * ctx.y := by
    have hrew : chainAvg ctx.C (fun s =>
        cumX ctx.C h a s * cumX ctx.C h b s + cumX ctx.C h a s * cumY ctx.C h b s +
        cumY ctx.C h a s * cumX ctx.C h b s + cumY ctx.C h a s * cumY ctx.C h b s) -
        chainLambda ctx.C h a * chainLambda ctx.C h b =
      ∑ s, stageWeightPi ctx.C s *
        ((cumX ctx.C h a s + cumY ctx.C h a s) * (cumX ctx.C h b s + cumY ctx.C h b s) -
          chainLambda ctx.C h a * chainLambda ctx.C h b) := by
      simp only [chainAvg, mul_sub, sum_sub_distrib, ← sum_mul,
        sum_stageWeightPi ctx.C ctx.bounds.hsigma_pos, one_mul]
      congr 1; exact sum_congr rfl fun s _ => by ring
    rw [hrew]
    have hpt : ∀ s, |stageWeightPi ctx.C s *
        ((cumX ctx.C h a s + cumY ctx.C h a s) * (cumX ctx.C h b s + cumY ctx.C h b s) -
          chainLambda ctx.C h a * chainLambda ctx.C h b)| ≤
        stageWeightPi ctx.C s * (5 * deficitE ctx.C h a s + 2 * deficitE ctx.C h b s) := fun s => by
      rcases (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s).eq_or_lt with h0 | hpos
      · simp [← h0]
      · have hs := (ctx.breakNoHits_pos_iff_pi_pos s).1 hpos
        have ha_r := ctx.basic_stage_rates a s hs; have hb_r := ctx.basic_stage_rates b s hs
        have hda := deficitE_eq_lambda_sub ctx.C h a s; have hdb :=
          deficitE_eq_lambda_sub ctx.C h b s
        have hxy : (cumX ctx.C h a s + cumY ctx.C h a s) * (cumX ctx.C h b s + cumY ctx.C h b s) -
            chainLambda ctx.C h a * chainLambda ctx.C h b =
          -(chainLambda ctx.C h b * deficitE ctx.C h a s) -
            chainLambda ctx.C h a * deficitE ctx.C h b s +
            deficitE ctx.C h a s * deficitE ctx.C h b s := by
          have h1 : cumX ctx.C h a s + cumY ctx.C h a s = chainLambda ctx.C h a -
            deficitE ctx.C h a s := by linarith only [hda]
          have h2 : cumX ctx.C h b s + cumY ctx.C h b s = chainLambda ctx.C h b -
            deficitE ctx.C h b s := by linarith only [hdb]
          rw [h1, h2]; ring
        rw [abs_mul, abs_of_pos hpos, hxy]
        refine mul_le_mul_of_nonneg_left ?_ hpos.le
        have hla := ctx.lambda_bounds a; have hlb := ctx.lambda_bounds b
        have hea := ha_r.2.2.1; have heb := hb_r.2.2.1; have heb3 := hb_r.2.2.2.1
        have hba_nn : 0 ≤ chainLambda ctx.C h b * deficitE ctx.C h a s :=
          mul_nonneg (by linarith only [hlb.1]) hea
        have hba_le : chainLambda ctx.C h b * deficitE ctx.C h a s ≤ 2 * deficitE ctx.C h a s :=
          mul_le_mul_of_nonneg_right (by linarith only [hlb.2]) hea
        have hab_nn : 0 ≤ chainLambda ctx.C h a * deficitE ctx.C h b s :=
          mul_nonneg (by linarith only [hla.1]) heb
        have hab_le : chainLambda ctx.C h a * deficitE ctx.C h b s ≤ 2 * deficitE ctx.C h b s :=
          mul_le_mul_of_nonneg_right (by linarith only [hla.2]) heb
        have hee_nn : 0 ≤ deficitE ctx.C h a s * deficitE ctx.C h b s := mul_nonneg hea heb
        have hee_le : deficitE ctx.C h a s * deficitE ctx.C h b s ≤ 3 * deficitE ctx.C h a s :=
          (mul_le_mul_of_nonneg_left heb3 hea).trans_eq (by ring)
        rw [abs_le]
        constructor <;> linarith only [hba_nn, hba_le, hab_nn, hab_le, hee_nn, hee_le, hea, heb]
    calc _ ≤ ∑ s, |stageWeightPi ctx.C s *
          ((cumX ctx.C h a s + cumY ctx.C h a s) * (cumX ctx.C h b s + cumY ctx.C h b s) -
            chainLambda ctx.C h a * chainLambda ctx.C h b)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ s, stageWeightPi ctx.C s * (5 * deficitE ctx.C h a s + 2 * deficitE ctx.C h b s) :=
          sum_le_sum fun s _ => hpt s
      _ = 5 * chainAvg ctx.C (deficitE ctx.C h a) + 2 * chainAvg ctx.C (deficitE ctx.C h b) := by
          simp only [chainAvg, mul_add, sum_add_distrib, mul_sum]
          congr 1 <;> exact sum_congr rfl fun s _ => by ring
      _ ≤ 5 * ((1 + ctx.C₁ + 4 * ctx.Ccnt + 400 * ctx.C₃) * ctx.y) +
          2 * ((1 + ctx.C₁ + 4 * ctx.Ccnt + 400 * ctx.C₃) * ctx.y) := by
          have ha := (ctx.deficit_avg_le a).trans
            (mul_le_mul_of_nonneg_left ctx.sqrt_ρ_le_y (by positivity))
          have hb := (ctx.deficit_avg_le b).trans
            (mul_le_mul_of_nonneg_left ctx.sqrt_ρ_le_y (by positivity))
          linarith only [ha, hb]
      _ = (7 + 7 * ctx.C₁ + 28 * ctx.Ccnt + 2800 * ctx.C₃) * ctx.y := by ring
  have hsplit : chainAvg ctx.C (fun s =>
      localOrientCov ctx.C h s a b false false + localOrientCov ctx.C h s a b false true +
      localOrientCov ctx.C h s a b true false + localOrientCov ctx.C h s a b true true) =
    ((orientedRow ctx.μ {a, b} ∅ + orientedRow ctx.μ {a} {b} +
        orientedRow ctx.μ {b} {a} + orientedRow ctx.μ ∅ {a, b}) - 1) -
    (orientedRow ctx.μ {a, b} ∅ - chainAvg ctx.C (fun s =>
        cumX ctx.C h a s * cumX ctx.C h b s + localOrientCov ctx.C h s a b false false)) -
    (orientedRow ctx.μ {a} {b} - chainAvg ctx.C (fun s =>
        cumX ctx.C h a s * cumY ctx.C h b s + localOrientCov ctx.C h s a b false true)) -
    (orientedRow ctx.μ {b} {a} - chainAvg ctx.C (fun s =>
        cumY ctx.C h a s * cumX ctx.C h b s + localOrientCov ctx.C h s a b true false)) -
    (orientedRow ctx.μ ∅ {a, b} - chainAvg ctx.C (fun s =>
        cumY ctx.C h a s * cumY ctx.C h b s + localOrientCov ctx.C h s a b true true)) -
    (chainAvg ctx.C (fun s =>
        cumX ctx.C h a s * cumX ctx.C h b s + cumX ctx.C h a s * cumY ctx.C h b s +
        cumY ctx.C h a s * cumX ctx.C h b s + cumY ctx.C h a s * cumY ctx.C h b s) -
        chainLambda ctx.C h a * chainLambda ctx.C h b) -
    (chainLambda ctx.C h a * chainLambda ctx.C h b - 1) := by
    have hlin : chainAvg ctx.C (fun s =>
        cumX ctx.C h a s * cumX ctx.C h b s + localOrientCov ctx.C h s a b false false) +
      chainAvg ctx.C (fun s =>
        cumX ctx.C h a s * cumY ctx.C h b s + localOrientCov ctx.C h s a b false true) +
      chainAvg ctx.C (fun s =>
        cumY ctx.C h a s * cumX ctx.C h b s + localOrientCov ctx.C h s a b true false) +
      chainAvg ctx.C (fun s =>
        cumY ctx.C h a s * cumY ctx.C h b s + localOrientCov ctx.C h s a b true true) =
      chainAvg ctx.C (fun s =>
        cumX ctx.C h a s * cumX ctx.C h b s + cumX ctx.C h a s * cumY ctx.C h b s +
        cumY ctx.C h a s * cumX ctx.C h b s + cumY ctx.C h a s * cumY ctx.C h b s) +
      chainAvg ctx.C (fun s =>
        localOrientCov ctx.C h s a b false false + localOrientCov ctx.C h s a b false true +
        localOrientCov ctx.C h s a b true false + localOrientCov ctx.C h s a b true true) := by
      simp only [chainAvg, ← sum_add_distrib]
      exact sum_congr rfl fun s _ => by ring
    linarith only [hlin]
  rw [hsplit]
  have h1 := abs_le.1 (ctx.hW.pair_sum a b hab); have h2 := abs_le.1 hLL; have h3 := abs_le.1 hLR
  have h4 := abs_le.1 hRL; have h5 := abs_le.1 hRR; have h6 := abs_le.1 hprod_avg
  have h7 := abs_le.1 hlam_prod
  rw [abs_le]
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2,
    h6.1, h6.2, h7.1, h7.2]

private lemma cov_row_pair_avg_le (ctx : NeutralCtx) {a b : Fin 4} (hab : a ≠ b) :
    let h := scaleH ctx.μ
    let K_rc := 25 + 30 * ctx.C₁ + 90 * ctx.Ccnt + 9000 * ctx.C₃
    chainAvg ctx.C (fun s => |localOrientCov ctx.C h s a b false false +
        localOrientCov ctx.C h s a b false true|) +
    chainAvg ctx.C (fun s => |localOrientCov ctx.C h s a b true false +
        localOrientCov ctx.C h s a b true true|) ≤ K_rc * ctx.y := by
  intro h K_rc
  have hC1_pos : 0 < ctx.C₁ := ctx.bounds.hC₁
  have hC3_pos : 0 < ctx.C₃ := ctx.bounds.hC₃
  have hCc_pos : 0 < ctx.Ccnt := ctx.bounds.hCcnt
  have hy_pos : 0 < ctx.y := ctx.hW.y_pos
  let U (s : Fin ctx.C.len) : ℝ :=
    3 * deficitE ctx.C h b s +
    (ctx.C.stages s).hitCov (weakProbe a) (weakProbe b) /
      ((ctx.C.stages s).breakProb * h ^ 2)
  have hpt : ∀ s : Fin ctx.C.len,
      stageWeightPi ctx.C s *
        (|localOrientCov ctx.C h s a b false false + localOrientCov ctx.C h s a b false true| +
         |localOrientCov ctx.C h s a b true false + localOrientCov ctx.C h s a b true true|) ≤
      stageWeightPi ctx.C s * (4 * U s -
        (localOrientCov ctx.C h s a b false false + localOrientCov ctx.C h s a b false true +
         localOrientCov ctx.C h s a b true false + localOrientCov ctx.C h s a b true true)) := by
    intro s
    rcases (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s).eq_or_lt with h0 | hpos
    · simp [← h0]
    · have hs := (ctx.breakNoHits_pos_iff_pi_pos s).1 hpos
      have hU_nn : 0 ≤ U s :=
        add_nonneg (mul_nonneg (by norm_num) (ctx.basic_stage_rates b s hs).2.2.1)
        (div_nonneg (hitCov_nonneg ctx.C s _ _)
          (mul_nonneg (bernProb_nonneg (ctx.C.stages s).isBias _) (sq_nonneg _)))
      have hL := ctx.localOrientCov_row_le s hs hab false
      have hR := ctx.localOrientCov_row_le s hs hab true
      have ha1 : |localOrientCov ctx.C h s a b false false +
        localOrientCov ctx.C h s a b false true| ≤
          2 * U s - (localOrientCov ctx.C h s a b false false +
            localOrientCov ctx.C h s a b false true) :=
        abs_le.2 ⟨by linarith only [hU_nn], by linarith only [hL]⟩
      have ha2 : |localOrientCov ctx.C h s a b true false +
        localOrientCov ctx.C h s a b true true| ≤
          2 * U s - (localOrientCov ctx.C h s a b true false +
            localOrientCov ctx.C h s a b true true) :=
        abs_le.2 ⟨by linarith only [hU_nn], by linarith only [hR]⟩
      exact mul_le_mul_of_nonneg_left (by linarith only [ha1, ha2]) hpos.le
  have hU_avg : chainAvg ctx.C U ≤
      (3 * (1 + ctx.C₁ + 4 * ctx.Ccnt + 400 * ctx.C₃) + 2 * ctx.C₁) * ctx.y := by
    have hcov_avg : (∑ s, stageWeightPi ctx.C s *
        ((ctx.C.stages s).hitCov (weakProbe a) (weakProbe b) /
          ((ctx.C.stages s).breakProb * h ^ 2))) ≤ 2 * ctx.C₁ * ctx.y := by
      calc _ ≤ ∑ s, (2 / massO ctx.μ) *
            ((ctx.C.stages s).hitCov (weakProbe a) (weakProbe b) / h ^ 2) := by
            refine sum_le_sum fun s _ => ?_
            rcases (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s).eq_or_lt with h0 | hpos
            · rw [← h0, zero_mul]
              exact mul_nonneg (div_nonneg (by norm_num) ctx.hW.massO_pos.le)
                (div_nonneg (hitCov_nonneg ctx.C s _ _) (sq_nonneg _))
            · have hs := (ctx.breakNoHits_pos_iff_pi_pos s).1 hpos
              have hrew : stageWeightPi ctx.C s *
                  ((ctx.C.stages s).hitCov (weakProbe a) (weakProbe b) /
                    ((ctx.C.stages s).breakProb * h ^ 2)) =
                (stageWeightPi ctx.C s / (ctx.C.stages s).breakProb) *
                  ((ctx.C.stages s).hitCov (weakProbe a) (weakProbe b) / h ^ 2) := by ring
              rw [hrew]
              exact mul_le_mul_of_nonneg_right (ctx.stageWeightPi_div_breakProb_le s hs)
                (div_nonneg (hitCov_nonneg ctx.C s _ _) (sq_nonneg _))
        _ = (2 / massO ctx.μ) * ∑ s, (ctx.C.stages s).hitCov (weakProbe a) (weakProbe b) / h ^ 2 :=
            (mul_sum _ _ _).symm
        _ ≤ (2 / massO ctx.μ) * (ctx.C₁ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (ctx.sum_hitCov_le hab)
              (div_nonneg (by norm_num) ctx.hW.massO_pos.le)
        _ = 2 * ctx.C₁ * ((ratioRho ctx.μ) ^ (7 / 4 : ℝ) / massO ctx.μ) := by ring
        _ ≤ 2 * ctx.C₁ * (ratioRho ctx.μ) ^ (2 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left ctx.rpow74_div_massO_le (by positivity)
        _ ≤ 2 * ctx.C₁ * ctx.y :=
            mul_le_mul_of_nonneg_left (ctx.rpow23_le_sqrt_ρ.trans ctx.sqrt_ρ_le_y) (by positivity)
    have hsplitU : chainAvg ctx.C U = 3 * chainAvg ctx.C (deficitE ctx.C h b) +
        ∑ s, stageWeightPi ctx.C s * ((ctx.C.stages s).hitCov (weakProbe a) (weakProbe b) /
          ((ctx.C.stages s).breakProb * h ^ 2)) := by
      simp only [chainAvg, U, mul_add, sum_add_distrib, mul_sum]
      congr 1; exact sum_congr rfl fun s _ => by ring
    rw [hsplitU]
    have hd := (ctx.deficit_avg_le b).trans
      (mul_le_mul_of_nonneg_left ctx.sqrt_ρ_le_y (by positivity))
    linarith only [hd, hcov_avg]
  have hsum_step : chainAvg ctx.C (fun s => |localOrientCov ctx.C h s a b false false +
        localOrientCov ctx.C h s a b false true|) +
      chainAvg ctx.C (fun s => |localOrientCov ctx.C h s a b true false +
        localOrientCov ctx.C h s a b true true|) ≤
      4 * chainAvg ctx.C U - chainAvg ctx.C (fun s =>
        localOrientCov ctx.C h s a b false false + localOrientCov ctx.C h s a b false true +
        localOrientCov ctx.C h s a b true false + localOrientCov ctx.C h s a b true true) := by
    have hL_eq : chainAvg ctx.C (fun s => |localOrientCov ctx.C h s a b false false +
          localOrientCov ctx.C h s a b false true|) +
        chainAvg ctx.C (fun s => |localOrientCov ctx.C h s a b true false +
          localOrientCov ctx.C h s a b true true|) =
        ∑ s, stageWeightPi ctx.C s *
          (|localOrientCov ctx.C h s a b false false + localOrientCov ctx.C h s a b false true| +
           |localOrientCov ctx.C h s a b true false + localOrientCov ctx.C h s a b true true|) := by
      simp only [chainAvg, ← sum_add_distrib, mul_add]
    have hR_eq : 4 * chainAvg ctx.C U - chainAvg ctx.C (fun s =>
        localOrientCov ctx.C h s a b false false + localOrientCov ctx.C h s a b false true +
        localOrientCov ctx.C h s a b true false + localOrientCov ctx.C h s a b true true) =
        ∑ s, stageWeightPi ctx.C s * (4 * U s -
          (localOrientCov ctx.C h s a b false false + localOrientCov ctx.C h s a b false true +
           localOrientCov ctx.C h s a b true false + localOrientCov ctx.C h s a b true true)) := by
      simp only [chainAvg, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun s _ => by ring
    rw [hL_eq, hR_eq]; exact sum_le_sum fun s _ => hpt s
  have hneg := (abs_le.1 (ctx.cov_sum_avg_abs_le hab)).1
  have hpos_diff : 0 ≤ (2 + 6 * ctx.Ccnt + 600 * ctx.C₃) * ctx.y := by positivity
  dsimp only [K_rc]; linarith only [hsum_step, hU_avg, hneg, hpos_diff]

/-- Both rows, the first column and the diagonal difference have small mean absolute value. -/
lemma cov_row_col_avg_le (ctx : NeutralCtx) {i j : Fin 4} (hij : i ≠ j) :
    let h := scaleH ctx.μ
    let K_rc := 25 + 30 * ctx.C₁ + 90 * ctx.Ccnt + 9000 * ctx.C₃
    chainAvg ctx.C (fun s => |localOrientCov ctx.C h s i j false false +
        localOrientCov ctx.C h s i j false true|) ≤ K_rc * ctx.y ∧
    chainAvg ctx.C (fun s => |localOrientCov ctx.C h s i j true false +
        localOrientCov ctx.C h s i j true true|) ≤ K_rc * ctx.y ∧
    chainAvg ctx.C (fun s => |localOrientCov ctx.C h s i j false false +
        localOrientCov ctx.C h s i j true false|) ≤ K_rc * ctx.y ∧
    chainAvg ctx.C (fun s => |localOrientCov ctx.C h s i j true true -
        localOrientCov ctx.C h s i j false false|) ≤ 2 * K_rc * ctx.y := by
  intro h K_rc
  have hr := ctx.cov_row_pair_avg_le hij
  have hc := ctx.cov_row_pair_avg_le hij.symm
  have hnn : ∀ g : Fin ctx.C.len → ℝ, 0 ≤ chainAvg ctx.C (fun s => |g s|) := fun g =>
    sum_nonneg fun s _ =>
      mul_nonneg (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s) (abs_nonneg _)
  have hcolL_eq : chainAvg ctx.C (fun s => |localOrientCov ctx.C h s j i false false +
      localOrientCov ctx.C h s j i false true|) =
      chainAvg ctx.C (fun s => |localOrientCov ctx.C h s i j false false +
      localOrientCov ctx.C h s i j true false|) := by
    dsimp only [chainAvg]
    refine sum_congr rfl fun s _ => by
      rw [localOrientCov_comm ctx.C h s j i false false,
        localOrientCov_comm ctx.C h s j i false true]
  have h1 : chainAvg ctx.C (fun s => |localOrientCov ctx.C h s i j false false +
      localOrientCov ctx.C h s i j false true|) ≤ K_rc * ctx.y := by
    linarith only [hr, hnn (fun s => localOrientCov ctx.C h s i j true false +
      localOrientCov ctx.C h s i j true true)]
  have h2 : chainAvg ctx.C (fun s => |localOrientCov ctx.C h s i j true false +
      localOrientCov ctx.C h s i j true true|) ≤ K_rc * ctx.y := by
    linarith only [hr, hnn (fun s => localOrientCov ctx.C h s i j false false +
      localOrientCov ctx.C h s i j false true)]
  have h3 : chainAvg ctx.C (fun s => |localOrientCov ctx.C h s i j false false +
      localOrientCov ctx.C h s i j true false|) ≤ K_rc * ctx.y := by
    rw [← hcolL_eq]
    linarith only [hc, hnn (fun s => localOrientCov ctx.C h s j i true false +
      localOrientCov ctx.C h s j i true true)]
  have h4 : chainAvg ctx.C (fun s => |localOrientCov ctx.C h s i j true true -
      localOrientCov ctx.C h s i j false false|) ≤ 2 * K_rc * ctx.y := by
    have htri : chainAvg ctx.C (fun s => |localOrientCov ctx.C h s i j true true -
        localOrientCov ctx.C h s i j false false|) ≤
        chainAvg ctx.C (fun s => |localOrientCov ctx.C h s i j true false +
          localOrientCov ctx.C h s i j true true|) +
        chainAvg ctx.C (fun s => |localOrientCov ctx.C h s i j false false +
          localOrientCov ctx.C h s i j true false|) := by
      simp only [chainAvg, ← sum_add_distrib, ← mul_add]
      refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_
        (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s)
      have heq : localOrientCov ctx.C h s i j true true - localOrientCov ctx.C h s i j false false =
          (localOrientCov ctx.C h s i j true false + localOrientCov ctx.C h s i j true true) -
          (localOrientCov ctx.C h s i j false false + localOrientCov ctx.C h s i j true false) := by
            ring
      rw [heq]; exact abs_sub _ _
    linarith only [htri, h2, h3]
  exact ⟨h1, h2, h3, h4⟩

private lemma sum_symmetric (C : SerialChain (Fin 6)) (F : Fin C.len → Fin C.len → ℝ)
    (hsym : ∀ s t, F t s = F s t) :
    ∑ s, ∑ t, F s t = 2 * (∑ s, ∑ t, if s < t then F s t else 0) + ∑ s, F s s := by
  have hsplit (s t) : F s t = (if s < t then F s t else 0) +
      (if t < s then F t s else 0) + (if s = t then F s t else 0) := by
    rcases lt_trichotomy s t with h | rfl | h
    · simp only [h, h.ne, h.not_gt, ↓reduceIte, add_zero]
    · simp
    · simp only [h, h.ne', h.not_gt, ↓reduceIte, zero_add, add_zero, hsym t s]
  calc _ = (∑ s, ∑ t, if s < t then F s t else 0) +
          (∑ s, ∑ t, if t < s then F t s else 0) + ∑ s, ∑ t, if s = t then F s t else 0 := by
            simp only [← sum_add_distrib]
            exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => hsplit s t
    _ = _ := by
      rw [sum_comm (f := fun s t => if t < s then F t s else 0), two_mul]
      simp only [sum_ite_eq, mem_univ, ↓reduceIte]

/-- Discrete covariance identity `[(f t - f s)(g t - g s)] = ⟨f g⟩ - ⟨f⟩⟨g⟩`. -/
lemma chainOrdAvg_sub_mul_sub (C : SerialChain (Fin 6)) (hσ : 0 < C.sigma)
    (f g : Fin C.len → ℝ) :
    chainOrdAvg C (fun s t => (f t - f s) * (g t - g s)) =
      chainAvg C (fun s => f s * g s) - chainAvg C f * chainAvg C g := by
  let F (s t : Fin C.len) : ℝ :=
    stageWeightPi C s * stageWeightPi C t * ((f t - f s) * (g t - g s))
  have hsym : ∀ s t, F t s = F s t := fun s t => by dsimp only [F]; ring
  have hdiag : ∀ s, F s s = 0 := fun s => by dsimp only [F]; ring
  have hfull : (∑ s : Fin C.len, ∑ t : Fin C.len, F s t) =
      2 * (chainAvg C (fun s => f s * g s) - chainAvg C f * chainAvg C g) := by
    have h1 : ∀ s t : Fin C.len, F s t =
        stageWeightPi C s * (stageWeightPi C t * (f t * g t)) -
        (stageWeightPi C s * f s) * (stageWeightPi C t * g t) -
        (stageWeightPi C s * g s) * (stageWeightPi C t * f t) +
        (stageWeightPi C s * (f s * g s)) * stageWeightPi C t := fun s t => by dsimp only [F]; ring
    simp only [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      ← sum_mul,
      sum_stageWeightPi C hσ, one_mul, mul_one]
    dsimp only [chainAvg]; ring
  have hs := sum_symmetric C F hsym
  simp only [hdiag, sum_const_zero, add_zero] at hs
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (hs.symm.trans hfull)

/-- Diagonal excess identity `⟨f⟩ - [f(s) + f(t)] = ∑_s π_s² f(s)`. -/
lemma chainAvg_sub_ordAvg_add (C : SerialChain (Fin 6)) (hσ : 0 < C.sigma)
    (f : Fin C.len → ℝ) :
    chainAvg C f - chainOrdAvg C (fun s t => f s + f t) =
      ∑ s : Fin C.len, stageWeightPi C s ^ 2 * f s := by
  let F (s t : Fin C.len) : ℝ := stageWeightPi C s * stageWeightPi C t * (f s + f t)
  have hsym : ∀ s t, F t s = F s t := fun s t => by dsimp only [F]; ring
  have hfull : (∑ s : Fin C.len, ∑ t : Fin C.len, F s t) = 2 * chainAvg C f := by
    have h1 : ∀ s t : Fin C.len, F s t =
        (stageWeightPi C s * f s) * stageWeightPi C t +
        stageWeightPi C s * (stageWeightPi C t * f t) := fun s t => by dsimp only [F]; ring
    simp only [h1, sum_add_distrib, ← mul_sum, ← sum_mul,
      sum_stageWeightPi C hσ, one_mul, mul_one]
    dsimp only [chainAvg]; ring
  have hs := sum_symmetric C F hsym
  have he : ∑ s, F s s = 2 * ∑ s, stageWeightPi C s ^ 2 * f s := by
    rw [mul_sum]
    exact sum_congr rfl fun s _ => by dsimp only [F]; ring
  rw [he] at hs
  have hs' := hfull.symm.trans hs
  change 2 * chainAvg C f = 2 * chainOrdAvg C (fun s t => f s + f t) +
      2 * ∑ s, stageWeightPi C s ^ 2 * f s at hs'
  linarith only [hs']

end Percolation.BondChain.NeutralCtx
