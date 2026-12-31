/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.Loss
public import Percolation.Undecidability.Chain.WeakRows.OrientedRowApprox

/-!
# First increment and observed loss

See `GUIDE.md` §10. Normalize the singleton count as in the pair and triple rows. The
initial deficit and the error in the total rate control the difference between the
middle rate and the first increment of the normalized profile.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.NeutralCtx

private lemma weak_rows_loss_Smid_approx (ctx : NeutralCtx) (i : Fin 4) :
    let h := scaleH ctx.μ
    let ρ := ratioRho ctx.μ
    let S_mid := ∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
      if s < t then twoBreakMidWeight ctx.C s t {i} else 0
    |chainOrdAvg ctx.C (midRateB ctx.C h i)| ≤ 2 ∧
    |S_mid / (massO ctx.μ * ρ * h) - chainOrdAvg ctx.C (midRateB ctx.C h i)| ≤
      (2000000000 + 2 * ctx.C₃) * ρ ^ (2 / 3 : ℝ) := by
  intro h ρ S_mid
  have hh_pos : 0 < h := ctx.h_pos
  have hbi_avg_le : |chainOrdAvg ctx.C (midRateB ctx.C h i)| ≤ 2 := by
    refine ctx.abs_chainOrdAvg_le _ 2 (by norm_num) fun s t hst hs ht => ?_
    have hbs := ctx.basic_stage_rates i s hs
    have hbt := ctx.basic_stage_rates i t ht
    have hnn : 0 ≤ midRateB ctx.C h i s t := add_nonneg (add_nonneg hbs.2.1
      (sum_nonneg fun z _ =>
        div_nonneg (bernProb_nonneg (ctx.C.stages z).isBias _) hh_pos.le)) hbt.1
    rw [abs_of_nonneg hnn, midRateB_eq_sub_cumX ctx.C h i hst]
    have hX := hbt.2.2.2.2.2.1.trans (ctx.lambda_bounds i).2
    linarith only [hX, hbs.2.2.2.2.1, hbs.2.2.1]
  refine ⟨hbi_avg_le, ?_⟩
  have h2 : |S_mid / (massO ctx.μ * ρ * h) -
      (ctx.C.aStar * ctx.C.sigma ^ 2 / (massO ctx.μ * ρ)) *
        chainOrdAvg ctx.C (midRateB ctx.C h i)| ≤ 2000000000 * h := by
    have hu := ctx.middleRow_S_mid_diff_le (B := {i}) (midRateB ctx.C h i)
      (fun s t hst hs ht => by
        simpa only [card_singleton, pow_one] using (ctx.comp_two_break_mid_rule hst hs ht).1 i)
    simpa only [card_singleton, pow_one] using hu
  have h3 : |(ctx.C.aStar * ctx.C.sigma ^ 2 / (massO ctx.μ * ρ)) *
      chainOrdAvg ctx.C (midRateB ctx.C h i) - chainOrdAvg ctx.C (midRateB ctx.C h i)| ≤
      2 * ctx.C₃ * ρ ^ (2 / 3 : ℝ) := by
    rw [show (ctx.C.aStar * ctx.C.sigma ^ 2 / (massO ctx.μ * ρ)) *
        chainOrdAvg ctx.C (midRateB ctx.C h i) - chainOrdAvg ctx.C (midRateB ctx.C h i) =
      (ctx.C.aStar * ctx.C.sigma ^ 2 / (massO ctx.μ * ρ) - 1) *
        chainOrdAvg ctx.C (midRateB ctx.C h i) by ring, abs_mul]
    calc _ ≤ (ctx.C₃ * ρ ^ (2 / 3 : ℝ)) * 2 :=
          mul_le_mul ctx.bounds.hnorm2 hbi_avg_le (abs_nonneg _)
            (mul_nonneg ctx.bounds.hC₃.le (Real.rpow_nonneg ctx.ρ_pos.le _))
      _ = 2 * ctx.C₃ * ρ ^ (2 / 3 : ℝ) := by ring
  have ht := abs_sub_le (S_mid / (massO ctx.μ * ρ * h))
    ((ctx.C.aStar * ctx.C.sigma ^ 2 / (massO ctx.μ * ρ)) * chainOrdAvg ctx.C (midRateB ctx.C h i))
    (chainOrdAvg ctx.C (midRateB ctx.C h i))
  have h2' : |S_mid / (massO ctx.μ * ρ * h) -
      (ctx.C.aStar * ctx.C.sigma ^ 2 / (massO ctx.μ * ρ)) *
        chainOrdAvg ctx.C (midRateB ctx.C h i)| ≤ 2000000000 * ρ ^ (2 / 3 : ℝ) :=
    h2.trans (mul_le_mul_of_nonneg_left ctx.h_le_rpow23 (by norm_num))
  linarith only [ht, h2', h3]

private lemma weak_rows_loss_ord_le_mid (ctx : NeutralCtx) (i : Fin 4) :
    let h := scaleH ctx.μ
    chainOrdAvg ctx.C (fun s t => normProfile ctx.C h i t - normProfile ctx.C h i s) ≤
      chainOrdAvg ctx.C (midRateB ctx.C h i) + chainAvg ctx.C (deficitE ctx.C h i) +
      4 * (1 + ctx.C₁) * ctx.y := by
  intro h
  have hC1_pos : 0 < ctx.C₁ := ctx.bounds.hC₁
  have hy_pos : 0 < ctx.y := ctx.hW.y_pos
  have hh_pos : 0 < h := ctx.h_pos
  have hlam_lo := (ctx.lambda_bounds i).1
  have hlam_pos : 0 < chainLambda ctx.C h i := by linarith only [hlam_lo]
  have hinv_diff : |1 / chainLambda ctx.C h i - 1| ≤ 2 * (1 + ctx.C₁) * ctx.y := by
    rw [show 1 / chainLambda ctx.C h i - 1 = (1 - chainLambda ctx.C h i) / chainLambda ctx.C h i by
      field_simp [hlam_pos.ne'], abs_div, abs_of_pos hlam_pos, abs_sub_comm]
    calc |chainLambda ctx.C h i - 1| / chainLambda ctx.C h i
        ≤ ((1 + ctx.C₁) * ctx.y) / (1 / 2) :=
          div_le_div₀ (by positivity) (ctx.lambda_approx_one i) (by norm_num) hlam_lo
      _ = 2 * (1 + ctx.C₁) * ctx.y := by ring
  have hpt : ∀ s t : Fin ctx.C.len,
      (if s < t then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
        (normProfile ctx.C h i t - normProfile ctx.C h i s) else 0) ≤
      (if s < t then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
        midRateB ctx.C h i s t else 0) +
      stageWeightPi ctx.C s * stageWeightPi ctx.C t *
        (deficitE ctx.C h i s + 4 * (1 + ctx.C₁) * ctx.y) := fun s t => by
    rcases (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s).eq_or_lt with hs0 | hs_pos
    · split_ifs <;> simp [← hs0]
    · have hs := (ctx.breakNoHits_pos_iff_pi_pos s).1 hs_pos
      have hbs := ctx.basic_stage_rates i s hs
      by_cases hst : s < t
      · rcases (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos t).eq_or_lt with ht0 | ht_pos
        · simp [hst, ← ht0]
        · have ht := (ctx.breakNoHits_pos_iff_pi_pos t).1 ht_pos
          have hbt := ctx.basic_stage_rates i t ht
          simp only [hst, ↓reduceIte, ← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hs_pos.le ht_pos.le)
          have hdiff_eq : normProfile ctx.C h i t - normProfile ctx.C h i s =
              (cumX ctx.C h i t - cumX ctx.C h i s) +
              (1 / chainLambda ctx.C h i - 1) * (cumX ctx.C h i t - cumX ctx.C h i s) := by
            rw [normProfile, normProfile]; field_simp [hlam_pos.ne']; ring
          have hdX_nn : 0 ≤ cumX ctx.C h i t - cumX ctx.C h i s := by
            have h1 := midRateB_eq_sub_cumX ctx.C h i hst
            have h2 : 0 ≤ midRateB ctx.C h i s t := add_nonneg (add_nonneg hbs.2.1
              (sum_nonneg fun z _ =>
                div_nonneg (bernProb_nonneg (ctx.C.stages z).isBias _) hh_pos.le)) hbt.1
            linarith only [h1, h2, hbs.2.2.1]
          have hdX_le : cumX ctx.C h i t - cumX ctx.C h i s ≤ 2 := by
            have hX : cumX ctx.C h i t ≤ 2 := hbt.2.2.2.2.2.1.trans
              ((ctx.lambda_bounds i).2.trans (by norm_num))
            linarith only [hX, hbs.2.2.2.2.1]
          have herr : (1 / chainLambda ctx.C h i - 1) * (cumX ctx.C h i t - cumX ctx.C h i s) ≤
              4 * (1 + ctx.C₁) * ctx.y := by
            have h1 : 1 / chainLambda ctx.C h i - 1 ≤ 2 * (1 + ctx.C₁) * ctx.y :=
              (abs_le.1 hinv_diff).2
            have hmul := mul_le_mul_of_nonneg_right h1 hdX_nn
            have hpos_rhs : 0 ≤ 2 * (1 + ctx.C₁) * ctx.y := by positivity
            nlinarith only [hmul, hdX_le, hpos_rhs]
          have hmid := midRateB_eq_sub_cumX ctx.C h i hst
          linarith only [hdiff_eq, herr, hmid]
      · simp only [hst, ↓reduceIte, zero_add]
        exact mul_nonneg (mul_nonneg hs_pos.le (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos t))
          (add_nonneg hbs.2.2.1 (by positivity))
  calc chainOrdAvg ctx.C (fun s t => normProfile ctx.C h i t - normProfile ctx.C h i s)
      ≤ chainOrdAvg ctx.C (midRateB ctx.C h i) +
        ∑ s, ∑ t, stageWeightPi ctx.C s * stageWeightPi ctx.C t *
          (deficitE ctx.C h i s + 4 * (1 + ctx.C₁) * ctx.y) := by
        simp only [chainOrdAvg, ← sum_add_distrib]
        exact sum_le_sum fun s _ => sum_le_sum fun t _ => hpt s t
    _ = chainOrdAvg ctx.C (midRateB ctx.C h i) + chainAvg ctx.C (deficitE ctx.C h i) +
        4 * (1 + ctx.C₁) * ctx.y := by
        have h1 : ∀ s, (∑ t, stageWeightPi ctx.C s * stageWeightPi ctx.C t *
            (deficitE ctx.C h i s + 4 * (1 + ctx.C₁) * ctx.y)) =
          stageWeightPi ctx.C s * (deficitE ctx.C h i s + 4 * (1 + ctx.C₁) * ctx.y) := fun s => by
          have h2 : ∀ t, stageWeightPi ctx.C s * stageWeightPi ctx.C t *
              (deficitE ctx.C h i s + 4 * (1 + ctx.C₁) * ctx.y) =
            stageWeightPi ctx.C t * (stageWeightPi ctx.C s *
              (deficitE ctx.C h i s + 4 * (1 + ctx.C₁) * ctx.y)) := fun _ => by ring
          simp only [h2, ← sum_mul, sum_stageWeightPi ctx.C ctx.bounds.hsigma_pos, one_mul]
        rw [sum_congr rfl fun s _ => h1 s]
        simp only [mul_add, sum_add_distrib, ← sum_mul,
          sum_stageWeightPi ctx.C ctx.bounds.hsigma_pos, one_mul]
        dsimp only [chainAvg]; ring

/-- first-increment loss bound `[Δ_i] ≤ L_i + O(y)`. -/
lemma weak_rows_loss_bound (ctx : NeutralCtx) (i : Fin 4) :
    chainOrdAvg ctx.C (fun s t => normProfile ctx.C (scaleH ctx.μ) i t -
        normProfile ctx.C (scaleH ctx.μ) i s) ≤
      weakLoss ctx.μ i + (2000000020 + 10 * ctx.C₁ + 8 * ctx.Ccnt + 410 * ctx.C₃) * ctx.y := by
  set h := scaleH ctx.μ
  set ρ := ratioRho ctx.μ
  have hC1_pos : 0 < ctx.C₁ := ctx.bounds.hC₁
  have hC3_pos : 0 < ctx.C₃ := ctx.bounds.hC₃
  have hCc_pos : 0 < ctx.Ccnt := ctx.bounds.hCcnt
  have hy_pos : 0 < ctx.y := ctx.hW.y_pos
  have hh_pos : 0 < h := ctx.h_pos
  have hOρh_pos : 0 < massO ctx.μ * ρ * h := mul_pos (mul_pos ctx.hW.massO_pos ctx.ρ_pos) hh_pos
  obtain ⟨hbi_avg_le, hSmid_approx⟩ := ctx.weak_rows_loss_Smid_approx i
  have hprob_lb : chainOrdAvg ctx.C (midRateB ctx.C h i) -
      (2000000000 + 3 * ctx.C₃) * ρ ^ (2 / 3 : ℝ) ≤
      bernProb ctx.C.toBias {ω | chainLocalActivity ctx.C (weakProbe i) ω ∧
        ¬chainGlobalHit ctx.C (weakProbe i) ω ∧ chainSepOther ctx.C (weakProbe i) ω} /
        (massO ctx.μ * ρ * h) := by
    have hdiff_div : (h * ctx.C₃ * ρ ^ (11 / 4 : ℝ)) / (massO ctx.μ * ρ * h) ≤
        ctx.C₃ * ρ ^ (2 / 3 : ℝ) := by
      rw [show (h * ctx.C₃ * ρ ^ (11 / 4 : ℝ)) / (massO ctx.μ * ρ * h) =
        ctx.C₃ * (ρ ^ (11 / 4 : ℝ) / (massO ctx.μ * ρ)) by
        field_simp [ctx.hW.massO_pos.ne', ctx.ρ_pos.ne', hh_pos.ne']]
      exact mul_le_mul_of_nonneg_left ctx.rpow114_div_massO_rho_le ctx.bounds.hC₃.le
    have hdiv := div_le_div_of_nonneg_right (ctx.weak_rows_loss_two_break_lower i) hOρh_pos.le
    rw [sub_div] at hdiv
    have h3 := (abs_le.1 hSmid_approx).1
    linarith only [hdiv, hdiff_div, h3]
  obtain ⟨hsep_pos, hO_div_sep⟩ := ctx.massO_div_sepOtherProb_ge i
  have hloss_ge_mid : chainOrdAvg ctx.C (midRateB ctx.C h i) -
      (2000000000 + 3 * ctx.C₃) * ρ ^ (2 / 3 : ℝ) - 4 * h - ctx.C₁ * ρ ≤ weakLoss ctx.μ i := by
    have hlow := div_le_div_of_nonneg_right (ctx.bounds.hloss_lower i) (mul_pos ctx.ρ_pos hh_pos).le
    rw [← weakLoss] at hlow
    have hrew : (bernProb ctx.C.toBias {ω | chainLocalActivity ctx.C (weakProbe i) ω ∧
          ¬chainGlobalHit ctx.C (weakProbe i) ω ∧ chainSepOther ctx.C (weakProbe i) ω} /
          sepOtherProb ctx.μ i - ctx.C₁ * h * ρ ^ 2) / (ρ * h) =
        (massO ctx.μ / sepOtherProb ctx.μ i) *
          (bernProb ctx.C.toBias {ω | chainLocalActivity ctx.C (weakProbe i) ω ∧
            ¬chainGlobalHit ctx.C (weakProbe i) ω ∧ chainSepOther ctx.C (weakProbe i) ω} /
            (massO ctx.μ * ρ * h)) - ctx.C₁ * ρ := by
      field_simp [ctx.hW.massO_pos.ne', hsep_pos.ne', ctx.ρ_pos.ne', hh_pos.ne']
    rw [hrew] at hlow
    have hprob_nn : 0 ≤ bernProb ctx.C.toBias {ω | chainLocalActivity ctx.C (weakProbe i) ω ∧
        ¬chainGlobalHit ctx.C (weakProbe i) ω ∧ chainSepOther ctx.C (weakProbe i) ω} /
        (massO ctx.μ * ρ * h) :=
      div_nonneg (bernProb_nonneg ctx.C.isBias_toBias _) hOρh_pos.le
    have h12h : 0 ≤ 1 - 2 * h := by
      have hh16 : h ≤ 1 / 16 := ctx.h_le_rpow23.trans
        (ctx.rpow23_le_sqrt_ρ.trans (ctx.sqrt_ρ_le_y.trans ctx.bounds.hy16))
      linarith only [hh16]
    have hmul : (1 - 2 * h) * (chainOrdAvg ctx.C (midRateB ctx.C h i) -
          (2000000000 + 3 * ctx.C₃) * ρ ^ (2 / 3 : ℝ)) ≤
        (massO ctx.μ / sepOtherProb ctx.μ i) *
          (bernProb ctx.C.toBias {ω | chainLocalActivity ctx.C (weakProbe i) ω ∧
            ¬chainGlobalHit ctx.C (weakProbe i) ω ∧ chainSepOther ctx.C (weakProbe i) ω} /
            (massO ctx.μ * ρ * h)) :=
      (mul_le_mul_of_nonneg_left hprob_lb h12h).trans
        (mul_le_mul_of_nonneg_right hO_div_sep hprob_nn)
    have hbi_up := (abs_le.1 hbi_avg_le).2
    have hE_nn : 0 ≤ (2000000000 + 3 * ctx.C₃) * ρ ^ (2 / 3 : ℝ) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg ctx.ρ_pos.le _)
    nlinarith only [hlow, hmul, hbi_up, hE_nn, hh_pos]
  have hρy : ρ ^ (2 / 3 : ℝ) ≤ ctx.y := ctx.rpow23_le_sqrt_ρ.trans ctx.sqrt_ρ_le_y
  have hhy : h ≤ ctx.y := ctx.h_le_rpow23.trans hρy
  have hρ_le_y : ρ ≤ ctx.y := ctx.ρ_le_y2.trans (by nlinarith only [hy_pos, ctx.bounds.hy16])
  have hdef_y : chainAvg ctx.C (deficitE ctx.C h i) ≤
      (1 + ctx.C₁ + 4 * ctx.Ccnt + 400 * ctx.C₃) * ctx.y :=
    (ctx.deficit_avg_le i).trans (mul_le_mul_of_nonneg_left ctx.sqrt_ρ_le_y (by positivity))
  have hloss_y : chainOrdAvg ctx.C (midRateB ctx.C h i) -
      (2000000004 + ctx.C₁ + 3 * ctx.C₃) * ctx.y ≤ weakLoss ctx.μ i := by
    have h1 := mul_le_mul_of_nonneg_left hρy (show (0 : ℝ) ≤ 2000000000 + 3 * ctx.C₃ by positivity)
    have h2 := mul_le_mul_of_nonneg_left hρ_le_y hC1_pos.le
    linarith only [hloss_ge_mid, h1, h2, hhy]
  have hord_le := ctx.weak_rows_loss_ord_le_mid i
  have hrem : 0 ≤ (11 + 4 * ctx.C₁ + 4 * ctx.Ccnt + 7 * ctx.C₃) * ctx.y := by positivity
  linarith only [hord_le, hloss_y, hdef_y, hrem]

end Percolation.BondChain.NeutralCtx
