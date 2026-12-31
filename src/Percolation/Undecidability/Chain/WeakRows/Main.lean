/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.ProfileMoments
public import Percolation.Undecidability.Chain.WeakRows.LossBound
public import Percolation.Tools.Analysis.StepProfile.OfDiscrete

/-!
# Neutral extraction for four weak probes

See `GUIDE.md` §10. Choose a single calibration threshold for stage costs, both layers,
and the one-break counting rule. The resulting estimates are discrete; the step profile
of these weights and rates is the one given by `stepProfileOfDiscrete`.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain

/-- **Neutral weak rows.** For sufficiently small calibration error the normalized left
rates are increasing on the support of the break distribution. Their products and strict
ordered increments recover the left rows and middle triples. The loss bounds the first
increment, and the mean deficit and absolute oriented covariances tend to zero at the
specified rates. All estimates use the same constant, independently of the chain. -/
theorem weak_rows_neutral :
    ∃ (y₀ C_w : ℝ), 0 < y₀ ∧ 0 < C_w ∧
      ∀ {C : SerialChain (Fin 6)} {μ : Setoid (Fin 8) → ℝ} {y : ℝ},
        chainLawEight C = μ → WeakHyp μ y → y ≤ y₀ →
        let h := scaleH μ
        let ρ := ratioRho μ
        0 < C.sigma ∧
        (∀ i : Fin 4, |chainLambda C h i - 1| ≤ C_w * y) ∧
        (∀ i : Fin 4, ∀ s : Fin C.len, 0 < stageWeightPi C s →
          0 ≤ deficitE C h i s ∧ normProfile C h i s ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ i : Fin 4, ∀ s t : Fin C.len,
          0 < stageWeightPi C s → 0 < stageWeightPi C t → s ≤ t →
          normProfile C h i s ≤ normProfile C h i t) ∧
        (∀ i : Fin 4, chainAvg C (deficitE C h i) ≤ C_w * Real.sqrt ρ) ∧
        (∀ i j : Fin 4, i ≠ j → ∀ u v : Bool,
          chainAvg C (fun s => |localOrientCov C h s i j u v|) ≤ C_w * Real.sqrt y) ∧
        (∀ B : Finset (Fin 4), B.Nonempty →
          |leftRow μ B - chainAvg C (fun s => ∏ i ∈ B, normProfile C h i s)| ≤
            C_w * Real.sqrt y) ∧
        (∀ i : Fin 4,
          chainOrdAvg C (fun s t => normProfile C h i t - normProfile C h i s) ≤
            weakLoss μ i + C_w * y) ∧
        (∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
          |middleRow μ {i, j, l} -
            chainOrdAvg C (fun s t =>
              (normProfile C h i t - normProfile C h i s) *
              (normProfile C h j t - normProfile C h j s) *
              (normProfile C h l t - normProfile C h l s))| ≤ C_w * Real.sqrt y) := by
  obtain ⟨ρ₁, C₁, hρ₁, hC₁, hcosts⟩ := stage_costs
  obtain ⟨ρ₃, C₃, hρ₃, hC₃, hlayers⟩ := stage_layers
  obtain ⟨y_cnt, C_cnt, hy_cnt, hCcnt, hcnt⟩ := comp_one_break_count_rule
  let y₀ : ℝ := min (min (1 / 16) y_cnt)
    (min (min (Real.sqrt ρ₁) (Real.sqrt ρ₃))
      (min (1 / (2 * (1 + C₁))) (min (1 / (2 * C₃)) (1 / C₁))))
  let K_cov : ℝ := 2000000200 + 200 * C₁ + 500 * C_cnt + 50000 * C₃
  let C_w : ℝ := 2000000050 + 50 * C₁ + 100 * C_cnt + 8000 * C₃ + (12 + 12 * C_cnt + 1200 * C₃) *
    K_cov
  have hy₀_pos : 0 < y₀ := by unfold y₀; positivity
  have hCw_pos : 0 < C_w := by positivity
  refine ⟨y₀, C_w, hy₀_pos, hCw_pos, ?_⟩
  intro C μ y hC hW hy
  simp only [y₀, le_min_iff] at hy
  obtain ⟨⟨hy16, hy_c⟩, ⟨hy_r1, hy_r3⟩, hy_lam, hy_c3, hy_c1⟩ := hy
  have hA1 : massA μ ≤ 1 := massA_le_one_of_chain hC
  have hSt0 : StageHyp μ (y ^ 2) := hW.toStageHyp hA1
  have hy2_r1 : y ^ 2 ≤ ρ₁ := by
    calc y ^ 2 ≤ (Real.sqrt ρ₁) ^ 2 := pow_le_pow_left₀ hW.y_pos.le hy_r1 2
      _ = ρ₁ := Real.sq_sqrt hρ₁.le
  have hy2_r3 : y ^ 2 ≤ ρ₃ := by
    calc y ^ 2 ≤ (Real.sqrt ρ₃) ^ 2 := pow_le_pow_left₀ hW.y_pos.le hy_r3 2
      _ = ρ₃ := Real.sq_sqrt hρ₃.le
  have hSt1 : StageHyp μ ρ₁ := { hSt0 with rho_le := hSt0.rho_le.trans hy2_r1 }
  have hSt3 : StageHyp μ ρ₃ := { hSt0 with rho_le := hSt0.rho_le.trans hy2_r3 }
  obtain ⟨hcost_sum, _, hlam_approx, hloss_lower⟩ := hcosts hC hSt1
  obtain ⟨_, hdiff1, hdiff2, htail, _, _, hsigma_pos, hnorm1, hnorm2⟩ := hlayers hC hSt3
  have hρ_pos : 0 < ratioRho μ := ratioRho_pos hW.massA_pos hW.massO_pos
  have hρ_le1 : ratioRho μ ≤ 1 := hSt0.rho_le.trans (pow_le_one₀ hW.y_pos.le hW.y_lt_one.le)
  have hρ23_le_y : (ratioRho μ) ^ (2 / 3 : ℝ) ≤ y := by
    have h1 : (ratioRho μ) ^ (2 / 3 : ℝ) ≤ Real.sqrt (ratioRho μ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_le1 (by norm_num)
    have h2 : Real.sqrt (ratioRho μ) ≤ y := by
      calc Real.sqrt (ratioRho μ) ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt hSt0.rho_le
        _ = y := Real.sqrt_sq hW.y_pos.le
    exact h1.trans h2
  have hρ74_le_y : (ratioRho μ) ^ (7 / 4 : ℝ) ≤ y :=
    (Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_le1 (by norm_num : (2 / 3 : ℝ) ≤ 7 / 4)).trans
      hρ23_le_y
  have hlam_gap : (1 + C₁) * y ≤ 1 / 2 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 2 * (1 + C₁))).mp hy_lam]
  have hC3_half : C₃ * ratioRho μ ^ (2 / 3 : ℝ) ≤ 1 / 2 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 2 * C₃)).mp (hρ23_le_y.trans hy_c3)]
  have hC1_rho : C₁ * ratioRho μ ^ (7 / 4 : ℝ) ≤ 1 := by
    rw [mul_comm]; exact (le_div_iff₀ hC₁).mp (hρ74_le_y.trans hy_c1)
  let ctx : NeutralCtx :=
    ⟨C, μ, y, C₁, C₃, C_cnt, hC, hW,
      ⟨hC₁, hC₃, hCcnt, hy16, hlam_gap, hC3_half, hC1_rho, hcost_sum, hlam_approx,
        hloss_lower, hdiff1, hdiff2, htail, hsigma_pos, hnorm1, hnorm2, hcnt hC hW hy_c⟩⟩
  have hKcov_pos : 0 < K_cov := by positivity
  have hprod_nn : 0 ≤ (12 * C_cnt + 1200 * C₃) * K_cov := by positivity
  have hCw_eq : C_w = 2000000050 + 50 * C₁ + 100 * C_cnt + 8000 * C₃ + 12 * K_cov +
      (12 * C_cnt + 1200 * C₃) * K_cov := by dsimp only [C_w]; ring
  refine ⟨hsigma_pos, fun i => ?_, fun i s hs => ?_, fun i s t hs ht hst => ?_,
    fun i => ?_, fun i j hij u v => ?_, fun B _ => ?_, fun i => ?_, fun i j l hij hil hjl => ?_⟩
  · exact (ctx.lambda_approx_one i).trans
      (mul_le_mul_of_nonneg_right
        (by change 1 + C₁ ≤ C_w; linarith only [hCw_eq, hC₁, hC₃, hCcnt, hKcov_pos, hprod_nn])
        hW.y_pos.le)
  · have hb := ctx.basic_stage_rates i s ((ctx.breakNoHits_pos_iff_pi_pos s).1 hs)
    exact ⟨hb.2.2.1, hb.2.2.2.2.2.2.2.2⟩
  · exact ctx.normProfile_mono i ((ctx.breakNoHits_pos_iff_pi_pos s).1 hs)
      ((ctx.breakNoHits_pos_iff_pi_pos t).1 ht) hst
  · exact (ctx.deficit_avg_le i).trans
      (mul_le_mul_of_nonneg_right
        (by
          change 1 + C₁ + 4 * C_cnt + 400 * C₃ ≤ C_w
          linarith only [hCw_eq, hC₁, hC₃, hCcnt, hKcov_pos, hprod_nn])
        (Real.sqrt_nonneg _))
  · exact (ctx.weak_rows_cov_bounds hij u v).trans
      (mul_le_mul_of_nonneg_right
        (by change K_cov ≤ C_w; linarith only [hCw_eq, hC₁, hC₃, hCcnt, hKcov_pos, hprod_nn])
        (Real.sqrt_nonneg _))
  · exact (ctx.weak_rows_leftRow_bound B).trans
      (mul_le_mul_of_nonneg_right
        (by
          change 2 * C_cnt + 200 * C₃ + (12 * C_cnt + 1200 * C₃) * K_cov + 15 * (1 + C₁) ≤ C_w
          linarith only [hCw_eq, hC₁, hC₃, hCcnt, hKcov_pos])
        (Real.sqrt_nonneg _))
  · exact (ctx.weak_rows_loss_bound i).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (by
          change 2000000020 + 10 * C₁ + 8 * C_cnt + 410 * C₃ ≤ C_w
          linarith only [hCw_eq, hC₁, hC₃, hCcnt, hKcov_pos, hprod_nn])
        hW.y_pos.le))
  · exact (ctx.weak_rows_middleTriple_bound hij hil hjl).trans
      (mul_le_mul_of_nonneg_right
        (by
          change 2000000030 + 30 * C₁ + 50 * C_cnt + 7000 * C₃ + 12 * K_cov ≤ C_w
          linarith only [hCw_eq, hC₁, hC₃, hCcnt, hKcov_pos, hprod_nn])
        (Real.sqrt_nonneg _))

end Percolation.BondChain
