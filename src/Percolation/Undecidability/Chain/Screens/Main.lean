/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Screens.Weighted

/-!
# Recovering contrasts and weighted increments

See `GUIDE.md` §10. The alternating combination of four singleton rows removes the linear
terms and leaves the negative primitive-square contrast. A single choice of constants works
for that contrast and all the one-sided weighted increments.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.Screens

namespace ScreenCtx

private theorem screenRow_singleton_approx (ctx : ScreenCtx) {j i k : Fin 4}
    (hij : i ≠ j) (hkj : k ≠ j)
    (hloss : weakLoss ctx.μ j - screenRow ctx.μ j ∅ ∅ ≤ 2 * ctx.y) :
    let h := scaleH ctx.μ
    |screenRow ctx.μ j {i} {k} -
      chainOrdAvg ctx.C (fun s t =>
        (normProfile ctx.C h j t - normProfile ctx.C h j s) *
        normProfile ctx.C h i t * (1 - normProfile ctx.C h k s))| ≤
      (ctx.revGenConst + 768 * ctx.payConst + 16 * ctx.Cw) * Real.sqrt ctx.y := by
  intro h
  have hV : ValidExt j {i} {k} :=
    ⟨by simp [hij.symm], by simp [hkj.symm],
      Or.inr ⟨Finset.card_singleton i, Finset.card_singleton k⟩⟩
  have hdrop := ctx.screenRow_drop_nonempty hV hloss
  have hlam_pos : ∀ a : Fin 4, 0 < chainLambda ctx.C h a := fun a => by
    linarith only [(ctx.lambda_bounds a).1]
  have hcumX_eq : ∀ a : Fin 4, ∀ s : Fin ctx.C.len,
      cumX ctx.C h a s = chainLambda ctx.C h a * normProfile ctx.C h a s := fun a s => by
    rw [normProfile, mul_div_cancel₀ _ (hlam_pos a).ne']
  have hcumY_eq : ∀ a : Fin 4, ∀ s : Fin ctx.C.len,
      cumY ctx.C h a s =
        chainLambda ctx.C h a * (1 - normProfile ctx.C h a s) - deficitE ctx.C h a s :=
    fun a s => by
    have hdef := deficitE_eq_lambda_sub ctx.C h a s
    rw [hcumX_eq a s] at hdef
    linarith only [hdef]
  set L3 := chainLambda ctx.C h j * chainLambda ctx.C h i * chainLambda ctx.C h k
  set target := chainOrdAvg ctx.C (fun s t =>
    (normProfile ctx.C h j t - normProfile ctx.C h j s) *
    normProfile ctx.C h i t * (1 - normProfile ctx.C h k s))
  set defJ := chainOrdAvg ctx.C (fun s t =>
    deficitE ctx.C h j t * cumX ctx.C h i t * cumY ctx.C h k s)
  set defK := chainOrdAvg ctx.C (fun s t =>
    (cumX ctx.C h j t - cumX ctx.C h j s) * cumX ctx.C h i t * deficitE ctx.C h k s)
  have hmain_eq :
      chainOrdAvg ctx.C (fun s t =>
        (cumX ctx.C h j t - cumX ctx.C h j s + deficitE ctx.C h j t) *
          (∏ a ∈ ({i} : Finset (Fin 4)), cumX ctx.C h a t) *
          (∏ b ∈ ({k} : Finset (Fin 4)), cumY ctx.C h b s)) =
      L3 * target + defJ - defK := by
    unfold target defJ defK chainOrdAvg
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs
    · simp only [Finset.prod_singleton]
      have hY := hcumY_eq k s
      have hXj_t := hcumX_eq j t
      have hXj_s := hcumX_eq j s
      have hXi_t := hcumX_eq i t
      dsimp only [L3]
      calc stageWeightPi ctx.C s * stageWeightPi ctx.C t *
              ((cumX ctx.C h j t - cumX ctx.C h j s + deficitE ctx.C h j t) *
                cumX ctx.C h i t * cumY ctx.C h k s)
          = stageWeightPi ctx.C s * stageWeightPi ctx.C t *
              ((cumX ctx.C h j t - cumX ctx.C h j s) * cumX ctx.C h i t *
                (chainLambda ctx.C h k * (1 - normProfile ctx.C h k s) - deficitE ctx.C h k s) +
              deficitE ctx.C h j t * cumX ctx.C h i t * cumY ctx.C h k s) := by
            conv_lhs => rw [add_mul, add_mul]
            rw [hY]
        _ = _ := by rw [hXj_t, hXj_s, hXi_t]; ring
    · simp
  have htarget_bd : |target| ≤ 1 := ctx.singleton_target_abs_le_one j i k
  have hL3_err : |L3 - 1| ≤ 8 * ctx.Cw * ctx.y := by
    have hlj := ctx.profiles.hlam_one j
    have hli := ctx.profiles.hlam_one i
    have hlk := ctx.profiles.hlam_one k
    have hbi : |chainLambda ctx.C h i| ≤ 2 := by
      rw [abs_of_pos (hlam_pos i)]; exact (ctx.lambda_bounds i).2.trans (by norm_num)
    have hbk : |chainLambda ctx.C h k| ≤ 2 := by
      rw [abs_of_pos (hlam_pos k)]; exact (ctx.lambda_bounds k).2.trans (by norm_num)
    have hsp : L3 - 1 =
        (chainLambda ctx.C h j - 1) * (chainLambda ctx.C h i * chainLambda ctx.C h k) +
        (chainLambda ctx.C h i - 1) * chainLambda ctx.C h k +
        (chainLambda ctx.C h k - 1) := by dsimp only [L3]; ring
    rw [hsp]
    have hε0 : 0 ≤ ctx.Cw * ctx.y := mul_nonneg ctx.hC_w.le ctx.hW.y_pos.le
    calc _ ≤ |(chainLambda ctx.C h j - 1) * (chainLambda ctx.C h i * chainLambda ctx.C h k) +
            (chainLambda ctx.C h i - 1) * chainLambda ctx.C h k| +
            |chainLambda ctx.C h k - 1| := abs_add_le _ _
      _ ≤ |(chainLambda ctx.C h j - 1) * (chainLambda ctx.C h i * chainLambda ctx.C h k)| +
            |(chainLambda ctx.C h i - 1) * chainLambda ctx.C h k| +
            |chainLambda ctx.C h k - 1| := add_le_add (abs_add_le _ _) le_rfl
      _ = |chainLambda ctx.C h j - 1| * (|chainLambda ctx.C h i| * |chainLambda ctx.C h k|) +
            |chainLambda ctx.C h i - 1| * |chainLambda ctx.C h k| +
            |chainLambda ctx.C h k - 1| := by rw [abs_mul, abs_mul, abs_mul]
      _ ≤ (ctx.Cw * ctx.y) * (2 * 2) + (ctx.Cw * ctx.y) * 2 + ctx.Cw * ctx.y := by
          refine add_le_add (add_le_add
            (mul_le_mul hlj (mul_le_mul hbi hbk (abs_nonneg _) (by norm_num))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hε0)
            (mul_le_mul hli hbk (abs_nonneg _) hε0)) hlk
      _ ≤ 8 * ctx.Cw * ctx.y := by linarith only [hε0]
  have hdefJ_bd : |defJ| ≤ 4 * ctx.Cw * ctx.y := ctx.singleton_defJ_abs_le j i k
  have hdefK_bd : |defK| ≤ 4 * ctx.Cw * ctx.y := ctx.singleton_defK_abs_le j i k
  have hsp : screenRow ctx.μ j {i} {k} - target =
      (screenRow ctx.μ j {i} {k} - (L3 * target + defJ - defK)) +
      (L3 - 1) * target + defJ - defK := by ring
  dsimp only at hdrop
  rw [hmain_eq] at hdrop
  rw [hsp]
  have h16 : 16 * ctx.Cw * ctx.y ≤ 16 * ctx.Cw * Real.sqrt ctx.y :=
    mul_le_mul_of_nonneg_left ctx.y_le_sqrt_y (by linarith only [ctx.hC_w])
  calc |(screenRow ctx.μ j {i} {k} - (L3 * target + defJ - defK)) + (L3 - 1) * target +
          defJ - defK|
      ≤ |(screenRow ctx.μ j {i} {k} - (L3 * target + defJ - defK)) + (L3 - 1) * target +
          defJ| + |defK| := abs_sub _ _
    _ ≤ |(screenRow ctx.μ j {i} {k} - (L3 * target + defJ - defK)) + (L3 - 1) * target| +
          |defJ| + |defK| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ |screenRow ctx.μ j {i} {k} - (L3 * target + defJ - defK)| +
          |(L3 - 1) * target| + |defJ| + |defK| :=
        add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ ≤ (ctx.revGenConst + 768 * ctx.payConst) * Real.sqrt ctx.y +
          8 * ctx.Cw * ctx.y + 4 * ctx.Cw * ctx.y + 4 * ctx.Cw * ctx.y := by
        refine add_le_add (add_le_add (add_le_add hdrop ?_) hdefJ_bd) hdefK_bd
        rw [abs_mul]
        calc |L3 - 1| * |target| ≤ (8 * ctx.Cw * ctx.y) * 1 :=
              mul_le_mul hL3_err htarget_bd (abs_nonneg _)
                (mul_nonneg (mul_nonneg (by norm_num) ctx.hC_w.le) ctx.hW.y_pos.le)
          _ = 8 * ctx.Cw * ctx.y := mul_one _
    _ ≤ (ctx.revGenConst + 768 * ctx.payConst + 16 * ctx.Cw) * Real.sqrt ctx.y := by
        linarith only [h16]

private theorem contrastRow_approx (ctx : ScreenCtx) {j i k : Fin 4}
    (hij : i ≠ j) (hkj : k ≠ j)
    (hloss : weakLoss ctx.μ j - screenRow ctx.μ j ∅ ∅ ≤ 2 * ctx.y) :
    let h := scaleH ctx.μ
    |contrastRow ctx.μ j i k -
      (-(chainOrdAvg ctx.C fun s t =>
        (normProfile ctx.C h i s - normProfile ctx.C h k s) *
        (normProfile ctx.C h i t - normProfile ctx.C h k t) *
        (normProfile ctx.C h j t - normProfile ctx.C h j s)))| ≤
      4 * (ctx.revGenConst + 768 * ctx.payConst + 16 * ctx.Cw) * Real.sqrt ctx.y := by
  intro h
  set Tii := chainOrdAvg ctx.C (fun s t =>
    (normProfile ctx.C h j t - normProfile ctx.C h j s) *
    normProfile ctx.C h i t * (1 - normProfile ctx.C h i s))
  set Tkk := chainOrdAvg ctx.C (fun s t =>
    (normProfile ctx.C h j t - normProfile ctx.C h j s) *
    normProfile ctx.C h k t * (1 - normProfile ctx.C h k s))
  set Tik := chainOrdAvg ctx.C (fun s t =>
    (normProfile ctx.C h j t - normProfile ctx.C h j s) *
    normProfile ctx.C h i t * (1 - normProfile ctx.C h k s))
  set Tki := chainOrdAvg ctx.C (fun s t =>
    (normProfile ctx.C h j t - normProfile ctx.C h j s) *
    normProfile ctx.C h k t * (1 - normProfile ctx.C h i s))
  have halg : Tii + Tkk - Tik - Tki =
      -(chainOrdAvg ctx.C fun s t =>
        (normProfile ctx.C h i s - normProfile ctx.C h k s) *
        (normProfile ctx.C h i t - normProfile ctx.C h k t) *
        (normProfile ctx.C h j t - normProfile ctx.C h j s)) := by
    unfold Tii Tkk Tik Tki chainOrdAvg
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  rw [← halg, contrastRow]
  have hsp : (screenRow ctx.μ j {i} {i} + screenRow ctx.μ j {k} {k} -
        screenRow ctx.μ j {i} {k} - screenRow ctx.μ j {k} {i}) - (Tii + Tkk - Tik - Tki) =
      (screenRow ctx.μ j {i} {i} - Tii) + (screenRow ctx.μ j {k} {k} - Tkk) -
      (screenRow ctx.μ j {i} {k} - Tik) - (screenRow ctx.μ j {k} {i} - Tki) := by ring
  rw [hsp]
  have h1 := ctx.screenRow_singleton_approx hij hij hloss
  have h2 := ctx.screenRow_singleton_approx hkj hkj hloss
  have h3 := ctx.screenRow_singleton_approx hij hkj hloss
  have h4 := ctx.screenRow_singleton_approx hkj hij hloss
  calc _ ≤ |(screenRow ctx.μ j {i} {i} - Tii) + (screenRow ctx.μ j {k} {k} - Tkk) -
          (screenRow ctx.μ j {i} {k} - Tik)| + |screenRow ctx.μ j {k} {i} - Tki| := abs_sub _ _
    _ ≤ |(screenRow ctx.μ j {i} {i} - Tii) + (screenRow ctx.μ j {k} {k} - Tkk)| +
          |screenRow ctx.μ j {i} {k} - Tik| + |screenRow ctx.μ j {k} {i} - Tki| :=
        add_le_add (abs_sub _ _) le_rfl
    _ ≤ |screenRow ctx.μ j {i} {i} - Tii| + |screenRow ctx.μ j {k} {k} - Tkk| +
          |screenRow ctx.μ j {i} {k} - Tik| + |screenRow ctx.μ j {k} {i} - Tki| :=
        add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ ≤ _ := by linarith only [h1, h2, h3, h4]

end ScreenCtx

end Percolation.BondChain.Screens

namespace Percolation.BondChain

open Screens

/-- **Screened contrast and weighted increments.** When the empty row nearly attains the
neutral loss, the four-row contrast gives the negative ordered product of profile differences.
Every one-sided row gives a weighted increment, with the same uniform square-root accuracy. -/
theorem screen_rows_contrast_and_weighted :
    ∃ (y₀ C_s : ℝ), 0 < y₀ ∧ 0 < C_s ∧
      ∀ {C : SerialChain (Fin 6)} {μ : Setoid (Fin 8) → ℝ} {y : ℝ},
        chainLawEight C = μ → WeakHyp μ y → y ≤ y₀ →
        ∀ j : Fin 4, weakLoss μ j - screenRow μ j ∅ ∅ ≤ 2 * y →
        let h := scaleH μ
        (∀ i k : Fin 4, i ≠ j → k ≠ j → i ≠ k →
          |contrastRow μ j i k -
            (-(chainOrdAvg C fun s t =>
              (normProfile C h i s - normProfile C h k s) *
              (normProfile C h i t - normProfile C h k t) *
              (normProfile C h j t - normProfile C h j s)))| ≤ C_s * Real.sqrt y) ∧
        (∀ B : Finset (Fin 4), j ∉ B →
          |screenRow μ j B ∅ -
            chainOrdAvg C (fun s t =>
              (normProfile C h j t - normProfile C h j s) *
              ∏ i ∈ B, normProfile C h i t)| ≤ C_s * Real.sqrt y) := by
  obtain ⟨ρ₀₁, C₁, hρ₀₁, hC₁, hcosts⟩ := stage_costs
  obtain ⟨ρ₀₃, C₃, hρ₀₃, hC₃, hlayers⟩ := stage_layers
  obtain ⟨y₀_cnt, C_cnt, hy₀_cnt, hC_cnt, hcount⟩ := comp_one_break_count_rule
  obtain ⟨y₀_w, C_w, hy₀_w, hC_w, hneutral⟩ := weak_rows_neutral
  let armB : ℝ := 16 + 1457 * C_cnt
  let bM : ℝ := max 32 armB
  let layE : ℝ := C₃ * (2 + 96 * armB ^ 2) +
    4 * (136 * C₁ * armB ^ 2 + 320 * C₃ * (1 + armB) ^ 2 + 160 * C₃ ^ 2 * (1 + armB) ^ 2)
  let diagE : ℝ := 16 * (256 * C_w + 12 * bM * C_cnt + 512 * C₁ + 4096)
  let revB : ℝ := layE + diagE + 4 * (12 * bM * C_cnt + 512 * C₁ + 4096)
  let payC : ℝ := 2 + 3 * C_w + revB
  let revG : ℝ := revB + 576 * bM * C_cnt * C_w
  let C_s : ℝ := 4 * (revG + 768 * payC + 32 * C_w)
  let y₀ := min (min y₀_cnt y₀_w) (min (min (Real.sqrt ρ₀₁) (Real.sqrt ρ₀₃))
    (min (1 / 16) (min (1 / (2 * (1 + C₁))) (1 / (2 * C₃)))))
  have hy₀_pos : 0 < y₀ := by unfold y₀; positivity
  have hCs_pos : 0 < C_s := by
    have hbM : 0 < bM := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hlay : 0 < layE := by unfold layE; positivity
    have hdiag : 0 < diagE := by unfold diagE; positivity
    have hbase : 0 < revB := by unfold revB; positivity
    have hpay : 0 < payC := by unfold payC; positivity
    have hgen : 0 < revG := by unfold revG; positivity
    unfold C_s
    positivity
  refine ⟨y₀, C_s, hy₀_pos, hCs_pos, ?_⟩
  intro C μ y hC hW hy j hloss
  simp only [y₀, le_min_iff] at hy
  obtain ⟨⟨hy_cnt, hy_w⟩, ⟨hr1, hr3⟩, hy16, hc1, hc3⟩ := hy
  have hy_r1 := (pow_le_pow_left₀ hW.y_pos.le hr1 2).trans_eq (Real.sq_sqrt hρ₀₁.le)
  have hy_r3 := (pow_le_pow_left₀ hW.y_pos.le hr3 2).trans_eq (Real.sq_sqrt hρ₀₃.le)
  have hgap : (1 + C₁) * y ≤ 1 / 2 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 2 * (1 + C₁))).mp hc1]
  have hy_c3 : C₃ * y ≤ 1 / 2 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 2 * C₃)).mp hc3]
  have hS := hW.toStageHyp (massA_le_one_of_chain hC)
  have hS1 : StageHyp μ ρ₀₁ := { hS with rho_le := hS.rho_le.trans hy_r1 }
  have hS3 : StageHyp μ ρ₀₃ := { hS with rho_le := hS.rho_le.trans hy_r3 }
  obtain ⟨hsum_cov, hq_diff, hlam_diff, hloss_lower⟩ := hcosts hC hS1
  obtain ⟨_, hL1_diff, hL2_diff, hL_tail, haStar_diff, _, hσ, hnorm1, hnorm2⟩ := hlayers hC hS3
  obtain ⟨_, hlam_one, hdef_rng, hprof_mono, hdef_avg, hcov_avg, _, hord1_loss, _⟩ :=
    hneutral hC hW hy_w
  have hρ := ratioRho_pos hW.massA_pos hW.massO_pos
  have hρ1 := hS.rho_le.trans (pow_le_one₀ hW.y_pos.le hW.y_lt_one.le)
  have hsmall (a : ℝ) (ha : 1 / 2 ≤ a) : ratioRho μ ^ a ≤ y := by
    calc
      _ ≤ ratioRho μ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hρ hρ1 ha
      _ ≤ y := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_le_sqrt hS.rho_le).trans_eq (Real.sqrt_sq hW.y_pos.le)
  have hcost : C₁ * ratioRho μ ^ (7 / 4 : ℝ) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (hsmall _ (by norm_num)) hC₁.le).trans ?_
    linarith only [hgap, hW.y_pos]
  have hlayer := (mul_le_mul_of_nonneg_left (hsmall (2 / 3) (by norm_num)) hC₃.le).trans hy_c3
  let neutral : NeutralCtx := ⟨C, μ, y, C₁, C₃, C_cnt, hC, hW,
    ⟨hC₁, hC₃, hC_cnt, hy16, hgap, hlayer, hcost, hsum_cov, hlam_diff, hloss_lower,
      hL1_diff, hL2_diff, hL_tail, hσ, hnorm1, hnorm2, hcount hC hW hy_cnt⟩⟩
  let ctx : ScreenCtx := ⟨neutral, C_w, hC_w, hy_c3, hq_diff, haStar_diff,
    ⟨hlam_one, hdef_rng, hprof_mono, hdef_avg, hcov_avg, hord1_loss⟩⟩
  refine ⟨fun i k hij hkj _ => ?_, fun B hjB => ?_⟩
  · refine (ctx.contrastRow_approx hij hkj hloss).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    change 4 * (revG + 768 * payC + 16 * C_w) ≤ 4 * (revG + 768 * payC + 32 * C_w)
    gcongr; norm_num
  · refine (ctx.screenRow_weighted_approx hjB hloss).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have hg : 0 < revG := ctx.revGenConst_pos
    have hp : 0 < payC := ctx.payConst_pos
    change revG + 768 * payC + 32 * C_w ≤ 4 * (revG + 768 * payC + 32 * C_w)
    exact le_mul_of_one_le_left (by positivity) (by norm_num)

end Percolation.BondChain
