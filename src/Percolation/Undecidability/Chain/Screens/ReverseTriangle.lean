/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Screens.PermRates
public import Percolation.Undecidability.Chain.Screens.Diagonal
public import Percolation.Undecidability.Chain.Screens.RowApprox

/-!
# The diagonal and the reverse triangle

See `GUIDE.md` §10. On the diagonal either a screen cancels or the increment reduces to a
local deficit. On the reverse triangle the multiplier is bounded by one, allowing the
pointwise approximation to be summed.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.Screens

namespace ScreenCtx

/-- Uniform constant for the contribution of the diagonal. -/
noncomputable def diagErrConst (ctx : ScreenCtx) : ℝ :=
  16 * (256 * ctx.Cw + 12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096)

private theorem diag_case_both_screens_abs_le (ctx : ScreenCtx) {s : Fin ctx.C.len}
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) {j : Fin 4} {B K : Finset (Fin 4)}
    (hjB : j ∉ B) (hjK : j ∉ K)
    (he0 : ∃ e, Sum.inr (Sum.inl (screenProbe 0)) ∈ (ctx.C.stages s).net.members e)
    (he1 : ∃ e, Sum.inr (Sum.inl (screenProbe 1)) ∈ (ctx.C.stages s).net.members e) :
    |screenCompP ctx.C (scaleH ctx.μ) j B K s s| ≤ (16 / (massA ctx.μ) ^ 2) *
      (256 * deficitE ctx.C (scaleH ctx.μ) j s +
        (12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096) * Real.sqrt (ratioRho ctx.μ)) := by
  set h := scaleH ctx.μ
  have hpis_pos : 0 < stageWeightPi ctx.C s :=
    div_pos (div_pos hs (ctx.C.allMissProd_pos s)) ctx.bounds.hsigma_pos
  have hdef_nn : 0 ≤ deficitE ctx.C h j s := (ctx.profiles.hdef_rng j s hpis_pos).1
  obtain ⟨hcov0, hrate_eq⟩ := diag_case_both_screens ctx.C h hs he0 he1
  have hcovL0 : covErrL ctx.C h j B s = 0 := by
    unfold covErrL
    have h1 : (∑ a ∈ B, ∑ b ∈ B,
        if a < b then |localOrientCov ctx.C h s a b false false| else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
        split_ifs with hab
        · rw [hcov0 a b hab.ne false false, abs_zero]
        · rfl
    have h2 : (∑ a ∈ B, |localOrientCov ctx.C h s a j false true|) = 0 :=
      Finset.sum_eq_zero fun a ha => by
        rw [hcov0 a j (fun h => hjB (h ▸ ha)) false true, abs_zero]
    rw [h1, h2, add_zero]
  have hcovR0 : covErrR ctx.C h j K s = 0 := by
    unfold covErrR
    have h1 : (∑ a ∈ K, ∑ b ∈ K,
        if a < b then |localOrientCov ctx.C h s a b true true| else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
        split_ifs with hab
        · rw [hcov0 a b hab.ne true true, abs_zero]
        · rfl
    have h2 : (∑ b ∈ K, |localOrientCov ctx.C h s j b false true|) = 0 :=
      Finset.sum_eq_zero fun b hb => by
        rw [hcov0 j b (fun h => hjK (h ▸ hb)) false true, abs_zero]
    rw [h1, h2, add_zero]
  have hh_le_sqrt : h ≤ Real.sqrt (ratioRho ctx.μ) := by
    calc h ≤ ratioRho ctx.μ := ctx.h_le_rho
      _ = Real.sqrt (ratioRho ctx.μ) * Real.sqrt (ratioRho ctx.μ) :=
          (Real.mul_self_sqrt ctx.ρ_pos.le).symm
      _ ≤ 1 * Real.sqrt (ratioRho ctx.μ) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_one.2 ctx.ρ_le_one) (Real.sqrt_nonneg _)
      _ = Real.sqrt (ratioRho ctx.μ) := one_mul _
  have hr74_le_sqrt : (ratioRho ctx.μ) ^ (7 / 4 : ℝ) ≤ Real.sqrt (ratioRho ctx.μ) := by
    calc (ratioRho ctx.μ) ^ (7 / 4 : ℝ) ≤ ratioRho ctx.μ := ctx.rpow_seven_fourths_le_rho
      _ = Real.sqrt (ratioRho ctx.μ) * Real.sqrt (ratioRho ctx.μ) :=
          (Real.mul_self_sqrt ctx.ρ_pos.le).symm
      _ ≤ 1 * Real.sqrt (ratioRho ctx.μ) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_one.2 ctx.ρ_le_one) (Real.sqrt_nonneg _)
      _ = Real.sqrt (ratioRho ctx.μ) := one_mul _
  rw [screenCompP_factor_multV ctx.C h j B K hs hs]
  calc _ ≤ ∑ T : Finset (Fin 2), |(-1 : ℝ) ^ T.card * screenMultV ctx.C T s s *
          screenBilin h (ctx.C.qHat (weakProbe j)) _ _ _ _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _T : Finset (Fin 2), (4 / (massA ctx.μ) ^ 2) *
          (256 * deficitE ctx.C h j s +
            (12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096) *
              Real.sqrt (ratioRho ctx.μ)) := by
        refine Finset.sum_le_sum fun T _ => ?_
        have hCR1 := one_le_screenMultR ctx.C hs T
        have hCL1 := one_le_screenMultL ctx.C hs T
        have hV_pos : 0 < screenMultV ctx.C T s s :=
          mul_pos (mul_pos (ctx.C.qHatSet_pos _) (lt_of_lt_of_le zero_lt_one hCR1))
            (lt_of_lt_of_le zero_lt_one hCL1)
        have hV_le : screenMultV ctx.C T s s ≤ 4 / (massA ctx.μ) ^ 2 := by
          unfold screenMultV
          have hR := (screenMultR_le_inv_aStar ctx.C hs T).trans ctx.inv_aStar_le
          have hL := (screenMultL_le_inv_aStar ctx.C hs T).trans ctx.inv_aStar_le
          calc _ ≤ 1 * (2 / massA ctx.μ) * (2 / massA ctx.μ) :=
                mul_le_mul (mul_le_mul (qHatSet_le_one ctx.C _) hR
                  (zero_le_one.trans hCR1) zero_le_one) hL (zero_le_one.trans hCL1)
                  (mul_nonneg zero_le_one (div_nonneg (by norm_num) ctx.hW.massA_pos.le))
            _ = 4 / (massA ctx.μ) ^ 2 := by ring
        have hD_eq : screenIncD ctx.C h j T s s = deficitE ctx.C h j s := by
          rw [screenIncD, (hrate_eq j T).1, (hrate_eq j T).2, deficitE_eq_lambda_sub]; ring
        have hterm := ctx.screenCompP_term_approx hs hs hjB hjK T
        dsimp only at hterm
        rw [hcovL0, hcovR0, hD_eq] at hterm
        have hu0 : 0 ≤ ∏ i ∈ B, permX ctx.C h s T i :=
          Finset.prod_nonneg fun i _ => (ctx.permX_bounds hs T i).1
        have hu16 : (∏ i ∈ B, permX ctx.C h s T i) ≤ 16 := by
          calc _ ≤ ∏ _i ∈ B, (2 : ℝ) := Finset.prod_le_prod₀
                (fun i _ => (ctx.permX_bounds hs T i).1) (fun i _ => (ctx.permX_bounds hs T i).2)
            _ = (2 : ℝ) ^ B.card := Finset.prod_const _
            _ ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num)
                ((Finset.card_le_univ B).trans_eq (Fintype.card_fin 4))
            _ = 16 := by norm_num
        have hv0 : 0 ≤ ∏ k ∈ K, permY ctx.C h s T k :=
          Finset.prod_nonneg fun k _ => (ctx.permY_bounds hs T k).1
        have hv16 : (∏ k ∈ K, permY ctx.C h s T k) ≤ 16 := by
          calc _ ≤ ∏ _k ∈ K, (2 : ℝ) := Finset.prod_le_prod₀
                (fun k _ => (ctx.permY_bounds hs T k).1) (fun k _ => (ctx.permY_bounds hs T k).2)
            _ = (2 : ℝ) ^ K.card := Finset.prod_const _
            _ ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num)
                ((Finset.card_le_univ K).trans_eq (Fintype.card_fin 4))
            _ = 16 := by norm_num
        have hprod_le : |deficitE ctx.C h j s * (∏ i ∈ B, permX ctx.C h s T i) *
            (∏ k ∈ K, permY ctx.C h s T k)| ≤ 256 * deficitE ctx.C h j s := by
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg hdef_nn hu0) hv0), mul_assoc]
          have huv :
              (∏ i ∈ B, permX ctx.C h s T i) * (∏ k ∈ K, permY ctx.C h s T k) ≤ 256 :=
            (mul_le_mul hu16 hv16 hv0 (by norm_num)).trans_eq (by norm_num)
          exact (mul_le_mul_of_nonneg_left huv hdef_nn).trans_eq (mul_comm _ _)
        have hbil_abs : |screenBilin h (ctx.C.qHat (weakProbe j))
            (armLComp ctx.C h s B T none / screenMultR ctx.C s T)
            (armLComp ctx.C h s B T (some j) / screenMultR ctx.C s T)
            (armRComp ctx.C h s K T none / screenMultL ctx.C s T)
            (armRComp ctx.C h s K T (some j) / screenMultL ctx.C s T)| ≤
            256 * deficitE ctx.C h j s +
              (12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096) *
                Real.sqrt (ratioRho ctx.μ) := by
          have hsub := (abs_sub_abs_le_abs_sub _ _).trans hterm
          have hM0 : 0 ≤ ctx.bilinM := (by norm_num : (0 : ℝ) ≤ 32).trans (le_max_left _ _)
          have ha : 12 * ctx.bilinM * ctx.Ccnt * h ≤
              12 * ctx.bilinM * ctx.Ccnt * Real.sqrt (ratioRho ctx.μ) :=
            mul_le_mul_of_nonneg_left hh_le_sqrt
              (mul_nonneg (mul_nonneg (by norm_num) hM0) ctx.bounds.hCcnt.le)
          have hb : 512 * ctx.C₁ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ) ≤
              512 * ctx.C₁ * Real.sqrt (ratioRho ctx.μ) :=
            mul_le_mul_of_nonneg_left hr74_le_sqrt (by linarith only [ctx.bounds.hC₁])
          have hc : 4096 * h ≤ 4096 * Real.sqrt (ratioRho ctx.μ) :=
            mul_le_mul_of_nonneg_left hh_le_sqrt (by norm_num)
          linarith only [hsub, ha, hb, hc, hprod_le]
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hV_pos]
        exact mul_le_mul hV_le hbil_abs (abs_nonneg _) (div_nonneg (by norm_num) (sq_nonneg _))
    _ = (16 / (massA ctx.μ) ^ 2) * (256 * deficitE ctx.C h j s +
          (12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096) * Real.sqrt (ratioRho ctx.μ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
        norm_num; ring

private theorem diag_sum_bound (ctx : ScreenCtx) {j : Fin 4} {B K : Finset (Fin 4)}
    (hjB : j ∉ B) (hjK : j ∉ K) :
    |∑ s : Fin ctx.C.len, stageWeightPi ctx.C s * stageWeightPi ctx.C s *
      screenCompP ctx.C (scaleH ctx.μ) j B K s s| ≤ ctx.diagErrConst * ctx.y := by
  set h := scaleH ctx.μ
  have hpi_sum := sum_stageWeightPi ctx.C ctx.bounds.hsigma_pos
  have hpi_le1 : ∀ s : Fin ctx.C.len, stageWeightPi ctx.C s ≤ 1 := fun s =>
    (Finset.single_le_sum (f := fun z => stageWeightPi ctx.C z)
      (fun z _ => stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos z) (mem_univ s)).trans_eq
        hpi_sum
  have hKerr_nn : 0 ≤ 12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096 := by
    have hM0 : 0 ≤ ctx.bilinM := (by norm_num : (0 : ℝ) ≤ 32).trans (le_max_left _ _)
    positivity [ctx.bounds.hCcnt.le, ctx.bounds.hC₁.le]
  have hpt : ∀ s : Fin ctx.C.len,
      |stageWeightPi ctx.C s * stageWeightPi ctx.C s * screenCompP ctx.C h j B K s s| ≤
      stageWeightPi ctx.C s * (16 / (massA ctx.μ) ^ 2) *
        (256 * deficitE ctx.C h j s +
          (12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096) * Real.sqrt (ratioRho ctx.μ)) := by
    intro s
    by_cases hs : 0 < (ctx.C.stages s).breakNoHitsProb
    · have hpis_pos : 0 < stageWeightPi ctx.C s :=
        div_pos (div_pos hs (ctx.C.allMissProd_pos s)) ctx.bounds.hsigma_pos
      have hdef_nn : 0 ≤ deficitE ctx.C h j s := (ctx.profiles.hdef_rng j s hpis_pos).1
      by_cases he0 : ∃ e, Sum.inr (Sum.inl (screenProbe 0)) ∈ (ctx.C.stages s).net.members e
      · by_cases he1 : ∃ e, Sum.inr (Sum.inl (screenProbe 1)) ∈ (ctx.C.stages s).net.members e
        · have hP_bd := ctx.diag_case_both_screens_abs_le hs hjB hjK he0 he1
          rw [abs_mul, abs_mul, abs_of_nonneg (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s)]
          have hpi2 : stageWeightPi ctx.C s * stageWeightPi ctx.C s ≤ stageWeightPi ctx.C s := by
            exact mul_le_of_le_one_right hpis_pos.le (hpi_le1 s)
          calc _ ≤ stageWeightPi ctx.C s * |screenCompP ctx.C h j B K s s| :=
                mul_le_mul_of_nonneg_right hpi2 (abs_nonneg _)
            _ ≤ stageWeightPi ctx.C s * ((16 / (massA ctx.μ) ^ 2) *
                  (256 * deficitE ctx.C h j s +
                    (12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096) *
                      Real.sqrt (ratioRho ctx.μ))) :=
                mul_le_mul_of_nonneg_left hP_bd (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s)
            _ = _ := by ring
        · push Not at he1
          rw [screenCompP_diag_eq_zero_of_no_edges ctx.C ctx.h_pos hs j B K he1,
            mul_zero, abs_zero]
          exact mul_nonneg (mul_nonneg (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s)
            (div_nonneg (by norm_num) (sq_nonneg _)))
            (add_nonneg (mul_nonneg (by norm_num) hdef_nn)
              (mul_nonneg hKerr_nn (Real.sqrt_nonneg _)))
      · push Not at he0
        rw [screenCompP_diag_eq_zero_of_no_edges ctx.C ctx.h_pos hs j B K he0,
          mul_zero, abs_zero]
        exact mul_nonneg (mul_nonneg (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s)
          (div_nonneg (by norm_num) (sq_nonneg _)))
          (add_nonneg (mul_nonneg (by norm_num) hdef_nn)
            (mul_nonneg hKerr_nn (Real.sqrt_nonneg _)))
    · rw [stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos ctx.C hs]; simp
  calc |∑ s : Fin ctx.C.len, stageWeightPi ctx.C s * stageWeightPi ctx.C s *
          screenCompP ctx.C h j B K s s|
      ≤ ∑ s : Fin ctx.C.len, |stageWeightPi ctx.C s * stageWeightPi ctx.C s *
          screenCompP ctx.C h j B K s s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : Fin ctx.C.len, stageWeightPi ctx.C s * (16 / (massA ctx.μ) ^ 2) *
          (256 * deficitE ctx.C h j s +
            (12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096) * Real.sqrt (ratioRho ctx.μ)) :=
        Finset.sum_le_sum fun s _ => hpt s
    _ = (16 / (massA ctx.μ) ^ 2) * (256 * chainAvg ctx.C (deficitE ctx.C h j) +
          (12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096) * Real.sqrt (ratioRho ctx.μ)) := by
        unfold chainAvg
        have h1 : ∀ s : Fin ctx.C.len,
            stageWeightPi ctx.C s * (16 / (massA ctx.μ) ^ 2) *
              (256 * deficitE ctx.C h j s +
                (12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096) *
                  Real.sqrt (ratioRho ctx.μ)) =
            (16 / (massA ctx.μ) ^ 2) * (256 * (stageWeightPi ctx.C s * deficitE ctx.C h j s)) +
            stageWeightPi ctx.C s * ((16 / (massA ctx.μ) ^ 2) *
              ((12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096) *
                Real.sqrt (ratioRho ctx.μ))) := fun s => by ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          hpi_sum, one_mul]
        ring
    _ ≤ (16 / (massA ctx.μ) ^ 2) * (256 * (ctx.Cw * Real.sqrt (ratioRho ctx.μ)) +
          (12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096) * Real.sqrt (ratioRho ctx.μ)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left (ctx.profiles.hdef_avg j) (by norm_num)) le_rfl)
          (div_nonneg (by norm_num) (sq_nonneg _))
    _ = ctx.diagErrConst * (Real.sqrt (ratioRho ctx.μ) / (massA ctx.μ) ^ 2) := by
        unfold diagErrConst; ring
    _ ≤ ctx.diagErrConst * ctx.y := by
        have hdc : 0 ≤ ctx.diagErrConst := by
          unfold diagErrConst; linarith only [ctx.hC_w, hKerr_nn]
        exact mul_le_mul_of_nonneg_left ctx.sqrt_rho_div_A_sq_le_y hdc

/-- Replace the row by a sum over the strict reverse triangle with explicit covariance errors. -/
theorem rev_triangle_approx (ctx : ScreenCtx) {j : Fin 4} {B K : Finset (Fin 4)}
    (hV : ValidExt j B K) :
    let h := scaleH ctx.μ
    |screenRow ctx.μ j B K -
      ∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
        if t < s then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
          ∑ T : Finset (Fin 2), (-1 : ℝ) ^ T.card * screenMultV ctx.C T s t *
            (screenIncD ctx.C h j T s t * (∏ i ∈ B, permX ctx.C h s T i) *
              (∏ k ∈ K, permY ctx.C h t T k))
        else 0| ≤
      (ctx.layerErrConst + ctx.diagErrConst +
        4 * (12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096)) * ctx.y +
      24 * ctx.bilinM * ctx.Ccnt *
        (chainAvg ctx.C (covErrL ctx.C h j B) + chainAvg ctx.C (covErrR ctx.C h j K)) := by
  intro h
  have hpi := sum_stageWeightPi ctx.C ctx.bounds.hsigma_pos
  have hsplit_le :
      (∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
        if t ≤ s then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
          screenCompP ctx.C h j B K s t else 0) =
      (∑ s : Fin ctx.C.len, stageWeightPi ctx.C s * stageWeightPi ctx.C s *
        screenCompP ctx.C h j B K s s) +
      (∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
        if t < s then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
          screenCompP ctx.C h j B K s t else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hdiag : stageWeightPi ctx.C s * stageWeightPi ctx.C s * screenCompP ctx.C h j B K s s =
        ∑ t : Fin ctx.C.len, if t = s then
          stageWeightPi ctx.C s * stageWeightPi ctx.C t * screenCompP ctx.C h j B K s t else 0 := by
      simp
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases lt_trichotomy t s with hlt | rfl | hgt
    · simp [hlt, hlt.le, hlt.ne]
    · simp
    · simp [not_le_of_gt hgt, not_lt_of_gt hgt, hgt.ne']
  have hrev_pt : ∀ s t : Fin ctx.C.len, t < s →
      |stageWeightPi ctx.C s * stageWeightPi ctx.C t *
        (screenCompP ctx.C h j B K s t -
          ∑ T : Finset (Fin 2), (-1 : ℝ) ^ T.card * screenMultV ctx.C T s t *
            (screenIncD ctx.C h j T s t * (∏ i ∈ B, permX ctx.C h s T i) *
              (∏ k ∈ K, permY ctx.C h t T k)))| ≤
      stageWeightPi ctx.C s * stageWeightPi ctx.C t *
        (4 * (12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096) * ctx.y +
          24 * ctx.bilinM * ctx.Ccnt *
            (covErrL ctx.C h j B s + covErrR ctx.C h j K t)) := by
    intro s t hts
    by_cases hs : 0 < (ctx.C.stages s).breakNoHitsProb
    · by_cases ht : 0 < (ctx.C.stages t).breakNoHitsProb
      · rw [screenCompP_factor_multV ctx.C h j B K hs ht, ← Finset.sum_sub_distrib,
          abs_mul, abs_of_nonneg (mul_nonneg (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s)
            (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos t))]
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s)
              (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos t))
        calc _ ≤ ∑ T : Finset (Fin 2), |(-1 : ℝ) ^ T.card * screenMultV ctx.C T s t * _ -
                (-1 : ℝ) ^ T.card * screenMultV ctx.C T s t * _| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _T : Finset (Fin 2),
                ((12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096) * ctx.y +
                  6 * ctx.bilinM * ctx.Ccnt *
                    (covErrL ctx.C h j B s + covErrR ctx.C h j K t)) := by
              refine Finset.sum_le_sum fun T _ => ?_
              rw [← mul_sub, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
              have hVm := (screenMultV_bounds ctx.C hs ht T T (Finset.Subset.refl T)).2.2.2.2 hts
              rw [abs_of_nonneg hVm.1]
              have hterm := ctx.screenCompP_term_approx hs ht hV.1 hV.2.1 T
              dsimp only at hterm
              have hh_le_y : h ≤ ctx.y := ctx.h_le_rho.trans ctx.rho_le_y
              have hr74_le_y : (ratioRho ctx.μ) ^ (7 / 4 : ℝ) ≤ ctx.y :=
                ctx.rpow_seven_fourths_le_rho.trans ctx.rho_le_y
              have hM0 : 0 ≤ ctx.bilinM :=
                (by norm_num : (0 : ℝ) ≤ 32).trans (le_max_left _ _)
              have hbd : 6 * ctx.bilinM * ctx.Ccnt *
                  (2 * h + covErrL ctx.C h j B s + covErrR ctx.C h j K t) +
                  512 * ctx.C₁ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ) + 4096 * h ≤
                  (12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096) * ctx.y +
                  6 * ctx.bilinM * ctx.Ccnt *
                    (covErrL ctx.C h j B s + covErrR ctx.C h j K t) := by
                have h1 : 12 * ctx.bilinM * ctx.Ccnt * h ≤
                    12 * ctx.bilinM * ctx.Ccnt * ctx.y :=
                  mul_le_mul_of_nonneg_left hh_le_y
                    (mul_nonneg (mul_nonneg (by norm_num) hM0) ctx.bounds.hCcnt.le)
                have h2 :
                    512 * ctx.C₁ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ) ≤ 512 * ctx.C₁ * ctx.y :=
                  mul_le_mul_of_nonneg_left hr74_le_y (by linarith only [ctx.bounds.hC₁])
                have h3 : 4096 * h ≤ 4096 * ctx.y :=
                  mul_le_mul_of_nonneg_left hh_le_y (by norm_num)
                linarith only [h1, h2, h3]
              calc screenMultV ctx.C T s t * |screenBilin _ _ _ _ _ _ - _|
                  ≤ 1 * ((12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096) * ctx.y +
                      6 * ctx.bilinM * ctx.Ccnt *
                        (covErrL ctx.C h j B s + covErrR ctx.C h j K t)) :=
                    mul_le_mul hVm.2.2 (hterm.trans hbd) (abs_nonneg _) zero_le_one
                _ = _ := one_mul _
          _ = 4 * (12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096) * ctx.y +
                24 * ctx.bilinM * ctx.Ccnt *
                  (covErrL ctx.C h j B s + covErrR ctx.C h j K t) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
              norm_num; ring
      · rw [stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos ctx.C ht]; simp
    · rw [stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos ctx.C hs]; simp
  have hrev_sum :
      |(∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
          if t < s then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
            screenCompP ctx.C h j B K s t else 0) -
        (∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
          if t < s then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
            ∑ T : Finset (Fin 2), (-1 : ℝ) ^ T.card * screenMultV ctx.C T s t *
              (screenIncD ctx.C h j T s t * (∏ i ∈ B, permX ctx.C h s T i) *
                (∏ k ∈ K, permY ctx.C h t T k))
          else 0)| ≤
      4 * (12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096) * ctx.y +
      24 * ctx.bilinM * ctx.Ccnt *
        (chainAvg ctx.C (covErrL ctx.C h j B) + chainAvg ctx.C (covErrR ctx.C h j K)) := by
    rw [← Finset.sum_sub_distrib]
    have hM0 : 0 ≤ ctx.bilinM := (by norm_num : (0 : ℝ) ≤ 32).trans (le_max_left _ _)
    have hK0 : 0 ≤ 4 * (12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096) * ctx.y := by
      positivity [ctx.bounds.hCcnt.le, ctx.bounds.hC₁.le, ctx.hW.y_pos.le]
    calc _ ≤ ∑ s : Fin ctx.C.len, |(∑ t : Fin ctx.C.len, if t < s then _ else 0) -
            (∑ t : Fin ctx.C.len, if t < s then _ else 0)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
            stageWeightPi ctx.C s * stageWeightPi ctx.C t *
              (4 * (12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096) * ctx.y +
                24 * ctx.bilinM * ctx.Ccnt *
                  (covErrL ctx.C h j B s + covErrR ctx.C h j K t)) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
          by_cases hts : t < s
          · simp only [hts, ↓reduceIte, ← mul_sub]
            exact hrev_pt s t hts
          · simp only [hts, ↓reduceIte, sub_self, abs_zero]
            exact mul_nonneg (mul_nonneg (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s)
              (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos t))
              (add_nonneg hK0 (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM0)
                  ctx.bounds.hCcnt.le)
                (add_nonneg (covErrL_nonneg _ _ _ _ _) (covErrR_nonneg _ _ _ _ _))))
      _ = 4 * (12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096) * ctx.y +
            24 * ctx.bilinM * ctx.Ccnt *
              (chainAvg ctx.C (covErrL ctx.C h j B) + chainAvg ctx.C (covErrR ctx.C h j K)) := by
          unfold chainAvg
          have hexp : ∀ s t : Fin ctx.C.len,
              stageWeightPi ctx.C s * stageWeightPi ctx.C t *
                (4 * (12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096) * ctx.y +
                  24 * ctx.bilinM * ctx.Ccnt *
                    (covErrL ctx.C h j B s + covErrR ctx.C h j K t)) =
              stageWeightPi ctx.C s * stageWeightPi ctx.C t *
                (4 * (12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096) * ctx.y) +
              (24 * ctx.bilinM * ctx.Ccnt * (stageWeightPi ctx.C s * covErrL ctx.C h j B s)) *
                stageWeightPi ctx.C t +
              stageWeightPi ctx.C s *
                (24 * ctx.bilinM * ctx.Ccnt * (stageWeightPi ctx.C t * covErrR ctx.C h j K t)) :=
            fun s t => by ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            ← Finset.sum_mul, hpi, mul_one, one_mul, ← Finset.mul_sum]
          ring
  have hlayer := ctx.screenRow_approx_compSum hV
  have hdiag := ctx.diag_sum_bound hV.1 hV.2.1
  have hsqrt_le_y : Real.sqrt (ratioRho ctx.μ) ≤ ctx.y := by
    calc Real.sqrt (ratioRho ctx.μ) ≤ Real.sqrt (ctx.y ^ 2) := Real.sqrt_le_sqrt ctx.ρ_le_y2
      _ = ctx.y := Real.sqrt_sq ctx.hW.y_pos.le
  have hlay_nn : 0 ≤ ctx.layerErrConst := by
    unfold layerErrConst
    have ha := ctx.armBound_pos.le
    positivity [ctx.bounds.hC₁.le, ctx.bounds.hC₃.le]
  have hlayer_y : |screenRow ctx.μ j B K -
      ∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
        if t ≤ s then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
          screenCompP ctx.C h j B K s t else 0| ≤ ctx.layerErrConst * ctx.y :=
    hlayer.trans (mul_le_mul_of_nonneg_left hsqrt_le_y hlay_nn)
  set S_le := ∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
    if t ≤ s then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
      screenCompP ctx.C h j B K s t else 0
  set S_diag := ∑ s : Fin ctx.C.len, stageWeightPi ctx.C s * stageWeightPi ctx.C s *
    screenCompP ctx.C h j B K s s
  set S_lt := ∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
    if t < s then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
      screenCompP ctx.C h j B K s t else 0
  set S_mod := ∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
    if t < s then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
      ∑ T : Finset (Fin 2), (-1 : ℝ) ^ T.card * screenMultV ctx.C T s t *
        (screenIncD ctx.C h j T s t * (∏ i ∈ B, permX ctx.C h s T i) *
          (∏ k ∈ K, permY ctx.C h t T k))
    else 0
  have htri : screenRow ctx.μ j B K - S_mod =
      (screenRow ctx.μ j B K - S_le) + S_diag + (S_lt - S_mod) := by linarith only [hsplit_le]
  rw [htri]
  calc |(screenRow ctx.μ j B K - S_le) + S_diag + (S_lt - S_mod)|
      ≤ |(screenRow ctx.μ j B K - S_le) + S_diag| + |S_lt - S_mod| := abs_add_le _ _
    _ ≤ |screenRow ctx.μ j B K - S_le| + |S_diag| + |S_lt - S_mod| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ctx.layerErrConst * ctx.y + ctx.diagErrConst * ctx.y +
          (4 * (12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096) * ctx.y +
            24 * ctx.bilinM * ctx.Ccnt *
              (chainAvg ctx.C (covErrL ctx.C h j B) + chainAvg ctx.C (covErrR ctx.C h j K))) :=
        add_le_add (add_le_add hlayer_y hdiag) hrev_sum
    _ = _ := by ring

end ScreenCtx

end Percolation.BondChain.Screens
