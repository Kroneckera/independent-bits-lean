/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Screens.ScreenPayment

/-!
# Removing nonempty permissions

See `GUIDE.md` §10. The uniform product bounds transfer the cost of nonempty permissions
from the empty exterior to every admissible exterior. What remains is the unscreened
ordered increment.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.Screens

namespace ScreenCtx

private theorem screenRow_nonempty_terms_le (ctx : ScreenCtx) {j : Fin 4}
    {B K : Finset (Fin 4)}
    (hloss : weakLoss ctx.μ j - screenRow ctx.μ j ∅ ∅ ≤ 2 * ctx.y) :
    let h := scaleH ctx.μ
    |∑ T ∈ Finset.univ.erase (∅ : Finset (Fin 2)),
      ∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
        if t < s then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
          ((-1 : ℝ) ^ T.card * screenMultV ctx.C T s t *
            (screenIncD ctx.C h j T s t * (∏ i ∈ B, permX ctx.C h s T i) *
              (∏ k ∈ K, permY ctx.C h t T k)))
        else 0| ≤ 768 * ctx.payConst * ctx.y := by
  intro h
  calc _ ≤ ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin 2)),
          |∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len, _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _T ∈ Finset.univ.erase (∅ : Finset (Fin 2)), (256 * (ctx.payConst * ctx.y)) := by
        refine Finset.sum_le_sum fun T hT => ?_
        have hTne : T.Nonempty := Finset.ne_empty_iff_nonempty.1 (Finset.mem_erase.1 hT).1
        have hpay := (ctx.nonempty_perm_payment j hloss T hTne).2
        calc |∑ s, ∑ t, if t < s then _ else 0|
            ≤ ∑ s, |∑ t, if t < s then _ else 0| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s, ∑ t, if t < s then
                256 * (stageWeightPi ctx.C s * stageWeightPi ctx.C t *
                  screenMultV ctx.C T s t * screenIncD ctx.C h j T s t) else 0 := by
              refine Finset.sum_le_sum fun s _ =>
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
              split_ifs with hts
              · by_cases hs : 0 < (ctx.C.stages s).breakNoHitsProb
                · by_cases ht : 0 < (ctx.C.stages t).breakNoHitsProb
                  · have hV :=
                      (screenMultV_bounds ctx.C hs ht T T (Finset.Subset.refl T)).2.2.2.2 hts
                    have hD :=
                      (screenIncD_bounds ctx.C ctx.h_pos hs ht j T T
                        (Finset.Subset.refl T)).2.2 hts
                    have hu0 : 0 ≤ ∏ i ∈ B, permX ctx.C h s T i :=
                      Finset.prod_nonneg fun i _ => (ctx.permX_bounds hs T i).1
                    have hu16 : (∏ i ∈ B, permX ctx.C h s T i) ≤ 16 := by
                      calc _ ≤ ∏ _i ∈ B, (2 : ℝ) := Finset.prod_le_prod₀
                            (fun i _ => (ctx.permX_bounds hs T i).1)
                            (fun i _ => (ctx.permX_bounds hs T i).2)
                        _ = (2 : ℝ) ^ B.card := Finset.prod_const _
                        _ ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num)
                            ((Finset.card_le_univ B).trans_eq (Fintype.card_fin 4))
                        _ = 16 := by norm_num
                    have hv0 : 0 ≤ ∏ k ∈ K, permY ctx.C h t T k :=
                      Finset.prod_nonneg fun k _ => (ctx.permY_bounds ht T k).1
                    have hv16 : (∏ k ∈ K, permY ctx.C h t T k) ≤ 16 := by
                      calc _ ≤ ∏ _k ∈ K, (2 : ℝ) := Finset.prod_le_prod₀
                            (fun k _ => (ctx.permY_bounds ht T k).1)
                            (fun k _ => (ctx.permY_bounds ht T k).2)
                        _ = (2 : ℝ) ^ K.card := Finset.prod_const _
                        _ ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num)
                            ((Finset.card_le_univ K).trans_eq (Fintype.card_fin 4))
                        _ = 16 := by norm_num
                    have hre : stageWeightPi ctx.C s * stageWeightPi ctx.C t *
                        ((-1 : ℝ) ^ T.card * screenMultV ctx.C T s t *
                          (screenIncD ctx.C h j T s t * (∏ i ∈ B, permX ctx.C h s T i) *
                            (∏ k ∈ K, permY ctx.C h t T k))) =
                        (-1 : ℝ) ^ T.card *
                        ((stageWeightPi ctx.C s * stageWeightPi ctx.C t *
                          screenMultV ctx.C T s t * screenIncD ctx.C h j T s t) *
                         ((∏ i ∈ B, permX ctx.C h s T i) *
                           (∏ k ∈ K, permY ctx.C h t T k))) := by
                      ring
                    have hbase_nn : 0 ≤ stageWeightPi ctx.C s * stageWeightPi ctx.C t *
                        screenMultV ctx.C T s t * screenIncD ctx.C h j T s t :=
                      mul_nonneg (mul_nonneg (mul_nonneg
                          (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s)
                        (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos t)) hV.1) hD.1
                    rw [hre, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                      abs_of_nonneg (mul_nonneg hbase_nn (mul_nonneg hu0 hv0))]
                    have huv :
                        (∏ i ∈ B, permX ctx.C h s T i) *
                          (∏ k ∈ K, permY ctx.C h t T k) ≤ 256 := by
                      calc _ ≤ (16 : ℝ) * 16 := mul_le_mul hu16 hv16 hv0 (by norm_num)
                        _ = 256 := by norm_num
                    calc _ ≤ (stageWeightPi ctx.C s * stageWeightPi ctx.C t *
                            screenMultV ctx.C T s t * screenIncD ctx.C h j T s t) * 256 :=
                          mul_le_mul_of_nonneg_left huv hbase_nn
                      _ = _ := by ring
                  · rw [stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos ctx.C ht]; simp
                · rw [stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos ctx.C hs]; simp
              · simp
          _ = 256 * ctx.screenPStar j T := by
              unfold screenPStar
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
          _ ≤ 256 * (ctx.payConst * ctx.y) := mul_le_mul_of_nonneg_left hpay (by norm_num)
    _ = 768 * ctx.payConst * ctx.y := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_finset, Fintype.card_fin]
        norm_num; ring

private theorem screenRow_model_split_empty (ctx : ScreenCtx) (j : Fin 4)
    (B K : Finset (Fin 4)) :
    let h := scaleH ctx.μ
    (∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
      if t < s then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
        ∑ T : Finset (Fin 2), (-1 : ℝ) ^ T.card * screenMultV ctx.C T s t *
          (screenIncD ctx.C h j T s t * (∏ i ∈ B, permX ctx.C h s T i) *
            (∏ k ∈ K, permY ctx.C h t T k))
      else 0) =
    chainOrdAvg ctx.C (fun s t =>
      (cumX ctx.C h j t - cumX ctx.C h j s + deficitE ctx.C h j t) *
        (∏ i ∈ B, cumX ctx.C h i t) * (∏ k ∈ K, cumY ctx.C h k s)) +
    ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin 2)),
      ∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
        if t < s then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
          ((-1 : ℝ) ^ T.card * screenMultV ctx.C T s t *
            (screenIncD ctx.C h j T s t * (∏ i ∈ B, permX ctx.C h s T i) *
              (∏ k ∈ K, permY ctx.C h t T k)))
        else 0 := by
  intro h
  have hT_split : ∀ f : Finset (Fin 2) → ℝ,
      (∑ T : Finset (Fin 2), f T) = f ∅ + ∑ T ∈ Finset.univ.erase ∅, f T := fun f =>
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ ∅)).symm
  have hT0_eq :
      (∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
        if t < s then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
          ((-1 : ℝ) ^ (∅ : Finset (Fin 2)).card * screenMultV ctx.C ∅ s t *
            (screenIncD ctx.C h j ∅ s t * (∏ i ∈ B, permX ctx.C h s ∅ i) *
              (∏ k ∈ K, permY ctx.C h t ∅ k)))
        else 0) =
      chainOrdAvg ctx.C (fun s t =>
        (cumX ctx.C h j t - cumX ctx.C h j s + deficitE ctx.C h j t) *
          (∏ i ∈ B, cumX ctx.C h i t) * (∏ k ∈ K, cumY ctx.C h k s)) := by
    unfold chainOrdAvg
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    split_ifs with hts
    · by_cases hs : 0 < (ctx.C.stages s).breakNoHitsProb
      · by_cases ht : 0 < (ctx.C.stages t).breakNoHitsProb
        · rw [Finset.card_empty, pow_zero, one_mul, screenMultV_empty ctx.C hs ht,
            one_mul, screenIncD_empty ctx.C h j s t]
          simp_rw [permX_empty, permY_empty]
          ring
        · rw [stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos ctx.C ht]; simp
      · rw [stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos ctx.C hs]; simp
    · rfl
  rw [← hT0_eq]
  have h1 : ∀ s t : Fin ctx.C.len,
      (if t < s then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
        ∑ T : Finset (Fin 2), (-1 : ℝ) ^ T.card * screenMultV ctx.C T s t *
          (screenIncD ctx.C h j T s t * (∏ i ∈ B, permX ctx.C h s T i) *
            (∏ k ∈ K, permY ctx.C h t T k))
      else 0) =
      (if t < s then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
        ((-1 : ℝ) ^ (∅ : Finset (Fin 2)).card * screenMultV ctx.C ∅ s t *
          (screenIncD ctx.C h j ∅ s t * (∏ i ∈ B, permX ctx.C h s ∅ i) *
            (∏ k ∈ K, permY ctx.C h t ∅ k)))
      else 0) +
      ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin 2)),
        if t < s then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
          ((-1 : ℝ) ^ T.card * screenMultV ctx.C T s t *
            (screenIncD ctx.C h j T s t * (∏ i ∈ B, permX ctx.C h s T i) *
              (∏ k ∈ K, permY ctx.C h t T k)))
        else 0 := fun s t => by
    by_cases hts : t < s
    · simp only [hts, ↓reduceIte]
      rw [hT_split, mul_add, Finset.mul_sum]
    · simp [hts]
  simp_rw [h1, Finset.sum_add_distrib]
  congr 1
  calc _ = ∑ s : Fin ctx.C.len, ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin 2)),
            ∑ t : Fin ctx.C.len,
              if t < s then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
                ((-1 : ℝ) ^ T.card * screenMultV ctx.C T s t *
                  (screenIncD ctx.C h j T s t * (∏ i ∈ B, permX ctx.C h s T i) *
                    (∏ k ∈ K, permY ctx.C h t T k)))
              else 0 := Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Removing all nonempty permissions costs at most a uniform square-root error. -/
theorem screenRow_drop_nonempty (ctx : ScreenCtx) {j : Fin 4} {B K : Finset (Fin 4)}
    (hV : ValidExt j B K) (hloss : weakLoss ctx.μ j - screenRow ctx.μ j ∅ ∅ ≤ 2 * ctx.y) :
    let h := scaleH ctx.μ
    |screenRow ctx.μ j B K -
      chainOrdAvg ctx.C (fun s t =>
        (cumX ctx.C h j t - cumX ctx.C h j s + deficitE ctx.C h j t) *
          (∏ i ∈ B, cumX ctx.C h i t) * (∏ k ∈ K, cumY ctx.C h k s))| ≤
      (ctx.revGenConst + 768 * ctx.payConst) * Real.sqrt ctx.y := by
  intro h
  have hrev := ctx.rev_triangle_approx hV
  have hcovL := ctx.chainAvg_covErrL_le hV.1
  have hcovR := ctx.chainAvg_covErrR_le hV.2.1
  have hM0 : 0 ≤ ctx.bilinM := (by norm_num : (0 : ℝ) ≤ 32).trans (le_max_left _ _)
  have hrev_sqrt :
      |screenRow ctx.μ j B K -
        ∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
          if t < s then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
            ∑ T : Finset (Fin 2), (-1 : ℝ) ^ T.card * screenMultV ctx.C T s t *
              (screenIncD ctx.C h j T s t * (∏ i ∈ B, permX ctx.C h s T i) *
                (∏ k ∈ K, permY ctx.C h t T k))
          else 0| ≤ ctx.revGenConst * Real.sqrt ctx.y := by
    refine hrev.trans ?_
    have h1 : ctx.revBaseConst * ctx.y ≤ ctx.revBaseConst * Real.sqrt ctx.y :=
      mul_le_mul_of_nonneg_left ctx.y_le_sqrt_y ctx.revBaseConst_pos.le
    have h2 : 24 * ctx.bilinM * ctx.Ccnt *
        (chainAvg ctx.C (covErrL ctx.C h j B) + chainAvg ctx.C (covErrR ctx.C h j K)) ≤
        576 * ctx.bilinM * ctx.Ccnt * ctx.Cw * Real.sqrt ctx.y := by
      calc _ ≤ 24 * ctx.bilinM * ctx.Ccnt *
              (12 * ctx.Cw * Real.sqrt ctx.y + 12 * ctx.Cw * Real.sqrt ctx.y) :=
            mul_le_mul_of_nonneg_left (add_le_add hcovL hcovR)
              (mul_nonneg (mul_nonneg (by norm_num) hM0) ctx.bounds.hCcnt.le)
        _ = 576 * ctx.bilinM * ctx.Ccnt * ctx.Cw * Real.sqrt ctx.y := by ring
    unfold revGenConst
    have hbase : ctx.layerErrConst + ctx.diagErrConst +
        4 * (12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096) = ctx.revBaseConst := rfl
    rw [hbase]
    linarith only [h1, h2]
  have hne_bd := ctx.screenRow_nonempty_terms_le (B := B) (K := K) hloss
  have hmod_split := ctx.screenRow_model_split_empty j B K
  dsimp only at hne_bd hmod_split
  set S_mod := ∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
    if t < s then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
      ∑ T : Finset (Fin 2), (-1 : ℝ) ^ T.card * screenMultV ctx.C T s t *
        (screenIncD ctx.C h j T s t * (∏ i ∈ B, permX ctx.C h s T i) *
          (∏ k ∈ K, permY ctx.C h t T k))
    else 0
  set S_main := chainOrdAvg ctx.C (fun s t =>
    (cumX ctx.C h j t - cumX ctx.C h j s + deficitE ctx.C h j t) *
      (∏ i ∈ B, cumX ctx.C h i t) * (∏ k ∈ K, cumY ctx.C h k s))
  set S_ne := ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin 2)),
    ∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
      if t < s then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
        ((-1 : ℝ) ^ T.card * screenMultV ctx.C T s t *
          (screenIncD ctx.C h j T s t * (∏ i ∈ B, permX ctx.C h s T i) *
            (∏ k ∈ K, permY ctx.C h t T k)))
      else 0
  have htri : screenRow ctx.μ j B K - S_main = (screenRow ctx.μ j B K - S_mod) + S_ne := by
    linarith only [hmod_split]
  rw [htri]
  have hne_sqrt : 768 * ctx.payConst * ctx.y ≤ 768 * ctx.payConst * Real.sqrt ctx.y :=
    mul_le_mul_of_nonneg_left ctx.y_le_sqrt_y (mul_nonneg (by norm_num) ctx.payConst_pos.le)
  calc |(screenRow ctx.μ j B K - S_mod) + S_ne|
      ≤ |screenRow ctx.μ j B K - S_mod| + |S_ne| := abs_add_le _ _
    _ ≤ ctx.revGenConst * Real.sqrt ctx.y + 768 * ctx.payConst * Real.sqrt ctx.y :=
        add_le_add hrev_sqrt (hne_bd.trans hne_sqrt)
    _ = (ctx.revGenConst + 768 * ctx.payConst) * Real.sqrt ctx.y := by ring

end ScreenCtx

end Percolation.BondChain.Screens
