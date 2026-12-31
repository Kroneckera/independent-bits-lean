/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Screens.NonemptyScreens
public import PosetLaws.Tools.Algebra.ProductEstimates

/-!
# Products of normalized profiles

See `GUIDE.md` §10. The weak calibration permits termwise normalization of the products.
For singleton exteriors the two deficit terms are controlled by the neutral averages.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.Screens

namespace ScreenCtx

/-- A one-sided exterior reads the ordered increment weighted at its later stage. -/
theorem screenRow_weighted_approx (ctx : ScreenCtx) {j : Fin 4} {B : Finset (Fin 4)}
    (hjB : j ∉ B) (hloss : weakLoss ctx.μ j - screenRow ctx.μ j ∅ ∅ ≤ 2 * ctx.y) :
    let h := scaleH ctx.μ
    |screenRow ctx.μ j B ∅ -
      chainOrdAvg ctx.C (fun s t =>
        (normProfile ctx.C h j t - normProfile ctx.C h j s) *
        ∏ i ∈ B, normProfile ctx.C h i t)| ≤
      (ctx.revGenConst + 768 * ctx.payConst + 32 * ctx.Cw) * Real.sqrt ctx.y := by
  intro h
  have hpi := sum_stageWeightPi ctx.C ctx.bounds.hsigma_pos
  have hV : ValidExt j B ∅ := ⟨hjB, Finset.notMem_empty j, Or.inl rfl⟩
  have hdrop := ctx.screenRow_drop_nonempty hV hloss
  have hlam_pos : ∀ i : Fin 4, 0 < chainLambda ctx.C h i := fun i => by
    linarith only [(ctx.lambda_bounds i).1]
  have hcumX_eq : ∀ i : Fin 4, ∀ s : Fin ctx.C.len,
      cumX ctx.C h i s = chainLambda ctx.C h i * normProfile ctx.C h i s := fun i s => by
    rw [normProfile, mul_div_cancel₀ _ (hlam_pos i).ne']
  set Lprod := chainLambda ctx.C h j * ∏ i ∈ B, chainLambda ctx.C h i
  set target := chainOrdAvg ctx.C (fun s t =>
    (normProfile ctx.C h j t - normProfile ctx.C h j s) * ∏ i ∈ B, normProfile ctx.C h i t)
  set defTerm := chainOrdAvg ctx.C (fun _ t => deficitE ctx.C h j t * ∏ i ∈ B, cumX ctx.C h i t)
  have hmain_eq :
      chainOrdAvg ctx.C (fun s t =>
        (cumX ctx.C h j t - cumX ctx.C h j s + deficitE ctx.C h j t) *
          (∏ i ∈ B, cumX ctx.C h i t) * (∏ k ∈ (∅ : Finset (Fin 4)), cumY ctx.C h k s)) =
      Lprod * target + defTerm := by
    unfold target defTerm chainOrdAvg
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs
    · have hprod : (∏ i ∈ B, cumX ctx.C h i t) =
          (∏ i ∈ B, chainLambda ctx.C h i) * (∏ i ∈ B, normProfile ctx.C h i t) := by
        simp_rw [hcumX_eq, Finset.prod_mul_distrib]
      dsimp only
      rw [Finset.prod_empty, mul_one, hcumX_eq j t, hcumX_eq j s, hprod]
      dsimp only [Lprod]; ring
    · simp
  have htarget_bd : |target| ≤ 1 := by
    calc |target| ≤ ∑ s : Fin ctx.C.len, |∑ t : Fin ctx.C.len, if s < t then _ else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
            stageWeightPi ctx.C s * stageWeightPi ctx.C t * 1 := by
          refine Finset.sum_le_sum fun s _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
          split_ifs with hst
          · by_cases hs : 0 < (ctx.C.stages s).breakNoHitsProb
            · by_cases ht : 0 < (ctx.C.stages t).breakNoHitsProb
              · have hpis : 0 < stageWeightPi ctx.C s :=
                  div_pos (div_pos hs (ctx.C.allMissProd_pos s)) ctx.bounds.hsigma_pos
                have hpit : 0 < stageWeightPi ctx.C t :=
                  div_pos (div_pos ht (ctx.C.allMissProd_pos t)) ctx.bounds.hsigma_pos
                have hmono := ctx.profiles.hprof_mono j s t hpis hpit hst.le
                have hrng_js := (ctx.profiles.hdef_rng j s hpis).2
                have hrng_jt := (ctx.profiles.hdef_rng j t hpit).2
                have hdiff0 : 0 ≤ normProfile ctx.C h j t - normProfile ctx.C h j s :=
                    sub_nonneg.mpr hmono
                have hdiff1 : normProfile ctx.C h j t - normProfile ctx.C h j s ≤ 1 := by
                  linarith only [hrng_jt.2, hrng_js.1]
                have hp0 : 0 ≤ ∏ i ∈ B, normProfile ctx.C h i t :=
                  Finset.prod_nonneg fun i _ => (ctx.profiles.hdef_rng i t hpit).2.1
                have hp1 : (∏ i ∈ B, normProfile ctx.C h i t) ≤ 1 :=
                  Finset.prod_le_one₀ (fun i _ => (ctx.profiles.hdef_rng i t hpit).2.1)
                    (fun i _ => (ctx.profiles.hdef_rng i t hpit).2.2)
                rw [abs_of_nonneg (mul_nonneg (mul_nonneg hpis.le hpit.le) (mul_nonneg hdiff0 hp0))]
                exact mul_le_mul_of_nonneg_left
                  ((mul_le_mul hdiff1 hp1 hp0 zero_le_one).trans_eq (one_mul _))
                  (mul_nonneg hpis.le hpit.le)
              · rw [stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos ctx.C ht]; simp
            · rw [stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos ctx.C hs]; simp
          · simp [mul_nonneg (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s)
              (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos t)]
      _ = 1 := by
          simp_rw [mul_one, ← Finset.mul_sum, ← Finset.sum_mul, hpi, mul_one]
  have hLprod_err : |Lprod - 1| ≤ 16 * ctx.Cw * ctx.y := by
    have hL_eq : Lprod = ∏ i ∈ insert j B, chainLambda ctx.C h i := by
      rw [Finset.prod_insert hjB]
    rw [hL_eq]
    have hcard : (insert j B).card ≤ 4 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
    have h1 := Finset.abs_prod_sub_prod_le_of_abs_sub_le (insert j B)
      (f := chainLambda ctx.C h) (g := fun _ => (1 : ℝ)) (B := 3 / 2)
      (fun i _ => (abs_of_pos (hlam_pos i)).trans_le (ctx.lambda_bounds i).2)
      (fun _ _ => by norm_num) (fun i _ => ctx.profiles.hlam_one i)
    rw [prod_const_one] at h1
    have hpow : (3 / 2 : ℝ) ^ ((insert j B).card - 1) ≤ (3 / 2 : ℝ) ^ 3 :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_right hcard 1)
    have hc : ((insert j B).card : ℝ) ≤ 4 := by exact_mod_cast hcard
    rw [mul_assoc 16]
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul hc hpow (by positivity) (by norm_num)).trans (by norm_num))
      (mul_nonneg ctx.hC_w.le ctx.hW.y_pos.le))
  have hdef_bd : |defTerm| ≤ 16 * ctx.Cw * ctx.y := by
    have hdef_le_avg : |defTerm| ≤ 16 * chainAvg ctx.C (deficitE ctx.C h j) := by
      unfold defTerm chainOrdAvg chainAvg
      calc _ ≤ ∑ s : Fin ctx.C.len, |∑ t : Fin ctx.C.len, if s < t then _ else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
              stageWeightPi ctx.C s * (stageWeightPi ctx.C t * (16 * deficitE ctx.C h j t)) := by
            refine Finset.sum_le_sum fun s _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
            by_cases ht : 0 < (ctx.C.stages t).breakNoHitsProb
            · have hpit : 0 < stageWeightPi ctx.C t :=
                div_pos (div_pos ht (ctx.C.allMissProd_pos t)) ctx.bounds.hsigma_pos
              have hdef0 : 0 ≤ deficitE ctx.C h j t := (ctx.profiles.hdef_rng j t hpit).1
              split_ifs with hst
              · have hp0 : 0 ≤ ∏ i ∈ B, cumX ctx.C h i t := Finset.prod_nonneg fun i _ => by
                  rw [hcumX_eq i t]
                  exact mul_nonneg (hlam_pos i).le (ctx.profiles.hdef_rng i t hpit).2.1
                have hp16 : (∏ i ∈ B, cumX ctx.C h i t) ≤ 16 := by
                  calc _ ≤ ∏ _i ∈ B, (2 : ℝ) := Finset.prod_le_prod₀
                        (fun i _ => by
                          rw [hcumX_eq i t]
                          exact mul_nonneg (hlam_pos i).le (ctx.profiles.hdef_rng i t hpit).2.1)
                        (fun i _ => by
                          rw [hcumX_eq i t]
                          calc chainLambda ctx.C h i * normProfile ctx.C h i t
                              ≤ (3 / 2) * 1 := mul_le_mul (ctx.lambda_bounds i).2
                                (ctx.profiles.hdef_rng i t hpit).2.2
                                    (ctx.profiles.hdef_rng i t hpit).2.1
                                (by norm_num)
                            _ ≤ 2 := by norm_num)
                    _ = (2 : ℝ) ^ B.card := Finset.prod_const _
                    _ ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num)
                        ((Finset.card_le_univ B).trans_eq (Fintype.card_fin 4))
                    _ = 16 := by norm_num
                rw [abs_of_nonneg (mul_nonneg (mul_nonneg
                    (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s)
                  hpit.le) (mul_nonneg hdef0 hp0))]
                have hmul_le : deficitE ctx.C h j t * (∏ i ∈ B, cumX ctx.C h i t) ≤
                    16 * deficitE ctx.C h j t := by
                  rw [mul_comm]; exact mul_le_mul_of_nonneg_right hp16 hdef0
                have := mul_le_mul_of_nonneg_left hmul_le
                  (mul_nonneg (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s) hpit.le)
                linarith only [this]
              · rw [abs_zero]
                exact mul_nonneg (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s)
                  (mul_nonneg hpit.le (mul_nonneg (by norm_num) hdef0))
            · rw [stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos ctx.C ht]; simp
        _ = 16 * ∑ t : Fin ctx.C.len, stageWeightPi ctx.C t * deficitE ctx.C h j t := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hpi, one_mul]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by ring
    calc |defTerm| ≤ 16 * (ctx.Cw * Real.sqrt (ratioRho ctx.μ)) :=
          hdef_le_avg.trans (mul_le_mul_of_nonneg_left (ctx.profiles.hdef_avg j) (by norm_num))
      _ ≤ 16 * (ctx.Cw * ctx.y) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ctx.sqrt_ρ_le_y ctx.hC_w.le) (by norm_num)
      _ = 16 * ctx.Cw * ctx.y := by ring
  have hsp : screenRow ctx.μ j B ∅ - target =
      (screenRow ctx.μ j B ∅ - (Lprod * target + defTerm)) +
      (Lprod - 1) * target + defTerm := by ring
  dsimp only at hdrop
  rw [hmain_eq] at hdrop
  rw [hsp]
  have h32 : 32 * ctx.Cw * ctx.y ≤ 32 * ctx.Cw * Real.sqrt ctx.y :=
    mul_le_mul_of_nonneg_left ctx.y_le_sqrt_y (by linarith only [ctx.hC_w])
  calc |(screenRow ctx.μ j B ∅ - (Lprod * target + defTerm)) + (Lprod - 1) * target + defTerm|
      ≤ |(screenRow ctx.μ j B ∅ - (Lprod * target + defTerm)) + (Lprod - 1) * target| +
          |defTerm| := abs_add_le _ _
    _ ≤ |screenRow ctx.μ j B ∅ - (Lprod * target + defTerm)| +
          |(Lprod - 1) * target| + |defTerm| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (ctx.revGenConst + 768 * ctx.payConst) * Real.sqrt ctx.y +
          16 * ctx.Cw * ctx.y + 16 * ctx.Cw * ctx.y := by
        refine add_le_add (add_le_add hdrop ?_) hdef_bd
        rw [abs_mul]
        calc |Lprod - 1| * |target| ≤ (16 * ctx.Cw * ctx.y) * 1 :=
              mul_le_mul hLprod_err htarget_bd (abs_nonneg _)
                (mul_nonneg (mul_nonneg (by norm_num) ctx.hC_w.le) ctx.hW.y_pos.le)
          _ = 16 * ctx.Cw * ctx.y := mul_one _
    _ ≤ (ctx.revGenConst + 768 * ctx.payConst + 32 * ctx.Cw) * Real.sqrt ctx.y := by
        linarith only [h32]

/-- The normalized singleton target has absolute value at most one. -/
theorem singleton_target_abs_le_one (ctx : ScreenCtx) (j i k : Fin 4) :
    let h := scaleH ctx.μ
    |chainOrdAvg ctx.C (fun s t =>
      (normProfile ctx.C h j t - normProfile ctx.C h j s) *
      normProfile ctx.C h i t * (1 - normProfile ctx.C h k s))| ≤ 1 := by
  intro h
  have hpi := sum_stageWeightPi ctx.C ctx.bounds.hsigma_pos
  calc _ ≤ ∑ s : Fin ctx.C.len, |∑ t : Fin ctx.C.len, if s < t then _ else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
          stageWeightPi ctx.C s * stageWeightPi ctx.C t * 1 := by
        refine Finset.sum_le_sum fun s _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
        split_ifs with hst
        · by_cases hs : 0 < (ctx.C.stages s).breakNoHitsProb
          · by_cases ht : 0 < (ctx.C.stages t).breakNoHitsProb
            · have hpis : 0 < stageWeightPi ctx.C s :=
                div_pos (div_pos hs (ctx.C.allMissProd_pos s)) ctx.bounds.hsigma_pos
              have hpit : 0 < stageWeightPi ctx.C t :=
                div_pos (div_pos ht (ctx.C.allMissProd_pos t)) ctx.bounds.hsigma_pos
              have hmono := ctx.profiles.hprof_mono j s t hpis hpit hst.le
              have hrjs := (ctx.profiles.hdef_rng j s hpis).2
              have hrjt := (ctx.profiles.hdef_rng j t hpit).2
              have hrit := (ctx.profiles.hdef_rng i t hpit).2
              have hrks := (ctx.profiles.hdef_rng k s hpis).2
              have hd0 : 0 ≤ normProfile ctx.C h j t - normProfile ctx.C h j s :=
                  sub_nonneg.mpr hmono
              have hd1 : normProfile ctx.C h j t - normProfile ctx.C h j s ≤ 1 := by
                linarith only [hrjt.2, hrjs.1]
              have hk0 : 0 ≤ 1 - normProfile ctx.C h k s := by linarith only [hrks.2]
              have hk1 : 1 - normProfile ctx.C h k s ≤ 1 := by linarith only [hrks.1]
              have h1 : (normProfile ctx.C h j t - normProfile ctx.C h j s) *
                  normProfile ctx.C h i t ≤ 1 := by
                calc _ ≤ 1 * 1 := mul_le_mul hd1 hrit.2 hrit.1 zero_le_one
                  _ = 1 := one_mul 1
              have hval_nn : 0 ≤ (normProfile ctx.C h j t - normProfile ctx.C h j s) *
                  normProfile ctx.C h i t * (1 - normProfile ctx.C h k s) :=
                mul_nonneg (mul_nonneg hd0 hrit.1) hk0
              have hval_le : (normProfile ctx.C h j t - normProfile ctx.C h j s) *
                  normProfile ctx.C h i t * (1 - normProfile ctx.C h k s) ≤ 1 := by
                calc _ ≤ 1 * 1 := mul_le_mul h1 hk1 hk0 zero_le_one
                  _ = 1 := one_mul 1
              rw [abs_of_nonneg (mul_nonneg (mul_nonneg hpis.le hpit.le) hval_nn)]
              exact mul_le_mul_of_nonneg_left hval_le (mul_nonneg hpis.le hpit.le)
            · rw [stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos ctx.C ht]; simp
          · rw [stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos ctx.C hs]; simp
        · simp [mul_nonneg (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s)
            (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos t)]
    _ = 1 := by simp_rw [mul_one, ← Finset.mul_sum, ← Finset.sum_mul, hpi, mul_one]

/-- Bound the deficit error from the distinguished probe in a singleton row. -/
theorem singleton_defJ_abs_le (ctx : ScreenCtx) (j i k : Fin 4) :
    let h := scaleH ctx.μ
    |chainOrdAvg ctx.C (fun s t =>
      deficitE ctx.C h j t * cumX ctx.C h i t * cumY ctx.C h k s)| ≤
      4 * ctx.Cw * ctx.y := by
  intro h
  have hpi := sum_stageWeightPi ctx.C ctx.bounds.hsigma_pos
  have hlam_pos : ∀ a : Fin 4, 0 < chainLambda ctx.C h a := fun a => by
    linarith only [(ctx.lambda_bounds a).1]
  have hcumX_bd : ∀ a : Fin 4, ∀ t : Fin ctx.C.len, 0 < (ctx.C.stages t).breakNoHitsProb →
      0 ≤ cumX ctx.C h a t ∧ cumX ctx.C h a t ≤ 2 := fun a t ht => by
    have hpit : 0 < stageWeightPi ctx.C t :=
        div_pos (div_pos ht (ctx.C.allMissProd_pos t)) ctx.bounds.hsigma_pos
    have hxe : cumX ctx.C h a t = chainLambda ctx.C h a * normProfile ctx.C h a t := by
      rw [normProfile, mul_div_cancel₀ _ (hlam_pos a).ne']
    rw [hxe]
    exact ⟨mul_nonneg (hlam_pos a).le (ctx.profiles.hdef_rng a t hpit).2.1, by
      calc chainLambda ctx.C h a * normProfile ctx.C h a t
          ≤ (3 / 2) * 1 := mul_le_mul (ctx.lambda_bounds a).2 (ctx.profiles.hdef_rng a t hpit).2.2
            (ctx.profiles.hdef_rng a t hpit).2.1 (by norm_num)
        _ ≤ 2 := by norm_num⟩
  have hcumY_bd : ∀ a : Fin 4, ∀ s : Fin ctx.C.len, 0 < (ctx.C.stages s).breakNoHitsProb →
      0 ≤ cumY ctx.C h a s ∧ cumY ctx.C h a s ≤ 2 := fun a s hs => by
    rw [← cumYScreenR_empty ctx.C h a s]
    exact ctx.cumYScreenR_bounds hs a ∅
  have h1 : |chainOrdAvg ctx.C (fun s t =>
        deficitE ctx.C h j t * cumX ctx.C h i t * cumY ctx.C h k s)| ≤
      4 * chainAvg ctx.C (deficitE ctx.C h j) := by
    unfold chainOrdAvg chainAvg
    calc _ ≤ ∑ s : Fin ctx.C.len, |∑ t : Fin ctx.C.len, if s < t then _ else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
            stageWeightPi ctx.C s * (stageWeightPi ctx.C t * (4 * deficitE ctx.C h j t)) := by
          refine Finset.sum_le_sum fun s _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
          by_cases hs : 0 < (ctx.C.stages s).breakNoHitsProb
          · by_cases ht : 0 < (ctx.C.stages t).breakNoHitsProb
            · have hpis : 0 < stageWeightPi ctx.C s :=
                div_pos (div_pos hs (ctx.C.allMissProd_pos s)) ctx.bounds.hsigma_pos
              have hpit : 0 < stageWeightPi ctx.C t :=
                div_pos (div_pos ht (ctx.C.allMissProd_pos t)) ctx.bounds.hsigma_pos
              have hdef0 : 0 ≤ deficitE ctx.C h j t := (ctx.profiles.hdef_rng j t hpit).1
              split_ifs with hst
              · have hx := hcumX_bd i t ht
                have hy := hcumY_bd k s hs
                rw [abs_of_nonneg (mul_nonneg (mul_nonneg hpis.le hpit.le)
                  (mul_nonneg (mul_nonneg hdef0 hx.1) hy.1))]
                have hxy : cumX ctx.C h i t * cumY ctx.C h k s ≤ 4 := by
                  calc _ ≤ (2 : ℝ) * 2 := mul_le_mul hx.2 hy.2 hy.1 (by norm_num)
                    _ = 4 := by norm_num
                have hle : deficitE ctx.C h j t * cumX ctx.C h i t * cumY ctx.C h k s ≤
                    4 * deficitE ctx.C h j t := by
                  rw [mul_assoc]
                  calc _ ≤ deficitE ctx.C h j t * 4 := mul_le_mul_of_nonneg_left hxy hdef0
                    _ = 4 * deficitE ctx.C h j t := mul_comm _ _
                have := mul_le_mul_of_nonneg_left hle (mul_nonneg hpis.le hpit.le)
                linarith only [this]
              · rw [abs_zero]
                exact mul_nonneg hpis.le (mul_nonneg hpit.le (mul_nonneg (by norm_num) hdef0))
            · rw [stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos ctx.C ht]; simp
          · rw [stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos ctx.C hs]; simp
      _ = 4 * ∑ t : Fin ctx.C.len, stageWeightPi ctx.C t * deficitE ctx.C h j t := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hpi, one_mul]
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
  calc _ ≤ 4 * (ctx.Cw * Real.sqrt (ratioRho ctx.μ)) :=
        h1.trans (mul_le_mul_of_nonneg_left (ctx.profiles.hdef_avg j) (by norm_num))
    _ ≤ 4 * (ctx.Cw * ctx.y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ctx.sqrt_ρ_le_y ctx.hC_w.le)
          (by norm_num)
    _ = 4 * ctx.Cw * ctx.y := by ring

/-- Bound the deficit error from the right exterior probe in a singleton row. -/
theorem singleton_defK_abs_le (ctx : ScreenCtx) (j i k : Fin 4) :
    let h := scaleH ctx.μ
    |chainOrdAvg ctx.C (fun s t =>
      (cumX ctx.C h j t - cumX ctx.C h j s) * cumX ctx.C h i t * deficitE ctx.C h k s)| ≤
      4 * ctx.Cw * ctx.y := by
  intro h
  have hpi := sum_stageWeightPi ctx.C ctx.bounds.hsigma_pos
  have hlam_pos : ∀ a : Fin 4, 0 < chainLambda ctx.C h a := fun a => by
    linarith only [(ctx.lambda_bounds a).1]
  have hcumX_eq : ∀ a : Fin 4, ∀ s : Fin ctx.C.len,
      cumX ctx.C h a s = chainLambda ctx.C h a * normProfile ctx.C h a s := fun a s => by
    rw [normProfile, mul_div_cancel₀ _ (hlam_pos a).ne']
  have hcumX_bd : ∀ a : Fin 4, ∀ t : Fin ctx.C.len, 0 < (ctx.C.stages t).breakNoHitsProb →
      0 ≤ cumX ctx.C h a t ∧ cumX ctx.C h a t ≤ 2 := fun a t ht => by
    have hpit : 0 < stageWeightPi ctx.C t :=
        div_pos (div_pos ht (ctx.C.allMissProd_pos t)) ctx.bounds.hsigma_pos
    rw [hcumX_eq a t]
    exact ⟨mul_nonneg (hlam_pos a).le (ctx.profiles.hdef_rng a t hpit).2.1, by
      calc chainLambda ctx.C h a * normProfile ctx.C h a t
          ≤ (3 / 2) * 1 := mul_le_mul (ctx.lambda_bounds a).2 (ctx.profiles.hdef_rng a t hpit).2.2
            (ctx.profiles.hdef_rng a t hpit).2.1 (by norm_num)
        _ ≤ 2 := by norm_num⟩
  have h1 : |chainOrdAvg ctx.C (fun s t =>
        (cumX ctx.C h j t - cumX ctx.C h j s) * cumX ctx.C h i t * deficitE ctx.C h k s)| ≤
      4 * chainAvg ctx.C (deficitE ctx.C h k) := by
    unfold chainOrdAvg chainAvg
    calc _ ≤ ∑ s : Fin ctx.C.len, |∑ t : Fin ctx.C.len, if s < t then _ else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
            (stageWeightPi ctx.C s * (4 * deficitE ctx.C h k s)) * stageWeightPi ctx.C t := by
          refine Finset.sum_le_sum fun s _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
          by_cases hs : 0 < (ctx.C.stages s).breakNoHitsProb
          · by_cases ht : 0 < (ctx.C.stages t).breakNoHitsProb
            · have hpis : 0 < stageWeightPi ctx.C s :=
                div_pos (div_pos hs (ctx.C.allMissProd_pos s)) ctx.bounds.hsigma_pos
              have hpit : 0 < stageWeightPi ctx.C t :=
                div_pos (div_pos ht (ctx.C.allMissProd_pos t)) ctx.bounds.hsigma_pos
              have hdef0 : 0 ≤ deficitE ctx.C h k s := (ctx.profiles.hdef_rng k s hpis).1
              split_ifs with hst
              · have hx := hcumX_bd i t ht
                have hmono := ctx.profiles.hprof_mono j s t hpis hpit hst.le
                have hjs := hcumX_bd j s hs
                have hjt := hcumX_bd j t ht
                have hdj0 : 0 ≤ cumX ctx.C h j t - cumX ctx.C h j s := by
                  rw [hcumX_eq j t, hcumX_eq j s, ← mul_sub]
                  exact mul_nonneg (hlam_pos j).le (sub_nonneg.2 hmono)
                have hdj2 : cumX ctx.C h j t - cumX ctx.C h j s ≤ 2 := by
                  exact (sub_le_self _ hjs.1).trans hjt.2
                rw [abs_of_nonneg (mul_nonneg (mul_nonneg hpis.le hpit.le)
                  (mul_nonneg (mul_nonneg hdj0 hx.1) hdef0))]
                have hdx : (cumX ctx.C h j t - cumX ctx.C h j s) * cumX ctx.C h i t ≤ 4 := by
                  calc _ ≤ (2 : ℝ) * 2 := mul_le_mul hdj2 hx.2 hx.1 (by norm_num)
                    _ = 4 := by norm_num
                have hle : (cumX ctx.C h j t - cumX ctx.C h j s) * cumX ctx.C h i t *
                    deficitE ctx.C h k s ≤ 4 * deficitE ctx.C h k s :=
                  mul_le_mul_of_nonneg_right hdx hdef0
                have := mul_le_mul_of_nonneg_left hle (mul_nonneg hpis.le hpit.le)
                linarith only [this]
              · rw [abs_zero]
                exact mul_nonneg (mul_nonneg hpis.le (mul_nonneg (by norm_num) hdef0)) hpit.le
            · rw [stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos ctx.C ht]; simp
          · rw [stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos ctx.C hs]; simp
      _ = 4 * ∑ s : Fin ctx.C.len, stageWeightPi ctx.C s * deficitE ctx.C h k s := by
          simp_rw [← Finset.mul_sum, hpi, mul_one]
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  calc _ ≤ 4 * (ctx.Cw * Real.sqrt (ratioRho ctx.μ)) :=
        h1.trans (mul_le_mul_of_nonneg_left (ctx.profiles.hdef_avg k) (by norm_num))
    _ ≤ 4 * (ctx.Cw * ctx.y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ctx.sqrt_ρ_le_y ctx.hC_w.le)
          (by norm_num)
    _ = 4 * ctx.Cw * ctx.y := by ring

end ScreenCtx

end Percolation.BondChain.Screens
