/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Screens.ReverseTriangle
public import Percolation.Undecidability.Chain.Screens.RateMonotone

/-!
# Paying for nonempty permissions

See `GUIDE.md` §10. Permitted increments and multipliers are nonnegative and antitone.
Comparing the empty row with the neutral loss bounds the price of every nonempty permission.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.Screens

namespace ScreenCtx

/-- Approximation cost for empty exteriors, before covariance errors. -/
noncomputable def revBaseConst (ctx : ScreenCtx) : ℝ :=
  ctx.layerErrConst + ctx.diagErrConst +
  4 * (12 * ctx.bilinM * ctx.Ccnt + 512 * ctx.C₁ + 4096)

/-- Price of a single nonempty screen permission in the scalar comparison. -/
noncomputable def payConst (ctx : ScreenCtx) : ℝ :=
  2 + 3 * ctx.Cw + ctx.revBaseConst

/-- Uniform reverse-triangle error including the averaged covariance costs. -/
noncomputable def revGenConst (ctx : ScreenCtx) : ℝ :=
  ctx.revBaseConst + 576 * ctx.bilinM * ctx.Ccnt * ctx.Cw

/-- The empty-exterior error constant is positive. -/
theorem revBaseConst_pos (ctx : ScreenCtx) : 0 < ctx.revBaseConst := by
  unfold revBaseConst layerErrConst diagErrConst
  have ha := ctx.armBound_pos.le
  have hM : 0 ≤ ctx.bilinM := (by norm_num : (0 : ℝ) ≤ 32).trans (le_max_left _ _)
  positivity [ctx.bounds.hC₁.le, ctx.bounds.hC₃.le, ctx.bounds.hCcnt.le, ctx.hC_w.le]

/-- The permission price is positive. -/
theorem payConst_pos (ctx : ScreenCtx) : 0 < ctx.payConst := by
  unfold payConst; linarith only [ctx.hC_w, ctx.revBaseConst_pos]

/-- The general reverse-triangle error constant is positive. -/
theorem revGenConst_pos (ctx : ScreenCtx) : 0 < ctx.revGenConst := by
  unfold revGenConst
  have hM : 0 ≤ ctx.bilinM := (by norm_num : (0 : ℝ) ≤ 32).trans (le_max_left _ _)
  have h1 : 0 ≤ 576 * ctx.bilinM * ctx.Ccnt * ctx.Cw :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM) ctx.bounds.hCcnt.le) ctx.hC_w.le
  linarith only [h1, ctx.revBaseConst_pos]

/-- The calibration error is at most its square root. -/
theorem y_le_sqrt_y (ctx : ScreenCtx) : ctx.y ≤ Real.sqrt ctx.y := by
  calc ctx.y = Real.sqrt ctx.y * Real.sqrt ctx.y := (Real.mul_self_sqrt ctx.hW.y_pos.le).symm
    _ ≤ 1 * Real.sqrt ctx.y :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_one.2 ctx.hW.y_lt_one.le) (Real.sqrt_nonneg _)
    _ = Real.sqrt ctx.y := one_mul _

private theorem chainAvg_cov_sum_le (ctx : ScreenCtx) {j : Fin 4} {B : Finset (Fin 4)}
    (hjB : j ∉ B) (b₀ : Bool) (g : Fin 4 → Fin ctx.C.len → ℝ)
    (hg : ∀ a ∈ B, chainAvg ctx.C (g a) ≤ ctx.Cw * Real.sqrt ctx.y) :
    chainAvg ctx.C (fun s =>
      (∑ a ∈ B, ∑ b ∈ B, if a < b then |localOrientCov ctx.C (scaleH ctx.μ) s a b b₀ b₀| else 0) +
      ∑ a ∈ B, g a s) ≤ 12 * ctx.Cw * Real.sqrt ctx.y := by
  set h := scaleH ctx.μ
  unfold chainAvg
  have hsplit : (∑ s : Fin ctx.C.len, stageWeightPi ctx.C s *
      ((∑ a ∈ B, ∑ b ∈ B, if a < b then |localOrientCov ctx.C h s a b b₀ b₀| else 0) +
        ∑ a ∈ B, g a s)) =
      (∑ a ∈ B, ∑ b ∈ B, if a < b then
        chainAvg ctx.C (fun s => |localOrientCov ctx.C h s a b b₀ b₀|) else 0) +
      ∑ a ∈ B, chainAvg ctx.C (fun s => g a s) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a < b
      · simp [hab, chainAvg]
      · simp [hab]
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      rfl
  rw [hsplit]
  have hB3 : B.card ≤ 3 := by
    have hsub : B ⊆ Finset.univ.erase j := fun a ha =>
      Finset.mem_erase.2 ⟨fun heq => hjB (heq ▸ ha), Finset.mem_univ a⟩
    calc B.card ≤ (Finset.univ.erase j).card := Finset.card_le_card hsub
      _ = 3 := by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]; decide
  have hB3r : (B.card : ℝ) ≤ 3 := by exact_mod_cast hB3
  have hc0 : 0 ≤ ctx.Cw * Real.sqrt ctx.y := mul_nonneg ctx.hC_w.le (Real.sqrt_nonneg _)
  have h1 : (∑ a ∈ B, ∑ b ∈ B, if a < b then
      chainAvg ctx.C (fun s => |localOrientCov ctx.C h s a b b₀ b₀|) else 0) ≤
      (B.card : ℝ) * (B.card : ℝ) * (ctx.Cw * Real.sqrt ctx.y) := by
    calc _ ≤ ∑ _a ∈ B, ∑ _b ∈ B, (ctx.Cw * Real.sqrt ctx.y) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
            split_ifs with hab
            · exact ctx.profiles.hcov_avg a b hab.ne b₀ b₀
            · exact hc0
      _ = (B.card : ℝ) * (B.card : ℝ) * (ctx.Cw * Real.sqrt ctx.y) := by simp [mul_assoc]
  have h2 : (∑ a ∈ B, chainAvg ctx.C (fun s => g a s)) ≤
      (B.card : ℝ) * (ctx.Cw * Real.sqrt ctx.y) := by
    calc _ ≤ ∑ _a ∈ B, (ctx.Cw * Real.sqrt ctx.y) := Finset.sum_le_sum fun a ha =>
          hg a ha
      _ = (B.card : ℝ) * (ctx.Cw * Real.sqrt ctx.y) := by simp
  have hBc0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have hsq : (B.card : ℝ) * (B.card : ℝ) + (B.card : ℝ) ≤ 12 := by
    exact (add_le_add (mul_self_le_mul_self hBc0 hB3r) hB3r).trans (by norm_num)
  refine (add_le_add h1 h2).trans ?_
  rw [← add_mul, mul_assoc 12]
  exact mul_le_mul_of_nonneg_right hsq hc0

/-- The mean covariance cost on the left is bounded by twelve neutral errors. -/
theorem chainAvg_covErrL_le (ctx : ScreenCtx) {j : Fin 4} {B : Finset (Fin 4)}
    (hjB : j ∉ B) :
    chainAvg ctx.C (covErrL ctx.C (scaleH ctx.μ) j B) ≤ 12 * ctx.Cw * Real.sqrt ctx.y := by
  exact ctx.chainAvg_cov_sum_le hjB false
    (fun a s => |localOrientCov ctx.C (scaleH ctx.μ) s a j false true|)
    fun a ha => ctx.profiles.hcov_avg a j (fun e => hjB (e ▸ ha)) false true

/-- The mean covariance cost on the right is bounded by twelve neutral errors. -/
theorem chainAvg_covErrR_le (ctx : ScreenCtx) {j : Fin 4} {K : Finset (Fin 4)}
    (hjK : j ∉ K) :
    chainAvg ctx.C (covErrR ctx.C (scaleH ctx.μ) j K) ≤ 12 * ctx.Cw * Real.sqrt ctx.y := by
  exact ctx.chainAvg_cov_sum_le hjK true
    (fun b t => |localOrientCov ctx.C (scaleH ctx.μ) t j b false true|)
    fun b hb => ctx.profiles.hcov_avg j b (fun e => hjK (e ▸ hb)) false true

/-- Reverse-triangle contribution of a permission for empty exteriors, before its sign. -/
noncomputable def screenPStar (ctx : ScreenCtx) (j : Fin 4) (T : Finset (Fin 2)) : ℝ :=
  ∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
    if t < s then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
      screenMultV ctx.C T s t * screenIncD ctx.C (scaleH ctx.μ) j T s t
    else 0

/-- With no permissions the combined multiplier is one. -/
theorem screenMultV_empty (C : SerialChain (Fin 6)) {s t : Fin C.len}
    (hs : 0 < (C.stages s).breakNoHitsProb) (ht : 0 < (C.stages t).breakNoHitsProb) :
    screenMultV C ∅ s t = 1 := by
  simp [screenMultV, screenMultR, screenMultL, SerialChain.qHatSet,
    singleBreakAllowance_empty_empty C hs, singleBreakAllowance_empty_empty C ht]

/-- The empty-permission increment is the neutral difference plus a local deficit. -/
theorem screenIncD_empty (C : SerialChain (Fin 6)) (h : ℝ) (j : Fin 4)
    (s t : Fin C.len) :
    screenIncD C h j ∅ s t = cumX C h j s - cumX C h j t + deficitE C h j s := by
  rw [screenIncD, cumYScreenR_empty, cumXScreenL_empty, deficitE_eq_lambda_sub]
  ring

private theorem screenPStar_anti (ctx : ScreenCtx) (j : Fin 4) {T T' : Finset (Fin 2)}
    (hTT' : T ⊆ T') :
    0 ≤ ctx.screenPStar j T' ∧ ctx.screenPStar j T' ≤ ctx.screenPStar j T := by
  unfold screenPStar
  constructor
  · refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ => ?_
    split_ifs with hts
    · by_cases hs : 0 < (ctx.C.stages s).breakNoHitsProb
      · by_cases ht : 0 < (ctx.C.stages t).breakNoHitsProb
        · have hV := (screenMultV_bounds ctx.C hs ht T T' hTT').2.2.2.2 hts
          have hD := (screenIncD_bounds ctx.C ctx.h_pos hs ht j T T' hTT').2.2 hts
          exact mul_nonneg (mul_nonneg (mul_nonneg
              (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s)
            (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos t)) hV.1) hD.1
        · rw [stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos ctx.C ht]; simp
      · rw [stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos ctx.C hs]; simp
    · exact le_rfl
  · refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
    split_ifs with hts
    · by_cases hs : 0 < (ctx.C.stages s).breakNoHitsProb
      · by_cases ht : 0 < (ctx.C.stages t).breakNoHitsProb
        · have hV := (screenMultV_bounds ctx.C hs ht T T' hTT').2.2.2.2 hts
          have hD := (screenIncD_bounds ctx.C ctx.h_pos hs ht j T T' hTT').2.2 hts
          rw [mul_assoc (stageWeightPi ctx.C s * stageWeightPi ctx.C t),
            mul_assoc (stageWeightPi ctx.C s * stageWeightPi ctx.C t)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hV.2.1 hD.2.1 hD.1 (hV.1.trans hV.2.1))
            (mul_nonneg (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s)
              (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos t))
        · rw [stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos ctx.C ht]; simp
      · rw [stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos ctx.C hs]; simp
    · exact le_rfl

private theorem screenRow_empty_model_eq (ctx : ScreenCtx) (j : Fin 4) :
    let h := scaleH ctx.μ
    (∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
      if t < s then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
        ∑ U : Finset (Fin 2), (-1 : ℝ) ^ U.card * screenMultV ctx.C U s t *
          (screenIncD ctx.C h j U s t * (∏ i ∈ (∅ : Finset (Fin 4)), permX ctx.C h s U i) *
            (∏ k ∈ (∅ : Finset (Fin 4)), permY ctx.C h t U k))
      else 0) =
    ctx.screenPStar j ∅ - ctx.screenPStar j {0} - ctx.screenPStar j {1} +
      ctx.screenPStar j {0, 1} := by
  intro h
  have hsumU : ∀ f : Finset (Fin 2) → ℝ,
      (∑ U : Finset (Fin 2), (-1 : ℝ) ^ U.card * f U) =
      f ∅ - f {0} - f {1} + f {0, 1} := by
    intro f
    have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by
      ext U
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h0 : (0 : Fin 2) ∈ U <;> by_cases h1 : (1 : Fin 2) ∈ U
      · right; right; right; ext x; fin_cases x <;> simp [h0, h1]
      · right; left; ext x; fin_cases x <;> simp [h0, h1]
      · right; right; left; ext x; fin_cases x <;> simp [h0, h1]
      · left; ext x; fin_cases x <;> simp [h0, h1]
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hc01 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.card_singleton, pow_one,
      neg_mul, hc01, neg_one_sq]
    ring
  have hswap : ∀ U : Finset (Fin 2),
      (∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
        if t < s then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
          ((-1 : ℝ) ^ U.card * screenMultV ctx.C U s t * screenIncD ctx.C h j U s t)
        else 0) = (-1 : ℝ) ^ U.card * ctx.screenPStar j U := by
    intro U
    unfold screenPStar
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
  have h1 :
      (∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
        if t < s then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
          ∑ U : Finset (Fin 2), (-1 : ℝ) ^ U.card * screenMultV ctx.C U s t *
            (screenIncD ctx.C h j U s t * (∏ i ∈ (∅ : Finset (Fin 4)), permX ctx.C h s U i) *
              (∏ k ∈ (∅ : Finset (Fin 4)), permY ctx.C h t U k))
        else 0) =
      ∑ U : Finset (Fin 2), (-1 : ℝ) ^ U.card * ctx.screenPStar j U := by
    simp_rw [Finset.prod_empty, mul_one]
    conv_rhs => rw [Finset.sum_congr rfl fun U _ => (hswap U).symm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hts : t < s
    · simp only [hts, ↓reduceIte, Finset.mul_sum]
    · simp [hts]
  rw [h1, hsumU]

private theorem screenPStar_empty_le (ctx : ScreenCtx) (j : Fin 4) :
    ctx.screenPStar j ∅ ≤ weakLoss ctx.μ j + 3 * ctx.Cw * ctx.y := by
  set h := scaleH ctx.μ
  have hpi := sum_stageWeightPi ctx.C ctx.bounds.hsigma_pos
  have hlam_pos : 0 < chainLambda ctx.C h j := by linarith only [(ctx.lambda_bounds j).1]
  have hlam_ub : chainLambda ctx.C h j ≤ 1 + ctx.Cw * ctx.y := by
    linarith only [(abs_le.1 (ctx.profiles.hlam_one j)).2]
  have hP0_eq : ctx.screenPStar j ∅ =
      ∑ t : Fin ctx.C.len, ∑ s : Fin ctx.C.len,
        if t < s then stageWeightPi ctx.C t * stageWeightPi ctx.C s *
          (chainLambda ctx.C h j * (normProfile ctx.C h j s - normProfile ctx.C h j t) +
            deficitE ctx.C h j s)
        else 0 := by
    unfold screenPStar
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    split_ifs with hts
    · by_cases hs : 0 < (ctx.C.stages s).breakNoHitsProb
      · by_cases ht : 0 < (ctx.C.stages t).breakNoHitsProb
        · rw [screenMultV_empty ctx.C hs ht, mul_one, screenIncD_empty ctx.C h j s t]
          have hxs : cumX ctx.C h j s = chainLambda ctx.C h j * normProfile ctx.C h j s := by
            rw [normProfile, mul_div_cancel₀ _ hlam_pos.ne']
          have hxt : cumX ctx.C h j t = chainLambda ctx.C h j * normProfile ctx.C h j t := by
            rw [normProfile, mul_div_cancel₀ _ hlam_pos.ne']
          rw [hxs, hxt]; ring
        · rw [stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos ctx.C ht]; simp
      · rw [stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos ctx.C hs]; simp
    · rfl
  have hpt : ∀ t s : Fin ctx.C.len,
      (if t < s then stageWeightPi ctx.C t * stageWeightPi ctx.C s *
        (chainLambda ctx.C h j * (normProfile ctx.C h j s - normProfile ctx.C h j t) +
          deficitE ctx.C h j s) else 0) ≤
      (if t < s then stageWeightPi ctx.C t * stageWeightPi ctx.C s *
        (normProfile ctx.C h j s - normProfile ctx.C h j t) else 0) +
      stageWeightPi ctx.C t * stageWeightPi ctx.C s * (ctx.Cw * ctx.y + deficitE ctx.C h j s) := by
    intro t s
    by_cases hts : t < s
    · simp only [hts, ↓reduceIte]
      by_cases hs : 0 < (ctx.C.stages s).breakNoHitsProb
      · by_cases ht : 0 < (ctx.C.stages t).breakNoHitsProb
        · have hpis : 0 < stageWeightPi ctx.C s :=
            div_pos (div_pos hs (ctx.C.allMissProd_pos s)) ctx.bounds.hsigma_pos
          have hpit : 0 < stageWeightPi ctx.C t :=
            div_pos (div_pos ht (ctx.C.allMissProd_pos t)) ctx.bounds.hsigma_pos
          have hmono := ctx.profiles.hprof_mono j t s hpit hpis hts.le
          have hrng_s := (ctx.profiles.hdef_rng j s hpis).2
          have hrng_t := (ctx.profiles.hdef_rng j t hpit).2
          have hdiff_nn : 0 ≤ normProfile ctx.C h j s - normProfile ctx.C h j t :=
              sub_nonneg.mpr hmono
          have hdiff_le1 : normProfile ctx.C h j s - normProfile ctx.C h j t ≤ 1 := by
            linarith only [hrng_s.2, hrng_t.1]
          have hcy0 : 0 ≤ ctx.Cw * ctx.y := mul_nonneg ctx.hC_w.le ctx.hW.y_pos.le
          have hterm : chainLambda ctx.C h j *
              (normProfile ctx.C h j s - normProfile ctx.C h j t) ≤
              (normProfile ctx.C h j s - normProfile ctx.C h j t) + ctx.Cw * ctx.y := by
            have h1 := mul_le_mul_of_nonneg_right hlam_ub hdiff_nn
            have h2 := mul_le_mul_of_nonneg_left hdiff_le1 hcy0
            linarith only [h1, h2]
          have hprod_nn : 0 ≤ stageWeightPi ctx.C t * stageWeightPi ctx.C s :=
            mul_nonneg hpit.le hpis.le
          have h3 := mul_le_mul_of_nonneg_left
            (add_le_add hterm (le_rfl : deficitE ctx.C h j s ≤ deficitE ctx.C h j s)) hprod_nn
          linarith only [h3]
        · rw [stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos ctx.C ht]; simp
      · rw [stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos ctx.C hs]; simp
    · simp only [hts, ↓reduceIte, zero_add]
      by_cases hs : 0 < (ctx.C.stages s).breakNoHitsProb
      · have hpis : 0 < stageWeightPi ctx.C s :=
          div_pos (div_pos hs (ctx.C.allMissProd_pos s)) ctx.bounds.hsigma_pos
        exact mul_nonneg (mul_nonneg (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos t) hpis.le)
          (add_nonneg (mul_nonneg ctx.hC_w.le ctx.hW.y_pos.le) (ctx.profiles.hdef_rng j s hpis).1)
      · rw [stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos ctx.C hs]; simp
  have hsum_rem : (∑ t : Fin ctx.C.len, ∑ s : Fin ctx.C.len,
      stageWeightPi ctx.C t * stageWeightPi ctx.C s *
        (ctx.Cw * ctx.y + deficitE ctx.C h j s)) =
      ctx.Cw * ctx.y + chainAvg ctx.C (deficitE ctx.C h j) := by
    unfold chainAvg
    have hexp : ∀ t s : Fin ctx.C.len,
        stageWeightPi ctx.C t * stageWeightPi ctx.C s *
          (ctx.Cw * ctx.y + deficitE ctx.C h j s) =
        stageWeightPi ctx.C t * (stageWeightPi ctx.C s * (ctx.Cw * ctx.y)) +
        stageWeightPi ctx.C t * (stageWeightPi ctx.C s * deficitE ctx.C h j s) := fun t s => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hpi, one_mul]
  have hdef_le : chainAvg ctx.C (deficitE ctx.C h j) ≤ ctx.Cw * ctx.y :=
    (ctx.profiles.hdef_avg j).trans (mul_le_mul_of_nonneg_left ctx.sqrt_ρ_le_y ctx.hC_w.le)
  rw [hP0_eq]
  calc _ ≤ ∑ t : Fin ctx.C.len, ∑ s : Fin ctx.C.len,
          ((if t < s then stageWeightPi ctx.C t * stageWeightPi ctx.C s *
              (normProfile ctx.C h j s - normProfile ctx.C h j t) else 0) +
            stageWeightPi ctx.C t * stageWeightPi ctx.C s *
              (ctx.Cw * ctx.y + deficitE ctx.C h j s)) :=
        Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun s _ => hpt t s
    _ = chainOrdAvg ctx.C (fun t s => normProfile ctx.C h j s - normProfile ctx.C h j t) +
          (ctx.Cw * ctx.y + chainAvg ctx.C (deficitE ctx.C h j)) := by
        simp_rw [Finset.sum_add_distrib, hsum_rem]; rfl
    _ ≤ (weakLoss ctx.μ j + ctx.Cw * ctx.y) + (ctx.Cw * ctx.y + ctx.Cw * ctx.y) :=
        add_le_add (ctx.profiles.hord1_loss j) (add_le_add le_rfl hdef_le)
    _ = weakLoss ctx.μ j + 3 * ctx.Cw * ctx.y := by ring

/-- The loss comparison bounds each nonempty permission separately. -/
theorem nonempty_perm_payment (ctx : ScreenCtx) (j : Fin 4)
    (hloss : weakLoss ctx.μ j - screenRow ctx.μ j ∅ ∅ ≤ 2 * ctx.y)
    (T : Finset (Fin 2)) (hT : T.Nonempty) :
    0 ≤ ctx.screenPStar j T ∧ ctx.screenPStar j T ≤ ctx.payConst * ctx.y := by
  set h := scaleH ctx.μ
  have hV00 : ValidExt j ∅ ∅ := ⟨Finset.notMem_empty j, Finset.notMem_empty j, Or.inl rfl⟩
  have hrev := ctx.rev_triangle_approx hV00
  have hcov0L : chainAvg ctx.C (covErrL ctx.C h j ∅) = 0 := by
    simp [chainAvg, covErrL_empty]
  have hcov0R : chainAvg ctx.C (covErrR ctx.C h j ∅) = 0 := by
    simp [chainAvg, covErrR_empty]
  have hrev00 : |screenRow ctx.μ j ∅ ∅ -
      (ctx.screenPStar j ∅ - ctx.screenPStar j {0} - ctx.screenPStar j {1} +
        ctx.screenPStar j {0, 1})| ≤ ctx.revBaseConst * ctx.y := by
    dsimp only at hrev
    rw [ctx.screenRow_empty_model_eq j, hcov0L, hcov0R] at hrev
    simpa only [add_zero, mul_zero, revBaseConst] using hrev
  have hP0_le := ctx.screenPStar_empty_le j
  have hcomb : ctx.screenPStar j {0} + ctx.screenPStar j {1} - ctx.screenPStar j {0, 1} ≤
      ctx.payConst * ctx.y := by
    have hhigh := (abs_le.1 hrev00).2
    unfold payConst
    linarith only [hP0_le, hloss, hhigh]
  have h01_le0 := (ctx.screenPStar_anti j (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1})).2
  have h01_le1 := (ctx.screenPStar_anti j (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1})).2
  have hnn := (ctx.screenPStar_anti j (Finset.empty_subset T)).1
  refine ⟨hnn, ?_⟩
  have hT_cases : T = {0} ∨ T = {1} ∨ T = {0, 1} := by
    by_cases h0 : (0 : Fin 2) ∈ T <;> by_cases h1 : (1 : Fin 2) ∈ T
    · right; right; ext x; fin_cases x <;> simp [h0, h1]
    · left; ext x; fin_cases x <;> simp [h0, h1]
    · right; left; ext x; fin_cases x <;> simp [h0, h1]
    · exfalso
      obtain ⟨x, hx⟩ := hT
      fin_cases x
      · exact h0 hx
      · exact h1 hx
  rcases hT_cases with rfl | rfl | rfl <;> linarith only [hcomb, h01_le0, h01_le1]

end ScreenCtx

end Percolation.BondChain.Screens
