/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Screens.CountBounds
public import Percolation.Undecidability.Chain.Screens.Reflection
public import Percolation.Undecidability.Chain.Screens.Layers

/-!
# Uniform estimates for normalized arms

See `GUIDE.md` §10. One estimate for disjoint weak sets handles both primed and unprimed
coefficients. The denominator is the all-miss mass times the screen multiplier.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.Screens

namespace ScreenCtx

/-- Uniform bound on the ratio of an arm coefficient to its multiplier. -/
noncomputable def armBound (ctx : ScreenCtx) : ℝ := 16 + 1457 * ctx.Ccnt

/-- The uniform arm bound is positive. -/
theorem armBound_pos (ctx : ScreenCtx) : 0 < ctx.armBound := by
  unfold armBound; linarith only [ctx.bounds.hCcnt]

private theorem count_bounds (ctx : ScreenCtx) {s : Fin ctx.C.len}
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) (side : Bool) (T : Finset (Fin 2))
    {L R : Finset (Fin 4)} (hd : Disjoint L R) :
    let h := scaleH ctx.μ
    let w := oneBreakNumW ctx.C s side T L R /
      (oneBreakNumW ctx.C s side T ∅ ∅ * h ^ (L.card + R.card))
    0 ≤ w ∧ w ≤ ctx.armBound := by
  intro h w
  have h0 := ctx.oneBreakNumW_nonneg s side T ∅ ∅
  refine ⟨div_nonneg (ctx.oneBreakNumW_nonneg s side T L R)
    (mul_nonneg h0 (pow_nonneg ctx.h_pos.le _)), ?_⟩
  have hprod (D : Finset (Fin 4)) (f : Fin 4 → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 2) :
      (∏ i ∈ D, f i) ≤ (2 : ℝ) ^ D.card := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun i _ => (hf i).1) (fun i _ => (hf i).2)
  have hc : L.card + R.card ≤ 4 := by
    rw [← card_union_of_disjoint hd]
    exact (card_le_univ _).trans_eq (Fintype.card_fin 4)
  have hp : (∏ i ∈ L, allowedX ctx.C h s side T i) *
      (∏ i ∈ R, allowedY ctx.C h s side T i) ≤ 16 := by
    calc
      _ ≤ (2 : ℝ) ^ L.card * 2 ^ R.card :=
        mul_le_mul (hprod L _ (ctx.X_perm_bounds hs side T))
          (hprod R _ (ctx.Y_perm_bounds hs side T))
          (prod_nonneg fun i _ => (ctx.Y_perm_bounds hs side T i).1) (by positivity)
      _ = 2 ^ (L.card + R.card) := (pow_add _ _ _).symm
      _ ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hc
      _ = 16 := by norm_num
  have he : ctx.Ccnt * (h + countCov ctx.C h s L R) ≤ 1457 * ctx.Ccnt := by
    rw [mul_comm 1457]
    apply mul_le_mul_of_nonneg_left _ ctx.bounds.hCcnt.le
    exact (add_le_add ctx.h_le_one (ctx.covSum_le_1456 hs hd)).trans (by norm_num)
  have hr := (abs_le.mp (ctx.count_approx hs side T hd)).2
  exact (sub_le_iff_le_add'.mp hr).trans (add_le_add hp he)

/-- Dividing a left arm by its multiplier gives a ratio of one-break counts. -/
theorem armLComp_div_eq (ctx : ScreenCtx) {s : Fin ctx.C.len}
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb)
    (B : Finset (Fin 4)) (T : Finset (Fin 2)) (jOpt : Option (Fin 4)) :
    armLComp ctx.C (scaleH ctx.μ) s B T jOpt / screenMultR ctx.C s T =
      oneBreakNumW ctx.C s true T B jOpt.toFinset /
        (oneBreakNumW ctx.C s true T ∅ ∅ * scaleH ctx.μ ^ (B.card + jOpt.toFinset.card)) := by
  rw [oneBreakNumW_empty_eq_allow ctx.C hs]
  cases jOpt <;> simp only [armLComp, Option.toFinset_none, Option.toFinset_some,
    card_empty, card_singleton, add_zero,
    ↓reduceIte, div_div] <;> rw [mul_right_comm]

private theorem armLComp_div_bounds (ctx : ScreenCtx) {s : Fin ctx.C.len}
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb)
    (B : Finset (Fin 4)) (T : Finset (Fin 2)) (jOpt : Option (Fin 4))
    (hjB : ∀ j, jOpt = some j → j ∉ B) :
    0 ≤ armLComp ctx.C (scaleH ctx.μ) s B T jOpt / screenMultR ctx.C s T ∧
    armLComp ctx.C (scaleH ctx.μ) s B T jOpt / screenMultR ctx.C s T ≤ ctx.armBound := by
  rw [ctx.armLComp_div_eq hs]
  apply ctx.count_bounds hs
  cases jOpt with
  | none => exact Finset.disjoint_empty_right _
  | some j => exact Finset.disjoint_singleton_right.mpr (hjB j rfl)

/-- Dividing the reflected arm by its multiplier gives the opposite ratio of counts. -/
theorem armRComp_div_eq (ctx : ScreenCtx) {t : Fin ctx.C.len}
    (ht : 0 < (ctx.C.stages t).breakNoHitsProb)
    (K : Finset (Fin 4)) (T : Finset (Fin 2)) (jOpt : Option (Fin 4)) :
    armRComp ctx.C (scaleH ctx.μ) t K T jOpt / screenMultL ctx.C t T =
      oneBreakNumW ctx.C t false T jOpt.toFinset K /
        (oneBreakNumW ctx.C t false T ∅ ∅ * scaleH ctx.μ ^ (jOpt.toFinset.card + K.card)) := by
  rw [oneBreakNumW_empty_eq_allow ctx.C ht]
  cases jOpt <;> simp only [armRComp_eq, Option.toFinset_none, Option.toFinset_some,
    card_empty, card_singleton, zero_add,
    Bool.false_eq_true, ↓reduceIte, add_comm 1 K.card, div_div] <;> rw [mul_right_comm]

/-- The reflected normalized arm is nonnegative and uniformly bounded. -/
theorem armRComp_div_bounds (ctx : ScreenCtx) {t : Fin ctx.C.len}
    (ht : 0 < (ctx.C.stages t).breakNoHitsProb)
    (K : Finset (Fin 4)) (T : Finset (Fin 2)) (jOpt : Option (Fin 4))
    (hjK : ∀ j, jOpt = some j → j ∉ K) :
    0 ≤ armRComp ctx.C (scaleH ctx.μ) t K T jOpt / screenMultL ctx.C t T ∧
    armRComp ctx.C (scaleH ctx.μ) t K T jOpt / screenMultL ctx.C t T ≤ ctx.armBound := by
  rw [ctx.armRComp_div_eq ht]
  apply ctx.count_bounds ht
  cases jOpt with
  | none => exact Finset.disjoint_empty_left _
  | some j => exact Finset.disjoint_singleton_left.mpr (hjK j rfl)

private theorem arm_bounds_of_div (ctx : ScreenCtx) {a m : ℝ} (hm : 1 ≤ m)
    (hm' : m ≤ ctx.C.aStar⁻¹) (ha : 0 ≤ a / m ∧ a / m ≤ ctx.armBound) :
    0 ≤ a ∧ a ≤ 2 * ctx.armBound / massA ctx.μ := by
  have hpos := zero_lt_one.trans_le hm
  rw [← div_mul_cancel₀ a hpos.ne']
  exact ⟨mul_nonneg ha.1 hpos.le,
    (mul_le_mul ha.2 (hm'.trans ctx.inv_aStar_le) hpos.le ctx.armBound_pos.le).trans_eq
      (by ring)⟩

private theorem armLComp_bounds (ctx : ScreenCtx) {s : Fin ctx.C.len}
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb)
    (B : Finset (Fin 4)) (T : Finset (Fin 2)) (jOpt : Option (Fin 4))
    (hjB : ∀ j, jOpt = some j → j ∉ B) :
    0 ≤ armLComp ctx.C (scaleH ctx.μ) s B T jOpt ∧
    armLComp ctx.C (scaleH ctx.μ) s B T jOpt ≤ 2 * ctx.armBound / massA ctx.μ := by
  exact ctx.arm_bounds_of_div (one_le_screenMultR ctx.C hs T) (screenMultR_le_inv_aStar ctx.C hs T)
    (ctx.armLComp_div_bounds hs B T jOpt hjB)

private theorem armRComp_bounds (ctx : ScreenCtx) {t : Fin ctx.C.len}
    (ht : 0 < (ctx.C.stages t).breakNoHitsProb)
    (K : Finset (Fin 4)) (T : Finset (Fin 2)) (jOpt : Option (Fin 4))
    (hjK : ∀ j, jOpt = some j → j ∉ K) :
    0 ≤ armRComp ctx.C (scaleH ctx.μ) t K T jOpt ∧
    armRComp ctx.C (scaleH ctx.μ) t K T jOpt ≤ 2 * ctx.armBound / massA ctx.μ := by
  exact ctx.arm_bounds_of_div (one_le_screenMultL ctx.C ht T) (screenMultL_le_inv_aStar ctx.C ht T)
    (ctx.armRComp_div_bounds ht K T jOpt hjK)

/-- The pair comparison coefficient costs at most two inverse anchor masses. -/
theorem abs_screenCompP_le (ctx : ScreenCtx) {s t : Fin ctx.C.len}
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) (ht : 0 < (ctx.C.stages t).breakNoHitsProb)
    {j : Fin 4} {B K : Finset (Fin 4)} (hjB : j ∉ B) (hjK : j ∉ K) :
    |screenCompP ctx.C (scaleH ctx.μ) j B K s t| ≤
      96 * ctx.armBound ^ 2 / (massA ctx.μ) ^ 2 := by
  set M := 2 * ctx.armBound / massA ctx.μ
  have hM0 : 0 ≤ M := div_nonneg (mul_nonneg (by norm_num) ctx.armBound_pos.le) ctx.hW.massA_pos.le
  have hq := ctx.one_sub_qHat_div_h_bounds j
  have hqj_nn : 0 ≤ ctx.C.qHat (weakProbe j) := (ctx.C.qHat_pos _).le
  have hqj_le : ctx.C.qHat (weakProbe j) ≤ 1 := qHat_le_one ctx.C _
  calc |screenCompP ctx.C (scaleH ctx.μ) j B K s t|
      ≤ ∑ T : Finset (Fin 2), |(-1 : ℝ) ^ T.card * ctx.C.qHatSet (T.image screenProbe) *
          screenBilin (scaleH ctx.μ) (ctx.C.qHat (weakProbe j))
            (armLComp ctx.C (scaleH ctx.μ) s B T none)
            (armLComp ctx.C (scaleH ctx.μ) s B T (some j))
            (armRComp ctx.C (scaleH ctx.μ) t K T none)
            (armRComp ctx.C (scaleH ctx.μ) t K T (some j))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _T : Finset (Fin 2), (6 * M ^ 2) := by
        refine Finset.sum_le_sum fun T _ => ?_
        have ha := ctx.armLComp_bounds hs B T none (fun _ h => by cases h)
        have ha' := ctx.armLComp_bounds hs B T (some j) (fun _ h => by cases h; exact hjB)
        have hb := ctx.armRComp_bounds ht K T none (fun _ h => by cases h)
        have hb' := ctx.armRComp_bounds ht K T (some j) (fun _ h => by cases h; exact hjK)
        have hbil : |screenBilin (scaleH ctx.μ) (ctx.C.qHat (weakProbe j))
            (armLComp ctx.C (scaleH ctx.μ) s B T none)
            (armLComp ctx.C (scaleH ctx.μ) s B T (some j))
            (armRComp ctx.C (scaleH ctx.μ) t K T none)
            (armRComp ctx.C (scaleH ctx.μ) t K T (some j))| ≤ 6 * M ^ 2 := by
          unfold screenBilin
          have h1 : 0 ≤ (1 - ctx.C.qHat (weakProbe j)) / scaleH ctx.μ *
              armLComp ctx.C (scaleH ctx.μ) s B T none *
              armRComp ctx.C (scaleH ctx.μ) t K T none :=
            mul_nonneg (mul_nonneg hq.1 ha.1) hb.1
          have h2 : (1 - ctx.C.qHat (weakProbe j)) / scaleH ctx.μ *
              armLComp ctx.C (scaleH ctx.μ) s B T none *
              armRComp ctx.C (scaleH ctx.μ) t K T none ≤ 3 * M ^ 2 := by
            have ha_b : armLComp ctx.C (scaleH ctx.μ) s B T none *
                armRComp ctx.C (scaleH ctx.μ) t K T none ≤ M ^ 2 := by
              rw [sq]; exact mul_le_mul ha.2 hb.2 hb.1 hM0
            rw [mul_assoc]
            exact mul_le_mul hq.2 ha_b (mul_nonneg ha.1 hb.1) (by norm_num)
          have h3 : 0 ≤ ctx.C.qHat (weakProbe j) *
              (armLComp ctx.C (scaleH ctx.μ) s B T (some j) *
                armRComp ctx.C (scaleH ctx.μ) t K T none +
               armLComp ctx.C (scaleH ctx.μ) s B T none *
                armRComp ctx.C (scaleH ctx.μ) t K T (some j) +
               scaleH ctx.μ * armLComp ctx.C (scaleH ctx.μ) s B T (some j) *
                armRComp ctx.C (scaleH ctx.μ) t K T (some j)) :=
            mul_nonneg hqj_nn (add_nonneg (add_nonneg (mul_nonneg ha'.1 hb.1)
              (mul_nonneg ha.1 hb'.1)) (mul_nonneg (mul_nonneg ctx.h_pos.le ha'.1) hb'.1))
          have h4 : ctx.C.qHat (weakProbe j) *
              (armLComp ctx.C (scaleH ctx.μ) s B T (some j) *
                armRComp ctx.C (scaleH ctx.μ) t K T none +
               armLComp ctx.C (scaleH ctx.μ) s B T none *
                armRComp ctx.C (scaleH ctx.μ) t K T (some j) +
               scaleH ctx.μ * armLComp ctx.C (scaleH ctx.μ) s B T (some j) *
                armRComp ctx.C (scaleH ctx.μ) t K T (some j)) ≤ 3 * M ^ 2 := by
            have h4a : armLComp ctx.C (scaleH ctx.μ) s B T (some j) *
                armRComp ctx.C (scaleH ctx.μ) t K T none ≤ M ^ 2 := by
              rw [sq]; exact mul_le_mul ha'.2 hb.2 hb.1 hM0
            have h4b : armLComp ctx.C (scaleH ctx.μ) s B T none *
                armRComp ctx.C (scaleH ctx.μ) t K T (some j) ≤ M ^ 2 := by
              rw [sq]; exact mul_le_mul ha.2 hb'.2 hb'.1 hM0
            have h4c : scaleH ctx.μ * armLComp ctx.C (scaleH ctx.μ) s B T (some j) *
                armRComp ctx.C (scaleH ctx.μ) t K T (some j) ≤ M ^ 2 := by
              rw [mul_assoc, sq]
              calc scaleH ctx.μ * (armLComp ctx.C (scaleH ctx.μ) s B T (some j) *
                      armRComp ctx.C (scaleH ctx.μ) t K T (some j))
                  ≤ 1 * (M * M) := mul_le_mul ctx.h_le_one
                      (mul_le_mul ha'.2 hb'.2 hb'.1 hM0) (mul_nonneg ha'.1 hb'.1) zero_le_one
                _ = M * M := one_mul _
            calc _ ≤ 1 * (M ^ 2 + M ^ 2 + M ^ 2) := mul_le_mul hqj_le
                    (add_le_add (add_le_add h4a h4b) h4c)
                    (add_nonneg (add_nonneg (mul_nonneg ha'.1 hb.1) (mul_nonneg ha.1 hb'.1))
                      (mul_nonneg (mul_nonneg ctx.h_pos.le ha'.1) hb'.1)) zero_le_one
              _ = 3 * M ^ 2 := by ring
          rw [abs_le]; constructor <;> linarith only [h1, h2, h3, h4]
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (ctx.C.qHatSet_pos _)]
        calc ctx.C.qHatSet (T.image screenProbe) * |screenBilin _ _ _ _ _ _|
            ≤ 1 * (6 * M ^ 2) :=
              mul_le_mul (qHatSet_le_one ctx.C _) hbil (abs_nonneg _) zero_le_one
          _ = 6 * M ^ 2 := one_mul _
    _ = 4 * (6 * M ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
        norm_num
    _ = 96 * ctx.armBound ^ 2 / (massA ctx.μ) ^ 2 := by dsimp only [M]; ring

private theorem avg_bounds (ctx : ScreenCtx) (f : Fin ctx.C.len → ℝ)
    (hf : ∀ z, 0 < (ctx.C.stages z).breakNoHitsProb →
      0 ≤ f z ∧ f z ≤ 2 * ctx.armBound / massA ctx.μ) :
    0 ≤ chainAvg ctx.C f ∧ chainAvg ctx.C f ≤ 2 * ctx.armBound / massA ctx.μ := by
  have hpi := sum_stageWeightPi ctx.C ctx.bounds.hsigma_pos
  constructor
  · refine sum_nonneg fun s _ => ?_
    by_cases hs : 0 < (ctx.C.stages s).breakNoHitsProb
    · exact mul_nonneg (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s) (hf s hs).1
    · rw [stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos ctx.C hs, zero_mul]
  · calc
      _ ≤ ∑ s : Fin ctx.C.len, stageWeightPi ctx.C s * (2 * ctx.armBound / massA ctx.μ) := by
        refine sum_le_sum fun s _ => ?_
        by_cases hs : 0 < (ctx.C.stages s).breakNoHitsProb
        · exact mul_le_mul_of_nonneg_left (hf s hs).2
            (stageWeightPi_nonneg ctx.C ctx.bounds.hsigma_pos s)
        · rw [stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos ctx.C hs, zero_mul, zero_mul]
      _ = 2 * ctx.armBound / massA ctx.μ := by rw [← sum_mul, hpi, one_mul]

/-- A left-arm average costs at most one inverse anchor mass. -/
theorem chainAvg_armLComp_bounds (ctx : ScreenCtx) (B : Finset (Fin 4))
    (T : Finset (Fin 2))
    (jOpt : Option (Fin 4)) (hjB : ∀ j, jOpt = some j → j ∉ B) :
    0 ≤ chainAvg ctx.C (fun s => armLComp ctx.C (scaleH ctx.μ) s B T jOpt) ∧
    chainAvg ctx.C (fun s => armLComp ctx.C (scaleH ctx.μ) s B T jOpt) ≤
      2 * ctx.armBound / massA ctx.μ := by
  exact ctx.avg_bounds _ fun _ hs => ctx.armLComp_bounds hs B T jOpt hjB

/-- A right-arm average costs at most one inverse anchor mass. -/
theorem chainAvg_armRComp_bounds (ctx : ScreenCtx) (K : Finset (Fin 4))
    (T : Finset (Fin 2))
    (jOpt : Option (Fin 4)) (hjK : ∀ j, jOpt = some j → j ∉ K) :
    0 ≤ chainAvg ctx.C (fun t => armRComp ctx.C (scaleH ctx.μ) t K T jOpt) ∧
    chainAvg ctx.C (fun t => armRComp ctx.C (scaleH ctx.μ) t K T jOpt) ≤
      2 * ctx.armBound / massA ctx.μ := by
  exact ctx.avg_bounds _ fun _ ht => ctx.armRComp_bounds ht K T jOpt hjK

end ScreenCtx

end Percolation.BondChain.Screens
