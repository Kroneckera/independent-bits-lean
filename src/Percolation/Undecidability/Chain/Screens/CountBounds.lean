/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Screens.Context
public import Percolation.Undecidability.Chain.Screens.AllowanceSums

/-!
# Bounds for conditional products

See `GUIDE.md` §10. Under a screen permission the cumulative rates are bounded by two.
The neutral pointwise covariance estimate controls the error for all disjoint pairs of
exterior sets.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.Screens

/-- Total left rate with an arbitrary screen permission at the break. -/
noncomputable def allowedX (C : SerialChain (Fin 6)) (h : ℝ) (s : Fin C.len)
    (side : Bool) (T : Finset (Fin 2)) (i : Fin 4) : ℝ :=
  (∑ z ∈ univ.filter (· < s), stageRateM C h z i) + permRate C h s side T i false

/-- Total right rate with an arbitrary screen permission at the break. -/
noncomputable def allowedY (C : SerialChain (Fin 6)) (h : ℝ) (s : Fin C.len)
    (side : Bool) (T : Finset (Fin 2)) (i : Fin 4) : ℝ :=
  (∑ z ∈ univ.filter (s < ·), stageRateM C h z i) + permRate C h s side T i true

/-- Sum of the three absolute covariance corrections for disjoint weak sets. -/
noncomputable def countCov (C : SerialChain (Fin 6)) (h : ℝ) (s : Fin C.len)
    (L R : Finset (Fin 4)) : ℝ :=
  (∑ i ∈ L, ∑ j ∈ L, if i < j then |localOrientCov C h s i j false false| else 0) +
  (∑ i ∈ R, ∑ j ∈ R, if i < j then |localOrientCov C h s i j true true| else 0) +
  ∑ i ∈ L, ∑ j ∈ R, |localOrientCov C h s i j false true|

namespace ScreenCtx

private theorem allowed_bounds (ctx : ScreenCtx) {s : Fin ctx.C.len}
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) (side : Bool) (T : Finset (Fin 2))
    (i : Fin 4) (b : Bool) (D : Finset (Fin ctx.C.len)) (hd : s ∉ D) :
    let x := (∑ z ∈ D, stageRateM ctx.C (scaleH ctx.μ) z i) +
      permRate ctx.C (scaleH ctx.μ) s side T i b
    0 ≤ x ∧ x ≤ 2 := by
  have hn z := (ctx.stageRateM_bounds z i).1
  refine ⟨add_nonneg (sum_nonneg fun z _ => hn z) (permRate_nonneg ctx.C ctx.h_pos hs _ _ _ _), ?_⟩
  calc
    _ ≤ (∑ z ∈ D, stageRateM ctx.C (scaleH ctx.μ) z i) + stageRateM ctx.C (scaleH ctx.μ) s i :=
      add_le_add le_rfl (permRate_le ctx.C ctx.h_pos hs _ _ _ _)
    _ = ∑ z ∈ insert s D, stageRateM ctx.C (scaleH ctx.μ) z i := by rw [sum_insert hd, add_comm]
    _ ≤ chainLambda ctx.C (scaleH ctx.μ) i := sum_le_univ_sum_of_nonneg hn
    _ ≤ 2 := (ctx.lambda_bounds i).2.trans (by norm_num)

/-- All permitted cumulative left rates lie between zero and two. -/
theorem X_perm_bounds (ctx : ScreenCtx) {s : Fin ctx.C.len}
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) (side : Bool) (T : Finset (Fin 2)) (i : Fin 4) :
    0 ≤ allowedX ctx.C (scaleH ctx.μ) s side T i ∧ allowedX ctx.C (scaleH ctx.μ) s side T i ≤ 2 :=
  ctx.allowed_bounds hs side T i false (univ.filter (· < s)) (by simp)

/-- All permitted cumulative right rates lie between zero and two. -/
theorem Y_perm_bounds (ctx : ScreenCtx) {s : Fin ctx.C.len}
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) (side : Bool) (T : Finset (Fin 2)) (i : Fin 4) :
    0 ≤ allowedY ctx.C (scaleH ctx.μ) s side T i ∧ allowedY ctx.C (scaleH ctx.μ) s side T i ≤ 2 :=
  ctx.allowed_bounds hs side T i true (univ.filter (s < ·)) (by simp)

/-- Every exact one-break count is a sum of nonnegative comparison weights. -/
theorem oneBreakNumW_nonneg (ctx : ScreenCtx) (s : Fin ctx.C.len)
    (side : Bool) (T : Finset (Fin 2))
    (L R : Finset (Fin 4)) : 0 ≤ oneBreakNumW ctx.C s side T L R := by
  classical
  unfold oneBreakNumW
  refine sum_nonneg fun r _ => ?_
  refine ite_nonneg ?_ le_rfl
  unfold SerialChain.compLayer
  refine ite_nonneg ?_ le_rfl
  refine prod_nonneg fun z _ => ?_
  rcases r z with H | ⟨L, R, _ | p⟩
  · exact mul_nonneg (prod_nonneg fun i _ => bernProb_nonneg (ctx.C.stages z).isBias _)
      (prod_nonneg fun i _ => (ctx.C.missProb_pos z i).le)
  · exact bernProb_nonneg (ctx.C.stages z).isBias _
  · exact le_rfl

/-- At most sixteen contributions cost at most ninety-one each. -/
theorem covSum_le_1456 (ctx : ScreenCtx) {s : Fin ctx.C.len}
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb)
    {L R : Finset (Fin 4)} (hLR : Disjoint L R) :
    (∑ i ∈ L, ∑ j ∈ L,
      (if i < j then |localOrientCov ctx.C (scaleH ctx.μ) s i j false false|
        else 0)) +
    (∑ i ∈ R, ∑ j ∈ R, (if i < j then |localOrientCov ctx.C (scaleH ctx.μ) s i j true true|
        else 0)) +
    (∑ i ∈ L, ∑ j ∈ R, |localOrientCov ctx.C (scaleH ctx.μ) s i j false true|) ≤ 1456 := by
  have hL : (∑ i ∈ L, ∑ j ∈ L,
      if i < j then |localOrientCov ctx.C (scaleH ctx.μ) s i j false false| else 0) ≤
      (L.card : ℝ) * (L.card : ℝ) * 91 := by
    calc _ ≤ ∑ _i ∈ L, ∑ _j ∈ L, (91 : ℝ) := Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => by
            split_ifs with hij
            · exact ctx.abs_localOrientCov_le s hs hij.ne false false
            · norm_num
      _ = (L.card : ℝ) * (L.card : ℝ) * 91 := by simp [mul_assoc]
  have hR : (∑ i ∈ R, ∑ j ∈ R,
      if i < j then |localOrientCov ctx.C (scaleH ctx.μ) s i j true true| else 0) ≤
      (R.card : ℝ) * (R.card : ℝ) * 91 := by
    calc _ ≤ ∑ _i ∈ R, ∑ _j ∈ R, (91 : ℝ) := Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => by
            split_ifs with hij
            · exact ctx.abs_localOrientCov_le s hs hij.ne true true
            · norm_num
      _ = (R.card : ℝ) * (R.card : ℝ) * 91 := by simp [mul_assoc]
  have hX : (∑ i ∈ L, ∑ j ∈ R, |localOrientCov ctx.C (scaleH ctx.μ) s i j false true|) ≤
      (L.card : ℝ) * (R.card : ℝ) * 91 := by
    calc _ ≤ ∑ _i ∈ L, ∑ _j ∈ R, (91 : ℝ) := Finset.sum_le_sum fun i hi =>
          Finset.sum_le_sum fun j hj =>
            ctx.abs_localOrientCov_le s hs
              (show i ≠ j from fun heq => Finset.disjoint_left.1 hLR hi (heq ▸ hj)) _ _
      _ = (L.card : ℝ) * (R.card : ℝ) * 91 := by simp [mul_assoc]
  have hsum_c : (L.card : ℝ) + (R.card : ℝ) ≤ 4 := by
    have hnat : L.card + R.card ≤ 4 := by
      rw [← Finset.card_union_of_disjoint hLR]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
    exact_mod_cast hnat
  have hLc : (0 : ℝ) ≤ L.card := Nat.cast_nonneg _
  have hRc : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
  have hp := pow_le_pow_left₀ (add_nonneg hLc hRc) hsum_c 2
  nlinarith only [hL, hR, hX, hp, mul_nonneg hLc hRc]

/-- The general count-rule estimate with the all-miss denominator written as an empty count. -/
theorem count_approx (ctx : ScreenCtx) {s : Fin ctx.C.len}
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) (side : Bool) (T : Finset (Fin 2))
    {L R : Finset (Fin 4)} (hd : Disjoint L R) :
    let h := scaleH ctx.μ
    |oneBreakNumW ctx.C s side T L R / (oneBreakNumW ctx.C s side T ∅ ∅ * h ^ (L.card + R.card)) -
      (∏ i ∈ L, allowedX ctx.C h s side T i) * (∏ i ∈ R, allowedY ctx.C h s side T i)| ≤
        ctx.Ccnt * (h + countCov ctx.C h s L R) := by
  classical
  have hr := (ctx.bounds.hcnt_rule s hs side T L R hd).2.1
  dsimp only at hr ⊢
  unfold oneBreakNumW
  simp only [notMem_empty, iff_false, forall_and, and_assoc, allowedX, allowedY, permRate,
    stagePerm, breakScreenPermProb] at hr ⊢
  exact hr

end ScreenCtx

end Percolation.BondChain.Screens
