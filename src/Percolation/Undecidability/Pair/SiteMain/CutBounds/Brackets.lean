/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.CutBounds.ClearedAssign

/-!
# Evaluation of brackets and the second-hit relation

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws
open PosetLaws.PolyList (eval_append eval_mul eval_smul eval_sub eval_sum sum_cons sum_nil)
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

private lemma eval_clearedBrU_approx {n g : ℕ} (hn : siteMainOverhead ≤ n)
    (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H) {μ : Setoid (Fin n) → ℝ}
    (hnn : ∀ π, 0 ≤ μ π) (hsum : ∑ π, μ π = 1)
    {a s : ℝ} (ha : a = exactA g H (pairConn μ (scalarVar idxS)) (pairConn μ (scalarVar idxX)))
    (hp : RulerParams a s) {val : RulerCut → ℝ}
    (happrox : CutInterpApprox (starCutInterp hn (a ^ 2000) μ) val a (a ^ 50))
    (x : Port18) (r : ZMod 3) (qU : Fin 21) (S T : Finset (ZMod 3))
    (hqU : twoOppQueries[qU.val]'(by have := qU.isLt; decide +revert) = (r, S, T))
    (hS : S.Nonempty ∨ T.Nonempty) :
    |(clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x r qU).eval
        (exactScalarEnv g H (pairConn μ)) -
      cutWeight a g 1 6 *
        (cutMr val (opponents x.1).1 (opponents x.1).2 r - cutKr val x r S T)| ≤
      2 * (cutWeight a g 1 6 * a ^ 10) := by
  have hm := eval_clearedAssignPoly_std_approx hn hg hH hnn hsum ha hp happrox (d := 12) (e := 1)
    (l := 6) (by omega) (by omega) (by omega) (id := .treeEdge (opponentsPairIdx x.1) 0 r)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  have hk := eval_clearedAssignPoly_omt_approx hn hg hH hnn hsum ha hp happrox (w := 1) (e := 1)
    (l := 6) (by omega) (by omega) (by omega) (id := .twoOpp x qU)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  have hm_eq : val (assignCut (.treeEdge (opponentsPairIdx x.1) 0 r)) =
      cutMr val (opponents x.1).1 (opponents x.1).2 r := by
    dsimp only [assignCut, cutMr]
    rw [orderedGroupPair_opponentsPairIdx]; rfl
  have hk_eq : val (assignCut (.twoOpp x qU)) = cutKr val x r S T := by
    dsimp only [assignCut, cutKr]
    rw [hqU]
    have hnot : ¬(S = ∅ ∧ T = ∅) := by
      rintro ⟨rfl, rfl⟩; rcases hS with h | h <;> exact absurd h (by simp)
    rw [ite_eq_right hnot]
  rw [hm_eq] at hm; rw [hk_eq] at hk
  unfold clearedBrUPoly; rw [eval_sub]
  have h1 : (clearedAssignPoly (idxCutScale 12) (.treeEdge (opponentsPairIdx x.1) 0 r)).eval
        (exactScalarEnv g H (pairConn μ)) -
      (clearedAssignPoly (idxCutScaleOMT 1) (.twoOpp x qU)).eval
        (exactScalarEnv g H (pairConn μ)) -
      cutWeight a g 1 6 * (cutMr val (opponents x.1).1 (opponents x.1).2 r - cutKr val x r S T) =
      ((clearedAssignPoly (idxCutScale 12) (.treeEdge (opponentsPairIdx x.1) 0 r)).eval
        (exactScalarEnv g H (pairConn μ)) -
        cutWeight a g 1 6 * cutMr val (opponents x.1).1 (opponents x.1).2 r) -
      ((clearedAssignPoly (idxCutScaleOMT 1) (.twoOpp x qU)).eval
        (exactScalarEnv g H (pairConn μ)) -
        cutWeight a g 1 6 * cutKr val x r S T) := by ring
  rw [h1]
  exact (abs_sub _ _).trans (by linarith only [hm, hk])

private lemma eval_clearedBrUV_approx {n g : ℕ} (hn : siteMainOverhead ≤ n)
    (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H) {μ : Setoid (Fin n) → ℝ}
    (hnn : ∀ π, 0 ≤ μ π) (hsum : ∑ π, μ π = 1)
    {a s : ℝ} (ha : a = exactA g H (pairConn μ (scalarVar idxS)) (pairConn μ (scalarVar idxX)))
    (hp : RulerParams a s) {val : RulerCut → ℝ}
    (happrox : CutInterpApprox (starCutInterp hn (a ^ 2000) μ) val a (a ^ 50))
    (x : Port18) (r : ZMod 3) (qU qV qUV : Fin 21) (S T : Finset (ZMod 3))
    (hqU : twoOppQueries[qU.val]'(by have := qU.isLt; decide +revert) = (r, S, ∅))
    (hqV : twoOppQueries[qV.val]'(by have := qV.isLt; decide +revert) = (r, ∅, T))
    (hqUV : twoOppQueries[qUV.val]'(by have := qUV.isLt; decide +revert) = (r, S, T))
    (hS : S.Nonempty) (hT : T.Nonempty) :
    |(clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x r qU qV qUV).eval
        (exactScalarEnv g H (pairConn μ)) -
      cutWeight a g 3 6 * brUV val x r S T| ≤
      4 * (cutWeight a g 3 6 * a ^ 10) := by
  have hm := eval_clearedAssignPoly_std_approx hn hg hH hnn hsum ha hp happrox (d := 10) (e := 3)
    (l := 6) (by omega) (by omega) (by omega) (id := .treeEdge (opponentsPairIdx x.1) 0 r)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  have hu := eval_clearedAssignPoly_omt_approx hn hg hH hnn hsum ha hp happrox (w := 2) (e := 3)
    (l := 6) (by omega) (by omega) (by omega) (id := .twoOpp x qU)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  have hv := eval_clearedAssignPoly_omt_approx hn hg hH hnn hsum ha hp happrox (w := 2) (e := 3)
    (l := 6) (by omega) (by omega) (by omega) (id := .twoOpp x qV)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  have huv := eval_clearedAssignPoly_omt_approx hn hg hH hnn hsum ha hp happrox (w := 2) (e := 3)
    (l := 6) (by omega) (by omega) (by omega) (id := .twoOpp x qUV)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  have hm_eq : val (assignCut (.treeEdge (opponentsPairIdx x.1) 0 r)) =
      cutMr val (opponents x.1).1 (opponents x.1).2 r := by
    dsimp only [assignCut, cutMr]; rw [orderedGroupPair_opponentsPairIdx]; rfl
  have hu_eq : val (assignCut (.twoOpp x qU)) = cutKr val x r S ∅ := by
    dsimp only [assignCut, cutKr]; rw [hqU, ite_eq_right (fun h => by rw [h.1] at hS; simp at hS)]
  have hv_eq : val (assignCut (.twoOpp x qV)) = cutKr val x r ∅ T := by
    dsimp only [assignCut, cutKr]; rw [hqV, ite_eq_right (fun h => by rw [h.2] at hT; simp at hT)]
  have huv_eq : val (assignCut (.twoOpp x qUV)) = cutKr val x r S T := by
    dsimp only [assignCut, cutKr]; rw [hqUV, ite_eq_right (fun h => by rw [h.1] at hS; simp at hS)]
  rw [hm_eq] at hm; rw [hu_eq] at hu; rw [hv_eq] at hv; rw [huv_eq] at huv
  unfold clearedBrUVPoly brUV; rw [eval_append, eval_sub, eval_sub]
  set y := exactScalarEnv g H (pairConn μ)
  have hsplit : (clearedAssignPoly (idxCutScale 10) (.treeEdge (opponentsPairIdx x.1) 0 r)).eval y -
        (clearedAssignPoly (idxCutScaleOMT 2) (.twoOpp x qU)).eval y -
        (clearedAssignPoly (idxCutScaleOMT 2) (.twoOpp x qV)).eval y +
        (clearedAssignPoly (idxCutScaleOMT 2) (.twoOpp x qUV)).eval y -
        cutWeight a g 3 6 *
          (cutMr val (opponents x.1).1 (opponents x.1).2 r - cutKr val x r S ∅ -
            cutKr val x r ∅ T + cutKr val x r S T) =
      (((clearedAssignPoly (idxCutScale 10) (.treeEdge (opponentsPairIdx x.1) 0 r)).eval y -
          cutWeight a g 3 6 * cutMr val (opponents x.1).1 (opponents x.1).2 r) -
       ((clearedAssignPoly (idxCutScaleOMT 2) (.twoOpp x qU)).eval y -
          cutWeight a g 3 6 * cutKr val x r S ∅)) -
      (((clearedAssignPoly (idxCutScaleOMT 2) (.twoOpp x qV)).eval y -
          cutWeight a g 3 6 * cutKr val x r ∅ T) -
       ((clearedAssignPoly (idxCutScaleOMT 2) (.twoOpp x qUV)).eval y -
          cutWeight a g 3 6 * cutKr val x r S T)) := by ring
  rw [hsplit]
  have h1 := abs_sub ((clearedAssignPoly (idxCutScale 10)
      (.treeEdge (opponentsPairIdx x.1) 0 r)).eval y -
      cutWeight a g 3 6 * cutMr val (opponents x.1).1 (opponents x.1).2 r)
    ((clearedAssignPoly (idxCutScaleOMT 2) (.twoOpp x qU)).eval y -
      cutWeight a g 3 6 * cutKr val x r S ∅)
  have h2 := abs_sub ((clearedAssignPoly (idxCutScaleOMT 2) (.twoOpp x qV)).eval y -
      cutWeight a g 3 6 * cutKr val x r ∅ T)
    ((clearedAssignPoly (idxCutScaleOMT 2) (.twoOpp x qUV)).eval y -
      cutWeight a g 3 6 * cutKr val x r S T)
  exact (abs_sub _ _).trans (by linarith only [h1, h2, hm, hu, hv, huv])

private lemma cutWeight_1_eq_cutWeight_3_mul_sq {a : ℝ} (g l : ℕ) :
    cutWeight a g 1 l = cutWeight a g 3 l * a ^ 2 := by
  have hM : 3 ≤ siteMainM := by unfold siteMainM; norm_num
  unfold cutWeight
  have hp : a ^ (siteMainM - 1) = a ^ (siteMainM - 3) * a ^ 2 := by
    rw [← pow_add, show siteMainM - 3 + 2 = siteMainM - 1 by omega]
  exact alg_cw_1_3 hp

/-- Approximation of the `rSec` row at center port `x`. -/
lemma residual_secondHit {n g : ℕ} (hn : siteMainOverhead ≤ n)
    (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H) {μ : Setoid (Fin n) → ℝ}
    (hnn : ∀ π, 0 ≤ μ π) (hsum : ∑ π, μ π = 1)
    {a s : ℝ} (ha : a = exactA g H (pairConn μ (scalarVar idxS)) (pairConn μ (scalarVar idxX)))
    (hp : RulerParams a s) (hs : s = pairConn μ (scalarVar idxS)) {val : RulerCut → ℝ}
    (happrox : CutInterpApprox (starCutInterp hn (a ^ 2000) μ) val a (a ^ 50))
    (x : Port18) :
    let y := exactScalarEnv g H (pairConn μ)
    let Hp := PolyList.sum
      [ clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 1 9 10 11,
        clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 1 12 13 14,
        clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 2 15 16 17,
        clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 2 18 19 20,
        clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 0 3 4 5,
        clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 0 6 7 8 ]
    let Jp := PolyList.sum
      [ clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 1 9,
        clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 1 13,
        clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 2 16,
        clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 2 18,
        clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 0 3,
        clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 0 6 ]
    let sPol := PolyList.sub (((PolyList.sub (sVar (idxSPow 10)) (PolyList.smul 2 (sVar (idxSPow
        11)))) ++ (PolyList.smul 3 (sVar (idxSPow 12))))) (PolyList.smul 2 (sVar (idxSPow 13)))
    let R := ((PolyList.sub (PolyList.smul 2 Hp) (PolyList.smul 2 Jp)) ++
        (PolyList.smul (lagrangeFact54 : ℤ) (PolyList.mul (sVar (idxRHSBase 4)) sPol)))
    CutResidual a g 3 (R.eval y)
      (rulerH val x - a ^ 2 * (rulerJ val x - s ^ 10 * ((1 - s) ^ 2 / 2 + s ^ 2 * (1 - s)))) := by
  dsimp only
  refine ⟨6, 2, 72, by omega, by omega, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  set y := exactScalarEnv g H (pairConn μ)
  have hH1 := eval_clearedBrUV_approx hn hg hH hnn hsum ha hp happrox x 1 9 10 11 {1} {0, 2}
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hH2 := eval_clearedBrUV_approx hn hg hH hnn hsum ha hp happrox x 1 12 13 14 {0, 1} {2}
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hH3 := eval_clearedBrUV_approx hn hg hH hnn hsum ha hp happrox x 2 15 16 17 {0, 2} {1}
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hH4 := eval_clearedBrUV_approx hn hg hH hnn hsum ha hp happrox x 2 18 19 20 {2} {0, 1}
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hH5 := eval_clearedBrUV_approx hn hg hH hnn hsum ha hp happrox x 0 3 4 5 {1} {2}
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hH6 := eval_clearedBrUV_approx hn hg hH hnn hsum ha hp happrox x 0 6 7 8 {2} {1}
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hJ1 := eval_clearedBrU_approx hn hg hH hnn hsum ha hp happrox x 1 9 {1} ∅
    (by decide) (.inl (by decide))
  have hJ2 := eval_clearedBrU_approx hn hg hH hnn hsum ha hp happrox x 1 13 ∅ {2}
    (by decide) (.inr (by decide))
  have hJ3 := eval_clearedBrU_approx hn hg hH hnn hsum ha hp happrox x 2 16 ∅ {1}
    (by decide) (.inr (by decide))
  have hJ4 := eval_clearedBrU_approx hn hg hH hnn hsum ha hp happrox x 2 18 {2} ∅
    (by decide) (.inl (by decide))
  have hJ5 := eval_clearedBrU_approx hn hg hH hnn hsum ha hp happrox x 0 3 {1} ∅
    (by decide) (.inl (by decide))
  have hJ6 := eval_clearedBrU_approx hn hg hH hnn hsum ha hp happrox x 0 6 {2} ∅
    (by decide) (.inl (by decide))
  have hsPol : (PolyList.sub (((PolyList.sub (sVar (idxSPow 10)) (PolyList.smul 2 (sVar (idxSPow
      11)))) ++ (PolyList.smul 3 (sVar (idxSPow 12))))) (PolyList.smul 2 (sVar (idxSPow
        13)))).eval y =
      2 * (s ^ 10 * ((1 - s) ^ 2 / 2 + s ^ 2 * (1 - s))) := by
    have hsp : ∀ j, 1 ≤ j → j ≤ 17 → y (scalarVar (idxSPow j)) = s ^ j := fun j hj1 hj17 => by
      dsimp only [y]
      rw [exactScalarEnv_scalarVar g H (pairConn μ)
        (by unfold idxSPow idxS siteMainUsedScalars; split_ifs <;> omega),
        exactScalarVal_idxSPow g H _ _ hj1 hj17, ← hs]
    simp only [eval_sub, eval_append, eval_smul, eval_sVar, hsp 10 (by omega) (by omega),
      hsp 11 (by omega) (by omega), hsp 12 (by omega) (by omega), hsp 13 (by omega) (by omega)]
    push_cast; ring
  have hr4 := (eval_rhs_base ha).2.2.2.2.1
  have hcw1 : cutWeight a g 1 6 = cutWeight a g 3 6 * a ^ 2 := cutWeight_1_eq_cutWeight_3_mul_sq g 6
  have ha2_le1 : a ^ 2 ≤ 1 := hp.t_lt_one.le
  have hcw3_nn : 0 ≤ cutWeight a g 3 6 * a ^ 10 := by
    have := cutWeight_pos hp g 3 6; positivity [hp.a_pos]
  have hcw1_le : cutWeight a g 1 6 * a ^ 10 ≤ cutWeight a g 3 6 * a ^ 10 := by
    rw [hcw1, mul_comm (cutWeight a g 3 6), mul_assoc]
    exact mul_le_of_le_one_left hcw3_nn ha2_le1
  simp only [sum_cons, sum_nil, eval_append, PolyList.eval_nil, eval_sub, eval_smul, eval_mul,
    eval_sVar, add_zero, Int.cast_ofNat, Int.cast_natCast, hsPol]
  rw [← mul_assoc, hr4]
  set E1 := (clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 1 9 10 11).eval y -
      cutWeight a g 3 6 * brUV val x 1 {1} {0, 2}
  set E2 := (clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 1 12 13 14).eval y -
      cutWeight a g 3 6 * brUV val x 1 {0, 1} {2}
  set E3 := (clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 2 15 16 17).eval y -
      cutWeight a g 3 6 * brUV val x 2 {0, 2} {1}
  set E4 := (clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 2 18 19 20).eval y -
      cutWeight a g 3 6 * brUV val x 2 {2} {0, 1}
  set E5 := (clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 0 3 4 5).eval y -
      cutWeight a g 3 6 * brUV val x 0 {1} {2}
  set E6 := (clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 0 6 7 8).eval y -
      cutWeight a g 3 6 * brUV val x 0 {2} {1}
  set F1 := (clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 1 9).eval y -
      cutWeight a g 1 6 * brU val x 1 {1}
  set F2 := (clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 1 13).eval y -
      cutWeight a g 1 6 * brV val x 1 {2}
  set F3 := (clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 2 16).eval y -
      cutWeight a g 1 6 * brV val x 2 {1}
  set F4 := (clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 2 18).eval y -
      cutWeight a g 1 6 * brU val x 2 {2}
  set F5 := (clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 0 3).eval y -
      cutWeight a g 1 6 * brU val x 0 {1}
  set F6 := (clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 0 6).eval y -
      cutWeight a g 1 6 * brU val x 0 {2}
  have hid : 2 * ((clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 1 9 10 11).eval y +
        ((clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 1 12 13 14).eval y +
        ((clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 2 15 16 17).eval y +
        ((clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 2 18 19 20).eval y +
        ((clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 0 3 4 5).eval y +
        (clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 0 6 7 8).eval y))))) -
      2 * ((clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 1 9).eval y +
        ((clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 1 13).eval y +
        ((clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 2 16).eval y +
        ((clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 2 18).eval y +
        ((clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 0 3).eval y +
        (clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 0 6).eval y))))) +
      cutWeight a g 3 6 * a ^ 2 * (2 * (s ^ 10 * ((1 - s) ^ 2 / 2 + s ^ 2 * (1 - s)))) -
      2 * (cutWeight a g 3 6 *
        (rulerH val x - a ^ 2 * (rulerJ val x - s ^ 10 * ((1 - s) ^ 2 / 2 + s ^ 2 * (1 - s))))) =
      2 * (E1 + E2 + E3 + E4 + E5 + E6 - (F1 + F2 + F3 + F4 + F5 + F6)) := by
    dsimp only [E1, E2, E3, E4, E5, E6, F1, F2, F3, F4, F5, F6, rulerH, rulerJ]
    rw [hcw1]; ring
  rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hE : |E1 + E2 + E3 + E4 + E5 + E6| ≤ 24 * (cutWeight a g 3 6 * a ^ 10) := by
    have t1 := abs_add_le (E1 + E2 + E3 + E4 + E5) E6
    have t2 := abs_add_le (E1 + E2 + E3 + E4) E5
    have t3 := abs_add_le (E1 + E2 + E3) E4
    have t4 := abs_add_le (E1 + E2) E3
    have t5 := abs_add_le E1 E2
    linarith only [t1, t2, t3, t4, t5, hH1, hH2, hH3, hH4, hH5, hH6]
  have hF : |F1 + F2 + F3 + F4 + F5 + F6| ≤ 12 * (cutWeight a g 3 6 * a ^ 10) := by
    have hF1 : |F1| ≤ 2 * (cutWeight a g 1 6 * a ^ 10) := by
      dsimp only [F1, brU]; exact hJ1
    have hF2 : |F2| ≤ 2 * (cutWeight a g 1 6 * a ^ 10) := by
      dsimp only [F2, brV]; exact hJ2
    have hF3 : |F3| ≤ 2 * (cutWeight a g 1 6 * a ^ 10) := by
      dsimp only [F3, brV]; exact hJ3
    have hF4 : |F4| ≤ 2 * (cutWeight a g 1 6 * a ^ 10) := by
      dsimp only [F4, brU]; exact hJ4
    have hF5 : |F5| ≤ 2 * (cutWeight a g 1 6 * a ^ 10) := by
      dsimp only [F5, brU]; exact hJ5
    have hF6 : |F6| ≤ 2 * (cutWeight a g 1 6 * a ^ 10) := by
      dsimp only [F6, brU]; exact hJ6
    have t1 := abs_add_le (F1 + F2 + F3 + F4 + F5) F6
    have t2 := abs_add_le (F1 + F2 + F3 + F4) F5
    have t3 := abs_add_le (F1 + F2 + F3) F4
    have t4 := abs_add_le (F1 + F2) F3
    have t5 := abs_add_le F1 F2
    linarith only [t1, t2, t3, t4, t5, hF1, hF2, hF3, hF4, hF5, hF6, hcw1_le]
  have hsub := abs_sub (E1 + E2 + E3 + E4 + E5 + E6) (F1 + F2 + F3 + F4 + F5 + F6)
  linarith only [hsub, hE, hF]

section

variable {n g : ℕ} (hn : siteMainOverhead ≤ n) (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H)
    {μ : Setoid (Fin n) → ℝ} (hnn : ∀ π, 0 ≤ μ π) (hsum : ∑ π, μ π = 1)
    {a s : ℝ} (hs : s = pairConn μ (scalarVar idxS))
    (ha : a = exactA g H (pairConn μ (scalarVar idxS)) (pairConn μ (scalarVar idxX)))
    (hp : RulerParams a s) {val : RulerCut → ℝ}
    (happrox : CutInterpApprox (starCutInterp hn (a ^ 2000) μ) val a (a ^ 50))

include hg hH hnn hsum ha hp happrox

include hs in
/-- Cleared-row comparison for the `mr` test. -/
theorem residual_mr (pq : Fin 3) (r : ZMod 3) :
    let y := exactScalarEnv g H (pairConn μ)
    let P := (orderedGroupPair pq).1
    let Q := (orderedGroupPair pq).2
    CutResidual a g 1 ((PolyList.sub (PolyList.smul 2 (clearedAssignPoly (idxCutScale 12)
      (.treeEdge pq 0 r)))
        (PolyList.smul (lagrangeFact54 : ℤ) (PolyList.mul (sVar (idxRHSBase 2)) (twoPWSPowPoly 10
          r)))).eval y)
      (cutMr val P Q r - s ^ 10 * pairWeightZ s r) := by
  intro y P Q
  have hrhs := eval_rhs_base (g := g) (H := H) (base := pairConn μ) ha
  have happ := eval_clearedAssignPoly_std_approx hn hg hH hnn hsum ha hp happrox (d := 12) (e := 1)
    (l := 6) (by omega) (by omega) (by omega) (id := .treeEdge pq 0 r)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  have hpw : (twoPWSPowPoly 10 r).eval y = 2 * s ^ 10 * pairWeightZ s r := by
    have h := eval_twoPWSPowPoly_exact (g := g) (H := H) (pairConn μ) (d := 10)
      (by omega) (by omega) r
    dsimp only at h; rwa [← hs] at h
  refine ⟨6, 2, 2, by omega, by omega, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [eval_sub, eval_smul, eval_mul, eval_sVar, Int.cast_ofNat, Int.cast_natCast,
    hpw]
  rw [← mul_assoc (lagrangeFact54 : ℝ), hrhs.2.2.1]
  rw [show 2 * (clearedAssignPoly (idxCutScale 12) (.treeEdge pq 0 r)).eval y -
        cutWeight a g 1 6 * (2 * s ^ 10 * pairWeightZ s r) -
        2 * (cutWeight a g 1 6 * (cutMr val P Q r - s ^ 10 * pairWeightZ s r)) =
      2 * ((clearedAssignPoly (idxCutScale 12) (.treeEdge pq 0 r)).eval y -
        cutWeight a g 1 6 * val (assignCut (.treeEdge pq 0 r))) by
    have heq : cutMr val P Q r = val (assignCut (.treeEdge pq 0 r)) := rfl
    rw [heq]; ring]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left happ (by norm_num)

include hs in
/-- Cleared-row comparison for the `fullAgree` test. -/
theorem residual_fullAgree :
    let y := exactScalarEnv g H (pairConn μ)
    CutResidual a g 1 ((PolyList.sub (clearedAssignPoly (idxCutScale 0) .fullAgree)
        (PolyList.smul (lagrangeFact54 : ℤ) (PolyList.mul (sVar idxRhsLinear) (sVar (idxSPow
          17))))).eval y)
      (val fullAgreeCut - s ^ 17) := by
  intro y
  have hrhs := eval_rhs_base (g := g) (H := H) (base := pairConn μ) ha
  have hsp : ∀ j, 1 ≤ j → j ≤ 17 → y (scalarVar (idxSPow j)) = s ^ j :=
    fun _ => scalar_power_eq hs
  have happ := eval_clearedAssignPoly_std_approx hn hg hH hnn hsum ha hp happrox (d := 0) (e := 1)
    (l := 0) (by omega) (by omega) (by omega) (id := .fullAgree)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  refine ⟨0, 1, 1, by omega, by omega, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [eval_sub, eval_smul, eval_mul, eval_sVar, Int.cast_natCast, one_mul,
    hsp 17 (by omega) (by omega)]
  rw [← mul_assoc (lagrangeFact54 : ℝ), hrhs.2.2.2.2.2]
  rw [show _ - cutWeight a g 1 0 * s ^ 17 - cutWeight a g 1 0 * (val fullAgreeCut - s ^ 17) =
    _ - cutWeight a g 1 0 * val (assignCut .fullAgree) by dsimp only [assignCut]; ring]
  exact happ

include hs in
/-- Cleared-row comparison for the `oneOpp` test. -/
theorem residual_oneOpp (x : Port18) (opp : Bool) (sIdx : Fin 6) :
    let y := exactScalarEnv g H (pairConn μ)
    let P' := if opp then (opponents x.1).2 else (opponents x.1).1
    CutResidual a g 1 ((PolyList.sub (PolyList.smul 2 (PolyList.sub (clearedAssignPoly (idxCutScale
      24) (.display P'))
          (clearedAssignPoly (idxCutScaleOMT 0) (.oneOpp x opp sIdx))))
        (PolyList.smul (lagrangeFact54 : ℤ) (PolyList.mul (sVar (idxRHSBase 1))
          (PolyList.sum ((properSubsetsZ3List sIdx).map (twoPWSPowPoly 5)))))).eval y)
      ((val (displayCut P') - val (oneOppCut x P' (properSubsetsZ3 sIdx))) -
          s ^ 5 * ∑ u ∈ properSubsetsZ3 sIdx, pairWeightZ s u) := by
  intro y P'
  have hrhs := eval_rhs_base (g := g) (H := H) (base := pairConn μ) ha
  have haD : |(clearedAssignPoly (idxCutScale 24) (.display P')).eval y -
      cutWeight a g 1 12 * val (assignCut (.display P'))| ≤ cutWeight a g 1 12 * a ^ 10 :=
    eval_clearedAssignPoly_std_approx hn hg hH hnn hsum ha hp happrox (d := 24) (e := 1)
      (l := 12) (by omega) (by omega) (by omega) (id := .display P')
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  have haO : |(clearedAssignPoly (idxCutScaleOMT 0) (.oneOpp x opp sIdx)).eval y -
      cutWeight a g 1 12 * val (assignCut (.oneOpp x opp sIdx))| ≤ cutWeight a g 1 12 * a ^ 10 :=
    eval_clearedAssignPoly_omt_approx hn hg hH hnn hsum ha hp happrox (w := 0) (e := 1)
      (l := 12) (by omega) (by omega) (by omega) (id := .oneOpp x opp sIdx)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  have hsumPW : (PolyList.sum ((properSubsetsZ3List sIdx).map (twoPWSPowPoly 5))).eval y =
      2 * (s ^ 5 * ∑ u ∈ properSubsetsZ3 sIdx, pairWeightZ s u) := by
    rw [eval_sum, List.map_map, sum_properSubsetsZ3List]
    have hpt : ∀ u : ZMod 3, (twoPWSPowPoly 5 u).eval y = 2 * s ^ 5 * pairWeightZ s u := fun u => by
      have h := eval_twoPWSPowPoly_exact (g := g) (H := H) (pairConn μ) (d := 5)
        (by omega) (by omega) u
      dsimp only at h; rwa [← hs] at h
    simp only [Function.comp_def, hpt, ← mul_sum]; ring
  refine ⟨12, 2, 4, by omega, by omega, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [eval_sub, eval_smul, eval_mul, eval_sVar, Int.cast_ofNat, Int.cast_natCast,
    hsumPW]
  rw [← mul_assoc (lagrangeFact54 : ℝ), hrhs.2.1]
  rw [show 2 * ((clearedAssignPoly (idxCutScale 24) (.display P')).eval y -
          (clearedAssignPoly (idxCutScaleOMT 0) (.oneOpp x opp sIdx)).eval y) -
        cutWeight a g 1 12 * (2 * (s ^ 5 * ∑ u ∈ properSubsetsZ3 sIdx, pairWeightZ s u)) -
        2 * (cutWeight a g 1 12 * ((val (displayCut P') -
          val (oneOppCut x P' (properSubsetsZ3 sIdx))) -
          s ^ 5 * ∑ u ∈ properSubsetsZ3 sIdx, pairWeightZ s u)) =
      2 * (((clearedAssignPoly (idxCutScale 24) (.display P')).eval y -
          cutWeight a g 1 12 * val (assignCut (.display P'))) -
        ((clearedAssignPoly (idxCutScaleOMT 0) (.oneOpp x opp sIdx)).eval y -
          cutWeight a g 1 12 * val (assignCut (.oneOpp x opp sIdx)))) by
        dsimp only [assignCut]; ring]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hdiff := (abs_sub
    ((clearedAssignPoly (idxCutScale 24) (.display P')).eval y -
      cutWeight a g 1 12 * val (assignCut (.display P')))
    ((clearedAssignPoly (idxCutScaleOMT 0) (.oneOpp x opp sIdx)).eval y -
      cutWeight a g 1 12 * val (assignCut (.oneOpp x opp sIdx)))).trans
    (by linarith only [haD, haO] : _ ≤ 2 * (cutWeight a g 1 12 * a ^ 10))
  linarith only [hdiff]

include hs in
/-- Cleared-row comparison for the `tieReport` test. -/
theorem residual_tieReport (x : Port18) :
    let y := exactScalarEnv g H (pairConn μ)
    CutResidual a g 1 ((PolyList.sub (clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 0 0)
        (PolyList.smul (lagrangeFact54 : ℤ) (PolyList.mul (sVar (idxRHSBase 2)) (sVar (idxSPow
          12))))).eval y)
      (brU val x 0 {0} - s ^ 10 * s ^ 2) := by
  intro y
  have hrhs := eval_rhs_base (g := g) (H := H) (base := pairConn μ) ha
  have hsp : ∀ j, 1 ≤ j → j ≤ 17 → y (scalarVar (idxSPow j)) = s ^ j :=
    fun _ => scalar_power_eq hs
  have happ := eval_clearedBrU_approx hn hg hH hnn hsum ha hp happrox x 0 0 {0} ∅
    (by decide) (.inl (by decide))
  refine ⟨6, 1, 2, by omega, by omega, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [eval_sub, eval_smul, eval_mul, eval_sVar, Int.cast_natCast, one_mul,
    hsp 12 (by omega) (by omega)]
  rw [← mul_assoc (lagrangeFact54 : ℝ), hrhs.2.2.1]
  rw [show (clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 0 0).eval y -
        cutWeight a g 1 6 * s ^ 12 -
        cutWeight a g 1 6 * (brU val x 0 {0} - s ^ 10 * s ^ 2) =
      (clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 0 0).eval y -
        cutWeight a g 1 6 * (cutMr val (opponents x.1).1 (opponents x.1).2 0 -
          cutKr val x 0 {0} ∅) by unfold brU; ring]
  exact happ

/-- Cleared-row comparison for the `tieMismatch` test. -/
theorem residual_tieMismatch (x : Port18) :
    let y := exactScalarEnv g H (pairConn μ)
    CutResidual a g 1 ((PolyList.sub (((clearedAssignPoly (idxCutScaleOMT 1) (.twoOpp x 0)) ++
      (clearedAssignPoly (idxCutScaleOMT 1) (.twoOpp x 1))))
        (PolyList.smul 2 (clearedAssignPoly (idxCutScaleOMT 1) (.twoOpp x 2)))).eval y)
      (brU val x 0 {0} + brV val x 0 {0} - 2 * brUV val x 0 {0} {0}) := by
  intro y
  have h0 := eval_clearedAssignPoly_omt_approx hn hg hH hnn hsum ha hp happrox (w := 1) (e := 1)
    (l := 6) (by omega) (by omega) (by omega) (id := .twoOpp x 0)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  have h1 := eval_clearedAssignPoly_omt_approx hn hg hH hnn hsum ha hp happrox (w := 1) (e := 1)
    (l := 6) (by omega) (by omega) (by omega) (id := .twoOpp x 1)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  have h2 := eval_clearedAssignPoly_omt_approx hn hg hH hnn hsum ha hp happrox (w := 1) (e := 1)
    (l := 6) (by omega) (by omega) (by omega) (id := .twoOpp x 2)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  have hk0 : val (assignCut (.twoOpp x 0)) = cutKr val x 0 {0} ∅ := by
    dsimp only [assignCut, cutKr]; simp [twoOppQueries]
  have hk1 : val (assignCut (.twoOpp x 1)) = cutKr val x 0 ∅ {0} := by
    dsimp only [assignCut, cutKr]; simp [twoOppQueries]
  have hk2 : val (assignCut (.twoOpp x 2)) = cutKr val x 0 {0} {0} := by
    dsimp only [assignCut, cutKr]; simp [twoOppQueries]
  rw [hk0] at h0; rw [hk1] at h1; rw [hk2] at h2
  refine ⟨6, 1, 4, by omega, by omega, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [eval_sub, eval_append, eval_smul, Int.cast_ofNat, one_mul]
  rw [show (clearedAssignPoly (idxCutScaleOMT 1) (.twoOpp x 0)).eval y +
        (clearedAssignPoly (idxCutScaleOMT 1) (.twoOpp x 1)).eval y -
        2 * (clearedAssignPoly (idxCutScaleOMT 1) (.twoOpp x 2)).eval y -
        cutWeight a g 1 6 * (brU val x 0 {0} + brV val x 0 {0} -
          2 * brUV val x 0 {0} {0}) =
      (((clearedAssignPoly (idxCutScaleOMT 1) (.twoOpp x 0)).eval y -
          cutWeight a g 1 6 * cutKr val x 0 {0} ∅) +
        ((clearedAssignPoly (idxCutScaleOMT 1) (.twoOpp x 1)).eval y -
          cutWeight a g 1 6 * cutKr val x 0 ∅ {0})) -
      2 * ((clearedAssignPoly (idxCutScaleOMT 1) (.twoOpp x 2)).eval y -
          cutWeight a g 1 6 * cutKr val x 0 {0} {0}) by
    unfold brU brV brUV; ring]
  have t1 := abs_add_le ((clearedAssignPoly (idxCutScaleOMT 1) (.twoOpp x 0)).eval y -
      cutWeight a g 1 6 * cutKr val x 0 {0} ∅)
    ((clearedAssignPoly (idxCutScaleOMT 1) (.twoOpp x 1)).eval y -
      cutWeight a g 1 6 * cutKr val x 0 ∅ {0})
  have t2 : |2 * ((clearedAssignPoly (idxCutScaleOMT 1) (.twoOpp x 2)).eval y -
      cutWeight a g 1 6 * cutKr val x 0 {0} {0})| ≤ 2 * (cutWeight a g 1 6 * a ^ 10) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  exact (abs_sub _ _).trans (by linarith only [t1, t2, h0, h1])

end

end Percolation.SiteMain
