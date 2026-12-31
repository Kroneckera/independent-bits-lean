/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.RowBounds.Core

/-!
# Parameter bounds and pair tests for the two-star probes

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws
open PosetLaws.PolyList (eval_append eval_const eval_mul eval_sub)
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

private lemma mem_starExtList_of_mem {n : ℕ} (hn : siteMainOverhead ≤ n) {r : ℝ}
    {v : Fin n} (hv : v ∈ (siteMainStarData n hn r).extSet) : v.val ∈ starExtList := by
  unfold StarData.extSet siteMainStarData StarData.c StarData.d at hv
  simp only [mem_union, mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at hv
  unfold starExtList
  simp only [List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  rcases hv with hlt | hEq | hEq
  · exact .inl hlt
  · exact .inr (.inl (congrArg Fin.val hEq))
  · exact .inr (.inr (congrArg Fin.val hEq))

private lemma mem_starNonMonList_of_mem {n : ℕ} (hn : siteMainOverhead ≤ n) {r : ℝ}
    {v : Fin n} (hv : v ∈ (siteMainStarData n hn r).nonMonSet) : v.val ∈ starNonMonList := by
  unfold StarData.nonMonSet StarData.probeL at hv
  simp only [mem_union, mem_image, mem_univ, true_and, mem_singleton] at hv
  unfold starNonMonList
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_singleton]
  rcases hv with (((((((((hv | ⟨j, rfl⟩) | rfl) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) |
      ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨a, rfl⟩) | ⟨b, rfl⟩
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl
      (mem_starExtList_of_mem hn hv))))))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨j, rfl⟩)))))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr rfl))))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨j, rfl⟩)))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨j, rfl⟩))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inr ⟨j, rfl⟩)))))
  · exact .inl (.inl (.inl (.inl (.inr ⟨j, rfl⟩))))
  · exact .inl (.inl (.inl (.inr ⟨j, rfl⟩)))
  · exact .inl (.inl (.inr ⟨j, rfl⟩))
  · exact .inl (.inr ⟨a, rfl⟩)
  · exact .inr ⟨b, rfl⟩

private lemma lt_scalarBase_of_mem_starExtList {v : ℕ} (hv : v ∈ starExtList) :
    v < scalarBase := by
  unfold starExtList at hv
  simp only [List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with h | rfl | rfl
  · have := scalarBase_ge_coreCount; unfold siteMainCoreCount at this; omega
  · exact starSlotIdx_lt_scalarBase _
  · exact starSlotIdx_lt_scalarBase _

private lemma lt_scalarBase_of_mem_starNonMonList {v : ℕ} (hv : v ∈ starNonMonList) :
    v < scalarBase := by
  unfold starNonMonList at hv
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_singleton] at hv
  rcases hv with (((((((((h | ⟨j, rfl⟩) | rfl) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) |
      ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨a, rfl⟩) | ⟨b, rfl⟩
  · exact lt_scalarBase_of_mem_starExtList h
  all_goals exact starSlotIdx_lt_scalarBase _

/-! ### Unpacking `fixedStarRows` -/

private lemma eval_star_conn {n : ℕ} (hn : siteMainOverhead ≤ n)
    {μ : Setoid (Fin n) → ℝ} (hsum : ∑ π, μ π = 1) (g : ℕ) (H : ℤ)
    ⦃i j : ℕ⦄ (hi : i < scalarBase) (hj : j < scalarBase) :
    (connPoly i j).eval (exactScalarEnv g H (pairConn μ)) =
      connProb μ ⟨i, hi.trans (by have := scalarBase_add_leaves_lt_overhead; omega)⟩
        ⟨j, hj.trans (by have := scalarBase_add_leaves_lt_overhead; omega)⟩ :=
  eval_connPoly_exactScalarEnv hsum _ _ (by unfold scalarRoot; omega)
    (by unfold scalarRoot; omega)

-- The monitor, calibration and arm rows differ only in their scale and error exponent.
private lemma star_scale_bound {g : ℕ} {H : ℤ} (x : ℕ × ℕ → ℝ) {a : ℝ}
    (ha : a = exactA g H (x (scalarVar idxS)) (x (scalarVar idxX))) (ha₀ : 0 < a)
    (i k : ℕ) (hi : i < 8) (hs : aTargetExp ⟨i + 5, by omega⟩ + 400000 * k = siteMainM)
    ⦃d : ℝ⦄ (hd : |exactScalarEnv g H x (scalarVar (idxScaleE i)) * d| ≤
      exactScalarEnv g H x (scalarVar idxW) / 500) : |d| ≤ (a ^ 400000) ^ k := by
  have hi' : idxScaleE i < siteMainUsedScalars := by unfold idxScaleE siteMainUsedScalars; omega
  have hpos : 0 < exactScalarEnv g H x (scalarVar (idxScaleE i)) := by
    rw [exactScalarEnv_scalarVar g H x hi', exactScalarVal_idxScaleE g H _ _ hi, ← ha]
    exact mul_pos (pow_pos (sq_pos_of_pos ha₀) g) (pow_pos ha₀ _)
  have hW : exactScalarEnv g H x (scalarVar idxW) =
      exactScalarEnv g H x (scalarVar (idxScaleE i)) * a ^ (400000 * k) := by
    rw [exactScalarEnv_scalarVar g H x (by unfold idxW siteMainUsedScalars; omega),
      exactScalarEnv_scalarVar g H x hi', ha]
    exact exactScalarVal_idxW_eq_scaleE_mul hi hs
  rw [hW, pow_mul] at hd
  exact (abs_le_of_mul_le_div_500 hpos hd).trans
    (div_500_le (pow_nonneg (pow_nonneg ha₀.le _) _))

private lemma star_monitor_bounds {n g : ℕ} (hn : siteMainOverhead ≤ n)
    {H : ℤ} {μ : Setoid (Fin n) → ℝ} (hsum : ∑ π, μ π = 1)
    {a s : ℝ} (ha : a = exactA g H (pairConn μ (scalarVar idxS)) (pairConn μ (scalarVar idxX)))
    (hp : RulerParams a s)
    (hrows : ∀ R ∈ fixedStarRows,
      |R.eval (exactScalarEnv g H (pairConn μ))| ≤
        exactScalarEnv g H (pairConn μ) (scalarVar idxW) / 500) :
    let sd := siteMainStarData n hn (a ^ 2000)
    (∀ i : Fin (2 * siteMainArms),
    StarData.MonitorResAt μ (sd.halfB i) (sd.halfA i) (sd.halfZ i) ((a ^ 400000) ^ 60) ((a ^ 400000)
      ^ 120) sd.nonMonSet) ∧
    (StarData.MonitorResAt μ sd.U (sd.AM ⟨0, by unfold siteMainArms; omega⟩) sd.w ((a ^ 400000) ^
      60) ((a ^ 400000) ^ 120) sd.nonMonSet) ∧
    (∀ t : Fin siteMainTagsPerSide, StarData.MonitorResAt μ (sd.tagL t) sd.c (sd.monL t) ((a ^
      400000) ^ 60) ((a ^ 400000) ^ 120) sd.nonMonSet) ∧
    (∀ b : Fin siteMainTagsPerSide, StarData.MonitorResAt μ (sd.tagR b) sd.d (sd.monR b) ((a ^
      400000) ^ 60) ((a ^ 400000) ^ 120) sd.nonMonSet) := by
  intro sd
  have hconn_lt := eval_star_conn hn hsum g H
  set y := exactScalarEnv g H (pairConn μ)
  set s0 := pairConn μ (scalarVar idxS); set x0 := pairConn μ (scalarVar idxX)
  have hy_idx : ∀ k < siteMainUsedScalars, y (scalarVar k) = exactScalarVal g H s0 x0 k :=
    fun k hk => exactScalarEnv_scalarVar g H (pairConn μ) hk
  have hdiv7 := star_scale_bound (pairConn μ) ha hp.a_pos 7 120 (by omega)
    (by have := siteMainM_ge_48M; dsimp [aTargetExp]; omega)
  have hsig : y (scalarVar idxSigStar) = (a ^ 400000) ^ 60 := by
    rw [hy_idx _ (by unfold idxSigStar idxAExp idxAExpStep siteMainUsedScalars; omega),
      exactScalarVal_idxSigStar, ha, ← pow_mul]
  have hslot_lt := starSlotIdx_lt_scalarBase
  have hB_idx : ∀ i : Fin (2 * siteMainArms), (sd.halfB i).val = starHalfBIdx i := fun i => by
    unfold sd StarData.halfB StarData.BM StarData.BH starHalfBIdx siteMainStarData
    split_ifs <;> rfl
  have hA_idx : ∀ i : Fin (2 * siteMainArms), (sd.halfA i).val = starHalfAIdx i := fun i => by
    unfold sd StarData.halfA StarData.AM StarData.AH starHalfAIdx siteMainStarData
    split_ifs <;> rfl
  have hZ_idx : ∀ i : Fin (2 * siteMainArms), (sd.halfZ i).val = starHalfZIdx i := fun i => by
    unfold sd StarData.halfZ StarData.zM StarData.zH starHalfZIdx siteMainStarData
    split_ifs <;> rfl
  have hmon_pack : ∀ (B A z : Fin n), B.val < scalarBase → A.val < scalarBase → z.val < scalarBase →
      (∀ R ∈ monitorRows (idxScaleE 7) idxSigStar B.val A.val z.val starNonMonList,
        R ∈ fixedStarRows) →
      StarData.MonitorResAt μ B A z ((a ^ 400000) ^ 60) ((a ^ 400000) ^ 120) sd.nonMonSet := by
    intro B A z hBlt hAlt hZlt hsub
    refine ⟨?_, ?_, fun v hv hvA hvB => ?_⟩
    · have hr := hrows _ (hsub (PolyList.mul (sVar (idxScaleE 7))
          (PolyList.sub (connPoly z.val B.val) (sVar idxSigStar))) (by simp [monitorRows]))
      simp only [eval_mul, eval_sub, eval_sVar, hconn_lt hZlt hBlt, hsig] at hr
      exact hdiv7 hr
    · have hr := hrows _ (hsub (PolyList.mul (sVar (idxScaleE 7))
          (PolyList.sub (connPoly z.val A.val) (sVar idxSigStar))) (by simp [monitorRows]))
      simp only [eval_mul, eval_sub, eval_sVar, hconn_lt hZlt hAlt, hsig] at hr
      exact hdiv7 hr
    · have hneB : v.val ≠ B.val := fun h => hvB (Fin.ext h)
      have hneA : v.val ≠ A.val := fun h => hvA (Fin.ext h)
      have hmem : PolyList.mul (sVar (idxScaleE 7))
          (PolyList.sub (connPoly z.val v.val) (PolyList.mul (sVar idxSigStar) (connPoly
            A.val v.val))) ∈
          monitorRows (idxScaleE 7) idxSigStar B.val A.val z.val starNonMonList := by
        unfold monitorRows; simp only [List.mem_append]
        exact .inr (List.mem_map.2 ⟨v.val, List.mem_filter.2
          ⟨mem_starNonMonList_of_mem hn hv, by simp [hneB, hneA]⟩, rfl⟩)
      have hr := hrows _ (hsub _ hmem)
      have hvlt := lt_scalarBase_of_mem_starNonMonList (mem_starNonMonList_of_mem hn hv)
      simp only [eval_mul, eval_sub, eval_sVar, hconn_lt hZlt hvlt,
        hconn_lt hAlt hvlt, hsig] at hr
      exact hdiv7 hr
  have hB_lt : ∀ i, (sd.halfB i).val < scalarBase := fun i => by
    rw [hB_idx]; unfold starHalfBIdx; split_ifs <;> exact hslot_lt _
  have hA_lt : ∀ i, (sd.halfA i).val < scalarBase := fun i => by
    rw [hA_idx]; unfold starHalfAIdx; split_ifs <;> exact hslot_lt _
  have hZ_lt : ∀ i, (sd.halfZ i).val < scalarBase := fun i => by
    rw [hZ_idx]; unfold starHalfZIdx; split_ifs <;> exact hslot_lt _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    refine hmon_pack _ _ _ (hB_lt i) (hA_lt i) (hZ_lt i) fun R hR => ?_
    rw [hB_idx, hA_idx, hZ_idx] at hR
    unfold fixedStarRows fullTagRows; simp only [List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl
      (List.mem_flatMap.2 ⟨i, List.mem_finRange _, hR⟩)))))))))
  · refine hmon_pack _ _ _ (hslot_lt .switchU)
        (hslot_lt (.sockM ⟨0, by unfold siteMainArms; omega⟩)) (hslot_lt .switchW) fun R hR => ?_
    unfold fixedStarRows fullTagRows; simp only [List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr hR))))))))
  · intro a'
    refine hmon_pack _ _ _ (hslot_lt (.tagL a')) (hslot_lt .rootC) (hslot_lt (.monL a'))
      fun R hR => ?_
    unfold fixedStarRows fullTagRows; simp only [List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr
      (List.mem_flatMap.2 ⟨a', List.mem_finRange _, hR⟩))))))))
  · intro b'
    refine hmon_pack _ _ _ (hslot_lt (.tagR b')) (hslot_lt .rootD) (hslot_lt (.monR b'))
      fun R hR => ?_
    unfold fixedStarRows fullTagRows; simp only [List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl (.inl (.inr
      (List.mem_flatMap.2 ⟨b', List.mem_finRange _, hR⟩)))))))

private lemma star_calibration_bounds {n g : ℕ} (hn : siteMainOverhead ≤ n)
    {H : ℤ} {μ : Setoid (Fin n) → ℝ} (hsum : ∑ π, μ π = 1)
    {a s : ℝ} (ha : a = exactA g H (pairConn μ (scalarVar idxS)) (pairConn μ (scalarVar idxX)))
    (hp : RulerParams a s)
    (hrows : ∀ R ∈ fixedStarRows,
      |R.eval (exactScalarEnv g H (pairConn μ))| ≤
        exactScalarEnv g H (pairConn μ) (scalarVar idxW) / 500) :
    let sd := siteMainStarData n hn (a ^ 2000)
    (∀ i : Fin (2 * siteMainArms),
    |connProb μ (sd.halfB i) (sd.halfA i) - sd.halfRate i| ≤ (a ^ 400000) ^ 40 ∧
    |connProb μ (sd.halfB i) (sd.halfC i) - sd.halfRate i| ≤ (a ^ 400000) ^ 40 ∧
    |connProb μ (sd.halfA i) (sd.halfC i) - sd.halfRate i| ≤ (a ^ 400000) ^ 40 ∧
    |connProb μ sd.U (sd.halfA i) - (a ^ 400000) ^ 10| ≤ (a ^ 400000) ^ 40 ∧
    |connProb μ sd.U (sd.halfB i) - (a ^ 400000) ^ 10 * sd.halfRate i| ≤ (a ^ 400000) ^ 40) ∧
    (∀ i j : Fin (2 * siteMainArms), i < j →
    |connProb μ (sd.halfA i) (sd.halfA j) - connProb μ (sd.halfA i) (sd.halfB j) -
      connProb μ (sd.halfB i) (sd.halfA j) + connProb μ (sd.halfB i) (sd.halfB j) -
      (a ^ 400000) ^ 10 * (1 - sd.halfRate i) * (1 - sd.halfRate j)| ≤ (a ^ 400000) ^ 40) := by
  intro sd
  have hconn_lt := eval_star_conn hn hsum g H
  set y := exactScalarEnv g H (pairConn μ)
  set s0 := pairConn μ (scalarVar idxS); set x0 := pairConn μ (scalarVar idxX)
  have hy_idx : ∀ k < siteMainUsedScalars, y (scalarVar k) = exactScalarVal g H s0 x0 k :=
    fun k hk => exactScalarEnv_scalarVar g H (pairConn μ) hk
  have hdiv6 := star_scale_bound (pairConn μ) ha hp.a_pos 6 40 (by omega)
    (by have := siteMainM_ge_48M; dsimp [aTargetExp]; omega)
  have hq : y (scalarVar idxQStar) = (a ^ 400000) ^ 10 := by
    rw [hy_idx _ (by unfold idxQStar idxAExp idxAExpStep siteMainUsedScalars; omega),
      exactScalarVal_idxQStar, ha, ← pow_mul]
  have hscq : y (scalarVar idxScaleQStar) = y (scalarVar (idxScaleE 6)) * (a ^ 400000) ^ 10 := by
    rw [hy_idx _ (by unfold idxScaleQStar siteMainUsedScalars; omega),
      hy_idx _ (by unfold idxScaleE siteMainUsedScalars; omega),
      exactScalarVal_idxScaleQStar, ha, ← pow_mul]
  have hslot_lt := starSlotIdx_lt_scalarBase
  have hB_idx : ∀ i : Fin (2 * siteMainArms), (sd.halfB i).val = starHalfBIdx i := fun i => by
    unfold sd StarData.halfB StarData.BM StarData.BH starHalfBIdx siteMainStarData
    split_ifs <;> rfl
  have hA_idx : ∀ i : Fin (2 * siteMainArms), (sd.halfA i).val = starHalfAIdx i := fun i => by
    unfold sd StarData.halfA StarData.AM StarData.AH starHalfAIdx siteMainStarData
    split_ifs <;> rfl
  have hC_idx : ∀ i : Fin (2 * siteMainArms), (sd.halfC i).val = starHalfCIdx i := fun i => by
    unfold sd StarData.halfC StarData.CM StarData.CH starHalfCIdx siteMainStarData
    split_ifs <;> rfl
  have hB_lt : ∀ i, (sd.halfB i).val < scalarBase := fun i => by
    rw [hB_idx]; unfold starHalfBIdx; split_ifs <;> exact hslot_lt _
  have hA_lt : ∀ i, (sd.halfA i).val < scalarBase := fun i => by
    rw [hA_idx]; unfold starHalfAIdx; split_ifs <;> exact hslot_lt _
  have hC_lt : ∀ i, (sd.halfC i).val < scalarBase := fun i => by
    rw [hC_idx]; unfold starHalfCIdx; split_ifs <;> exact hslot_lt _
  refine ⟨?_, ?_⟩
  · intro i
    have hget : ∀ R ∈ [
        PolyList.mul (sVar (idxScaleE 6)) (PolyList.sub (connPoly (starHalfBIdx i) (starHalfAIdx i))
          (starHalfRatePoly i)),
        PolyList.mul (sVar (idxScaleE 6)) (PolyList.sub (connPoly (starHalfBIdx i) (starHalfCIdx i))
          (starHalfRatePoly i)),
        PolyList.mul (sVar (idxScaleE 6)) (PolyList.sub (connPoly (starHalfAIdx i) (starHalfCIdx i))
          (starHalfRatePoly i)),
        PolyList.mul (sVar (idxScaleE 6)) (PolyList.sub (connPoly (starSlotIdx .switchU)
          (starHalfAIdx i)) (sVar idxQStar)),
        PolyList.mul (sVar (idxScaleE 6)) (PolyList.sub (connPoly (starSlotIdx .switchU)
          (starHalfBIdx i))
          (PolyList.mul (sVar idxQStar) (starHalfRatePoly i))) ],
        |R.eval y| ≤ y (scalarVar idxW) / 500 := fun R hR =>
      hrows R (by
        unfold fixedStarRows fullTagRows; simp only [List.mem_append]
        exact .inl (.inl (.inl (.inl (.inl (.inr (List.mem_flatMap.2 ⟨i, List.mem_finRange _,
          hR⟩)))))))
    have hrate : (starHalfRatePoly i).eval y = sd.halfRate i := by
      have h := eval_starHalfRatePoly_exact (g := g) (H := H) hn (pairConn μ) i
      dsimp only at h; rw [← ha] at h; exact h
    have h1 := hget _ (.head _)
    have h2 := hget _ (.tail _ (.head _))
    have h3 := hget _ (.tail _ (.tail _ (.head _)))
    have h4 := hget _ (.tail _ (.tail _ (.tail _ (.head _))))
    have h5 := hget _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    simp only [eval_mul, eval_sub, eval_sVar, ← hB_idx, ← hA_idx, ← hC_idx,
      hconn_lt (hB_lt i) (hA_lt i), hconn_lt (hB_lt i) (hC_lt i), hconn_lt (hA_lt i) (hC_lt i),
      hconn_lt (hslot_lt .switchU) (hA_lt i), hconn_lt (hslot_lt .switchU) (hB_lt i),
      hrate, hq] at h1 h2 h3 h4 h5
    exact ⟨hdiv6 h1, hdiv6 h2, hdiv6 h3, hdiv6 h4, hdiv6 h5⟩
  · intro i j hij
    have hmem : PolyList.sub (PolyList.mul (sVar (idxScaleE 6))
          (((PolyList.sub (PolyList.sub (connPoly (starHalfAIdx i) (starHalfAIdx j))
            (connPoly (starHalfAIdx i) (starHalfBIdx j)))
            (connPoly (starHalfBIdx i) (starHalfAIdx j))) ++ (connPoly (starHalfBIdx i)
              (starHalfBIdx j)))))
        (PolyList.mul (PolyList.mul (sVar idxScaleQStar) (PolyList.sub (PolyList.const 1)
          (starHalfRatePoly i)))
          (PolyList.sub (PolyList.const 1) (starHalfRatePoly j))) ∈ fixedStarRows := by
      unfold fixedStarRows fullTagRows; simp only [List.mem_append]
      exact .inl (.inl (.inl (.inl (.inr (List.mem_flatMap.2 ⟨i, List.mem_finRange _,
        List.mem_map.2 ⟨j, List.mem_filter.2 ⟨List.mem_finRange _, by simp [hij]⟩, rfl⟩⟩)))))
    have hr := hrows _ hmem
    have hri : (starHalfRatePoly i).eval y = sd.halfRate i := by
      have h := eval_starHalfRatePoly_exact (g := g) (H := H) hn (pairConn μ) i
      dsimp only at h; rw [← ha] at h; exact h
    have hrj : (starHalfRatePoly j).eval y = sd.halfRate j := by
      have h := eval_starHalfRatePoly_exact (g := g) (H := H) hn (pairConn μ) j
      dsimp only at h; rw [← ha] at h; exact h
    simp only [eval_sub, eval_mul, eval_append, eval_const, eval_sVar, Int.cast_one,
      ← hB_idx, ← hA_idx, hconn_lt (hA_lt i) (hA_lt j), hconn_lt (hA_lt i) (hB_lt j),
      hconn_lt (hB_lt i) (hA_lt j), hconn_lt (hB_lt i) (hB_lt j), hri, hrj, hscq] at hr
    rw [alt_factor_alg] at hr
    exact hdiv6 hr

private lemma star_arm_bounds {n g : ℕ} (hn : siteMainOverhead ≤ n)
    {H : ℤ} {μ : Setoid (Fin n) → ℝ} (hsum : ∑ π, μ π = 1)
    {a s : ℝ} (ha : a = exactA g H (pairConn μ (scalarVar idxS)) (pairConn μ (scalarVar idxX)))
    (hp : RulerParams a s)
    (hrows : ∀ R ∈ fixedStarRows,
      |R.eval (exactScalarEnv g H (pairConn μ))| ≤
        exactScalarEnv g H (pairConn μ) (scalarVar idxW) / 500) :
    let sd := siteMainStarData n hn (a ^ 2000)
    (∀ j : Fin siteMainArms,
    |connProb μ (sd.BM j) (sd.armRoot j) - (sd.arm j).rateX| ≤ (a ^ 400000) ^ 6 ∧
    |connProb μ (sd.BM j) (sd.u j) - (sd.arm j).rateX| ≤ (a ^ 400000) ^ 6 ∧
    |connProb μ (sd.BH j) (sd.arm j).endpt - (sd.arm j).rateY| ≤ (a ^ 400000) ^ 6 ∧
    |connProb μ (sd.BH j) (sd.u j) - (sd.arm j).rateY| ≤ (a ^ 400000) ^ 6 ∧
    (∀ v ∈ sd.extSet,
      |(1 - (sd.arm j).rateX) * (connProb μ (sd.u j) v - connProb μ (sd.BH j) v) -
        (sd.arm j).rateX * (1 - (sd.arm j).rateY) *
          (connProb μ (sd.armRoot j) v - connProb μ (sd.BM j) v)| ≤ (a ^ 400000) ^ 6 ∧
      |(1 - (sd.arm j).rateY) * (connProb μ (sd.u j) v - connProb μ (sd.BM j) v) -
        (sd.arm j).rateY * (1 - (sd.arm j).rateX) *
          (connProb μ (sd.arm j).endpt v - connProb μ (sd.BH j) v)| ≤ (a ^ 400000) ^ 6)) := by
  intro sd
  have hconn_lt := eval_star_conn hn hsum g H
  set y := exactScalarEnv g H (pairConn μ)
  set s0 := pairConn μ (scalarVar idxS); set x0 := pairConn μ (scalarVar idxX)
  have hy_idx : ∀ k < siteMainUsedScalars, y (scalarVar k) = exactScalarVal g H s0 x0 k :=
    fun k hk => exactScalarEnv_scalarVar g H (pairConn μ) hk
  have hdiv5 := star_scale_bound (pairConn μ) ha hp.a_pos 5 6 (by omega)
    (by have := siteMainM_ge_48M; dsimp [aTargetExp]; omega)
  have hr_val : y (scalarVar idxR) = a ^ 2000 := by
    rw [hy_idx _ (by unfold idxR idxAExp idxAExpStep siteMainUsedScalars; omega),
      exactScalarVal_idxR, ha]
  have h1mr : y (scalarVar (idxOneMinusRPow 0)) = 1 - a ^ 2000 := by
    rw [hy_idx _ (by unfold idxOneMinusRPow siteMainUsedScalars; omega),
      exactScalarVal_idxOneMinusRPow g H s0 x0 (k := 0) (by omega), ha, pow_one]
  have hslot_lt := starSlotIdx_lt_scalarBase
  have hroot_idx : ∀ j : Fin siteMainArms, (sd.armRoot j).val = starArmRootIdx j := fun j => by
    unfold sd StarData.armRoot StarData.c StarData.d starArmRootIdx siteMainStarData
    split_ifs <;> rfl
  have hend_idx : ∀ j : Fin siteMainArms, (sd.arm j).endpt.val = starArmEndptIdx j := fun _ => rfl
  intro j
  have hyj : (starArmRateYPoly j).eval y = (sd.arm j).rateY := by
    have h := eval_starArmRateYPoly_exact (g := g) (H := H) hn (pairConn μ) j
    dsimp only at h; rw [← ha] at h; exact h
  have hrt_lt : (sd.armRoot j).val < scalarBase := by
    rw [hroot_idx]; unfold starArmRootIdx; split_ifs <;> exact hslot_lt _
  have hep_lt : (sd.arm j).endpt.val < scalarBase := by
    have h1 : armEndptIdx (decodeArm j).2.1 (decodeArm j).2.2 < 36 :=
      armEndptIdx_lt_36 _ _
    have h2 := scalarBase_ge_coreCount; unfold siteMainCoreCount at h2
    change armEndptIdx (decodeArm j).2.1 (decodeArm j).2.2 < scalarBase; omega
  have hget : ∀ R, (R ∈ [
      PolyList.mul (sVar (idxScaleE 5)) (PolyList.sub (connPoly (starSlotIdx (.markM j))
        (starArmRootIdx j)) (sVar idxR)),
      PolyList.mul (sVar (idxScaleE 5)) (PolyList.sub (connPoly (starSlotIdx (.markM j))
        (starSlotIdx (.mid j))) (sVar idxR)),
      PolyList.mul (sVar (idxScaleE 5)) (PolyList.sub (connPoly (starSlotIdx (.markH j))
        (starArmEndptIdx j)) (starArmRateYPoly j)),
      PolyList.mul (sVar (idxScaleE 5)) (PolyList.sub (connPoly (starSlotIdx (.markH j))
        (starSlotIdx (.mid j))) (starArmRateYPoly j)) ] ∨
    R ∈ starExtList.flatMap fun v =>
      [ PolyList.mul (sVar (idxScaleE 5))
          (PolyList.sub (PolyList.mul (sVar (idxOneMinusRPow 0))
              (PolyList.sub (connPoly (starSlotIdx (.mid j)) v) (connPoly (starSlotIdx
                (.markH j)) v)))
            (PolyList.mul (PolyList.mul (sVar idxR) (PolyList.sub (PolyList.const 1)
              (starArmRateYPoly j)))
              (PolyList.sub (connPoly (starArmRootIdx j) v) (connPoly (starSlotIdx
                (.markM j)) v)))),
        PolyList.mul (sVar (idxScaleE 5))
          (PolyList.sub (PolyList.mul (PolyList.sub (PolyList.const 1) (starArmRateYPoly j))
              (PolyList.sub (connPoly (starSlotIdx (.mid j)) v) (connPoly (starSlotIdx
                (.markM j)) v)))
            (PolyList.mul (PolyList.mul (starArmRateYPoly j) (sVar (idxOneMinusRPow 0)))
              (PolyList.sub (connPoly (starArmEndptIdx j) v) (connPoly (starSlotIdx (.markH
                j)) v)))) ]) →
    |R.eval y| ≤ y (scalarVar idxW) / 500 := fun R hR =>
    hrows R (by
      unfold fixedStarRows fullTagRows; simp only [List.mem_append]
      exact .inl (.inl (.inl (.inr (List.mem_flatMap.2 ⟨j, List.mem_finRange _,
        List.mem_append.2 hR⟩)))))
  have h1 := hget _ (.inl (.head _))
  have h2 := hget _ (.inl (.tail _ (.head _)))
  have h3 := hget _ (.inl (.tail _ (.tail _ (.head _))))
  have h4 := hget _ (.inl (.tail _ (.tail _ (.tail _ (.head _)))))
  simp only [eval_mul, eval_sub, eval_sVar, ← hroot_idx, ← hend_idx,
    hconn_lt (hslot_lt (.markM j)) hrt_lt, hconn_lt (hslot_lt (.markM j)) (hslot_lt (.mid j)),
    hconn_lt (hslot_lt (.markH j)) hep_lt, hconn_lt (hslot_lt (.markH j)) (hslot_lt (.mid j)),
    hr_val, hyj] at h1 h2 h3 h4
  refine ⟨hdiv5 h1, hdiv5 h2, hdiv5 h3, hdiv5 h4, fun v hv => ?_⟩
  have hv_mem := mem_starExtList_of_mem hn hv
  have hv_lt := lt_scalarBase_of_mem_starExtList hv_mem
  have ha1 := hget _ (.inr (List.mem_flatMap.2 ⟨v.val, hv_mem, .head _⟩))
  have ha2 := hget _ (.inr (List.mem_flatMap.2 ⟨v.val, hv_mem, .tail _ (.head _)⟩))
  simp only [eval_mul, eval_sub, eval_const, eval_sVar, Int.cast_one, ← hroot_idx, ← hend_idx,
    hconn_lt (hslot_lt (.mid j)) hv_lt, hconn_lt (hslot_lt (.markH j)) hv_lt,
    hconn_lt hrt_lt hv_lt, hconn_lt (hslot_lt (.markM j)) hv_lt,
    hconn_lt hep_lt hv_lt, hr_val, h1mr, hyj] at ha1 ha2
  exact ⟨hdiv5 ha1, hdiv5 ha2⟩

private lemma star_tag_bounds {n g : ℕ} (hn : siteMainOverhead ≤ n)
    {H : ℤ} {μ : Setoid (Fin n) → ℝ} (hsum : ∑ π, μ π = 1)
    {a s : ℝ} (ha : a = exactA g H (pairConn μ (scalarVar idxS)) (pairConn μ (scalarVar idxX)))
    (hp : RulerParams a s)
    (hrows : ∀ R ∈ fixedStarRows,
      |R.eval (exactScalarEnv g H (pairConn μ))| ≤
        exactScalarEnv g H (pairConn μ) (scalarVar idxW) / 500) :
    let sd := siteMainStarData n hn (a ^ 2000)
    (∀ t : Fin siteMainTagsPerSide,
    |connProb μ (sd.tagL t) sd.c - (1 - ∏ j ∈ sd.setL t, (1 - (sd.arm j).rateX))| ≤
      (a ^ 400000) ^ 6 ∧
    ∀ j ∈ sd.setL t, |connProb μ (sd.tagL t) (sd.BM j) - (sd.arm j).rateX| ≤ (a ^ 400000) ^ 6) ∧
    (∀ b : Fin siteMainTagsPerSide,
    |connProb μ (sd.tagR b) sd.d - (1 - ∏ j ∈ sd.setR b, (1 - (sd.arm j).rateX))| ≤
      (a ^ 400000) ^ 6 ∧
    ∀ j ∈ sd.setR b, |connProb μ (sd.tagR b) (sd.BM j) - (sd.arm j).rateX| ≤ (a ^ 400000) ^ 6) ∧
    (∀ v ∈ sd.extSet, v ≠ sd.c →
    |connProb μ sd.c v - connProb μ (sd.tagL sd.fullL) v| ≤ (a ^ 400000) ^ 6) ∧
    (∀ v ∈ sd.extSet, v ≠ sd.d →
    |connProb μ sd.d v - connProb μ (sd.tagR sd.fullR) v| ≤ (a ^ 400000) ^ 6) := by
  intro sd
  have hconn_lt := eval_star_conn hn hsum g H
  set y := exactScalarEnv g H (pairConn μ)
  set s0 := pairConn μ (scalarVar idxS); set x0 := pairConn μ (scalarVar idxX)
  have hy_idx : ∀ k < siteMainUsedScalars, y (scalarVar k) = exactScalarVal g H s0 x0 k :=
    fun k hk => exactScalarEnv_scalarVar g H (pairConn μ) hk
  have hdiv5 := star_scale_bound (pairConn μ) ha hp.a_pos 5 6 (by omega)
    (by have := siteMainM_ge_48M; dsimp [aTargetExp]; omega)
  have hr_val : y (scalarVar idxR) = a ^ 2000 := by
    rw [hy_idx _ (by unfold idxR idxAExp idxAExpStep siteMainUsedScalars; omega),
      exactScalarVal_idxR, ha]
  have hslot_lt := starSlotIdx_lt_scalarBase
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a'
    refine ⟨?_, fun j hj => ?_⟩
    · have hmem : PolyList.mul (sVar (idxScaleE 5))
          (PolyList.sub (connPoly (starSlotIdx (.tagL a')) (starSlotIdx .rootC))
            (PolyList.sub (PolyList.const 1) (sVar (tagLOMRIdx a')))) ∈ fixedStarRows := by
        unfold fixedStarRows fullTagRows; simp only [List.mem_append]
        exact .inl (.inl (.inr (List.mem_flatMap.2 ⟨a', List.mem_finRange _, .head _⟩)))
      have hr := hrows _ hmem
      have homr : y (scalarVar (tagLOMRIdx a')) =
          ∏ j ∈ sd.setL a', (1 - (sd.arm j).rateX) := by
        have h := eval_tagLOMRIdx_exact (g := g) (H := H) hn (pairConn μ) a'
        dsimp only at h; rw [← ha] at h; exact h
      simp only [eval_mul, eval_sub, eval_const, eval_sVar, Int.cast_one,
        hconn_lt (hslot_lt (.tagL a')) (hslot_lt .rootC), homr] at hr
      exact hdiv5 hr
    · have hdis : isDisabledArm false a' j = true := (mem_disabledArms_iff false a' j).1 hj
      have hmem : PolyList.mul (sVar (idxScaleE 5))
          (PolyList.sub (connPoly (starSlotIdx (.tagL a')) (starSlotIdx (.markM j))) (sVar idxR)) ∈
          fixedStarRows := by
        unfold fixedStarRows fullTagRows; simp only [List.mem_append]
        exact .inl (.inl (.inr (List.mem_flatMap.2 ⟨a', List.mem_finRange _,
          List.mem_cons_of_mem _ (List.mem_map.2 ⟨j, List.mem_filter.2
            ⟨List.mem_finRange _, hdis⟩, rfl⟩)⟩)))
      have hr := hrows _ hmem
      simp only [eval_mul, eval_sub, eval_sVar,
        hconn_lt (hslot_lt (.tagL a')) (hslot_lt (.markM j)), hr_val] at hr
      exact hdiv5 hr
  · intro b'
    refine ⟨?_, fun j hj => ?_⟩
    · have hmem : PolyList.mul (sVar (idxScaleE 5))
          (PolyList.sub (connPoly (starSlotIdx (.tagR b')) (starSlotIdx .rootD))
            (PolyList.sub (PolyList.const 1) (sVar (tagROMRIdx b')))) ∈ fixedStarRows := by
        unfold fixedStarRows fullTagRows; simp only [List.mem_append]
        exact .inl (.inr (List.mem_flatMap.2 ⟨b', List.mem_finRange _, .head _⟩))
      have hr := hrows _ hmem
      have homr : y (scalarVar (tagROMRIdx b')) =
          ∏ j ∈ sd.setR b', (1 - (sd.arm j).rateX) := by
        have h := eval_tagROMRIdx_exact (g := g) (H := H) hn (pairConn μ) b'
        dsimp only at h; rw [← ha] at h; exact h
      simp only [eval_mul, eval_sub, eval_const, eval_sVar, Int.cast_one,
        hconn_lt (hslot_lt (.tagR b')) (hslot_lt .rootD), homr] at hr
      exact hdiv5 hr
    · have hdis : isDisabledArm true b' j = true := (mem_disabledArms_iff true b' j).1 hj
      have hmem : PolyList.mul (sVar (idxScaleE 5))
          (PolyList.sub (connPoly (starSlotIdx (.tagR b')) (starSlotIdx (.markM j))) (sVar idxR)) ∈
          fixedStarRows := by
        unfold fixedStarRows fullTagRows; simp only [List.mem_append]
        exact .inl (.inr (List.mem_flatMap.2 ⟨b', List.mem_finRange _,
          List.mem_cons_of_mem _ (List.mem_map.2 ⟨j, List.mem_filter.2
            ⟨List.mem_finRange _, hdis⟩, rfl⟩)⟩))
      have hr := hrows _ hmem
      simp only [eval_mul, eval_sub, eval_sVar,
        hconn_lt (hslot_lt (.tagR b')) (hslot_lt (.markM j)), hr_val] at hr
      exact hdiv5 hr
  · intro v hv hvc
    have hne : v.val ≠ starSlotIdx .rootC := fun h => hvc (Fin.ext h)
    have hv_mem := mem_starExtList_of_mem hn hv
    have hv_lt := lt_scalarBase_of_mem_starExtList hv_mem
    have hmem : PolyList.mul (sVar (idxScaleE 5))
        (PolyList.sub (connPoly (starSlotIdx .rootC) v.val)
          (connPoly (starSlotIdx (.tagL fullTagIdx)) v.val)) ∈ fixedStarRows := by
      unfold fixedStarRows fullTagRows; simp only [List.mem_append]
      exact .inr (.inl (List.mem_map.2 ⟨v.val, List.mem_filter.2
        ⟨hv_mem, by simp [hne]⟩, rfl⟩))
    have hr := hrows _ hmem
    simp only [eval_mul, eval_sub, eval_sVar, hconn_lt (hslot_lt .rootC) hv_lt,
      hconn_lt (hslot_lt (.tagL fullTagIdx)) hv_lt] at hr
    exact hdiv5 hr
  · intro v hv hvd
    have hne : v.val ≠ starSlotIdx .rootD := fun h => hvd (Fin.ext h)
    have hv_mem := mem_starExtList_of_mem hn hv
    have hv_lt := lt_scalarBase_of_mem_starExtList hv_mem
    have hmem : PolyList.mul (sVar (idxScaleE 5))
        (PolyList.sub (connPoly (starSlotIdx .rootD) v.val)
          (connPoly (starSlotIdx (.tagR fullTagIdx)) v.val)) ∈ fixedStarRows := by
      unfold fixedStarRows fullTagRows; simp only [List.mem_append]
      exact .inr (.inr (List.mem_map.2 ⟨v.val, List.mem_filter.2
        ⟨hv_mem, by simp [hne]⟩, rfl⟩))
    have hr := hrows _ hmem
    simp only [eval_mul, eval_sub, eval_sVar, hconn_lt (hslot_lt .rootD) hv_lt,
      hconn_lt (hslot_lt (.tagR fullTagIdx)) hv_lt] at hr
    exact hdiv5 hr

/-- Extract `StarPairTests` (at `ε = a ^ 400000`) directly from `fixedStarRows` on `y`. -/
theorem starPairTests_of_row_bounds {n g : ℕ} (hn : siteMainOverhead ≤ n)
    {H : ℤ} {μ : Setoid (Fin n) → ℝ} (hsum : ∑ π, μ π = 1)
    {a s : ℝ} (ha : a = exactA g H (pairConn μ (scalarVar idxS)) (pairConn μ (scalarVar idxX)))
    (hp : RulerParams a s)
    (hrows : ∀ R ∈ fixedStarRows,
      |R.eval (exactScalarEnv g H (pairConn μ))| ≤
        exactScalarEnv g H (pairConn μ) (scalarVar idxW) / 500) :
    (siteMainStarData n hn (a ^ 2000)).StarPairTests (by unfold siteMainArms; omega) μ
      (a ^ 400000) := by
  obtain ⟨hhalf, hswitch, hleft, hright⟩ := star_monitor_bounds hn hsum ha hp hrows
  obtain ⟨htrip, halt⟩ := star_calibration_bounds hn hsum ha hp hrows
  obtain ⟨hl, hr, hfullL, hfullR⟩ := star_tag_bounds hn hsum ha hp hrows
  exact ⟨hhalf, hswitch, hleft, hright, htrip, halt, star_arm_bounds hn hsum ha hp hrows,
    hl, hr, hfullL, hfullR⟩

end Percolation.SiteMain
