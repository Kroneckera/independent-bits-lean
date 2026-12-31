/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.Complete.Scalars
public import Percolation.Undecidability.Pair.SiteMain.RowBounds.Exact

/-!
# Bounds on the monitor, calibration and arm rows of the probes

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws PosetLaws.Laws
open PosetLaws.PolyList (eval_append eval_const eval_mul eval_sub)
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### Row bounds for `fixedStarRows` from `cleanStars_realize_sharp` -/

private lemma abs_star_calibration_le {n b g K : ℕ}
    (hn : b + siteMainOverhead ≤ n) (thresh : Fin b → Fin (K + 1)) (hg : 1 ≤ g)
    {H : ℤ} (hH : 1 ≤ H) (hK : 1 ≤ K) {x c : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hp : RulerParams (exactA g H ((K : ℝ)⁻¹) x) ((K : ℝ)⁻¹))
    (hac : exactA g H ((K : ℝ)⁻¹) x ≤ c) :
    let hn_ov : siteMainOverhead ≤ n := by omega
    let a := exactA g H ((K : ℝ)⁻¹) x
    let sd := siteMainStarData n hn_ov (a ^ 2000)
    let hpS := starParams_siteMainStarData hn_ov hp
    let G' := cleanStarNet hpS.h_pos sd (baseNet hn thresh) baseEmb
    let f' := cleanStarEmb sd (baseEmb (K := K))
    let p' := cleanStarBias sd (baseBias g H K x) (a ^ 400000)
    let μ' := G'.termLaw f' p'
    ∀ R ∈ starTripleRows ++ starAlternatingRows,
      |R.eval (exactScalarEnv g H (pairConn μ'))| ≤
        c * exactScalarEnv g H (pairConn μ') (scalarVar idxW) := by
  intro hn_ov a sd hpS G' f' p' μ'
  let s : ℝ := (K : ℝ)⁻¹
  let ε : ℝ := a ^ 400000
  let G₀ := baseNet hn thresh
  let y := exactScalarEnv g H (pairConn μ')
  have hsum' : ∑ π, μ' π = 1 := G'.sum_termLaw_eq_one f' p'
  obtain ⟨_, hs_val, hx_val, _⟩ := scalar_exact_and_gates_zero hn thresh hg hH hK hx0 hx1 hp
  have hy_idx : ∀ k < siteMainUsedScalars, y (scalarVar k) = exactScalarVal g H s x k :=
    fun k hk => by
    dsimp only [y]; rw [exactScalarEnv_scalarVar g H (pairConn μ') hk, hs_val, hx_val]
  have hsc_nn : ∀ i < 8, 0 ≤ y (scalarVar (idxScaleE i)) := fun i hi => by
    rw [hy_idx _ (by unfold idxScaleE siteMainUsedScalars; omega),
      exactScalarVal_idxScaleE g H s x hi]
    exact mul_nonneg (pow_nonneg (sq_nonneg a) g) (pow_nonneg hp.a_pos.le _)
  have hW_e : ∀ i e : ℕ, (hi : i < 8) → aTargetExp ⟨i + 5, by omega⟩ + e = siteMainM →
      y (scalarVar idxW) = y (scalarVar (idxScaleE i)) * a ^ e := fun i e hi hsum_e => by
    rw [hy_idx idxW (by unfold idxW siteMainUsedScalars; omega),
      hy_idx (idxScaleE i) (by unfold idxScaleE siteMainUsedScalars; omega)]
    exact exactScalarVal_idxW_eq_scaleE_mul hi hsum_e
  have hW6 := hW_e 6 16000000 (by omega) (by have := siteMainM_ge_48M; dsimp [aTargetExp]; omega)
  have hq : y (scalarVar idxQStar) = ε ^ 10 := by
    rw [hy_idx _ (by unfold idxQStar idxAExp idxAExpStep siteMainUsedScalars; omega),
      exactScalarVal_idxQStar, ← pow_mul]
  have hscq : y (scalarVar idxScaleQStar) = y (scalarVar (idxScaleE 6)) * ε ^ 10 := by
    rw [hy_idx _ (by unfold idxScaleQStar siteMainUsedScalars; omega),
      hy_idx _ (by unfold idxScaleE siteMainUsedScalars; omega),
      exactScalarVal_idxScaleQStar, ← pow_mul]
  have heps0 : 0 < ε := pow_pos hp.a_pos 400000
  have heps_le_a : ε ≤ a :=
    (pow_le_pow_of_le_one hp.a_pos.le hp.a_lt_one.le (by omega : 1 ≤ 400000)).trans
      (by rw [pow_one])
  have heps_sm : ε ≤ 1 / 1000000 :=
    heps_le_a.trans (exactA_le_small hg hH ⟨hp.s_pos.le, hp.s_le_one⟩ ⟨hx0.le, hx1⟩)
  have htolCal : 4 * ((siteMainStarN : ℝ) * ε ^ 60) ≤ c * a ^ 16000000 := by
    have h1 := starN_mul_eps60_le hp
    have h59 : 4 * ε ^ 59 ≤ c * ε ^ 40 := by
      have hsp : ε ^ 59 = ε ^ 18 * (ε * ε ^ 40) := by rw [← pow_succ', ← pow_add]
      have hsm : 4 * ε ^ 18 ≤ 1 := by
        have := pow_le_pow_of_le_one heps0.le (heps_sm.trans (by norm_num)) (by omega : 1 ≤ 18)
        rw [pow_one] at this; linarith
      rw [hsp, ← mul_assoc]
      exact (mul_le_mul hsm (mul_le_mul_of_nonneg_right (heps_le_a.trans hac) (pow_nonneg
        heps0.le _))
        (by positivity) zero_le_one).trans_eq (one_mul _)
    have he40 : ε ^ 40 = a ^ 16000000 := by dsimp [ε]; rw [← pow_mul]
    rw [← he40]; linarith only [h1, h59]
  have hstar := (cleanStars_realize_sharp sd hpS G₀ baseEmb (isBias_baseBias hg hH hK hx0 hx1)).2.1
  have hconn_lt : ∀ {i j : ℕ} (hi : i < scalarBase) (hj : j < scalarBase),
      (connPoly i j).eval y =
        connProb μ' ⟨i, hi.trans (by have := scalarBase_add_leaves_lt_overhead; omega)⟩
          ⟨j, hj.trans (by have := scalarBase_add_leaves_lt_overhead; omega)⟩ := fun hi hj =>
    eval_connPoly_exactScalarEnv hsum' _ _ (by unfold scalarRoot; omega)
      (by unfold scalarRoot; omega)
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
  have hscale_bd : ∀ {i e : ℕ} (hi : i < 8) (hW : y (scalarVar idxW) = y (scalarVar (idxScaleE i)) *
      a ^ e)
      {d : ℝ}, |d| ≤ c * a ^ e → |y (scalarVar (idxScaleE i)) * d| ≤ c * y (scalarVar idxW) :=
    fun {i e} hi hW {d} hd => by
      rw [abs_mul, abs_of_nonneg (hsc_nn i hi), hW]
      calc y (scalarVar (idxScaleE i)) * |d|
          ≤ y (scalarVar (idxScaleE i)) * (c * a ^ e) := mul_le_mul_of_nonneg_left hd (hsc_nn i hi)
        _ = c * (y (scalarVar (idxScaleE i)) * a ^ e) := by ring
  intro R hR
  change |R.eval y| ≤ c * y (scalarVar idxW)
  rcases List.mem_append.1 hR with hR | hR
  · -- calTrip
    obtain ⟨i, -, hR⟩ := List.mem_flatMap.1 hR
    have hri : (starHalfRatePoly i).eval y = sd.halfRate i := by
      have h := eval_starHalfRatePoly_exact (g := g) (H := H) hn_ov (pairConn μ') i
      dsimp only at h; rw [hs_val, hx_val] at h; exact h
    have hc := hstar.cal_triple i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl
    · simp only [eval_mul, eval_sub, eval_sVar, ← hB_idx, ← hA_idx, hconn_lt (hB_lt i)
        (hA_lt i), hri]
      exact hscale_bd (by omega) hW6 (hc.1.trans htolCal)
    · simp only [eval_mul, eval_sub, eval_sVar, ← hB_idx, ← hC_idx, hconn_lt (hB_lt i)
        (hC_lt i), hri]
      exact hscale_bd (by omega) hW6 (hc.2.1.trans htolCal)
    · simp only [eval_mul, eval_sub, eval_sVar, ← hA_idx, ← hC_idx, hconn_lt (hA_lt i)
        (hC_lt i), hri]
      exact hscale_bd (by omega) hW6 (hc.2.2.1.trans htolCal)
    · simp only [eval_mul, eval_sub, eval_sVar, ← hA_idx, hconn_lt (hslot_lt .switchU)
        (hA_lt i), hq]
      exact hscale_bd (by omega) hW6 (hc.2.2.2.1.trans htolCal)
    · simp only [eval_mul, eval_sub, eval_sVar, ← hB_idx, hconn_lt (hslot_lt .switchU) (hB_lt i),
        hq, hri]
      exact hscale_bd (by omega) hW6 (hc.2.2.2.2.trans htolCal)
  · -- calAlt
    obtain ⟨i, -, hR⟩ := List.mem_flatMap.1 hR
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hR
    have hij : i < j := by have := (List.mem_filter.1 hj).2; simpa using this
    have hri : (starHalfRatePoly i).eval y = sd.halfRate i := by
      have h := eval_starHalfRatePoly_exact (g := g) (H := H) hn_ov (pairConn μ') i
      dsimp only at h; rw [hs_val, hx_val] at h; exact h
    have hrj : (starHalfRatePoly j).eval y = sd.halfRate j := by
      have h := eval_starHalfRatePoly_exact (g := g) (H := H) hn_ov (pairConn μ') j
      dsimp only at h; rw [hs_val, hx_val] at h; exact h
    simp only [eval_sub, eval_mul, eval_append, eval_const, eval_sVar, Int.cast_one,
      ← hB_idx, ← hA_idx, hconn_lt (hA_lt i) (hA_lt j), hconn_lt (hA_lt i) (hB_lt j),
      hconn_lt (hB_lt i) (hA_lt j), hconn_lt (hB_lt i) (hB_lt j), hri, hrj, hscq]
    rw [show y (scalarVar (idxScaleE 6)) *
          (connProb μ' (sd.halfA i) (sd.halfA j) - connProb μ' (sd.halfA i) (sd.halfB j) -
            connProb μ' (sd.halfB i) (sd.halfA j) + connProb μ' (sd.halfB i) (sd.halfB j)) -
          y (scalarVar (idxScaleE 6)) * ε ^ 10 * (1 - sd.halfRate i) * (1 - sd.halfRate j) =
        y (scalarVar (idxScaleE 6)) *
          ((connProb μ' (sd.halfA i) (sd.halfA j) - connProb μ' (sd.halfA i) (sd.halfB j) -
            connProb μ' (sd.halfB i) (sd.halfA j) + connProb μ' (sd.halfB i) (sd.halfB j)) -
            ε ^ 10 * (1 - sd.halfRate i) * (1 - sd.halfRate j)) by ring]
    exact hscale_bd (by omega) hW6 ((hstar.cal_alt i j hij).trans htolCal)

private lemma abs_star_arms_le {n b g K : ℕ}
    (hn : b + siteMainOverhead ≤ n) (thresh : Fin b → Fin (K + 1)) (hg : 1 ≤ g)
    {H : ℤ} (hH : 1 ≤ H) (hK : 1 ≤ K) {x c : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hp : RulerParams (exactA g H ((K : ℝ)⁻¹) x) ((K : ℝ)⁻¹))
    (hac : exactA g H ((K : ℝ)⁻¹) x ≤ c) :
    let hn_ov : siteMainOverhead ≤ n := by omega
    let a := exactA g H ((K : ℝ)⁻¹) x
    let sd := siteMainStarData n hn_ov (a ^ 2000)
    let hpS := starParams_siteMainStarData hn_ov hp
    let G' := cleanStarNet hpS.h_pos sd (baseNet hn thresh) baseEmb
    let f' := cleanStarEmb sd (baseEmb (K := K))
    let p' := cleanStarBias sd (baseBias g H K x) (a ^ 400000)
    let μ' := G'.termLaw f' p'
    ∀ R ∈ starArmRows,
      |R.eval (exactScalarEnv g H (pairConn μ'))| ≤
        c * exactScalarEnv g H (pairConn μ') (scalarVar idxW) := by
  intro hn_ov a sd hpS G' f' p' μ'
  let s : ℝ := (K : ℝ)⁻¹
  let ε : ℝ := a ^ 400000
  let G₀ := baseNet hn thresh
  let y := exactScalarEnv g H (pairConn μ')
  have hsum' : ∑ π, μ' π = 1 := G'.sum_termLaw_eq_one f' p'
  obtain ⟨_, hs_val, hx_val, _⟩ := scalar_exact_and_gates_zero hn thresh hg hH hK hx0 hx1 hp
  have hy_idx : ∀ k < siteMainUsedScalars, y (scalarVar k) = exactScalarVal g H s x k :=
    fun k hk => by
    dsimp only [y]; rw [exactScalarEnv_scalarVar g H (pairConn μ') hk, hs_val, hx_val]
  have hsc_nn : ∀ i < 8, 0 ≤ y (scalarVar (idxScaleE i)) := fun i hi => by
    rw [hy_idx _ (by unfold idxScaleE siteMainUsedScalars; omega),
      exactScalarVal_idxScaleE g H s x hi]
    exact mul_nonneg (pow_nonneg (sq_nonneg a) g) (pow_nonneg hp.a_pos.le _)
  have hW_e : ∀ i e : ℕ, (hi : i < 8) → aTargetExp ⟨i + 5, by omega⟩ + e = siteMainM →
      y (scalarVar idxW) = y (scalarVar (idxScaleE i)) * a ^ e := fun i e hi hsum_e => by
    rw [hy_idx idxW (by unfold idxW siteMainUsedScalars; omega),
      hy_idx (idxScaleE i) (by unfold idxScaleE siteMainUsedScalars; omega)]
    exact exactScalarVal_idxW_eq_scaleE_mul hi hsum_e
  have hW5 := hW_e 5 2400000 (by omega) (by have := siteMainM_ge_48M; dsimp [aTargetExp]; omega)
  have hr_val : y (scalarVar idxR) = a ^ 2000 := by
    rw [hy_idx _ (by unfold idxR idxAExp idxAExpStep siteMainUsedScalars; omega),
      exactScalarVal_idxR]
  have h1mr : y (scalarVar (idxOneMinusRPow 0)) = 1 - a ^ 2000 := by
    rw [hy_idx _ (by unfold idxOneMinusRPow siteMainUsedScalars; omega),
      exactScalarVal_idxOneMinusRPow g H s x (k := 0) (by omega), pow_one]
  have heps0 : 0 < ε := pow_pos hp.a_pos 400000
  have heps_le_a : ε ≤ a :=
    (pow_le_pow_of_le_one hp.a_pos.le hp.a_lt_one.le (by omega : 1 ≤ 400000)).trans
      (by rw [pow_one])
  have heps_sm : ε ≤ 1 / 1000000 :=
    heps_le_a.trans (exactA_le_small hg hH ⟨hp.s_pos.le, hp.s_le_one⟩ ⟨hx0.le, hx1⟩)
  have htolArm : 4 * (ε ^ 10 + (siteMainStarN : ℝ) * ε ^ 60) ≤ c * a ^ 2400000 := by
    have h1 := starN_mul_eps60_le hp
    have h59 : ε ^ 59 ≤ ε ^ 10 := pow_le_pow_of_le_one heps0.le (heps_sm.trans (by norm_num))
        (by omega)
    have h8 : 8 * ε ^ 10 ≤ c * ε ^ 6 := by
      have hsp : ε ^ 10 = ε ^ 3 * (ε * ε ^ 6) := by rw [← pow_succ', ← pow_add]
      have hsm : 8 * ε ^ 3 ≤ 1 := by
        have := pow_le_pow_of_le_one heps0.le (heps_sm.trans (by norm_num)) (by omega : 1 ≤ 3)
        rw [pow_one] at this; linarith
      rw [hsp, ← mul_assoc]
      exact (mul_le_mul hsm (mul_le_mul_of_nonneg_right (heps_le_a.trans hac) (pow_nonneg
        heps0.le _))
        (by positivity) zero_le_one).trans_eq (one_mul _)
    have he6 : ε ^ 6 = a ^ 2400000 := by dsimp [ε]; rw [← pow_mul]
    rw [← he6]; linarith only [h1, h59, h8]
  have hstar := (cleanStars_realize_sharp sd hpS G₀ baseEmb (isBias_baseBias hg hH hK hx0 hx1)).2.1
  have hconn_lt : ∀ {i j : ℕ} (hi : i < scalarBase) (hj : j < scalarBase),
      (connPoly i j).eval y =
        connProb μ' ⟨i, hi.trans (by have := scalarBase_add_leaves_lt_overhead; omega)⟩
          ⟨j, hj.trans (by have := scalarBase_add_leaves_lt_overhead; omega)⟩ := fun hi hj =>
    eval_connPoly_exactScalarEnv hsum' _ _ (by unfold scalarRoot; omega)
      (by unfold scalarRoot; omega)
  have hslot_lt := starSlotIdx_lt_scalarBase
  have hroot_idx : ∀ j : Fin siteMainArms, (sd.armRoot j).val = starArmRootIdx j := fun j => by
    unfold sd StarData.armRoot StarData.c StarData.d starArmRootIdx siteMainStarData
    split_ifs <;> rfl
  have hend_idx : ∀ j : Fin siteMainArms, (sd.arm j).endpt.val = starArmEndptIdx j := fun _ => rfl
  have hscale_bd : ∀ {i e : ℕ} (hi : i < 8) (hW : y (scalarVar idxW) = y (scalarVar (idxScaleE i)) *
      a ^ e)
      {d : ℝ}, |d| ≤ c * a ^ e → |y (scalarVar (idxScaleE i)) * d| ≤ c * y (scalarVar idxW) :=
    fun {i e} hi hW {d} hd => by
      rw [abs_mul, abs_of_nonneg (hsc_nn i hi), hW]
      calc y (scalarVar (idxScaleE i)) * |d|
          ≤ y (scalarVar (idxScaleE i)) * (c * a ^ e) := mul_le_mul_of_nonneg_left hd (hsc_nn i hi)
        _ = c * (y (scalarVar (idxScaleE i)) * a ^ e) := by ring
  intro R hR
  change |R.eval y| ≤ c * y (scalarVar idxW)
  obtain ⟨j, -, hR⟩ := List.mem_flatMap.1 hR
  have hyj : (starArmRateYPoly j).eval y = (sd.arm j).rateY := by
    have h := eval_starArmRateYPoly_exact (g := g) (H := H) hn_ov (pairConn μ') j
    dsimp only at h; rw [hs_val, hx_val] at h; exact h
  have hrt_lt : (sd.armRoot j).val < scalarBase := by
    rw [hroot_idx]; unfold starArmRootIdx; split_ifs <;> exact hslot_lt _
  have hep_lt : (sd.arm j).endpt.val < scalarBase := by
    have h1 := armEndptIdx_lt_36 (decodeArm j).2.1 (decodeArm j).2.2
    have h2 := scalarBase_ge_coreCount; unfold siteMainCoreCount at h2
    change armEndptIdx (decodeArm j).2.1 (decodeArm j).2.2 < scalarBase; omega
  have ha := hstar.arm_tests j
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with (rfl | rfl | rfl | rfl) | hR
  · simp only [eval_mul, eval_sub, eval_sVar, ← hroot_idx, hconn_lt (hslot_lt (.markM j)) hrt_lt,
      hr_val]
    exact hscale_bd (by omega) hW5 (ha.1.trans htolArm)
  · simp only [eval_mul, eval_sub, eval_sVar, hconn_lt (hslot_lt (.markM j)) (hslot_lt (.mid j)),
      hr_val]
    exact hscale_bd (by omega) hW5 (ha.2.1.trans htolArm)
  · simp only [eval_mul, eval_sub, eval_sVar, ← hend_idx, hconn_lt (hslot_lt (.markH j)) hep_lt,
      hyj]
    exact hscale_bd (by omega) hW5 (ha.2.2.1.trans htolArm)
  · simp only [eval_mul, eval_sub, eval_sVar, hconn_lt (hslot_lt (.markH j))
      (hslot_lt (.mid j)), hyj]
    exact hscale_bd (by omega) hW5 (ha.2.2.2.1.trans htolArm)
  · obtain ⟨v, hvL, hR⟩ := List.mem_flatMap.1 hR
    obtain ⟨hv_lt, hv_mem⟩ := mem_starExtSet_of_list hn_ov (a ^ 2000) hvL
    have hv_sc : v < scalarBase := by
      unfold starExtList at hvL
      simp only [List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hvL
      rcases hvL with h36 | rfl | rfl
      · have := scalarBase_ge_coreCount; unfold siteMainCoreCount at this; omega
      · exact hslot_lt .rootC
      · exact hslot_lt .rootD
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl
    · simp only [eval_mul, eval_sub, eval_const, eval_sVar, Int.cast_one, ← hroot_idx,
        hconn_lt (hslot_lt (.mid j)) hv_sc, hconn_lt (hslot_lt (.markH j)) hv_sc,
        hconn_lt hrt_lt hv_sc, hconn_lt (hslot_lt (.markM j)) hv_sc, hr_val, h1mr, hyj]
      exact hscale_bd (by omega) hW5 ((ha.2.2.2.2 ⟨v, hv_lt⟩ hv_mem).1.trans htolArm)
    · simp only [eval_mul, eval_sub, eval_const, eval_sVar, Int.cast_one, ← hend_idx,
        hconn_lt (hslot_lt (.mid j)) hv_sc, hconn_lt (hslot_lt (.markM j)) hv_sc,
        hconn_lt hep_lt hv_sc, hconn_lt (hslot_lt (.markH j)) hv_sc, h1mr, hyj]
      exact hscale_bd (by omega) hW5 ((ha.2.2.2.2 ⟨v, hv_lt⟩ hv_mem).2.trans htolArm)

private lemma abs_star_tags_le {n b g K : ℕ}
    (hn : b + siteMainOverhead ≤ n) (thresh : Fin b → Fin (K + 1)) (hg : 1 ≤ g)
    {H : ℤ} (hH : 1 ≤ H) (hK : 1 ≤ K) {x c : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hp : RulerParams (exactA g H ((K : ℝ)⁻¹) x) ((K : ℝ)⁻¹))
    (hac : exactA g H ((K : ℝ)⁻¹) x ≤ c) :
    let hn_ov : siteMainOverhead ≤ n := by omega
    let a := exactA g H ((K : ℝ)⁻¹) x
    let sd := siteMainStarData n hn_ov (a ^ 2000)
    let hpS := starParams_siteMainStarData hn_ov hp
    let G' := cleanStarNet hpS.h_pos sd (baseNet hn thresh) baseEmb
    let f' := cleanStarEmb sd (baseEmb (K := K))
    let p' := cleanStarBias sd (baseBias g H K x) (a ^ 400000)
    let μ' := G'.termLaw f' p'
    ∀ R ∈ leftTagRows ++ rightTagRows ++ fullTagRows,
      |R.eval (exactScalarEnv g H (pairConn μ'))| ≤
        c * exactScalarEnv g H (pairConn μ') (scalarVar idxW) := by
  intro hn_ov a sd hpS G' f' p' μ'
  let s : ℝ := (K : ℝ)⁻¹
  let ε : ℝ := a ^ 400000
  let G₀ := baseNet hn thresh
  let y := exactScalarEnv g H (pairConn μ')
  have hsum' : ∑ π, μ' π = 1 := G'.sum_termLaw_eq_one f' p'
  obtain ⟨_, hs_val, hx_val, _⟩ := scalar_exact_and_gates_zero hn thresh hg hH hK hx0 hx1 hp
  have hy_idx : ∀ k < siteMainUsedScalars, y (scalarVar k) = exactScalarVal g H s x k :=
    fun k hk => by
    dsimp only [y]; rw [exactScalarEnv_scalarVar g H (pairConn μ') hk, hs_val, hx_val]
  have hsc_nn : ∀ i < 8, 0 ≤ y (scalarVar (idxScaleE i)) := fun i hi => by
    rw [hy_idx _ (by unfold idxScaleE siteMainUsedScalars; omega),
      exactScalarVal_idxScaleE g H s x hi]
    exact mul_nonneg (pow_nonneg (sq_nonneg a) g) (pow_nonneg hp.a_pos.le _)
  have hW_e : ∀ i e : ℕ, (hi : i < 8) → aTargetExp ⟨i + 5, by omega⟩ + e = siteMainM →
      y (scalarVar idxW) = y (scalarVar (idxScaleE i)) * a ^ e := fun i e hi hsum_e => by
    rw [hy_idx idxW (by unfold idxW siteMainUsedScalars; omega),
      hy_idx (idxScaleE i) (by unfold idxScaleE siteMainUsedScalars; omega)]
    exact exactScalarVal_idxW_eq_scaleE_mul hi hsum_e
  have hW5 := hW_e 5 2400000 (by omega) (by have := siteMainM_ge_48M; dsimp [aTargetExp]; omega)
  have hr_val : y (scalarVar idxR) = a ^ 2000 := by
    rw [hy_idx _ (by unfold idxR idxAExp idxAExpStep siteMainUsedScalars; omega),
      exactScalarVal_idxR]
  have heps0 : 0 < ε := pow_pos hp.a_pos 400000
  have heps_le_a : ε ≤ a :=
    (pow_le_pow_of_le_one hp.a_pos.le hp.a_lt_one.le (by omega : 1 ≤ 400000)).trans
      (by rw [pow_one])
  have heps_sm : ε ≤ 1 / 1000000 :=
    heps_le_a.trans (exactA_le_small hg hH ⟨hp.s_pos.le, hp.s_le_one⟩ ⟨hx0.le, hx1⟩)
  have htolArm : 4 * (ε ^ 10 + (siteMainStarN : ℝ) * ε ^ 60) ≤ c * a ^ 2400000 := by
    have h1 := starN_mul_eps60_le hp
    have h59 : ε ^ 59 ≤ ε ^ 10 := pow_le_pow_of_le_one heps0.le (heps_sm.trans (by norm_num))
        (by omega)
    have h8 : 8 * ε ^ 10 ≤ c * ε ^ 6 := by
      have hsp : ε ^ 10 = ε ^ 3 * (ε * ε ^ 6) := by rw [← pow_succ', ← pow_add]
      have hsm : 8 * ε ^ 3 ≤ 1 := by
        have := pow_le_pow_of_le_one heps0.le (heps_sm.trans (by norm_num)) (by omega : 1 ≤ 3)
        rw [pow_one] at this; linarith
      rw [hsp, ← mul_assoc]
      exact (mul_le_mul hsm (mul_le_mul_of_nonneg_right (heps_le_a.trans hac) (pow_nonneg
        heps0.le _))
        (by positivity) zero_le_one).trans_eq (one_mul _)
    have he6 : ε ^ 6 = a ^ 2400000 := by dsimp [ε]; rw [← pow_mul]
    rw [← he6]; linarith only [h1, h59, h8]
  have hstar := (cleanStars_realize_sharp sd hpS G₀ baseEmb (isBias_baseBias hg hH hK hx0 hx1)).2.1
  have hconn_lt : ∀ {i j : ℕ} (hi : i < scalarBase) (hj : j < scalarBase),
      (connPoly i j).eval y =
        connProb μ' ⟨i, hi.trans (by have := scalarBase_add_leaves_lt_overhead; omega)⟩
          ⟨j, hj.trans (by have := scalarBase_add_leaves_lt_overhead; omega)⟩ := fun hi hj =>
    eval_connPoly_exactScalarEnv hsum' _ _ (by unfold scalarRoot; omega)
      (by unfold scalarRoot; omega)
  have hslot_lt := starSlotIdx_lt_scalarBase
  have hscale_bd : ∀ {i e : ℕ} (hi : i < 8) (hW : y (scalarVar idxW) = y (scalarVar (idxScaleE i)) *
      a ^ e)
      {d : ℝ}, |d| ≤ c * a ^ e → |y (scalarVar (idxScaleE i)) * d| ≤ c * y (scalarVar idxW) :=
    fun {i e} hi hW {d} hd => by
      rw [abs_mul, abs_of_nonneg (hsc_nn i hi), hW]
      calc y (scalarVar (idxScaleE i)) * |d|
          ≤ y (scalarVar (idxScaleE i)) * (c * a ^ e) := mul_le_mul_of_nonneg_left hd (hsc_nn i hi)
        _ = c * (y (scalarVar (idxScaleE i)) * a ^ e) := by ring
  intro R hR
  change |R.eval y| ≤ c * y (scalarVar idxW)
  simp only [List.mem_append] at hR
  rcases hR with (hR | hR) | hR
  · -- tagLRows
    obtain ⟨a', -, hR⟩ := List.mem_flatMap.1 hR
    rcases List.mem_cons.1 hR with rfl | hR
    · have homr : y (scalarVar (tagLOMRIdx a')) = ∏ j ∈ sd.setL a', (1 - (sd.arm j).rateX) := by
        have h := eval_tagLOMRIdx_exact (g := g) (H := H) hn_ov (pairConn μ') a'
        dsimp only at h; rw [hs_val, hx_val] at h; exact h
      simp only [eval_mul, eval_sub, eval_const, eval_sVar, Int.cast_one,
        hconn_lt (hslot_lt (.tagL a')) (hslot_lt .rootC), homr]
      exact hscale_bd (by omega) hW5 ((hstar.tagL_tests a').1.trans htolArm)
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hR
      have hj_mem : j ∈ sd.setL a' := (mem_disabledArms_iff false a' j).2 (List.mem_filter.1 hj).2
      simp only [eval_mul, eval_sub, eval_sVar,
        hconn_lt (hslot_lt (.tagL a')) (hslot_lt (.markM j)), hr_val]
      exact hscale_bd (by omega) hW5 (((hstar.tagL_tests a').2 j hj_mem).trans htolArm)
  · -- tagRRows
    obtain ⟨b', -, hR⟩ := List.mem_flatMap.1 hR
    rcases List.mem_cons.1 hR with rfl | hR
    · have homr : y (scalarVar (tagROMRIdx b')) = ∏ j ∈ sd.setR b', (1 - (sd.arm j).rateX) := by
        have h := eval_tagROMRIdx_exact (g := g) (H := H) hn_ov (pairConn μ') b'
        dsimp only at h; rw [hs_val, hx_val] at h; exact h
      simp only [eval_mul, eval_sub, eval_const, eval_sVar, Int.cast_one,
        hconn_lt (hslot_lt (.tagR b')) (hslot_lt .rootD), homr]
      exact hscale_bd (by omega) hW5 ((hstar.tagR_tests b').1.trans htolArm)
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hR
      have hj_mem : j ∈ sd.setR b' := (mem_disabledArms_iff true b' j).2 (List.mem_filter.1 hj).2
      simp only [eval_mul, eval_sub, eval_sVar,
        hconn_lt (hslot_lt (.tagR b')) (hslot_lt (.markM j)), hr_val]
      exact hscale_bd (by omega) hW5 (((hstar.tagR_tests b').2 j hj_mem).trans htolArm)
  · -- fullRows
    rcases List.mem_append.1 hR with hR | hR
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hR
      obtain ⟨hvL, hvne⟩ := List.mem_filter.1 hv
      obtain ⟨hv_lt, hv_mem⟩ := mem_starExtSet_of_list hn_ov (a ^ 2000) hvL
      have hv_sc : v < scalarBase := by
        unfold starExtList at hvL
        simp only [List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil,
          or_false] at hvL
        rcases hvL with h36 | rfl | rfl
        · have := scalarBase_ge_coreCount; unfold siteMainCoreCount at this; omega
        · exact hslot_lt .rootC
        · exact hslot_lt .rootD
      have hneC : (⟨v, hv_lt⟩ : Fin n) ≠ sd.c := fun h => by
        simp only [decide_eq_true_eq] at hvne; exact hvne (congrArg Fin.val h)
      simp only [eval_mul, eval_sub, eval_sVar, hconn_lt (hslot_lt .rootC) hv_sc,
        hconn_lt (hslot_lt (.tagL fullTagIdx)) hv_sc]
      exact hscale_bd (by omega) hW5 ((hstar.full_tag_L ⟨v, hv_lt⟩ hv_mem hneC).trans htolArm)
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hR
      obtain ⟨hvL, hvne⟩ := List.mem_filter.1 hv
      obtain ⟨hv_lt, hv_mem⟩ := mem_starExtSet_of_list hn_ov (a ^ 2000) hvL
      have hv_sc : v < scalarBase := by
        unfold starExtList at hvL
        simp only [List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil,
          or_false] at hvL
        rcases hvL with h36 | rfl | rfl
        · have := scalarBase_ge_coreCount; unfold siteMainCoreCount at this; omega
        · exact hslot_lt .rootC
        · exact hslot_lt .rootD
      have hneD : (⟨v, hv_lt⟩ : Fin n) ≠ sd.d := fun h => by
        simp only [decide_eq_true_eq] at hvne; exact hvne (congrArg Fin.val h)
      simp only [eval_mul, eval_sub, eval_sVar, hconn_lt (hslot_lt .rootD) hv_sc,
        hconn_lt (hslot_lt (.tagR fullTagIdx)) hv_sc]
      exact hscale_bd (by omega) hW5 ((hstar.full_tag_R ⟨v, hv_lt⟩ hv_mem hneD).trans htolArm)

/-- The realizing law satisfies the bound on every probe row. -/
lemma abs_star_rows_le {n b g K : ℕ}
    (hn : b + siteMainOverhead ≤ n) (thresh : Fin b → Fin (K + 1)) (hg : 1 ≤ g)
    {H : ℤ} (hH : 1 ≤ H) (hK : 1 ≤ K) {x c : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hp : RulerParams (exactA g H ((K : ℝ)⁻¹) x) ((K : ℝ)⁻¹))
    (hac : exactA g H ((K : ℝ)⁻¹) x ≤ c) :
    let hn_ov : siteMainOverhead ≤ n := by omega
    let a := exactA g H ((K : ℝ)⁻¹) x
    let sd := siteMainStarData n hn_ov (a ^ 2000)
    let hpS := starParams_siteMainStarData hn_ov hp
    let G' := cleanStarNet hpS.h_pos sd (baseNet hn thresh) baseEmb
    let f' := cleanStarEmb sd (baseEmb (K := K))
    let p' := cleanStarBias sd (baseBias g H K x) (a ^ 400000)
    let μ' := G'.termLaw f' p'
    ∀ R ∈ fixedStarRows,
      |R.eval (exactScalarEnv g H (pairConn μ'))| ≤
        c * exactScalarEnv g H (pairConn μ') (scalarVar idxW) := by
  intro hn_ov a sd hpS G' f' p' μ'
  let s : ℝ := (K : ℝ)⁻¹
  let ε : ℝ := a ^ 400000
  let G₀ := baseNet hn thresh
  let y := exactScalarEnv g H (pairConn μ')
  have hsum' : ∑ π, μ' π = 1 := G'.sum_termLaw_eq_one f' p'
  obtain ⟨_, hs_val, hx_val, _⟩ := scalar_exact_and_gates_zero hn thresh hg hH hK hx0 hx1 hp
  have hy_idx : ∀ k < siteMainUsedScalars, y (scalarVar k) = exactScalarVal g H s x k :=
    fun k hk => by
    dsimp only [y]; rw [exactScalarEnv_scalarVar g H (pairConn μ') hk, hs_val, hx_val]
  have hsc_nn : ∀ i < 8, 0 ≤ y (scalarVar (idxScaleE i)) := fun i hi => by
    rw [hy_idx _ (by unfold idxScaleE siteMainUsedScalars; omega),
      exactScalarVal_idxScaleE g H s x hi]
    exact mul_nonneg (pow_nonneg (sq_nonneg a) g) (pow_nonneg hp.a_pos.le _)
  have hW_e : ∀ i e : ℕ, (hi : i < 8) → aTargetExp ⟨i + 5, by omega⟩ + e = siteMainM →
      y (scalarVar idxW) = y (scalarVar (idxScaleE i)) * a ^ e := fun i e hi hsum_e => by
    rw [hy_idx idxW (by unfold idxW siteMainUsedScalars; omega),
      hy_idx (idxScaleE i) (by unfold idxScaleE siteMainUsedScalars; omega)]
    exact exactScalarVal_idxW_eq_scaleE_mul hi hsum_e
  have hW7 := hW_e 7 48000000 (by omega) (by have := siteMainM_ge_48M; dsimp [aTargetExp]; omega)
  have hsig : y (scalarVar idxSigStar) = ε ^ 60 := by
    rw [hy_idx _ (by unfold idxSigStar idxAExp idxAExpStep siteMainUsedScalars; omega),
      exactScalarVal_idxSigStar, ← pow_mul]
  have hstar := (cleanStars_realize_sharp sd hpS G₀ baseEmb (isBias_baseBias hg hH hK hx0 hx1)).2.1
  have hconn_lt : ∀ {i j : ℕ} (hi : i < scalarBase) (hj : j < scalarBase),
      (connPoly i j).eval y =
        connProb μ' ⟨i, hi.trans (by have := scalarBase_add_leaves_lt_overhead; omega)⟩
          ⟨j, hj.trans (by have := scalarBase_add_leaves_lt_overhead; omega)⟩ := fun hi hj =>
    eval_connPoly_exactScalarEnv hsum' _ _ (by unfold scalarRoot; omega)
      (by unfold scalarRoot; omega)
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
  have hB_lt : ∀ i, (sd.halfB i).val < scalarBase := fun i => by
    rw [hB_idx]; unfold starHalfBIdx; split_ifs <;> exact hslot_lt _
  have hA_lt : ∀ i, (sd.halfA i).val < scalarBase := fun i => by
    rw [hA_idx]; unfold starHalfAIdx; split_ifs <;> exact hslot_lt _
  have hZ_lt : ∀ i, (sd.halfZ i).val < scalarBase := fun i => by
    rw [hZ_idx]; unfold starHalfZIdx; split_ifs <;> exact hslot_lt _
  have hscale_bd : ∀ {i e : ℕ} (hi : i < 8) (hW : y (scalarVar idxW) = y (scalarVar (idxScaleE i)) *
      a ^ e)
      {d : ℝ}, |d| ≤ c * a ^ e → |y (scalarVar (idxScaleE i)) * d| ≤ c * y (scalarVar idxW) :=
    fun {i e} hi hW {d} hd => by
      rw [abs_mul, abs_of_nonneg (hsc_nn i hi), hW]
      calc y (scalarVar (idxScaleE i)) * |d|
          ≤ y (scalarVar (idxScaleE i)) * (c * a ^ e) := mul_le_mul_of_nonneg_left hd (hsc_nn i hi)
        _ = c * (y (scalarVar (idxScaleE i)) * a ^ e) := by ring
  have hmon_zero : ∀ {B A z : Fin n} (hB : B.val < scalarBase) (hA : A.val < scalarBase)
      (hZ : z.val < scalarBase),
      StarData.MonitorResAt μ' B A z (ε ^ 60) 0 sd.nonMonSet →
      ∀ R ∈ monitorRows (idxScaleE 7) idxSigStar B.val A.val z.val starNonMonList,
        |R.eval y| ≤ c * y (scalarVar idxW) := fun {B A z} hB hA hZ hM R hR => by
    have h0_le : (0 : ℝ) ≤ c * a ^ 48000000 :=
      mul_nonneg (hp.a_pos.le.trans hac) (pow_nonneg hp.a_pos.le _)
    unfold monitorRows at hR
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with (rfl | rfl) | hR
    · simp only [eval_mul, eval_sub, eval_sVar, hconn_lt hZ hB, hsig]
      exact hscale_bd (by omega) hW7 (hM.1.trans h0_le)
    · simp only [eval_mul, eval_sub, eval_sVar, hconn_lt hZ hA, hsig]
      exact hscale_bd (by omega) hW7 (hM.2.1.trans h0_le)
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hR
      obtain ⟨hvL, hvne⟩ := List.mem_filter.1 hv
      obtain ⟨hv_lt, hv_mem⟩ := mem_starNonMonSet_of_list hn_ov (a ^ 2000) hvL
      have hv_sc : v < scalarBase := by
        have hlt36 : 36 < scalarBase := by
          have := scalarBase_ge_coreCount; unfold siteMainCoreCount at this; omega
        unfold starNonMonList starExtList at hvL
        simp only [List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_finRange, true_and] at hvL
        rcases hvL with ((((((((((h | rfl | rfl) | ⟨j, rfl⟩) | rfl) | ⟨j, rfl⟩) | ⟨j, rfl⟩) |
            ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨a', rfl⟩) | ⟨b', rfl⟩
        · omega
        all_goals exact hslot_lt _
      have hneB : (⟨v, hv_lt⟩ : Fin n) ≠ B :=
        fun h => by simp only [decide_eq_true_eq] at hvne; exact hvne.1 (congrArg Fin.val h)
      have hneA : (⟨v, hv_lt⟩ : Fin n) ≠ A :=
        fun h => by simp only [decide_eq_true_eq] at hvne; exact hvne.2 (congrArg Fin.val h)
      simp only [eval_mul, eval_sub, eval_sVar, hconn_lt hZ hv_sc, hconn_lt hA hv_sc, hsig]
      exact hscale_bd (by omega) hW7 ((hM.2.2 ⟨v, hv_lt⟩ hv_mem hneA hneB).trans h0_le)
  have hcalibration := abs_star_calibration_le hn thresh hg hH hK hx0 hx1 hp hac
  have harms := abs_star_arms_le hn thresh hg hH hK hx0 hx1 hp hac
  have htags := abs_star_tags_le hn thresh hg hH hK hx0 hx1 hp hac
  intro R hR
  change |R.eval y| ≤ c * y (scalarVar idxW)
  unfold fixedStarRows at hR
  simp only [List.mem_append] at hR
  rcases hR with (((((((((hR | hR) | hR) | hR) | hR) | hR) | hR) | hR) | hR) | hR)
  · obtain ⟨i, -, hR⟩ := List.mem_flatMap.1 hR
    rw [← hB_idx i, ← hA_idx i, ← hZ_idx i] at hR
    exact hmon_zero (hB_lt i) (hA_lt i) (hZ_lt i) (hstar.mon_half i) R hR
  · exact hmon_zero (hslot_lt .switchU) (hslot_lt (.sockM ⟨0, by unfold siteMainArms; omega⟩))
      (hslot_lt .switchW) hstar.mon_switch R hR
  · obtain ⟨a', -, hR⟩ := List.mem_flatMap.1 hR
    exact hmon_zero (hslot_lt (.tagL a')) (hslot_lt .rootC) (hslot_lt (.monL a'))
      (hstar.mon_tagL a') R hR
  · obtain ⟨b', -, hR⟩ := List.mem_flatMap.1 hR
    exact hmon_zero (hslot_lt (.tagR b')) (hslot_lt .rootD) (hslot_lt (.monR b'))
      (hstar.mon_tagR b') R hR
  · exact hcalibration R (List.mem_append.2 (.inl hR))
  · exact hcalibration R (List.mem_append.2 (.inr hR))
  · exact harms R hR
  · exact htags R (List.mem_append.2 (.inl (List.mem_append.2 (.inl hR))))
  · exact htags R (List.mem_append.2 (.inl (List.mem_append.2 (.inr hR))))
  · exact htags R (List.mem_append.2 (.inr hR))

end Percolation.SiteMain
