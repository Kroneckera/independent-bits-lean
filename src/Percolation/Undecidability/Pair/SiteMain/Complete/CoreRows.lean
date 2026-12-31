/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.BaseNet.Calibration
public import Percolation.Undecidability.Pair.SiteMain.BaseNet.Ruler
public import Percolation.Undecidability.Pair.SiteMain.Complete.Scalars

/-!
# Bounds on all core rows in the realizing network

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws PosetLaws.Laws
open PosetLaws.PolyList (eval_append eval_mul eval_sub)
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### Row bounds for `fixedCoreRows` and `dynOutRows` -/

private lemma abs_core_monitor_le {n b g K : ℕ}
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
    ∀ R ∈ corePortRows ++ monitorRows (idxScaleE 4) idxSigCore coreU
        (coreA (port18Equiv.symm 0)) coreW coreFixedTested,
      |R.eval (exactScalarEnv g H (pairConn μ'))| ≤
        c * exactScalarEnv g H (pairConn μ') (scalarVar idxW) := by
  intro hn_ov a sd hpS G' f' p' μ'
  let s : ℝ := (K : ℝ)⁻¹
  let G₀ := baseNet hn thresh
  let p₀ := baseBias g H K x
  let μ₀ := G₀.termLaw baseEmb p₀
  let y := exactScalarEnv g H (pairConn μ')
  have hsum' : ∑ π, μ' π = 1 := G'.sum_termLaw_eq_one f' p'
  obtain ⟨_, hs_val, hx_val, _⟩ := scalar_exact_and_gates_zero hn thresh hg hH hK hx0 hx1 hp
  have hy_idx : ∀ k < siteMainUsedScalars, y (scalarVar k) = exactScalarVal g H s x k :=
    fun k hk => by
    dsimp only [y]; rw [exactScalarEnv_scalarVar g H (pairConn μ') hk, hs_val, hx_val]
  have hW_e : ∀ i e : ℕ, (hi : i < 8) → aTargetExp ⟨i + 5, by omega⟩ + e = siteMainM →
      y (scalarVar idxW) = y (scalarVar (idxScaleE i)) * a ^ e := fun i e hi hsum_e => by
    rw [hy_idx idxW (by unfold idxW siteMainUsedScalars; omega),
      hy_idx (idxScaleE i) (by unfold idxScaleE siteMainUsedScalars; omega)]
    exact exactScalarVal_idxW_eq_scaleE_mul hi hsum_e
  have hsc_nn : ∀ i < 8, 0 ≤ y (scalarVar (idxScaleE i)) := fun i hi => by
    rw [hy_idx _ (by unfold idxScaleE siteMainUsedScalars; omega),
      exactScalarVal_idxScaleE g H s x hi]
    exact mul_nonneg (pow_nonneg (sq_nonneg a) g) (pow_nonneg hp.a_pos.le _)
  have hW4 := hW_e 4 1200 (by omega) (by have := siteMainM_ge_48M; dsimp [aTargetExp]; omega)
  have hsig : y (scalarVar idxSigCore) = a ^ 640 := by
    rw [hy_idx _ (by unfold idxSigCore idxAExp idxAExpStep siteMainUsedScalars; omega),
      exactScalarVal_idxSigCore]
  have hconn_tv : ∀ u v : Fin n, u.val < siteMainCoreCount → v.val < siteMainCoreCount →
      |connProb μ' u v - connProb μ₀ u v| ≤ a ^ 1990 := fun u v hu hv =>
    abs_connProb_cleanStar_sub_le hn thresh hg hH hK hx0 hx1 hp u v hu (.inl hv)
  have hconn_core : ∀ {i j : ℕ} (hi : i < siteMainCoreCount) (hj : j < siteMainCoreCount),
      (connPoly i j).eval y =
        connProb μ' ⟨i, hi.trans (by unfold siteMainCoreCount siteMainOverhead at *; omega)⟩
          ⟨j, hj.trans (by unfold siteMainCoreCount siteMainOverhead at *; omega)⟩ := fun hi hj =>
    eval_connPoly_exactScalarEnv hsum' _ _
      (by have := scalarBase_ge_coreCount; unfold scalarRoot; omega)
      (by have := scalarBase_ge_coreCount; unfold scalarRoot; omega)
  have hscale_bd : ∀ {i e : ℕ} (hi : i < 8) (hW : y (scalarVar idxW) = y (scalarVar (idxScaleE i)) *
      a ^ e)
      {d : ℝ}, |d| ≤ c * a ^ e → |y (scalarVar (idxScaleE i)) * d| ≤ c * y (scalarVar idxW) :=
    fun {i e} hi hW {d} hd => by
      rw [abs_mul, abs_of_nonneg (hsc_nn i hi), hW]
      calc y (scalarVar (idxScaleE i)) * |d|
          ≤ y (scalarVar (idxScaleE i)) * (c * a ^ e) :=
            mul_le_mul_of_nonneg_left hd (hsc_nn i hi)
        _ = c * (y (scalarVar (idxScaleE i)) * a ^ e) := by ring
  have hcore_lt : ∀ v ∈ coreFixedTested, v < siteMainCoreCount := fun v hv => by
    unfold coreFixedTested at hv
    simp only [List.mem_append, List.mem_range, List.mem_singleton] at hv
    rcases hv with h | rfl
    · unfold siteMainCoreCount; omega
    · unfold siteMainCoreCount coreU; omega
  have ha_sm : a ≤ 1 / 1000000 :=
    exactA_le_small hg hH ⟨hp.s_pos.le, hp.s_le_one⟩ ⟨hx0.le, hx1⟩
  have hmon_exact := baseNet_core_monitors_exact (g := g) hn thresh H x
  intro R hR
  change |R.eval y| ≤ c * y (scalarVar idxW)
  rcases List.mem_append.1 hR with hR | hR
  · -- monPorts
    obtain ⟨p, -, hR⟩ := List.mem_flatMap.1 hR
    have hzp : coreZ p < siteMainCoreCount :=
      (coreZ_lt p).trans (by unfold siteMainCoreCount; omega)
    have hbp : coreB p < siteMainCoreCount :=
      (coreB_lt p).trans (by unfold siteMainCoreCount; omega)
    have hap : coreA p < siteMainCoreCount :=
      (coreA_lt p).trans (by unfold siteMainCoreCount; omega)
    have h2 : 2 * a ^ 1990 ≤ c * a ^ 1200 := by
      have h1 : 2 * a ^ 789 ≤ 1 := by
        have := pow_le_pow_of_le_one hp.a_pos.le (ha_sm.trans (by norm_num)) (by omega : 1 ≤ 789)
        rw [pow_one] at this; linarith
      have hsp : a ^ 1990 = a ^ 789 * (a * a ^ 1200) := by rw [← pow_succ', ← pow_add]
      rw [hsp, ← mul_assoc]
      calc (2 * a ^ 789) * (a * a ^ 1200) ≤ 1 * (c * a ^ 1200) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_right hac (pow_nonneg hp.a_pos.le _))
              (by positivity [hp.a_pos]) zero_le_one
        _ = c * a ^ 1200 := one_mul _
    unfold monitorRows at hR
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with (rfl | rfl) | hR
    · simp only [eval_mul, eval_sub, eval_sVar, hconn_core hzp hbp, hsig]
      refine hscale_bd (by omega) hW4 ?_
      rw [← (hmon_exact.1 p).1]
      exact (hconn_tv _ _ hzp hbp).trans (by linarith [pow_nonneg hp.a_pos.le 1990])
    · simp only [eval_mul, eval_sub, eval_sVar, hconn_core hzp hap, hsig]
      refine hscale_bd (by omega) hW4 ?_
      rw [← (hmon_exact.1 p).2.1]
      exact (hconn_tv _ _ hzp hap).trans (by linarith [pow_nonneg hp.a_pos.le 1990])
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hR
      obtain ⟨hvT, hvne⟩ := List.mem_filter.1 hv
      have hvc : v < siteMainCoreCount := hcore_lt v hvT
      have hneB : v ≠ coreB p := by simp only [decide_eq_true_eq] at hvne; exact hvne.1
      have hneZ : v ≠ coreZ p := by
        unfold coreFixedTested at hvT
        simp only [List.mem_append, List.mem_range, List.mem_singleton] at hvT
        rcases hvT with h54 | rfl
        · unfold coreZ; omega
        · have := coreZ_lt p; unfold coreU; omega
      simp only [eval_mul, eval_sub, eval_sVar, hconn_core hzp hvc, hconn_core hap hvc, hsig]
      refine hscale_bd (by omega) hW4 ?_
      have hvn : v < n := hvc.trans (by unfold siteMainCoreCount siteMainOverhead at *; omega)
      have heq0 := (hmon_exact.1 p).2.2 ⟨v, hvn⟩
        (fun h => hneZ (congrArg Fin.val h)) (fun h => hneB (congrArg Fin.val h))
      have d1 := hconn_tv ⟨coreZ p, coreZ_lt_n hn p⟩ ⟨v, hvn⟩ hzp hvc
      have d2 := hconn_tv ⟨coreA p, coreA_lt_n hn p⟩ ⟨v, hvn⟩ hap hvc
      have hsig_le1 : a ^ 640 ≤ 1 := pow_le_one₀ hp.a_pos.le hp.a_lt_one.le
      rw [show connProb μ' ⟨coreZ p, coreZ_lt_n hn p⟩ ⟨v, hvn⟩ -
            a ^ 640 * connProb μ' ⟨coreA p, coreA_lt_n hn p⟩ ⟨v, hvn⟩ =
          (connProb μ' ⟨coreZ p, coreZ_lt_n hn p⟩ ⟨v, hvn⟩ -
            connProb μ₀ ⟨coreZ p, coreZ_lt_n hn p⟩ ⟨v, hvn⟩) -
          a ^ 640 * (connProb μ' ⟨coreA p, coreA_lt_n hn p⟩ ⟨v, hvn⟩ -
            connProb μ₀ ⟨coreA p, coreA_lt_n hn p⟩ ⟨v, hvn⟩) by
          rw [heq0]; ring]
      refine ((abs_sub _ _).trans (add_le_add d1 ?_)).trans (by rw [← two_mul]; exact h2)
      rw [abs_mul, abs_of_nonneg (pow_nonneg hp.a_pos.le 640)]
      exact (mul_le_of_le_one_left (abs_nonneg _) hsig_le1).trans d2
  · -- monSwitch
    have hwc : coreW < siteMainCoreCount := by unfold coreW siteMainCoreCount; omega
    have huc : coreU < siteMainCoreCount := by unfold coreU siteMainCoreCount; omega
    have ha0c : coreA (port18Equiv.symm 0) < siteMainCoreCount :=
      (coreA_lt _).trans (by unfold siteMainCoreCount; omega)
    have h2 : 2 * a ^ 1990 ≤ c * a ^ 1200 := by
      have h1 : 2 * a ^ 789 ≤ 1 := by
        have := pow_le_pow_of_le_one hp.a_pos.le (ha_sm.trans (by norm_num)) (by omega : 1 ≤ 789)
        rw [pow_one] at this; linarith
      have hsp : a ^ 1990 = a ^ 789 * (a * a ^ 1200) := by rw [← pow_succ', ← pow_add]
      rw [hsp, ← mul_assoc]
      calc (2 * a ^ 789) * (a * a ^ 1200) ≤ 1 * (c * a ^ 1200) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_right hac (pow_nonneg hp.a_pos.le _))
              (by positivity [hp.a_pos]) zero_le_one
        _ = c * a ^ 1200 := one_mul _
    unfold monitorRows at hR
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with (rfl | rfl) | hR
    · simp only [eval_mul, eval_sub, eval_sVar, hconn_core hwc huc, hsig]
      refine hscale_bd (by omega) hW4 ?_
      rw [← hmon_exact.2.1]
      exact (hconn_tv _ _ hwc huc).trans (by linarith [pow_nonneg hp.a_pos.le 1990])
    · simp only [eval_mul, eval_sub, eval_sVar, hconn_core hwc ha0c, hsig]
      refine hscale_bd (by omega) hW4 ?_
      rw [← hmon_exact.2.2.1]
      exact (hconn_tv _ _ hwc ha0c).trans (by linarith [pow_nonneg hp.a_pos.le 1990])
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hR
      obtain ⟨hvT, hvne⟩ := List.mem_filter.1 hv
      have hvc : v < siteMainCoreCount := hcore_lt v hvT
      have hneU : v ≠ coreU := by simp only [decide_eq_true_eq] at hvne; exact hvne.1
      have hneW : v ≠ coreW := by
        unfold coreFixedTested at hvT
        simp only [List.mem_append, List.mem_range, List.mem_singleton] at hvT
        rcases hvT with h54 | rfl <;> unfold coreW coreU at * <;> omega
      simp only [eval_mul, eval_sub, eval_sVar, hconn_core hwc hvc, hconn_core ha0c hvc, hsig]
      refine hscale_bd (by omega) hW4 ?_
      have heq0 := hmon_exact.2.2.2 ⟨v,
          hvc.trans (by unfold siteMainCoreCount siteMainOverhead at *; omega)⟩
        (fun h => hneW (congrArg Fin.val h)) (fun h => hneU (congrArg Fin.val h))
      have hvn : v < n := hvc.trans (by unfold siteMainCoreCount siteMainOverhead at *; omega)
      have d1 := hconn_tv ⟨coreW, coreW_lt_n hn⟩ ⟨v, hvn⟩ hwc hvc
      have d2 := hconn_tv ⟨coreA (port18Equiv.symm 0), coreA_lt_n hn _⟩ ⟨v, hvn⟩ ha0c hvc
      have hsig_le1 : a ^ 640 ≤ 1 := pow_le_one₀ hp.a_pos.le hp.a_lt_one.le
      rw [show connProb μ' ⟨coreW, coreW_lt_n hn⟩ ⟨v, hvn⟩ - a ^ 640 * connProb μ'
        ⟨coreA (port18Equiv.symm 0), coreA_lt_n hn _⟩ ⟨v, hvn⟩ =
          (connProb μ' ⟨coreW, coreW_lt_n hn⟩ ⟨v, hvn⟩ - connProb μ₀ ⟨coreW,
            coreW_lt_n hn⟩ ⟨v, hvn⟩) -
          a ^ 640 * (connProb μ' ⟨coreA (port18Equiv.symm 0), coreA_lt_n hn _⟩ ⟨v, hvn⟩ -
            connProb μ₀ ⟨coreA (port18Equiv.symm 0), coreA_lt_n hn _⟩ ⟨v, hvn⟩) by rw [heq0]; ring]
      refine ((abs_sub _ _).trans (add_le_add d1 ?_)).trans (by rw [← two_mul]; exact h2)
      rw [abs_mul, abs_of_nonneg (pow_nonneg hp.a_pos.le 640)]
      exact (mul_le_of_le_one_left (abs_nonneg _) hsig_le1).trans d2

private lemma abs_core_reverse_le {n b g K : ℕ}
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
    ∀ R ∈ coreReverseRows,
      |R.eval (exactScalarEnv g H (pairConn μ'))| ≤
        c * exactScalarEnv g H (pairConn μ') (scalarVar idxW) := by
  intro hn_ov a sd hpS G' f' p' μ'
  let s : ℝ := (K : ℝ)⁻¹
  let G₀ := baseNet hn thresh
  let p₀ := baseBias g H K x
  let μ₀ := G₀.termLaw baseEmb p₀
  let y := exactScalarEnv g H (pairConn μ')
  have hsum' : ∑ π, μ' π = 1 := G'.sum_termLaw_eq_one f' p'
  obtain ⟨_, hs_val, hx_val, _⟩ := scalar_exact_and_gates_zero hn thresh hg hH hK hx0 hx1 hp
  have hy_idx : ∀ k < siteMainUsedScalars, y (scalarVar k) = exactScalarVal g H s x k :=
    fun k hk => by
    dsimp only [y]; rw [exactScalarEnv_scalarVar g H (pairConn μ') hk, hs_val, hx_val]
  have hW_e : ∀ i e : ℕ, (hi : i < 8) → aTargetExp ⟨i + 5, by omega⟩ + e = siteMainM →
      y (scalarVar idxW) = y (scalarVar (idxScaleE i)) * a ^ e := fun i e hi hsum_e => by
    rw [hy_idx idxW (by unfold idxW siteMainUsedScalars; omega),
      hy_idx (idxScaleE i) (by unfold idxScaleE siteMainUsedScalars; omega)]
    exact exactScalarVal_idxW_eq_scaleE_mul hi hsum_e
  have hsc_nn : ∀ i < 8, 0 ≤ y (scalarVar (idxScaleE i)) := fun i hi => by
    rw [hy_idx _ (by unfold idxScaleE siteMainUsedScalars; omega),
      exactScalarVal_idxScaleE g H s x hi]
    exact mul_nonneg (pow_nonneg (sq_nonneg a) g) (pow_nonneg hp.a_pos.le _)
  have hW3 := hW_e 3 750 (by omega) (by have := siteMainM_ge_48M; dsimp [aTargetExp]; omega)
  have hsig : y (scalarVar idxSigCore) = a ^ 640 := by
    rw [hy_idx _ (by unfold idxSigCore idxAExp idxAExpStep siteMainUsedScalars; omega),
      exactScalarVal_idxSigCore]
  have hconn_tv : ∀ u v : Fin n, u.val < siteMainCoreCount → v.val < siteMainCoreCount →
      |connProb μ' u v - connProb μ₀ u v| ≤ a ^ 1990 := fun u v hu hv =>
    abs_connProb_cleanStar_sub_le hn thresh hg hH hK hx0 hx1 hp u v hu (.inl hv)
  have hconn_core : ∀ {i j : ℕ} (hi : i < siteMainCoreCount) (hj : j < siteMainCoreCount),
      (connPoly i j).eval y =
        connProb μ' ⟨i, hi.trans (by unfold siteMainCoreCount siteMainOverhead at *; omega)⟩
          ⟨j, hj.trans (by unfold siteMainCoreCount siteMainOverhead at *; omega)⟩ := fun hi hj =>
    eval_connPoly_exactScalarEnv hsum' _ _
      (by have := scalarBase_ge_coreCount; unfold scalarRoot; omega)
      (by have := scalarBase_ge_coreCount; unfold scalarRoot; omega)
  have hscale_bd : ∀ {i e : ℕ} (hi : i < 8) (hW : y (scalarVar idxW) = y (scalarVar (idxScaleE i)) *
      a ^ e)
      {d : ℝ}, |d| ≤ c * a ^ e → |y (scalarVar (idxScaleE i)) * d| ≤ c * y (scalarVar idxW) :=
    fun {i e} hi hW {d} hd => by
      rw [abs_mul, abs_of_nonneg (hsc_nn i hi), hW]
      calc y (scalarVar (idxScaleE i)) * |d|
          ≤ y (scalarVar (idxScaleE i)) * (c * a ^ e) :=
            mul_le_mul_of_nonneg_left hd (hsc_nn i hi)
        _ = c * (y (scalarVar (idxScaleE i)) * a ^ e) := by ring
  have ha_sm : a ≤ 1 / 1000000 :=
    exactA_le_small hg hH ⟨hp.s_pos.le, hp.s_le_one⟩ ⟨hx0.le, hx1⟩
  have hmon_exact := baseNet_core_monitors_exact (g := g) hn thresh H x
  have hclean_eq := baseNet_clean_ruler_eq hn thresh hg hH hK hx0 hx1
  have hclean_tv : ∀ u v : Fin n,
      |connProb μ₀ u v - connProb (G₀.termLaw baseEmb (baseBiasClean g H K x)) u v| ≤
        a ^ 128 + 19 * a ^ 640 := fun u v => by
    rw [connProb_termLaw, connProb_termLaw]
    exact abs_baseBias_bernProb_sub_clean hg hH hK hx0 hx1 _
  intro R hR
  change |R.eval y| ≤ c * y (scalarVar idxW)
  obtain ⟨p, -, hR⟩ := List.mem_flatMap.1 hR
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hR
  obtain ⟨hv36, hvne⟩ := List.mem_filter.1 hv
  have hv_lt36 : v < 36 := by unfold coreMarksAndSockets at hv36; exact List.mem_range.1 hv36
  have hvc : v < siteMainCoreCount := hv_lt36.trans (by unfold siteMainCoreCount; omega)
  have hzp : coreZ p < siteMainCoreCount := (coreZ_lt p).trans (by unfold siteMainCoreCount; omega)
  have hbp : coreB p < siteMainCoreCount := (coreB_lt p).trans (by unfold siteMainCoreCount; omega)
  have hap : coreA p < siteMainCoreCount := (coreA_lt p).trans (by unfold siteMainCoreCount; omega)
  have hneB : v ≠ coreB p := by simp only [decide_eq_true_eq] at hvne; exact hvne.1
  have hneA : v ≠ coreA p := by simp only [decide_eq_true_eq] at hvne; exact hvne.2
  have hneZ : v ≠ coreZ p := by unfold coreZ; omega
  simp only [eval_mul, eval_sub, eval_sVar, hconn_core hzp hvc, hconn_core hbp hvc, hsig]
  refine hscale_bd (by omega) hW3 ?_
  set vF : Fin n := ⟨v, hvc.trans (by unfold siteMainCoreCount siteMainOverhead at *; omega)⟩
  have heq0 := (hmon_exact.1 p).2.2 vF (fun h => hneZ (congrArg Fin.val h))
    (fun h => hneB (congrArg Fin.val h))
  have hcl := hclean_eq.2.1 p vF hneB hneA
  have d1 := hconn_tv ⟨coreZ p, coreZ_lt_n hn p⟩ vF hzp hvc
  have d2 := hconn_tv ⟨coreB p, coreB_lt_n hn p⟩ vF hbp hvc
  have d3 := hclean_tv ⟨coreA p, coreA_lt_n hn p⟩ vF
  have d4 := hclean_tv ⟨coreB p, coreB_lt_n hn p⟩ vF
  have hsig_le1 : a ^ 640 ≤ 1 := pow_le_one₀ hp.a_pos.le hp.a_lt_one.le
  have hdiff0 : |connProb μ₀ ⟨coreA p, coreA_lt_n hn p⟩ vF - connProb μ₀ ⟨coreB p,
      coreB_lt_n hn p⟩ vF| ≤
      2 * (a ^ 128 + 19 * a ^ 640) := by
    have htri := abs_sub_le (connProb μ₀ ⟨coreA p, coreA_lt_n hn p⟩ vF)
      (connProb (G₀.termLaw baseEmb (baseBiasClean g H K x)) ⟨coreA p, coreA_lt_n hn p⟩ vF)
      (connProb μ₀ ⟨coreB p, coreB_lt_n hn p⟩ vF)
    rw [hcl] at htri d3
    rw [abs_sub_comm (connProb (G₀.termLaw baseEmb (baseBiasClean g H K x)) ⟨coreB p,
      coreB_lt_n hn p⟩ vF)] at htri
    linarith only [htri, d3, d4]
  have hmain : |connProb μ' ⟨coreZ p, coreZ_lt_n hn p⟩ vF - a ^ 640 * connProb μ' ⟨coreB p,
      coreB_lt_n hn p⟩ vF| ≤
      2 * a ^ 1990 + a ^ 640 * (2 * (a ^ 128 + 19 * a ^ 640)) := by
    rw [show connProb μ' ⟨coreZ p, coreZ_lt_n hn p⟩ vF - a ^ 640 * connProb μ' ⟨coreB p,
      coreB_lt_n hn p⟩ vF =
        (connProb μ' ⟨coreZ p, coreZ_lt_n hn p⟩ vF - connProb μ₀ ⟨coreZ p, coreZ_lt_n hn p⟩ vF) -
        a ^ 640 * (connProb μ' ⟨coreB p, coreB_lt_n hn p⟩ vF - connProb μ₀ ⟨coreB p,
          coreB_lt_n hn p⟩ vF) +
        a ^ 640 * (connProb μ₀ ⟨coreA p, coreA_lt_n hn p⟩ vF - connProb μ₀ ⟨coreB p,
          coreB_lt_n hn p⟩ vF) by
        rw [heq0]; ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_sub _ _).trans ((add_le_add d1 ?_).trans_eq (two_mul _).symm)
      rw [abs_mul, abs_of_nonneg (pow_nonneg hp.a_pos.le 640)]
      exact (mul_le_of_le_one_left (abs_nonneg _) hsig_le1).trans d2
    · rw [abs_mul, abs_of_nonneg (pow_nonneg hp.a_pos.le 640)]
      exact mul_le_mul_of_nonneg_left hdiff0 (pow_nonneg hp.a_pos.le 640)
  refine hmain.trans ?_
  have ha640 : 19 * a ^ 640 ≤ a ^ 128 := by
    have hsp : a ^ 640 = a ^ 512 * a ^ 128 := by rw [← pow_add]
    have h1 : 19 * a ^ 512 ≤ 1 := by
      have := pow_le_pow_of_le_one hp.a_pos.le (ha_sm.trans (by norm_num)) (by omega : 1 ≤ 512)
      rw [pow_one] at this; linarith
    rw [hsp, ← mul_assoc]; exact mul_le_of_le_one_left (pow_nonneg hp.a_pos.le _) h1
  have h1990 : a ^ 1990 ≤ a ^ 768 :=
    pow_le_pow_of_le_one hp.a_pos.le hp.a_lt_one.le (by omega)
  have h768 : 6 * a ^ 768 ≤ c * a ^ 750 := by
    have hsp : a ^ 768 = a ^ 17 * (a * a ^ 750) := by rw [← pow_succ', ← pow_add]
    have h1 : 6 * a ^ 17 ≤ 1 := by
      have := pow_le_pow_of_le_one hp.a_pos.le (ha_sm.trans (by norm_num)) (by omega : 1 ≤ 17)
      rw [pow_one] at this; linarith
    rw [hsp, ← mul_assoc]
    exact (mul_le_mul h1 (mul_le_mul_of_nonneg_right hac (pow_nonneg hp.a_pos.le _))
      (by positivity [hp.a_pos]) zero_le_one).trans_eq (one_mul _)
  have h640_128 : a ^ 640 * a ^ 128 = a ^ 768 := by rw [← pow_add]
  nlinarith only [ha640, h1990, h768, h640_128, pow_nonneg hp.a_pos.le 640]

private lemma abs_core_calibration_le {n b g K : ℕ}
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
    ∀ R ∈ coreTripleRows ++ coreAlternatingRows,
      |R.eval (exactScalarEnv g H (pairConn μ'))| ≤
        c * exactScalarEnv g H (pairConn μ') (scalarVar idxW) := by
  intro hn_ov a sd hpS G' f' p' μ'
  let s : ℝ := (K : ℝ)⁻¹
  let G₀ := baseNet hn thresh
  let p₀ := baseBias g H K x
  let μ₀ := G₀.termLaw baseEmb p₀
  let y := exactScalarEnv g H (pairConn μ')
  have hsum' : ∑ π, μ' π = 1 := G'.sum_termLaw_eq_one f' p'
  obtain ⟨_, hs_val, hx_val, _⟩ := scalar_exact_and_gates_zero hn thresh hg hH hK hx0 hx1 hp
  have hy_idx : ∀ k < siteMainUsedScalars, y (scalarVar k) = exactScalarVal g H s x k :=
    fun k hk => by
    dsimp only [y]; rw [exactScalarEnv_scalarVar g H (pairConn μ') hk, hs_val, hx_val]
  have hW_e : ∀ i e : ℕ, (hi : i < 8) → aTargetExp ⟨i + 5, by omega⟩ + e = siteMainM →
      y (scalarVar idxW) = y (scalarVar (idxScaleE i)) * a ^ e := fun i e hi hsum_e => by
    rw [hy_idx idxW (by unfold idxW siteMainUsedScalars; omega),
      hy_idx (idxScaleE i) (by unfold idxScaleE siteMainUsedScalars; omega)]
    exact exactScalarVal_idxW_eq_scaleE_mul hi hsum_e
  have hsc_nn : ∀ i < 8, 0 ≤ y (scalarVar (idxScaleE i)) := fun i hi => by
    rw [hy_idx _ (by unfold idxScaleE siteMainUsedScalars; omega),
      exactScalarVal_idxScaleE g H s x hi]
    exact mul_nonneg (pow_nonneg (sq_nonneg a) g) (pow_nonneg hp.a_pos.le _)
  have hW2 := hW_e 2 480 (by omega) (by have := siteMainM_ge_48M; dsimp [aTargetExp]; omega)
  have ht : y (scalarVar idxT) = a ^ 2 := by
    rw [hy_idx _ (by unfold idxT siteMainUsedScalars; omega), exactScalarVal_idxT]
  have hq : y (scalarVar idxQCore) = a ^ 128 := by
    rw [hy_idx _ (by unfold idxQCore idxAPow2 siteMainUsedScalars; norm_num),
      exactScalarVal_idxQCore]
  have h1mt2 : y (scalarVar (idxOneMinusTPow 1)) = (1 - a ^ 2) ^ 2 := by
    rw [hy_idx _ (by unfold idxOneMinusTPow siteMainUsedScalars; omega),
      exactScalarVal_idxOneMinusTPow g H s x (k := 1) (by omega)]
  have hconn_tv : ∀ u v : Fin n, u.val < siteMainCoreCount → v.val < siteMainCoreCount →
      |connProb μ' u v - connProb μ₀ u v| ≤ a ^ 1990 := fun u v hu hv =>
    abs_connProb_cleanStar_sub_le hn thresh hg hH hK hx0 hx1 hp u v hu (.inl hv)
  have hconn_core : ∀ {i j : ℕ} (hi : i < siteMainCoreCount) (hj : j < siteMainCoreCount),
      (connPoly i j).eval y =
        connProb μ' ⟨i, hi.trans (by unfold siteMainCoreCount siteMainOverhead at *; omega)⟩
          ⟨j, hj.trans (by unfold siteMainCoreCount siteMainOverhead at *; omega)⟩ := fun hi hj =>
    eval_connPoly_exactScalarEnv hsum' _ _
      (by have := scalarBase_ge_coreCount; unfold scalarRoot; omega)
      (by have := scalarBase_ge_coreCount; unfold scalarRoot; omega)
  have hscale_bd : ∀ {i e : ℕ} (hi : i < 8) (hW : y (scalarVar idxW) = y (scalarVar (idxScaleE i)) *
      a ^ e)
      {d : ℝ}, |d| ≤ c * a ^ e → |y (scalarVar (idxScaleE i)) * d| ≤ c * y (scalarVar idxW) :=
    fun {i e} hi hW {d} hd => by
      rw [abs_mul, abs_of_nonneg (hsc_nn i hi), hW]
      calc y (scalarVar (idxScaleE i)) * |d|
          ≤ y (scalarVar (idxScaleE i)) * (c * a ^ e) :=
            mul_le_mul_of_nonneg_left hd (hsc_nn i hi)
        _ = c * (y (scalarVar (idxScaleE i)) * a ^ e) := by ring
  have ha_sm : a ≤ 1 / 1000000 :=
    exactA_le_small hg hH ⟨hp.s_pos.le, hp.s_le_one⟩ ⟨hx0.le, hx1⟩
  have hcal_exact := baseNet_noMon_cal_exact hn thresh hg hH hK hx0 hx1
  have hnoMon_tv : ∀ u v : Fin n,
      |connProb μ₀ u v - connProb (G₀.termLaw baseEmb (baseBiasNoMon g H K x)) u v| ≤
        19 * a ^ 640 := fun u v => by
    rw [connProb_termLaw, connProb_termLaw]
    exact abs_baseBias_bernProb_sub_noMon hg hH hK hx0 hx1 _
  intro R hR
  change |R.eval y| ≤ c * y (scalarVar idxW)
  rcases List.mem_append.1 hR with hR | hR
  · -- calTriple
    obtain ⟨p, -, hR⟩ := List.mem_flatMap.1 hR
    have hbp : coreB p < siteMainCoreCount :=
      (coreB_lt p).trans (by unfold siteMainCoreCount; omega)
    have hap : coreA p < siteMainCoreCount :=
      (coreA_lt p).trans (by unfold siteMainCoreCount; omega)
    have hcp : coreC p < siteMainCoreCount :=
      (coreC_lt p).trans (by unfold siteMainCoreCount; omega)
    have huc : coreU < siteMainCoreCount := by unfold coreU siteMainCoreCount; omega
    have hsh : ∀ u v : Fin n, u.val < siteMainCoreCount → v.val < siteMainCoreCount →
        |connProb μ' u v - connProb (G₀.termLaw baseEmb (baseBiasNoMon g H K x)) u v| ≤
          c * a ^ 480 := fun u v hu hv => by
      have htri := abs_sub_le (connProb μ' u v) (connProb μ₀ u v)
        (connProb (G₀.termLaw baseEmb (baseBiasNoMon g H K x)) u v)
      have h1 := hconn_tv u v hu hv
      have h2 := hnoMon_tv u v
      have h1990 : a ^ 1990 ≤ a ^ 640 := pow_le_pow_of_le_one hp.a_pos.le hp.a_lt_one.le (by omega)
      have h640 : 20 * a ^ 640 ≤ c * a ^ 480 := by
        have hsp : a ^ 640 = a ^ 159 * (a * a ^ 480) := by rw [← pow_succ', ← pow_add]
        have hsm : 20 * a ^ 159 ≤ 1 := by
          have := pow_le_pow_of_le_one hp.a_pos.le (ha_sm.trans (by norm_num)) (by omega : 1 ≤ 159)
          rw [pow_one] at this; linarith
        rw [hsp, ← mul_assoc]
        exact (mul_le_mul hsm (mul_le_mul_of_nonneg_right hac (pow_nonneg hp.a_pos.le _))
          (by positivity [hp.a_pos]) zero_le_one).trans_eq (one_mul _)
      linarith only [htri, h1, h2, h1990, h640]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl
    · simp only [eval_mul, eval_sub, eval_sVar, hconn_core hbp hap, ht]
      refine hscale_bd (by omega) hW2 ?_
      rw [← (hcal_exact.1 p).1]; exact hsh _ _ hbp hap
    · simp only [eval_mul, eval_sub, eval_sVar, hconn_core hbp hcp, ht]
      refine hscale_bd (by omega) hW2 ?_
      rw [← (hcal_exact.1 p).2.1]; exact hsh _ _ hbp hcp
    · simp only [eval_mul, eval_sub, eval_sVar, hconn_core hap hcp, ht]
      refine hscale_bd (by omega) hW2 ?_
      rw [← (hcal_exact.1 p).2.2.1]; exact hsh _ _ hap hcp
    · simp only [eval_mul, eval_sub, eval_sVar, hconn_core huc hap, hq]
      refine hscale_bd (by omega) hW2 ?_
      rw [← (hcal_exact.1 p).2.2.2.1]; exact hsh _ _ huc hap
    · simp only [eval_mul, eval_sub, eval_sVar, hconn_core huc hbp, hq, ht]
      refine hscale_bd (by omega) hW2 ?_
      rw [← (hcal_exact.1 p).2.2.2.2]; exact hsh _ _ huc hbp
  · -- calAlt
    obtain ⟨i, -, hR⟩ := List.mem_flatMap.1 hR
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hR
    have hij : i < j := by have := (List.mem_filter.1 hj).2; simpa using this
    set xi := port18Equiv.symm i; set xj := port18Equiv.symm j
    have hai : coreA xi < siteMainCoreCount :=
      (coreA_lt _).trans (by unfold siteMainCoreCount; omega)
    have hbi : coreB xi < siteMainCoreCount :=
      (coreB_lt _).trans (by unfold siteMainCoreCount; omega)
    have haj : coreA xj < siteMainCoreCount :=
      (coreA_lt _).trans (by unfold siteMainCoreCount; omega)
    have hbj : coreB xj < siteMainCoreCount :=
      (coreB_lt _).trans (by unfold siteMainCoreCount; omega)
    simp only [eval_sub, eval_mul, eval_append, eval_sVar,
      hconn_core hai haj, hconn_core hai hbj, hconn_core hbi haj, hconn_core hbi hbj, hq, h1mt2]
    rw [show y (scalarVar (idxScaleE 2)) *
          (connProb μ' ⟨coreA xi, coreA_lt_n hn xi⟩ ⟨coreA xj, coreA_lt_n hn xj⟩ - connProb μ'
            ⟨coreA xi, coreA_lt_n hn xi⟩ ⟨coreB xj, coreB_lt_n hn xj⟩ -
            connProb μ' ⟨coreB xi, coreB_lt_n hn xi⟩ ⟨coreA xj, coreA_lt_n hn xj⟩ + connProb μ'
              ⟨coreB xi, coreB_lt_n hn xi⟩ ⟨coreB xj, coreB_lt_n hn xj⟩) -
          y (scalarVar (idxScaleE 2)) * a ^ 128 * (1 - a ^ 2) ^ 2 =
        y (scalarVar (idxScaleE 2)) *
          ((connProb μ' ⟨coreA xi, coreA_lt_n hn xi⟩ ⟨coreA xj, coreA_lt_n hn xj⟩ - connProb μ'
            ⟨coreA xi, coreA_lt_n hn xi⟩ ⟨coreB xj, coreB_lt_n hn xj⟩ -
            connProb μ' ⟨coreB xi, coreB_lt_n hn xi⟩ ⟨coreA xj, coreA_lt_n hn xj⟩ + connProb μ'
              ⟨coreB xi, coreB_lt_n hn xi⟩ ⟨coreB xj, coreB_lt_n hn xj⟩) -
            a ^ 128 * (1 - a ^ 2) ^ 2) by ring]
    refine hscale_bd (by omega) hW2 ?_
    rw [← hcal_exact.2 i j hij]
    have hsh1 : ∀ u v : Fin n, u.val < siteMainCoreCount → v.val < siteMainCoreCount →
        |connProb μ' u v - connProb (G₀.termLaw baseEmb (baseBiasNoMon g H K x)) u v| ≤
          20 * a ^ 640 := fun u v hu hv => by
      have htri := abs_sub_le (connProb μ' u v) (connProb μ₀ u v)
        (connProb (G₀.termLaw baseEmb (baseBiasNoMon g H K x)) u v)
      have h1990 : a ^ 1990 ≤ a ^ 640 := pow_le_pow_of_le_one hp.a_pos.le hp.a_lt_one.le (by omega)
      linarith only [htri, hconn_tv u v hu hv, hnoMon_tv u v, h1990]
    have d1 := abs_le.1 (hsh1 ⟨coreA xi, coreA_lt_n hn xi⟩ ⟨coreA xj, coreA_lt_n hn xj⟩ hai haj)
    have d2 := abs_le.1 (hsh1 ⟨coreA xi, coreA_lt_n hn xi⟩ ⟨coreB xj, coreB_lt_n hn xj⟩ hai hbj)
    have d3 := abs_le.1 (hsh1 ⟨coreB xi, coreB_lt_n hn xi⟩ ⟨coreA xj, coreA_lt_n hn xj⟩ hbi haj)
    have d4 := abs_le.1 (hsh1 ⟨coreB xi, coreB_lt_n hn xi⟩ ⟨coreB xj, coreB_lt_n hn xj⟩ hbi hbj)
    have h80 : 80 * a ^ 640 ≤ c * a ^ 480 := by
      have hsp : a ^ 640 = a ^ 159 * (a * a ^ 480) := by rw [← pow_succ', ← pow_add]
      have hsm : 80 * a ^ 159 ≤ 1 := by
        have := pow_le_pow_of_le_one hp.a_pos.le (ha_sm.trans (by norm_num)) (by omega : 1 ≤ 159)
        rw [pow_one] at this; linarith
      rw [hsp, ← mul_assoc]
      exact (mul_le_mul hsm (mul_le_mul_of_nonneg_right hac (pow_nonneg hp.a_pos.le _))
        (by positivity [hp.a_pos]) zero_le_one).trans_eq (one_mul _)
    exact abs_le.2 ⟨by linarith only [d1.1, d2.2, d3.2, d4.1, h80],
      by linarith only [d1.2, d2.1, d3.1, d4.2, h80]⟩

/-- The realizing law satisfies the bound for every fixed core row. -/
lemma abs_core_rows_le {n b g K : ℕ}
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
    ∀ R ∈ fixedCoreRows,
      |R.eval (exactScalarEnv g H (pairConn μ'))| ≤
        c * exactScalarEnv g H (pairConn μ') (scalarVar idxW) := by
  have hmonitor := abs_core_monitor_le hn thresh hg hH hK hx0 hx1 hp hac
  have hreverse := abs_core_reverse_le hn thresh hg hH hK hx0 hx1 hp hac
  have hcalibration := abs_core_calibration_le hn thresh hg hH hK hx0 hx1 hp hac
  intro hn_ov a sd hpS G' f' p' μ' R hR
  unfold fixedCoreRows at hR
  simp only [List.mem_append] at hR
  rcases hR with (((h | h) | h) | h) | h
  · exact hmonitor R (List.mem_append.2 (.inl h))
  · exact hmonitor R (List.mem_append.2 (.inr h))
  · exact hreverse R h
  · exact hcalibration R (List.mem_append.2 (.inl h))
  · exact hcalibration R (List.mem_append.2 (.inr h))

end Percolation.SiteMain
