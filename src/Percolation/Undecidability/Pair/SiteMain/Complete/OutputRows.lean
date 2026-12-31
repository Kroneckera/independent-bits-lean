/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.BaseNet.Ruler
public import Percolation.Undecidability.Pair.SiteMain.Complete.Scalars

/-!
# Bounds on the output and complementarity rows

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws PosetLaws.Laws
open PosetLaws.PolyList (eval_append eval_mul eval_sub)
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-- Error in reading a scaled conditional hit from an output connection. -/
lemma abs_output_connection_sub_hit_le {n b g K : ℕ}
    (hn : b + siteMainOverhead ≤ n) (thresh : Fin b → Fin (K + 1)) (hg : 1 ≤ g)
    {H : ℤ} (hH : 1 ≤ H) (hK : 1 ≤ K) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hp : RulerParams (exactA g H ((K : ℝ)⁻¹) x) ((K : ℝ)⁻¹))
    (i : Fin b) (p : Port18) :
    let hn_ov : siteMainOverhead ≤ n := by omega
    let a := exactA g H ((K : ℝ)⁻¹) x
    let sd := siteMainStarData n hn_ov (a ^ 2000)
    let hpS := starParams_siteMainStarData hn_ov hp
    let G' := cleanStarNet hpS.h_pos sd (baseNet hn thresh) baseEmb
    let f' := cleanStarEmb sd (baseEmb (K := K))
    let p' := cleanStarBias sd (baseBias g H K x) (a ^ 400000)
    let μ' := G'.termLaw f' p'
    let ce := rulerContactExp K hK outPortX0 outPortY0 thresh (a ^ 2)
      (sq_pos_of_pos hp.a_pos) hp.t_lt_one
    |connProb μ' ⟨coreB p, coreB_lt_n hn p⟩ ⟨outLabel i.val, outLabel_lt i.isLt hn⟩ -
      a ^ 2 * outputHit ce i p| ≤ 34 * a ^ 4 + a ^ 128 + 19 * a ^ 640 + a ^ 1990 := by
  intro hn_ov a sd hpS G' f' p' μ' ce
  let G₀ := baseNet hn thresh
  let μ₀ := G₀.termLaw baseEmb (baseBias g H K x)
  let v : Fin n := ⟨outLabel i.val, outLabel_lt i.isLt hn⟩
  let u : Fin n := ⟨coreB p, coreB_lt_n hn p⟩
  have d1 := abs_connProb_cleanStar_sub_le hn thresh hg hH hK hx0 hx1 hp u v
    ((coreB_lt p).trans (by unfold siteMainCoreCount; omega))
    (.inr (by dsimp only [v, outLabel]; omega))
  have d2 : |connProb μ₀ u v - connProb (G₀.termLaw baseEmb (baseBiasClean g H K x)) u v| ≤
      a ^ 128 + 19 * a ^ 640 := by
    rw [connProb_termLaw, connProb_termLaw]
    exact abs_baseBias_bernProb_sub_clean hg hH hK hx0 hx1 _
  have d3 := (baseNet_clean_ruler_eq hn thresh hg hH hK hx0 hx1).2.2.2.2 p i
  refine (abs_sub_le _ (connProb μ₀ u v) _).trans ?_
  refine (add_le_add d1 ((abs_sub_le _ _ _).trans (add_le_add d2 d3))).trans_eq ?_
  ring

private lemma complementarity_error_le {a s c : ℝ} (hp : RulerParams a s)
    (hac : 100 * a ≤ c) :
    2 * (34 * a ^ 4 + a ^ 128 + 19 * a ^ 640 + a ^ 1990) ≤ c * a ^ 3 := by
  have ha_sm := a_le_inv_million hp
  have hca4 : 100 * a ^ 4 ≤ c * a ^ 3 := by
    calc 100 * a ^ 4 = (100 * a) * a ^ 3 := by ring
      _ ≤ c * a ^ 3 := mul_le_mul_of_nonneg_right hac (pow_nonneg hp.a_pos.le 3)
  have h10 : 2 * (a ^ 128 + 19 * a ^ 640 + a ^ 1990) ≤ 32 * a ^ 4 := by
    have h128' : a ^ 128 ≤ a ^ 5 := pow_le_pow_of_le_one hp.a_pos.le hp.a_lt_one.le (by omega)
    have h640' : a ^ 640 ≤ a ^ 5 := pow_le_pow_of_le_one hp.a_pos.le hp.a_lt_one.le (by omega)
    have h1990' : a ^ 1990 ≤ a ^ 5 := pow_le_pow_of_le_one hp.a_pos.le hp.a_lt_one.le (by omega)
    have ha5 : a ^ 5 ≤ a ^ 4 := pow_le_pow_of_le_one hp.a_pos.le hp.a_lt_one.le (by omega)
    have h42a : 42 * a ^ 5 ≤ 32 * a ^ 4 := by
      have ha5_eq : a ^ 5 = a ^ 4 * a := by ring
      have ha_half : 42 * a ≤ 32 := by linarith
      rw [ha5_eq]
      nlinarith only [ha_half, pow_nonneg hp.a_pos.le 4]
    linarith only [h128', h640', h1990', ha5, h42a]
  linarith only [h10, hca4]

/-- The realizing law satisfies the output and complementarity bounds. -/
lemma abs_dynOut_rows_le {n b g K : ℕ}
    (hn : b + siteMainOverhead ≤ n) (thresh : Fin b → Fin (K + 1)) (hg : 1 ≤ g)
    {H : ℤ} (hH : 1 ≤ H) (hK : 1 ≤ K) {x c : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hp : RulerParams (exactA g H ((K : ℝ)⁻¹) x) ((K : ℝ)⁻¹))
    (hac : 100 * exactA g H ((K : ℝ)⁻¹) x ≤ c)
    (hce_x : ∀ l : Fin b,
      |outputHit (rulerContactExp K hK outPortX0 outPortY0 thresh
          ((exactA g H ((K : ℝ)⁻¹) x) ^ 2) (sq_pos_of_pos hp.a_pos) hp.t_lt_one) l outPortX0 -
        ((thresh l).val : ℝ) / (K : ℝ)| ≤ c * exactA g H ((K : ℝ)⁻¹) x)
    (hce_y : ∀ l : Fin b,
      |outputHit (rulerContactExp K hK outPortX0 outPortY0 thresh
          ((exactA g H ((K : ℝ)⁻¹) x) ^ 2) (sq_pos_of_pos hp.a_pos) hp.t_lt_one) l outPortY0 -
        ((K - (thresh l).val : ℕ) : ℝ) / (K : ℝ)| ≤ c * exactA g H ((K : ℝ)⁻¹) x) :
    let hn_ov : siteMainOverhead ≤ n := by omega
    let a := exactA g H ((K : ℝ)⁻¹) x
    let sd := siteMainStarData n hn_ov (a ^ 2000)
    let hpS := starParams_siteMainStarData hn_ov hp
    let G' := cleanStarNet hpS.h_pos sd (baseNet hn thresh) baseEmb
    let f' := cleanStarEmb sd (baseEmb (K := K))
    let p' := cleanStarBias sd (baseBias g H K x) (a ^ 400000)
    let μ' := G'.termLaw f' p'
    ∀ R ∈ dynOutRows b,
      |R.eval (exactScalarEnv g H (pairConn μ'))| ≤
        3 * c * exactScalarEnv g H (pairConn μ') (scalarVar idxW) := by
  intro hn_ov a sd hpS G' f' p' μ'
  let s : ℝ := (K : ℝ)⁻¹
  let G₀ := baseNet hn thresh
  let p₀ := baseBias g H K x
  let μ₀ := G₀.termLaw baseEmb p₀
  let y := exactScalarEnv g H (pairConn μ')
  change ∀ R ∈ dynOutRows b, |R.eval y| ≤ 3 * c * y (scalarVar idxW)
  have hsum' : ∑ π, μ' π = 1 := G'.sum_termLaw_eq_one f' p'
  obtain ⟨_, hs_val, hx_val, _⟩ := scalar_exact_and_gates_zero hn thresh hg hH hK hx0 hx1 hp
  have hy_idx : ∀ k < siteMainUsedScalars, y (scalarVar k) = exactScalarVal g H s x k :=
    fun k hk => by
    dsimp only [y]; rw [exactScalarEnv_scalarVar g H (pairConn μ') hk, hs_val, hx_val]
  have hsc_nn : ∀ i < 8, 0 ≤ y (scalarVar (idxScaleE i)) := fun i hi => by
    rw [hy_idx _ (by unfold idxScaleE siteMainUsedScalars; omega),
      exactScalarVal_idxScaleE g H s x hi]
    exact mul_nonneg (pow_nonneg (sq_nonneg a) g) (pow_nonneg hp.a_pos.le _)
  have hW4 : y (scalarVar idxW) = y (scalarVar (idxScaleE 4)) * a ^ 1200 := by
    rw [hy_idx idxW (by unfold idxW siteMainUsedScalars; omega),
      hy_idx (idxScaleE 4) (by unfold idxScaleE siteMainUsedScalars; omega)]
    exact exactScalarVal_idxW_eq_scaleE_mul (by omega)
      (by have := siteMainM_ge_48M; dsimp [aTargetExp]; omega)
  have hW1 : y (scalarVar idxW) = y (scalarVar (idxScaleE 1)) * a ^ 3 := by
    rw [hy_idx idxW (by unfold idxW siteMainUsedScalars; omega),
      hy_idx (idxScaleE 1) (by unfold idxScaleE siteMainUsedScalars; omega)]
    exact exactScalarVal_idxW_eq_scaleE_mul (by omega)
      (by have := siteMainM_ge_48M; dsimp [aTargetExp]; omega)
  have hsig : y (scalarVar idxSigCore) = a ^ 640 := by
    rw [hy_idx _ (by unfold idxSigCore idxAExp idxAExpStep siteMainUsedScalars; omega),
      exactScalarVal_idxSigCore]
  have ht : y (scalarVar idxT) = a ^ 2 := by
    rw [hy_idx _ (by unfold idxT siteMainUsedScalars; omega), exactScalarVal_idxT]
  have ha_sm : a ≤ 1 / 1000000 :=
    exactA_le_small hg hH ⟨hp.s_pos.le, hp.s_le_one⟩ ⟨hx0.le, hx1⟩
  have hconn_tv_out : ∀ (u : Fin n) (i : Fin b), u.val < siteMainCoreCount →
      |connProb μ' u ⟨outLabel i.val, outLabel_lt i.isLt hn⟩ -
        connProb μ₀ u ⟨outLabel i.val, outLabel_lt i.isLt hn⟩| ≤ a ^ 1990 := fun u i hu =>
    abs_connProb_cleanStar_sub_le hn thresh hg hH hK hx0 hx1 hp u _ hu
      (.inr (by dsimp only [outLabel]; omega))
  have hconn_co : ∀ {v : ℕ} (hv : v < siteMainCoreCount) (i : Fin b),
      (connPoly v (outLabel i.val)).eval y =
        connProb μ' ⟨v, hv.trans (by unfold siteMainCoreCount siteMainOverhead at *; omega)⟩
          ⟨outLabel i.val, outLabel_lt i.isLt hn⟩ := fun hv i =>
    eval_connPoly_exactScalarEnv hsum' _ _
      (by have := scalarBase_ge_coreCount; unfold scalarRoot; omega)
      (by have := scalarBase_add_leaves_lt_overhead; unfold outLabel scalarRoot; omega)
  have hmon_exact := baseNet_core_monitors_exact (g := g) hn thresh H x
  have h2 : 2 * a ^ 1990 ≤ 3 * c * a ^ 1200 := by
    have h1 : 2 * a ^ 789 ≤ 1 := by
      have := pow_le_pow_of_le_one hp.a_pos.le (ha_sm.trans (by norm_num)) (by omega : 1 ≤ 789)
      rw [pow_one] at this; linarith
    have hac1 : a ≤ 3 * c := by linarith [hp.a_pos]
    have hsp : a ^ 1990 = a ^ 789 * (a * a ^ 1200) := by rw [← pow_succ', ← pow_add]
    rw [hsp, ← mul_assoc]
    exact (mul_le_mul h1 (mul_le_mul_of_nonneg_right hac1 (pow_nonneg hp.a_pos.le _))
      (by positivity [hp.a_pos]) zero_le_one).trans_eq (one_mul _)
  intro R hR
  obtain ⟨i, hi_rng, hR⟩ := List.mem_flatMap.1 hR
  have hi : i < b := List.mem_range.1 hi_rng
  let iF : Fin b := ⟨i, hi⟩
  unfold dynOutRowsOne at hR
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with hR | rfl | rfl
  · -- Output monitor for port `p`
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hR
    have hzp : coreZ p < siteMainCoreCount :=
      (coreZ_lt p).trans (by unfold siteMainCoreCount; omega)
    have hap : coreA p < siteMainCoreCount :=
      (coreA_lt p).trans (by unfold siteMainCoreCount; omega)
    simp only [eval_mul, eval_sub, eval_sVar, hconn_co hzp ⟨i, hi⟩, hconn_co hap ⟨i, hi⟩, hsig]
    rw [abs_mul, abs_of_nonneg (hsc_nn 4 (by omega)), hW4,
      mul_left_comm (3 * c)]
    refine mul_le_mul_of_nonneg_left ?_ (hsc_nn 4 (by omega))
    change |connProb μ' ⟨coreZ p, coreZ_lt_n hn p⟩ ⟨outLabel i, outLabel_lt hi hn⟩ -
      a ^ 640 * connProb μ' ⟨coreA p, coreA_lt_n hn p⟩ ⟨outLabel i, outLabel_lt hi hn⟩| ≤ 3 *
        c * a ^ 1200
    have hneZ : (⟨outLabel i, outLabel_lt hi hn⟩ : Fin n) ≠ ⟨coreZ p, coreZ_lt_n hn p⟩ :=
      fun h => by
      have hval : outLabel i = coreZ p := congrArg Fin.val h; have := coreZ_lt p; unfold outLabel
          siteMainOverhead at hval; omega
    have hneB : (⟨outLabel i, outLabel_lt hi hn⟩ : Fin n) ≠ ⟨coreB p, coreB_lt_n hn p⟩ :=
      fun h => by
      have hval : outLabel i = coreB p := congrArg Fin.val h; have := coreB_lt p; unfold outLabel
          siteMainOverhead at hval; omega
    have heq0 := (hmon_exact.1 p).2.2 ⟨outLabel i, outLabel_lt hi hn⟩ hneZ hneB
    have d1 := hconn_tv_out ⟨coreZ p, coreZ_lt_n hn p⟩ iF hzp
    have d2 := hconn_tv_out ⟨coreA p, coreA_lt_n hn p⟩ iF hap
    rw [show connProb μ' ⟨coreZ p, coreZ_lt_n hn p⟩ ⟨outLabel i, outLabel_lt hi hn⟩ - a ^ 640 *
      connProb μ' ⟨coreA p, coreA_lt_n hn p⟩ ⟨outLabel i, outLabel_lt hi hn⟩ =
        (connProb μ' ⟨coreZ p, coreZ_lt_n hn p⟩ ⟨outLabel i, outLabel_lt hi hn⟩ - connProb μ₀
          ⟨coreZ p, coreZ_lt_n hn p⟩ ⟨outLabel i, outLabel_lt hi hn⟩) -
        a ^ 640 * (connProb μ' ⟨coreA p, coreA_lt_n hn p⟩ ⟨outLabel i, outLabel_lt hi hn⟩ -
          connProb μ₀ ⟨coreA p, coreA_lt_n hn p⟩ ⟨outLabel i, outLabel_lt hi hn⟩) by
        rw [heq0]; ring]
    refine ((abs_sub _ _).trans (add_le_add d1 ?_)).trans (by rw [← two_mul]; exact h2)
    rw [abs_mul, abs_of_nonneg (pow_nonneg hp.a_pos.le 640)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hp.a_pos.le hp.a_lt_one.le)).trans d2
  · -- Output monitor for switch `coreW`
    have hwc : coreW < siteMainCoreCount := by unfold coreW siteMainCoreCount; omega
    have ha0c : coreA (port18Equiv.symm 0) < siteMainCoreCount :=
      (coreA_lt _).trans (by unfold siteMainCoreCount; omega)
    simp only [eval_mul, eval_sub, eval_sVar, hconn_co hwc ⟨i, hi⟩, hconn_co ha0c ⟨i, hi⟩, hsig]
    rw [abs_mul, abs_of_nonneg (hsc_nn 4 (by omega)), hW4,
      mul_left_comm (3 * c)]
    refine mul_le_mul_of_nonneg_left ?_ (hsc_nn 4 (by omega))
    change |connProb μ' ⟨coreW, coreW_lt_n hn⟩ ⟨outLabel i, outLabel_lt hi hn⟩ -
      a ^ 640 * connProb μ' ⟨coreA (port18Equiv.symm 0), coreA_lt_n hn _⟩ ⟨outLabel i,
        outLabel_lt hi hn⟩| ≤ 3 * c * a ^ 1200
    have hneW : (⟨outLabel i, outLabel_lt hi hn⟩ : Fin n) ≠ ⟨coreW, coreW_lt_n hn⟩ := fun h => by
      have hval : outLabel i = coreW := congrArg Fin.val h; unfold outLabel coreW
          siteMainOverhead at hval; omega
    have hneU : (⟨outLabel i, outLabel_lt hi hn⟩ : Fin n) ≠ ⟨coreU, coreU_lt_n hn⟩ := fun h => by
      have hval : outLabel i = coreU := congrArg Fin.val h; unfold outLabel coreU
          siteMainOverhead at hval; omega
    have heq0 := hmon_exact.2.2.2 ⟨outLabel i, outLabel_lt hi hn⟩ hneW hneU
    have d1 := hconn_tv_out ⟨coreW, coreW_lt_n hn⟩ iF hwc
    have d2 := hconn_tv_out ⟨coreA (port18Equiv.symm 0), coreA_lt_n hn _⟩ iF ha0c
    rw [show connProb μ' ⟨coreW, coreW_lt_n hn⟩ ⟨outLabel i, outLabel_lt hi hn⟩ - a ^ 640 *
      connProb μ' ⟨coreA (port18Equiv.symm 0), coreA_lt_n hn _⟩ ⟨outLabel i, outLabel_lt hi hn⟩ =
        (connProb μ' ⟨coreW, coreW_lt_n hn⟩ ⟨outLabel i, outLabel_lt hi hn⟩ - connProb μ₀ ⟨coreW,
          coreW_lt_n hn⟩ ⟨outLabel i, outLabel_lt hi hn⟩) -
        a ^ 640 * (connProb μ' ⟨coreA (port18Equiv.symm 0), coreA_lt_n hn _⟩ ⟨outLabel i,
          outLabel_lt hi hn⟩ -
          connProb μ₀ ⟨coreA (port18Equiv.symm 0), coreA_lt_n hn _⟩ ⟨outLabel i,
            outLabel_lt hi hn⟩) by rw [heq0]; ring]
    refine ((abs_sub _ _).trans (add_le_add d1 ?_)).trans (by rw [← two_mul]; exact h2)
    rw [abs_mul, abs_of_nonneg (pow_nonneg hp.a_pos.le 640)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hp.a_pos.le hp.a_lt_one.le)).trans d2
  · -- Output complementarity `p_i + q_i - a ^ 2`
    have hbx : coreB outPortX0 < siteMainCoreCount :=
      (coreB_lt _).trans (by unfold siteMainCoreCount; omega)
    have hby : coreB outPortY0 < siteMainCoreCount :=
      (coreB_lt _).trans (by unfold siteMainCoreCount; omega)
    simp only [eval_mul, eval_sub, eval_append, eval_sVar, hconn_co hbx ⟨i, hi⟩,
      hconn_co hby ⟨i, hi⟩, ht]
    rw [abs_mul, abs_of_nonneg (hsc_nn 1 (by omega)), hW1,
      mul_left_comm (3 * c)]
    refine mul_le_mul_of_nonneg_left ?_ (hsc_nn 1 (by omega))
    change |connProb μ' ⟨coreB outPortX0, coreB_lt_n hn outPortX0⟩ ⟨outLabel i, outLabel_lt hi hn⟩ +
      connProb μ' ⟨coreB outPortY0, coreB_lt_n hn outPortY0⟩ ⟨outLabel i, outLabel_lt hi hn⟩ -
        a ^ 2| ≤ 3 * c * a ^ 3
    let ce := rulerContactExp K hK outPortX0 outPortY0 thresh (a ^ 2) (sq_pos_of_pos hp.a_pos)
        hp.t_lt_one
    have hcl_tv := abs_output_connection_sub_hit_le hn thresh hg hH hK hx0 hx1 hp iF
    have hsum1 : ((thresh iF).val : ℝ) / (K : ℝ) + ((K - (thresh iF).val : ℕ) : ℝ) / (K : ℝ) =
        1 := by
      have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hle : (thresh iF).val ≤ K := Nat.lt_succ_iff.1 (thresh iF).isLt
      rw [← add_div, ← Nat.cast_add, Nat.add_sub_cancel' hle, div_self hK_ne]
    have hhit_sum : |a ^ 2 * outputHit ce iF outPortX0 + a ^ 2 * outputHit ce iF outPortY0 -
        a ^ 2| ≤
        2 * c * a ^ 3 := by
      rw [show a ^ 2 * outputHit ce iF outPortX0 + a ^ 2 * outputHit ce iF outPortY0 - a ^ 2 =
          a ^ 2 * ((outputHit ce iF outPortX0 - ((thresh iF).val : ℝ) / (K : ℝ)) +
            (outputHit ce iF outPortY0 - ((K - (thresh iF).val : ℕ) : ℝ) / (K : ℝ))) by
          have := hsum1; linear_combination a ^ 2 * this]
      rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
      have hadd := (abs_add_le _ _).trans (add_le_add (hce_x iF) (hce_y iF))
      calc a ^ 2 * _ ≤ a ^ 2 * (c * a + c * a) := mul_le_mul_of_nonneg_left hadd (sq_nonneg a)
        _ = 2 * c * a ^ 3 := by ring
    have hsmall := complementarity_error_le hp hac
    have dx := hcl_tv outPortX0
    have dy := hcl_tv outPortY0
    let u := connProb μ' ⟨coreB outPortX0, coreB_lt_n hn outPortX0⟩ ⟨outLabel i, outLabel_lt hi hn⟩
    let v := connProb μ' ⟨coreB outPortY0, coreB_lt_n hn outPortY0⟩ ⟨outLabel i, outLabel_lt hi hn⟩
    let p := a ^ 2 * outputHit ce iF outPortX0
    let q := a ^ 2 * outputHit ce iF outPortY0
    have htri : |u + v - a ^ 2| ≤ |u - p| + |v - q| + |p + q - a ^ 2| := by
      rw [show u + v - a ^ 2 = ((u - p) + (v - q)) + (p + q - a ^ 2) by ring]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    change |u - p| ≤ _ at dx
    change |v - q| ≤ _ at dy
    change |p + q - a ^ 2| ≤ _ at hhit_sum
    exact htri.trans (by linarith only [dx, dy, hhit_sum, hsmall])

end Percolation.SiteMain
