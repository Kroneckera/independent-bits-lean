/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.CutBounds.ClearedAssign
public import Percolation.Undecidability.Pair.SiteMain.SignedCut.AnchorLeak
public import Percolation.Undecidability.Pair.SiteMain.Sound.Roles

/-!
# Approximation of every cut after trigger extraction

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws PosetLaws.Laws
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### Per-unknown integer rounding from a violating finite hyperedge network -/

/-- The interpolated probe readings approximate all cuts of the adjusted experiment. -/
lemma cutInterpApprox_of_core_and_stars {n : ℕ} (hn_ov : siteMainOverhead ≤ n)
    {o : Fin n} (ho_ge : siteMainCoreCount ≤ o.val) {V E : Type*} [Fintype E]
    [DecidableEq E] (G : Network V E) (f : Fin n → V) {p : E → ℝ} (hp_bias : IsBias p)
    {a s : ℝ} (hp : RulerParams a s)
    (hleak_anc : lawProb (G.termLaw f p) {π | ¬NoAnchorLeak hn_ov (π.comap Subtype.val)} ≤ a ^ 105)
    (bg : Setoid (coreV n) → ℝ)
    (hread : ∀ a₁ b₁ : Fin siteMainTagsPerSide,
      |(siteMainStarData n hn_ov (a ^ 2000)).starReading (G.termLaw f p) a₁ b₁ -
        ∑ π, bg π * (siteMainStarData n hn_ov (a ^ 2000)).starNoConnProb π a₁ b₁| ≤ a ^ 400000)
    (htv_bg : (1 / 2 : ℝ) * ∑ π : Setoid (coreV n),
      |bernProb p {ω | (G.conn ω).comap (fun v : coreV n => f v.val) = π} - bg π| ≤
        4 * (siteMainStarN : ℝ) ^ 2 * a ^ 2000)
    (ce₀ : ContactExperiment 18
      (siteMainCoreData n hn_ov (some o) (fun o' h => by cases h; exact ho_ge)).L
      (fun j : Fin 18 => connProb (G.termLaw f p)
        ((siteMainCoreData n hn_ov (some o) (fun o' h => by cases h; exact ho_ge)).B j)
        ((siteMainCoreData n hn_ov (some o) (fun o' h => by cases h; exact ho_ge)).A j)))
    (ht_cal : ∀ j : Fin 18, |connProb (G.termLaw f p)
        ((siteMainCoreData n hn_ov (some o) (fun o' h => by cases h; exact ho_ge)).B j)
        ((siteMainCoreData n hn_ov (some o) (fun o' h => by cases h; exact ho_ge)).A j) - a ^ 2| ≤
      a ^ 480 / 500)
    (ht_mem : ∀ j : Fin 18, connProb (G.termLaw f p)
        ((siteMainCoreData n hn_ov (some o) (fun o' h => by cases h; exact ho_ge)).B j)
        ((siteMainCoreData n hn_ov (some o) (fun o' h => by cases h; exact ho_ge)).A j) ∈
      Set.Icc (0 : ℝ) (2 / 3))
    (ht'_mem : ∀ _ : Fin 18, a ^ 2 ∈ Set.Icc (0 : ℝ) (2 / 3))
    (hTV : (1 / 2 : ℝ) * ∑ y : PortObs 18
        (siteMainCoreData n hn_ov (some o) (fun o' h => by cases h; exact ho_ge)).L,
        |(siteMainCoreData n hn_ov (some o) (fun o' h => by cases h; exact
          ho_ge)).toPortTriple.obsLaw
          G f p y - ce₀.obsLaw y| ≤ 10000 * (18 : ℝ) ^ 2 * a ^ 80) :
    CutInterpApprox (starCutInterp hn_ov (a ^ 2000) (G.termLaw f p))
      (cutProb (ce₀.adjustRates ht_mem ht'_mem)) a (a ^ 50) := by
  classical
  let pm := siteMainCoreData n hn_ov (some o) (fun o' h => by cases h; exact ho_ge)
  let μ := G.termLaw f p
  let ce := ce₀.adjustRates ht_mem ht'_mem
  have hnn : ∀ π, 0 ≤ μ π := G.termLaw_nonneg f hp_bias
  have ha_sm := a_le_inv_million hp
  have hstar_err : ∀ id : AssignId,
      |starCutInterp hn_ov (a ^ 2000) μ id -
        lawProb μ {π | roleMatchesCut hn_ov (assignRole id) (π.comap Subtype.val)}| ≤
        3 * a ^ 100 := fun id => by
    have hr2_sm : 55 * (a ^ 2000) ^ 2 ≤ 1 / 100 := by
      have h4000 : (a ^ 2000) ^ 2 ≤ (1000000 : ℝ)⁻¹ := by
        rw [← pow_mul]; exact a_pow_le_inv_million hp (by omega)
      linarith only [h4000]
    have htv_eq : (1 / 2 : ℝ) * ∑ π : Setoid (coreV n),
        |lawProb μ {π' | π'.comap Subtype.val = π} - bg π| ≤
        4 * (siteMainStarN : ℝ) ^ 2 * a ^ 2000 := by
      have hrew : ∀ π : Setoid (coreV n),
          lawProb μ {π' | π'.comap Subtype.val = π} =
            bernProb p {ω | (G.conn ω).comap (fun v : coreV n => f v.val) = π} := fun π => by
        rw [lawProb_termLaw]; rfl
      simp_rw [hrew]; exact htv_bg
    have h1 := abs_starCutInterp_sub_prob_le hn_ov hnn (pow_pos hp.a_pos 2000) hr2_sm
      (pow_nonneg hp.a_pos.le 400000)
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg hp.a_pos.le 2000))
      (pow_nonneg hp.a_pos.le 105) id bg (fun j => hread (tagIdx id j) (tagIdx id j))
      htv_eq hleak_anc
    have ht1 : 110 / (a ^ 2000) ^ 108 * a ^ 400000 ≤ a ^ 100 := by
      have hdiv : a ^ 400000 / (a ^ 2000) ^ 108 = a ^ 184000 := by
        rw [← pow_mul, div_eq_iff (pow_pos hp.a_pos _).ne', ← pow_add]
      have hsp : a ^ 184000 = a ^ 100 * a ^ 183900 := by rw [← pow_add]
      have ha18 : a ^ 183900 ≤ (1000000 : ℝ)⁻¹ := a_pow_le_inv_million hp (by omega)
      calc 110 / (a ^ 2000) ^ 108 * a ^ 400000 = 110 * (a ^ 400000 / (a ^ 2000) ^ 108) := by ring
        _ = 110 * a ^ 184000 := by rw [hdiv]
        _ = (110 * a ^ 183900) * a ^ 100 := by rw [hsp]; ring
        _ ≤ 1 * a ^ 100 := mul_le_mul_of_nonneg_right (by linarith only [ha18]) (pow_nonneg
          hp.a_pos.le 100)
        _ = a ^ 100 := one_mul _
    have ht2 : (2 : ℝ) ^ 19 * (4 * (siteMainStarN : ℝ) ^ 2 * a ^ 2000) ≤ a ^ 100 := by
      have hsp : a ^ 2000 = a ^ 100 * a ^ 1900 := by rw [← pow_add]
      have ha1900 : a ^ 1900 ≤ ((1000000 : ℝ)⁻¹) ^ 4 :=
        (a_pow_le_pow hp (by omega : 4 ≤ 1900)).trans (pow_le_pow_left₀ hp.a_pos.le ha_sm 4)
      have hnum : (2 : ℝ) ^ 19 * (4 * (siteMainStarN : ℝ) ^ 2) * ((1000000 : ℝ)⁻¹) ^ 4 ≤ 1 := by
        unfold siteMainStarN; norm_num
      have hcoef : (2 : ℝ) ^ 19 * (4 * (siteMainStarN : ℝ) ^ 2) * a ^ 1900 ≤ 1 :=
        (mul_le_mul_of_nonneg_left ha1900 (by positivity)).trans hnum
      calc (2 : ℝ) ^ 19 * (4 * (siteMainStarN : ℝ) ^ 2 * a ^ 2000)
          = ((2 : ℝ) ^ 19 * (4 * (siteMainStarN : ℝ) ^ 2) * a ^ 1900) * a ^ 100 := by rw [hsp]; ring
        _ ≤ 1 * a ^ 100 := mul_le_mul_of_nonneg_right hcoef (pow_nonneg hp.a_pos.le 100)
        _ = a ^ 100 := one_mul _
    have ht3 : ((2 : ℝ) ^ 18 + 1) * a ^ 105 ≤ a ^ 100 := by
      have hsp : a ^ 105 = a ^ 100 * a ^ 5 := by rw [← pow_add]
      have ha5 : a ^ 5 ≤ (1000000 : ℝ)⁻¹ := a_pow_le_inv_million hp (by omega)
      calc ((2 : ℝ) ^ 18 + 1) * a ^ 105 = (((2 : ℝ) ^ 18 + 1) * a ^ 5) *
        a ^ 100 := by rw [hsp]; ring
        _ ≤ 1 * a ^ 100 := mul_le_mul_of_nonneg_right (by linarith only [ha5]) (pow_nonneg
          hp.a_pos.le 100)
        _ = a ^ 100 := one_mul _
    linarith only [h1, ht1, ht2, ht3]
  have hobs_ce_err : ∀ (φ : PortObs 18 pm.L → ℝ), (∀ y, |φ y| ≤ 1) →
      |∑ y, pm.toPortTriple.obsLaw G f p y * φ y - ce.exp φ| ≤ a ^ 50 / 2 := fun φ hφ => by
    have h1 := abs_sum_obsLaw_sub_ce_exp_le pm.toPortTriple G f p ce₀ hTV hφ
    have h2 : |ce₀.exp φ - ce.exp φ| ≤ 6 * (18 * (a ^ 480 / 500)) := by
      have hsub : ce₀.exp φ - ce.exp φ =
          ce₀.envExp (fun z : ce₀.Env => ce₀.condExp φ z - (ce₀.adjustRates ht_mem
            ht'_mem).condExp φ z) :=
        (ce₀.envExp_sub (ce₀.condExp φ) ((ce₀.adjustRates ht_mem ht'_mem).condExp φ)).symm
      rw [hsub]
      refine (ce₀.abs_envExp_le _).trans ?_
      exact (ce₀.envExp_mono fun z => (ce₀.abs_condExp_adjustRates_sub_le ht_mem ht'_mem hφ z).trans
        (mul_le_mul_of_nonneg_left ((sum_le_sum fun j _ => ht_cal j).trans_eq (by simp))
          (by norm_num))).trans_eq (ce₀.envExp_const _)
    have hsp80 : a ^ 80 = a ^ 50 * a ^ 30 := by rw [← pow_add]
    have ha30 : a ^ 30 ≤ ((1000000 : ℝ)⁻¹) ^ 2 :=
      (a_pow_le_pow hp (by omega : 2 ≤ 30)).trans (pow_le_pow_left₀ hp.a_pos.le ha_sm 2)
    have h480 : a ^ 480 ≤ a ^ 50 * a ^ 30 := by rw [← pow_add]; exact a_pow_le_pow hp (by omega)
    have htri := abs_sub_le (∑ y, pm.toPortTriple.obsLaw G f p y * φ y) (ce₀.exp φ) (ce.exp φ)
    rw [hsp80] at h1
    nlinarith only [htri, h1, h2, ha30, h480, pow_nonneg hp.a_pos.le 50]
  have h3a100 : 3 * a ^ 100 ≤ a ^ 50 / 2 := by
    have hsp : a ^ 100 = a ^ 50 * a ^ 50 := by rw [← pow_add]
    have ha50 : a ^ 50 ≤ (1000000 : ℝ)⁻¹ := a_pow_le_inv_million hp (by omega)
    rw [hsp]; nlinarith only [ha50, pow_nonneg hp.a_pos.le 50]
  refine ⟨fun id hoff1 hoff2 => ?_, fun g' t' => ?_⟩
  · have hs := hstar_err id
    rw [lawProb_roleMatchesCut_eq_sum_obsLaw hn_ov (outOpt := some o)
      (fun o' h => by cases h; exact ho_ge)] at hs
    have hfun : (fun y : PortObs 18 pm.L =>
          @ite ℝ (obsMatchesRole (assignRole id) y) (Classical.propDecidable _) 1 0) =
        fun y => @ite ℝ (y.1 = (fun j => decide (j ∈ (assignCut id).viewFin)) ∧
          (assignCut id).holds y) (Classical.propDecidable _) 1 0 :=
      funext fun y => by
        by_cases h : obsMatchesRole (assignRole id) y
        · rw [ite_eq_left h, ite_eq_left ((obsMatchesRole_std_iff hoff1 hoff2 y).1 h)]
        · rw [ite_eq_right h, ite_eq_right (fun h1 => h ((obsMatchesRole_std_iff hoff1
            hoff2 y).2 h1))]
    have hrew : ∑ y : PortObs 18 pm.L, pm.toPortTriple.obsLaw G f p y *
          (@ite ℝ (obsMatchesRole (assignRole id) y) (Classical.propDecidable _) 1 0) =
        ∑ y : PortObs 18 pm.L, pm.toPortTriple.obsLaw G f p y *
          (@ite ℝ (y.1 = (fun j => decide (j ∈ (assignCut id).viewFin)) ∧
            (assignCut id).holds y) (Classical.propDecidable _) 1 0) :=
      sum_congr rfl fun y _ => congrArg _ (congrFun hfun y)
    rw [hrew] at hs
    have ho := hobs_ce_err (fun y => @ite ℝ (y.1 = (fun j => decide (j ∈ (assignCut id).viewFin)) ∧
        (assignCut id).holds y) (Classical.propDecidable _) 1 0)
      (fun y => by split_ifs <;> norm_num)
    rw [ce_exp_cut_eq hp.a_pos ce (assignCut id), assignCut_view_card] at ho
    have htri := abs_sub_le (starCutInterp hn_ov (a ^ 2000) μ id)
      (∑ y, pm.toPortTriple.obsLaw G f p y *
        @ite ℝ (y.1 = (fun j => decide (j ∈ (assignCut id).viewFin)) ∧
          (assignCut id).holds y) (Classical.propDecidable _) 1 0)
      ((a ^ 2) ^ assignViewCard id * (1 - a ^ 2) ^ (18 - assignViewCard id) *
        cutProb ce (assignCut id))
    linarith only [htri, hs, ho, h3a100]
  · have hs1 := hstar_err (.tripleSepOmit g' t')
    have hs2 := hstar_err (.tripleSepOff g' t')
    rw [lawProb_roleMatchesCut_eq_sum_obsLaw hn_ov (outOpt := some o)
      (fun o' h => by cases h; exact ho_ge)] at hs1 hs2
    have hdiff_law :
        (∑ y, pm.toPortTriple.obsLaw G f p y *
          @ite ℝ (obsMatchesRole (assignRole (.tripleSepOmit g' t')) y)
            (Classical.propDecidable _) 1 0) -
        (∑ y, pm.toPortTriple.obsLaw G f p y *
          @ite ℝ (obsMatchesRole (assignRole (.tripleSepOff g' t')) y)
            (Classical.propDecidable _) 1 0) =
        ∑ y, pm.toPortTriple.obsLaw G f p y *
          @ite ℝ (y.1 = (fun j => decide (j ∈ (assignCut (.tripleSepOmit g' t')).viewFin)) ∧
            (assignCut (.tripleSepOmit g' t')).holds y) (Classical.propDecidable _) 1 0 := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [← mul_sub, obsMatchesRole_tripleSep_sub]
    have ho := hobs_ce_err (fun y =>
        @ite ℝ (y.1 = (fun j => decide (j ∈ (assignCut (.tripleSepOmit g' t')).viewFin)) ∧
          (assignCut (.tripleSepOmit g' t')).holds y) (Classical.propDecidable _) 1 0)
      (fun y => by split_ifs <;> norm_num)
    rw [ce_exp_cut_eq hp.a_pos ce (assignCut (.tripleSepOmit g' t')), assignCut_view_card] at ho
    have htri1 : |(starCutInterp hn_ov (a ^ 2000) μ (.tripleSepOmit g' t') -
          starCutInterp hn_ov (a ^ 2000) μ (.tripleSepOff g' t')) -
        ∑ y, pm.toPortTriple.obsLaw G f p y *
          @ite ℝ (y.1 = (fun j => decide (j ∈ (assignCut (.tripleSepOmit g' t')).viewFin)) ∧
            (assignCut (.tripleSepOmit g' t')).holds y) (Classical.propDecidable _) 1 0| ≤
        6 * a ^ 100 := by
      rw [← hdiff_law]
      set A₁ := starCutInterp hn_ov (a ^ 2000) μ (.tripleSepOmit g' t')
      set A₂ := starCutInterp hn_ov (a ^ 2000) μ (.tripleSepOff g' t')
      set B₁ := ∑ y, pm.toPortTriple.obsLaw G f p y *
          @ite ℝ (obsMatchesRole (assignRole (.tripleSepOmit g' t')) y)
            (Classical.propDecidable _) 1 0
      set B₂ := ∑ y, pm.toPortTriple.obsLaw G f p y *
          @ite ℝ (obsMatchesRole (assignRole (.tripleSepOff g' t')) y)
            (Classical.propDecidable _) 1 0
      rw [show (A₁ - A₂) - (B₁ - B₂) = (A₁ - B₁) - (A₂ - B₂) by ring]
      exact (abs_sub _ _).trans (by linarith only [hs1, hs2])
    have htri2 := abs_sub_le (starCutInterp hn_ov (a ^ 2000) μ (.tripleSepOmit g' t') -
        starCutInterp hn_ov (a ^ 2000) μ (.tripleSepOff g' t'))
      (∑ y, pm.toPortTriple.obsLaw G f p y *
        @ite ℝ (y.1 = (fun j => decide (j ∈ (assignCut (.tripleSepOmit g' t')).viewFin)) ∧
          (assignCut (.tripleSepOmit g' t')).holds y) (Classical.propDecidable _) 1 0)
      ((a ^ 2) ^ 3 * (1 - a ^ 2) ^ 15 * cutProb ce (assignCut (.tripleSepOmit g' t')))
    dsimp only [assignViewCard] at ho
    rw [show (18 : ℕ) - 3 = 15 by omega] at ho
    linarith only [htri1, htri2, ho, h3a100, pow_nonneg hp.a_pos.le 50]

end Percolation.SiteMain
