/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.BaseNet.Ruler
public import Percolation.Undecidability.Pair.SiteMain.Complete.Scalars
public import Percolation.Undecidability.Pair.SiteMain.CutBounds.ClearedAssign
public import Percolation.Undecidability.Pair.SiteMain.SignedCut.AnchorLeak

/-!
# The interpolation error in the realizing network

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws PosetLaws.Laws
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### `CutInterpApprox` at tolerance `a ^ 50` on `cleanStarNet` -/

private lemma restricted_variation_le {n : ℕ} {μ ν : Setoid (Fin n) → ℝ} {δ : ℝ}
    (hμ : ∑ π, μ π = 1) (hν : ∑ π, ν π = 1)
    (h : ∀ E : Set (Setoid (coreV n)), |lawProb μ {π | π.comap Subtype.val ∈ E} -
      lawProb ν {π | π.comap Subtype.val ∈ E}| ≤ δ) :
    (1 / 2 : ℝ) * ∑ π : Setoid (coreV n),
        |lawProb μ {σ | σ.comap Subtype.val = π} - lawProb ν {σ | σ.comap Subtype.val =
          π}| ≤ δ := by
  classical
  have htot : ∀ (q₁ q₂ : Setoid (coreV n) → ℝ),
      ∑ π, q₁ π = 1 → ∑ π, q₂ π = 1 →
      (1 / 2 : ℝ) * ∑ π, |q₁ π - q₂ π| =
        (∑ π, if q₂ π ≤ q₁ π then q₁ π else 0) - (∑ π, if q₂ π ≤ q₁ π then q₂ π else 0) := by
    intro q₁ q₂ h1 h2
    have hsplit : ∑ π, |q₁ π - q₂ π| =
        (∑ π ∈ univ.filter (fun π => q₂ π ≤ q₁ π), (q₁ π - q₂ π)) +
        (∑ π ∈ univ.filter (fun π => ¬q₂ π ≤ q₁ π), (q₂ π - q₁ π)) := by
      rw [← sum_filter_add_sum_filter_not univ (fun π => q₂ π ≤ q₁ π)]
      congr 1
      · refine sum_congr rfl fun π hπ => abs_of_nonneg (sub_nonneg.2 (mem_filter.1 hπ).2)
      · refine sum_congr rfl fun π hπ => by
          rw [abs_of_neg (sub_neg.2 (not_le.1 (mem_filter.1 hπ).2))]; ring
    have hzero : (∑ π ∈ univ.filter (fun π => q₂ π ≤ q₁ π), (q₁ π - q₂ π)) +
        (∑ π ∈ univ.filter (fun π => ¬q₂ π ≤ q₁ π), (q₁ π - q₂ π)) = 0 := by
      rw [sum_filter_add_sum_filter_not, sum_sub_distrib, h1, h2, sub_self]
    have hneg : ∑ π ∈ univ.filter (fun π => ¬q₂ π ≤ q₁ π), (q₂ π - q₁ π) =
        -(∑ π ∈ univ.filter (fun π => ¬q₂ π ≤ q₁ π), (q₁ π - q₂ π)) := by
      rw [← sum_neg_distrib]; refine sum_congr rfl fun π _ => by ring
    have hpos_eq : (∑ π, if q₂ π ≤ q₁ π then q₁ π else 0) -
        (∑ π, if q₂ π ≤ q₁ π then q₂ π else 0) =
        ∑ π ∈ univ.filter (fun π => q₂ π ≤ q₁ π), (q₁ π - q₂ π) := by
      rw [← sum_sub_distrib, sum_filter]
      refine sum_congr rfl fun π _ => by split_ifs <;> ring
    linarith only [hsplit, hzero, hneg, hpos_eq]
  let f : coreV n → Fin n := Subtype.val
  let E := {π | lawComap f ν π ≤ lawComap f μ π}
  simp_rw [← lawComap_apply_eq_lawProb]
  rw [htot _ _ ((sum_lawComap f μ).trans hμ) ((sum_lawComap f ν).trans hν)]
  have he := h E
  rw [← lawProb_lawComap, ← lawProb_lawComap] at he
  refine le_trans ?_ ((le_abs_self _).trans he)
  simp only [lawProb_def, Set.indicator_apply, E, Set.mem_ofPred_eq, f, le_refl]

/-- Uniform accuracy of the interpolated cuts after adding the star probes. -/
lemma cutInterpApprox_cleanStar {n b g K : ℕ}
    (hn : b + siteMainOverhead ≤ n) (thresh : Fin b → Fin (K + 1)) (hg : 1 ≤ g)
    {H : ℤ} (hH : 1 ≤ H) (hK : 1 ≤ K) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hp : RulerParams (exactA g H ((K : ℝ)⁻¹) x) ((K : ℝ)⁻¹)) :
    let hn_ov : siteMainOverhead ≤ n := by omega
    let a := exactA g H ((K : ℝ)⁻¹) x
    let sd := siteMainStarData n hn_ov (a ^ 2000)
    let hpS := starParams_siteMainStarData hn_ov hp
    let G' := cleanStarNet hpS.h_pos sd (baseNet hn thresh) baseEmb
    let f' := cleanStarEmb sd (baseEmb (K := K))
    let p' := cleanStarBias sd (baseBias g H K x) (a ^ 400000)
    let μ' := G'.termLaw f' p'
    let ce := rulerContactExp K hK outPortX0 outPortY0 thresh (a ^ 2) (sq_pos_of_pos hp.a_pos)
        hp.t_lt_one
    CutInterpApprox (starCutInterp hn_ov (a ^ 2000) μ') (cutProb ce) a (a ^ 50) := by
  classical
  intro hn_ov a sd hpS G' f' p' μ' ce
  let s : ℝ := (K : ℝ)⁻¹
  let r : ℝ := a ^ 2000
  let ε : ℝ := a ^ 400000
  let G₀ := baseNet hn thresh
  let p₀ := baseBias g H K x
  let μ₀ := G₀.termLaw baseEmb p₀
  let μC := G₀.termLaw baseEmb (baseBiasClean g H K x)
  have hreal := cleanStars_realize_sharp sd hpS G₀ baseEmb (isBias_baseBias hg hH hK hx0 hx1)
  have hclean_eq := baseNet_clean_ruler_eq hn thresh hg hH hK hx0 hx1
  -- Background law `bg` on `coreV n` from `μ₀`
  let bg : Setoid (coreV n) → ℝ := fun π => lawProb μ₀ {π' | π'.comap Subtype.val = π}
  have hcore_not_loc : ∀ v : coreV n, ∀ sl, sd.loc sl ≠ v.val := fun v sl hEq => by
    have hge := siteMainCoreCount_le_starSlotIdx sl
    have hv36 : v.val.val < 36 := (mem_filter.1 v.property).2
    have hval := congrArg Fin.val hEq; dsimp [sd, siteMainStarData] at hval
    unfold siteMainCoreCount at hge; omega
  have hcomap_eq : ∀ ω : BaseE K ⊕ CleanStarSite siteMainArms siteMainTagsPerSide
      siteMainTagsPerSide → Bool,
      (G'.termPartition f' ω).comap Subtype.val =
      ((G'.conn ω).comap Sum.inl).comap (fun v : coreV n => baseEmb v.val) := fun ω => by
    ext v₁ v₂
    change G'.conn ω (f' v₁.val) (f' v₂.val) ↔ G'.conn ω (.inl (baseEmb v₁.val)) (.inl
      (baseEmb v₂.val))
    dsimp only [f']
    rw [cleanStarEmb_of_notMem_range sd baseEmb (hcore_not_loc v₁),
      cleanStarEmb_of_notMem_range sd baseEmb (hcore_not_loc v₂)]
  have hbg_read : ∀ a' b' : Fin siteMainTagsPerSide,
      ∑ π : Setoid (coreV n), bg π * sd.starNoConnProb π a' b' =
      bernExp p₀ (fun ω₀ => sd.starNoConnProb ((G₀.conn ω₀).comap fun v : sd.V => baseEmb v.val)
        a' b') := by
    intro a' b'
    have hterm : ∀ π : Setoid (coreV n),
        bg π * sd.starNoConnProb π a' b' =
        bernExp p₀ (fun ω₀ =>
          sd.starNoConnProb π a' b' *
            if (G₀.conn ω₀).comap (fun v : coreV n => baseEmb v.val) = π then 1 else 0) :=
              fun π => by
      dsimp only [bg]
      rw [lawProb_termLaw, bernProb_def, mul_comm, ← bernExp_const_mul]
      rfl
    rw [sum_congr rfl (fun π _ => hterm π), ← bernExp_finset_sum]
    refine bernExp_congr p₀ fun ω₀ => ?_
    rw [sum_eq_single ((G₀.conn ω₀).comap fun v : coreV n => baseEmb v.val)]
    · simp only [↓reduceIte, mul_one]; rfl
    · intro π _ hne; simp [hne.symm]
    · intro h; exact absurd (mem_univ _) h
  have htv_evt : ∀ E : Set (Setoid (coreV n)),
      |lawProb μ' {π' | π'.comap Subtype.val ∈ E} -
        lawProb μ₀ {π' | π'.comap Subtype.val ∈ E}| ≤ a ^ 1990 := fun E => by
    rw [lawProb_termLaw, lawProb_termLaw]
    have hset : {ω | G'.termPartition f' ω ∈ {π' | π'.comap Subtype.val ∈ E}} =
        {ω | (G'.conn ω).comap Sum.inl ∈ {π | π.comap (fun v : coreV n => baseEmb v.val) ∈ E}} := by
      ext ω; simp [hcomap_eq]
    rw [hset]
    exact (hreal.2.2.2 {π : Setoid (BaseV n K) |
      π.comap (fun v : coreV n => baseEmb v.val) ∈ E}).trans (four_starN_sq_mul_r_le hp)
  have htv_core := restricted_variation_le (G'.sum_termLaw_eq_one f' p')
    (G₀.sum_termLaw_eq_one baseEmb p₀) htv_evt
  have hleak_bd : lawProb μ' {π | ¬NoAnchorLeak hn_ov (π.comap Subtype.val)} ≤
      a ^ 128 + 19 * a ^ 640 + a ^ 1990 := by
    have h1 : |lawProb μ' {π' | ¬NoAnchorLeak hn_ov (π'.comap Subtype.val)} -
        lawProb μ₀ {π' | ¬NoAnchorLeak hn_ov (π'.comap Subtype.val)}| ≤ a ^ 1990 :=
      htv_evt {π | ¬NoAnchorLeak hn_ov π}
    have h2 : |lawProb μ₀ {π' | ¬NoAnchorLeak hn_ov (π'.comap Subtype.val)} -
        lawProb μC {π' | ¬NoAnchorLeak hn_ov (π'.comap Subtype.val)}| ≤ a ^ 128 + 19 * a ^ 640 := by
      rw [lawProb_termLaw, lawProb_termLaw]
      exact abs_baseBias_bernProb_sub_clean hg hH hK hx0 hx1 _
    have h0 := hclean_eq.1
    rw [h0, sub_zero] at h2
    linarith only [(abs_le.1 h1).2, (abs_le.1 h2).2]
  have ha_sm : a ≤ 1 / 1000000 :=
    exactA_le_small hg hH ⟨hp.s_pos.le, hp.s_le_one⟩ ⟨hx0.le, hx1⟩
  have hr2 : 55 * r ^ 2 ≤ 1 / 100 := by
    have hr1 : r ≤ 1 / 1000000 :=
      (pow_le_pow_of_le_one hp.a_pos.le (ha_sm.trans (by norm_num)) (by omega : 1 ≤ 2000)).trans
        (by rw [pow_one]; exact ha_sm)
    nlinarith only [hr1, pow_nonneg hp.a_pos.le 2000]
  have herr_id : ∀ id : AssignId,
      |starCutInterp hn_ov r μ' id -
        lawProb μC {π | roleMatchesCut hn_ov (assignRole id) (π.comap Subtype.val)}| ≤ a ^ 50 := by
    intro id
    have h1 := abs_starCutInterp_sub_prob_le hn_ov (G'.termLaw_nonneg f' hreal.1)
      (r := r) (errR := 8 * (ε ^ 10 + (siteMainStarN : ℝ) * ε ^ 60))
      (errTV := a ^ 1990) (errLeak := a ^ 128 + 19 * a ^ 640 + a ^ 1990)
      (pow_pos hp.a_pos 2000) hr2 (by positivity [hp.a_pos]) (pow_nonneg hp.a_pos.le _)
      (by positivity [hp.a_pos]) id bg
      (fun j => by rw [hbg_read]; exact hreal.2.2.1 (tagIdx id j) (tagIdx id j))
      htv_core hleak_bd
    have h2 : |lawProb μ' {π | roleMatchesCut hn_ov (assignRole id) (π.comap Subtype.val)} -
        lawProb μ₀ {π | roleMatchesCut hn_ov (assignRole id) (π.comap Subtype.val)}| ≤
        a ^ 1990 :=
      htv_evt {π | roleMatchesCut hn_ov (assignRole id) π}
    have h3 : |lawProb μ₀ {π | roleMatchesCut hn_ov (assignRole id) (π.comap Subtype.val)} -
        lawProb μC {π | roleMatchesCut hn_ov (assignRole id) (π.comap Subtype.val)}| ≤
        a ^ 128 + 19 * a ^ 640 := by
      rw [lawProb_termLaw, lawProb_termLaw]
      exact abs_baseBias_bernProb_sub_clean hg hH hK hx0 hx1 _
    have htri1 := abs_sub_le (starCutInterp hn_ov r μ' id)
      (lawProb μ' {π | roleMatchesCut hn_ov (assignRole id) (π.comap Subtype.val)})
      (lawProb μC {π | roleMatchesCut hn_ov (assignRole id) (π.comap Subtype.val)})
    have htri2 := abs_sub_le
      (lawProb μ' {π | roleMatchesCut hn_ov (assignRole id) (π.comap Subtype.val)})
      (lawProb μ₀ {π | roleMatchesCut hn_ov (assignRole id) (π.comap Subtype.val)})
      (lawProb μC {π | roleMatchesCut hn_ov (assignRole id) (π.comap Subtype.val)})
    -- Bound each error piece by `a ^ 50 / 4`
    have he_term : (110 / r ^ 108) * (8 * (ε ^ 10 + (siteMainStarN : ℝ) * ε ^ 60)) ≤
        a ^ 50 / 4 := by
      have hN := starN_mul_eps60_le hp
      have h59 : ε ^ 59 ≤ ε ^ 10 := pow_le_pow_of_le_one (pow_pos hp.a_pos _).le
        ((pow_le_pow_of_le_one hp.a_pos.le hp.a_lt_one.le (by omega : 1 ≤ 400000)).trans
          (by rw [pow_one]; exact hp.a_lt_one.le)) (by omega)
      have he10 : ε ^ 10 = a ^ 4000000 := by dsimp [ε]; rw [← pow_mul]
      have hr108 : r ^ 108 = a ^ 216000 := by dsimp [r]; rw [← pow_mul]
      have hdiv : a ^ 4000000 / a ^ 216000 = a ^ 3784000 := by
        rw [div_eq_iff (pow_pos hp.a_pos _).ne', ← pow_add]
      have hsm : 1760 * a ^ 3783950 ≤ 1 / 4 := by
        have := pow_le_pow_of_le_one hp.a_pos.le (ha_sm.trans (by norm_num))
            (by omega : 1 ≤ 3783950)
        rw [pow_one] at this; linarith
      calc (110 / r ^ 108) * (8 * (ε ^ 10 + (siteMainStarN : ℝ) * ε ^ 60))
          ≤ (110 / r ^ 108) * (16 * ε ^ 10) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity [hp.a_pos]); linarith only [hN, h59]
        _ = 1760 * (a ^ 4000000 / a ^ 216000) := by rw [he10, hr108]; ring
        _ = (1760 * a ^ 3783950) * a ^ 50 := by rw [hdiv, mul_assoc, ← pow_add]
        _ ≤ (1 / 4) * a ^ 50 := mul_le_mul_of_nonneg_right hsm (pow_nonneg hp.a_pos.le 50)
        _ = a ^ 50 / 4 := by ring
    have htv_term : ((2 : ℝ) ^ 19 + ((2 : ℝ) ^ 18 + 1) + 1) * a ^ 1990 ≤ a ^ 50 / 4 := by
      have hsp : a ^ 1990 = a ^ 1940 * a ^ 50 := by rw [← pow_add]
      have hsm : ((2 : ℝ) ^ 19 + ((2 : ℝ) ^ 18 + 1) + 1) * a ^ 1940 ≤ 1 / 4 := by
        have h2 : a ^ 1940 ≤ ((1000000 : ℝ)⁻¹) ^ 2 :=
          (pow_le_pow_of_le_one hp.a_pos.le hp.a_lt_one.le (by omega : 2 ≤ 1940)).trans
            (pow_le_pow_left₀ hp.a_pos.le (by simpa using ha_sm) 2)
        have hnum : ((2 : ℝ) ^ 19 + ((2 : ℝ) ^ 18 + 1) + 1) * ((1000000 : ℝ)⁻¹) ^ 2 ≤
            1 / 4 := by norm_num
        exact (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans hnum
      rw [hsp, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hsm (pow_nonneg hp.a_pos.le 50)).trans_eq (by ring)
    have hcl_term : (((2 : ℝ) ^ 18 + 1) + 1) * (a ^ 128 + 19 * a ^ 640) ≤ a ^ 50 / 4 := by
      have h640 : 19 * a ^ 640 ≤ a ^ 128 := by
        have hsp : a ^ 640 = a ^ 512 * a ^ 128 := by rw [← pow_add]
        have hsm : 19 * a ^ 512 ≤ 1 := by
          have := pow_le_pow_of_le_one hp.a_pos.le (ha_sm.trans (by norm_num)) (by omega : 1 ≤ 512)
          rw [pow_one] at this; linarith
        rw [hsp, ← mul_assoc]; exact mul_le_of_le_one_left (pow_nonneg hp.a_pos.le _) hsm
      have hsp : a ^ 128 = a ^ 78 * a ^ 50 := by rw [← pow_add]
      have hsm : 2 * (((2 : ℝ) ^ 18 + 1) + 1) * a ^ 78 ≤ 1 / 4 := by
        have h2 : a ^ 78 ≤ ((1000000 : ℝ)⁻¹) ^ 2 :=
          (pow_le_pow_of_le_one hp.a_pos.le hp.a_lt_one.le (by omega : 2 ≤ 78)).trans
            (pow_le_pow_left₀ hp.a_pos.le (by simpa using ha_sm) 2)
        have hnum : 2 * (((2 : ℝ) ^ 18 + 1) + 1) * ((1000000 : ℝ)⁻¹) ^ 2 ≤ 1 / 4 := by norm_num
        exact (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans hnum
      have hstep : (((2 : ℝ) ^ 18 + 1) + 1) * (a ^ 128 + 19 * a ^ 640) ≤
          2 * (((2 : ℝ) ^ 18 + 1) + 1) * a ^ 128 := by linarith only [h640]
      calc _ ≤ (2 * (((2 : ℝ) ^ 18 + 1) + 1) * a ^ 78) * a ^ 50 := by rw [hsp] at hstep; linarith
        only [hstep]
        _ ≤ (1 / 4) * a ^ 50 := mul_le_mul_of_nonneg_right hsm (pow_nonneg hp.a_pos.le 50)
        _ = a ^ 50 / 4 := by ring
    have hsum_all : (110 / r ^ 108) * (8 * (ε ^ 10 + (siteMainStarN : ℝ) * ε ^ 60)) +
        (2 : ℝ) ^ 19 * a ^ 1990 + ((2 : ℝ) ^ 18 + 1) * (a ^ 128 + 19 * a ^ 640 + a ^ 1990) +
        a ^ 1990 + (a ^ 128 + 19 * a ^ 640) =
        (110 / r ^ 108) * (8 * (ε ^ 10 + (siteMainStarN : ℝ) * ε ^ 60)) +
        ((2 : ℝ) ^ 19 + ((2 : ℝ) ^ 18 + 1) + 1) * a ^ 1990 +
        (((2 : ℝ) ^ 18 + 1) + 1) * (a ^ 128 + 19 * a ^ 640) := by ring
    linarith only [htri1, htri2, h1, h2, h3, hsum_all, he_term, htv_term, hcl_term,
      pow_nonneg hp.a_pos.le 50]
  refine ⟨fun id h1 h2 => ?_, fun g' t => ?_⟩
  · rw [← hclean_eq.2.2.1 id h1 h2]
    exact herr_id id
  · rw [← hclean_eq.2.2.2.1 g' t]
    have h1 := herr_id (.tripleSepOmit g' t)
    have h2 := herr_id (.tripleSepOff g' t)
    rw [show (starCutInterp hn_ov r μ' (.tripleSepOmit g' t) - starCutInterp hn_ov r μ'
      (.tripleSepOff g' t)) -
        (lawProb μC {π | roleMatchesCut hn_ov (assignRole (.tripleSepOmit g' t)) (π.comap
          Subtype.val)} -
          lawProb μC {π | roleMatchesCut hn_ov (assignRole (.tripleSepOff g' t)) (π.comap
            Subtype.val)}) =
        (starCutInterp hn_ov r μ' (.tripleSepOmit g' t) -
          lawProb μC {π | roleMatchesCut hn_ov (assignRole (.tripleSepOmit g' t)) (π.comap
            Subtype.val)}) -
        (starCutInterp hn_ov r μ' (.tripleSepOff g' t) -
          lawProb μC {π | roleMatchesCut hn_ov (assignRole (.tripleSepOff g' t)) (π.comap
            Subtype.val)}) by ring]
    exact (abs_sub _ _).trans (by linarith only [h1, h2])

end Percolation.SiteMain
