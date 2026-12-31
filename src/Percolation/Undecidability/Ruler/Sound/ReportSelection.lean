/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Ruler.Sound.ReportHarris

/-!
# Replacing reports by selected signs

See `GUIDE.md` §10. Bound the error caused by exceptional reports in the one- and two-opponent
brackets. In particular, the tie mismatch is small.
-/

@[expose] public section

open Finset Real

namespace Percolation.SiteRuler

open scoped Classical in
/-- Replacing report probabilities by selected-sign probabilities in a single `brUV` term after
applying Harris's inequality. -/
lemma brUV_sep_select_lower {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce)
    (x : Port18) (r : ZMod 3) {S T : Finset (ZMod 3)} (hSnu : S ≠ univ) (hTnu : T ≠ univ) :
    rulerExp ce (fun z W =>
      if twoDisplay (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 ∧
         hasShiftMatching (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 r then
        (∑ u ∈ S, signProbAt ce z W x (opponents x.1).1 u) *
          (∑ v ∈ T, signProbAt ce z W x (opponents x.1).2 v)
      else 0) - 46 * a - 4 * (2 : ℝ) ^ 24 * a ≤ brUV (cutProb ce) x r S T / a ^ 2 := by
  set P := (opponents x.1).1
  set Q := (opponents x.1).2
  obtain ⟨_, hxP, hxQ⟩ := opponents_spec x.1
  have htp : ∀ _ : Fin 18, 0 < a ^ 2 := fun _ => h.params.t_pos
  have ht : ∀ _ : Fin 18, 0 ≤ a ^ 2 := fun _ => sq_nonneg a
  have hbr := (abs_le.1 (brUV_approx h x r hSnu hTnu)).1
  have hcond_indep : ∀ (z : ce.Env) (W : ActiveTuple ce z)
      (w : Finset (Fin (ce.numSites z (port18Equiv x)))),
      (twoDisplay (wordGraph ce z (Function.update W (port18Equiv x) w)) P Q ∧
        hasShiftMatching (wordGraph ce z (Function.update W (port18Equiv x) w)) P Q r) ↔
      (twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r) := by
    intro z W w
    have hP : ∀ p ∈ groupPorts P, (Function.update W (port18Equiv x) w) (port18Equiv p) =
        W (port18Equiv p) := fun p hp => by
      have hne : port18Equiv p ≠ port18Equiv x :=
        port18Equiv.injective.ne fun he =>
          hxP ((congrArg Prod.fst he).symm.trans (mem_groupPorts.1 hp))
      simp [Function.update, hne]
    have hQ : ∀ q ∈ groupPorts Q, (Function.update W (port18Equiv x) w) (port18Equiv q) =
        W (port18Equiv q) := fun q hq => by
      have hne : port18Equiv q ≠ port18Equiv x :=
        port18Equiv.injective.ne fun he =>
          hxQ ((congrArg Prod.fst he).symm.trans (mem_groupPorts.1 hq))
      simp [Function.update, hne]
    unfold twoDisplay
    rw [groupDisplay_iff_of_eq ce z hP, groupDisplay_iff_of_eq ce z hQ,
      hasShiftMatching_iff_of_eq ce z hP hQ]
  have hharris_exp : a ^ 2 * rulerExp ce (fun z W =>
      if twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r then
        reportProbAt ce z W x P S * reportProbAt ce z W x Q T else 0) ≤
      rulerExp ce (fun z W =>
        if twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r ∧
           hasReport (wordGraph ce z W) x P S ∧ hasReport (wordGraph ce z W) x Q T
        then 1 else 0) := by
    rw [← rulerExp_const_mul]
    have hrhs_upd : rulerExp ce (fun z W =>
        if twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r ∧
           hasReport (wordGraph ce z W) x P S ∧ hasReport (wordGraph ce z W) x Q T
        then 1 else 0) =
        rulerExp ce (fun z W =>
          if twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r then
            ∑ w, ce.activeWordProb z (port18Equiv x) w *
              (if hasReport (wordGraph ce z (Function.update W (port18Equiv x) w)) x P S ∧
                  hasReport (wordGraph ce z (Function.update W (port18Equiv x) w)) x Q T
               then 1 else 0) else 0) := by
      unfold rulerExp
      simp only [fibreMean, LinearMap.coe_mk, AddHom.coe_mk, lawExp_apply]
      refine congrArg ce.envExp (funext fun z => ?_)
      conv_lhs => rw [← sum_tupleProb_update_eq ce htp z (port18Equiv x)]
      refine sum_congr rfl fun W _ => congrArg _ ?_
      by_cases hc : twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r
      · rw [ite_eq_left hc]
        refine sum_congr rfl fun w _ => congrArg _ ?_
        have hc' := (hcond_indep z W w).2 hc
        simp [hc'.1, hc'.2]
      · rw [ite_eq_right hc]
        exact sum_eq_zero fun w _ => by
          have hc' := mt (hcond_indep z W w).1 hc
          rw [ite_eq_right (fun h1 => hc' ⟨h1.1, h1.2.1⟩), mul_zero]
    rw [hrhs_upd]
    refine rulerExp_mono ce ht fun z W => ?_
    by_cases hc : twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r
    · rw [ite_eq_left hc, ite_eq_left hc]
      exact harris_active_reports h.params.a_pos ce z W x P Q S T
    · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]
  have hsum_sel_Icc : ∀ (R : Fin 3) (U : Finset (ZMod 3)) (z : ce.Env) (W : ActiveTuple ce z),
      (∑ u ∈ U, signProbAt ce z W x R u) ∈ Set.Icc (0 : ℝ) 1 := fun R U z W => by
    refine ⟨sum_nonneg fun u _ => (signProbAt_mem_Icc ce htp z W x R u).1, ?_⟩
    calc ∑ u ∈ U, signProbAt ce z W x R u
        ≤ ∑ u : ZMod 3, signProbAt ce z W x R u :=
          sum_le_univ_sum_of_nonneg fun u => (signProbAt_mem_Icc ce htp z W x R u).1
      _ = 1 := by
          have hu : (univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
          rw [hu, sum_insert (by decide), sum_insert (by decide), sum_singleton]
          linarith only [sum_signProbAt ce htp z W x R]
  have hdiff_sep : rulerExp ce (fun z W =>
      if twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r then
        (∑ u ∈ S, signProbAt ce z W x P u) * (∑ v ∈ T, signProbAt ce z W x Q v) else 0) -
      rulerExp ce (fun z W =>
        if twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r then
          reportProbAt ce z W x P S * reportProbAt ce z W x Q T else 0) ≤ 46 * a := by
    rw [← rulerExp_sub]
    have hpt : ∀ z W,
        (if twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r then
          (∑ u ∈ S, signProbAt ce z W x P u) * (∑ v ∈ T, signProbAt ce z W x Q v) else 0) -
        (if twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r then
          reportProbAt ce z W x P S * reportProbAt ce z W x Q T else 0) ≤
        (if groupDisplay (wordGraph ce z W) P then
          ∑ w, ce.activeWordProb z (port18Equiv x) w *
            (if ¬uniqueReport (wordGraph ce z (Function.update W (port18Equiv x) w)) x P
             then 1 else 0) else 0) +
        (if groupDisplay (wordGraph ce z W) Q then
          ∑ w, ce.activeWordProb z (port18Equiv x) w *
            (if ¬uniqueReport (wordGraph ce z (Function.update W (port18Equiv x) w)) x Q
             then 1 else 0) else 0) := fun z W => by
      have hnn : ∀ R', (0 : ℝ) ≤ if groupDisplay (wordGraph ce z W) R' then
          ∑ w, ce.activeWordProb z (port18Equiv x) w *
            (if ¬uniqueReport (wordGraph ce z (Function.update W (port18Equiv x) w)) x R'
             then 1 else 0) else 0 := fun R' => by
        split_ifs
        · exact sum_nonneg fun w _ => mul_nonneg (ce.activeWordProb_nonneg z _ h.params.t_pos.le w)
            (by split_ifs <;> norm_num)
        · exact le_rfl
      by_cases hc : twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r
      · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc.1.1, ite_eq_left hc.1.2]
        set a1 := ∑ u ∈ S, signProbAt ce z W x P u
        set b1 := ∑ v ∈ T, signProbAt ce z W x Q v
        set a2 := reportProbAt ce z W x P S
        set b2 := reportProbAt ce z W x Q T
        have hb1 := hsum_sel_Icc Q T z W
        have ha2 := reportProbAt_mem_Icc ce htp z W x P S
        have hsp : a1 * b1 - a2 * b2 = (a1 - a2) * b1 + a2 * (b1 - b2) := by ring
        have hle : a1 * b1 - a2 * b2 ≤ |a2 - a1| + |b2 - b1| := by
          have h1 : (a1 - a2) * b1 ≤ |a2 - a1| := by
            calc (a1 - a2) * b1 ≤ |a1 - a2| * b1 :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) hb1.1
              _ ≤ |a1 - a2| * 1 := mul_le_mul_of_nonneg_left hb1.2 (abs_nonneg _)
              _ = |a2 - a1| := by rw [mul_one, abs_sub_comm]
          have h2 : a2 * (b1 - b2) ≤ |b2 - b1| := by
            calc a2 * (b1 - b2) ≤ a2 * |b1 - b2| :=
                  mul_le_mul_of_nonneg_left (le_abs_self _) ha2.1
              _ ≤ 1 * |b1 - b2| := mul_le_mul_of_nonneg_right ha2.2 (abs_nonneg _)
              _ = |b2 - b1| := by rw [one_mul, abs_sub_comm]
          linarith only [hsp, h1, h2]
        exact hle.trans (add_le_add
          (reportProbAt_sub_sum_signProbAt_le ce htp z W x P S)
          (reportProbAt_sub_sum_signProbAt_le ce htp z W x Q T))
      · rw [ite_eq_right hc, ite_eq_right hc, sub_self]
        exact add_nonneg (hnn P) (hnn Q)
    refine (rulerExp_mono ce ht hpt).trans ?_
    rw [rulerExp_add]
    linarith only [rulerExp_display_not_uniqueReport_update_le h hxP.symm,
      rulerExp_display_not_uniqueReport_update_le h hxQ.symm]
  have hdiv : rulerExp ce (fun z W =>
      if twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r then
        reportProbAt ce z W x P S * reportProbAt ce z W x Q T else 0) - 4 * (2 : ℝ) ^ 24 * a ≤
      brUV (cutProb ce) x r S T / a ^ 2 := by
    rw [le_div_iff₀ h.params.t_pos]
    have h1 : 4 * (2 : ℝ) ^ 24 * a * a ^ 2 = 4 * ((2 : ℝ) ^ 24 * a ^ 3) := by ring
    linarith only [hharris_exp, hbr, h1]
  linarith only [hdiff_sep, hdiv]

open scoped Classical in
/-- Replacing a single `brU` or `brV` term by its selected-sign expectation. -/
lemma brU_select_approx {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce)
    (x : Port18) (r : ZMod 3) (u : ZMod 3) :
    |brU (cutProb ce) x r {u} -
      rulerExp ce (fun z W =>
        if twoDisplay (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 ∧
           hasShiftMatching (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 r then
          signProbAt ce z W x (opponents x.1).1 u else 0)| ≤ 24 * a := by
  set P := (opponents x.1).1
  set Q := (opponents x.1).2
  obtain ⟨_, hxP, hxQ⟩ := opponents_spec x.1
  have htp : ∀ _ : Fin 18, 0 < a ^ 2 := fun _ => h.params.t_pos
  have ht : ∀ _ : Fin 18, 0 ≤ a ^ 2 := fun _ => sq_nonneg a
  have hSnu : ({u} : Finset (ZMod 3)) ≠ univ := fun he => by
    have := congrArg Finset.card he; simp [ZMod.card] at this
  have h1 := brU_approx h x r hSnu
  have h2δa : 2 * ((2 : ℝ) ^ 24 * a ^ 3) ≤ a := by
    have h0 := rulerParams_delta_le_div h.params (k := 1)
      (le_rulerScaleExp_of_le_pow (m := 5) (by decide) (by decide))
    rwa [pow_one] at h0
  have hsel_eq : rulerExp ce (fun z W =>
      if twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r then
        signProbAt ce z W x P u else 0) =
      rulerExp ce (fun z W =>
        if twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r ∧
           selectSign (wordGraph ce z W) x P = u then 1 else 0) := by
    unfold rulerExp
    simp only [fibreMean, LinearMap.coe_mk, AddHom.coe_mk, lawExp_apply]
    refine congrArg ce.envExp (funext fun z => ?_)
    conv_rhs => rw [← sum_tupleProb_update_eq ce htp z (port18Equiv x)]
    refine sum_congr rfl fun W _ => congrArg _ ?_
    have hP : ∀ w, ∀ p ∈ groupPorts P,
        (Function.update W (port18Equiv x) w) (port18Equiv p) = W (port18Equiv p) := by
      intro w p hp
      have hne : port18Equiv p ≠ port18Equiv x :=
        port18Equiv.injective.ne fun he =>
          hxP ((congrArg Prod.fst he).symm.trans (mem_groupPorts.1 hp))
      simp [Function.update, hne]
    have hQ : ∀ w, ∀ q ∈ groupPorts Q,
        (Function.update W (port18Equiv x) w) (port18Equiv q) = W (port18Equiv q) := by
      intro w q hq
      have hne : port18Equiv q ≠ port18Equiv x :=
        port18Equiv.injective.ne fun he =>
          hxQ ((congrArg Prod.fst he).symm.trans (mem_groupPorts.1 hq))
      simp [Function.update, hne]
    have hcond : ∀ w, (twoDisplay (wordGraph ce z (Function.update W (port18Equiv x) w)) P Q ∧
        hasShiftMatching (wordGraph ce z (Function.update W (port18Equiv x) w)) P Q r) ↔
        (twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r) := by
      intro w
      unfold twoDisplay
      rw [groupDisplay_iff_of_eq ce z (hP w), groupDisplay_iff_of_eq ce z (hQ w),
        hasShiftMatching_iff_of_eq ce z (hP w) (hQ w)]
    by_cases hc : twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r
    · rw [ite_eq_left hc]; unfold signProbAt
      refine sum_congr rfl fun w _ => congrArg _ ?_
      have hc' := (hcond w).2 hc
      simp [hc'.1, hc'.2]
    · rw [ite_eq_right hc]
      exact (sum_eq_zero fun w _ => by
        have hc' := mt (hcond w).1 hc
        have hf : ¬(twoDisplay (wordGraph ce z (Function.update W (port18Equiv x) w)) P Q ∧
            hasShiftMatching (wordGraph ce z (Function.update W (port18Equiv x) w)) P Q r ∧
            selectSign (wordGraph ce z (Function.update W (port18Equiv x) w)) x P = u) :=
          fun h0 => hc' ⟨h0.1, h0.2.1⟩
        rw [ite_eq_right hf, mul_zero]).symm
  have hdiff : |rulerExp ce (fun z W =>
      if twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r ∧
         hasReport (wordGraph ce z W) x P {u} then 1 else 0) -
      rulerExp ce (fun z W =>
        if twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r ∧
           selectSign (wordGraph ce z W) x P = u then 1 else 0)| ≤ 23 * a := by
    rw [← rulerExp_sub]
    refine (abs_rulerExp_le ce ht _).trans ?_
    refine (rulerExp_mono ce ht fun z W => ?_).trans (not_uniqueReport_mass_le h hxP.symm)
    by_cases hc : twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r
    · by_cases hu : uniqueReport (wordGraph ce z W) x P
      · have hiff : hasReport (wordGraph ce z W) x P {u} ↔
            selectSign (wordGraph ce z W) x P = u := by
          rw [hasReport_iff_selectSign_mem hu, mem_singleton]
        rw [ite_eq_right (not_and_of_not_right _ (not_not.2 hu))]
        by_cases hs : selectSign (wordGraph ce z W) x P = u
        · rw [ite_eq_left ⟨hc.1, hc.2, hiff.2 hs⟩, ite_eq_left ⟨hc.1, hc.2, hs⟩, sub_self, abs_zero]
        · rw [ite_eq_right (fun h0 => hs (hiff.1 h0.2.2)),
            ite_eq_right (fun h0 => hs h0.2.2), sub_self, abs_zero]
      · have hR1 : (if groupDisplay (wordGraph ce z W) P ∧ ¬uniqueReport (wordGraph ce z W) x P
            then (1 : ℝ) else 0) = 1 := ite_eq_left ⟨hc.1.1, hu⟩
        rw [hR1]; split_ifs <;> norm_num
    · rw [ite_eq_right (fun h0 => hc ⟨h0.1, h0.2.1⟩), ite_eq_right (fun h0 => hc ⟨h0.1, h0.2.1⟩),
        sub_self, abs_zero]
      split_ifs <;> norm_num
  rw [hsel_eq]
  have hab1 := abs_le.1 h1; have hab2 := abs_le.1 hdiff
  exact abs_le.2 ⟨by linarith, by linarith⟩

open scoped Classical in
/-- Estimate the second bracket by averaging selected signs. -/
lemma brV_select_approx {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce)
    (x : Port18) (r : ZMod 3) (v : ZMod 3) :
    |brV (cutProb ce) x r {v} -
      rulerExp ce (fun z W =>
        if twoDisplay (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 ∧
           hasShiftMatching (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 r then
          signProbAt ce z W x (opponents x.1).2 v else 0)| ≤ 24 * a := by
  set P := (opponents x.1).1
  set Q := (opponents x.1).2
  obtain ⟨_, hxP, hxQ⟩ := opponents_spec x.1
  have htp : ∀ _ : Fin 18, 0 < a ^ 2 := fun _ => h.params.t_pos
  have ht : ∀ _ : Fin 18, 0 ≤ a ^ 2 := fun _ => sq_nonneg a
  have hTnu : ({v} : Finset (ZMod 3)) ≠ univ := fun he => by
    have := congrArg Finset.card he; simp [ZMod.card] at this
  have h1 := brV_approx h x r hTnu
  have h2δa : 2 * ((2 : ℝ) ^ 24 * a ^ 3) ≤ a := by
    have h0 := rulerParams_delta_le_div h.params (k := 1)
      (le_rulerScaleExp_of_le_pow (m := 5) (by decide) (by decide))
    rwa [pow_one] at h0
  have hsel_eq : rulerExp ce (fun z W =>
      if twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r then
        signProbAt ce z W x Q v else 0) =
      rulerExp ce (fun z W =>
        if twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r ∧
           selectSign (wordGraph ce z W) x Q = v then 1 else 0) := by
    unfold rulerExp
    simp only [fibreMean, LinearMap.coe_mk, AddHom.coe_mk, lawExp_apply]
    refine congrArg ce.envExp (funext fun z => ?_)
    conv_rhs => rw [← sum_tupleProb_update_eq ce htp z (port18Equiv x)]
    refine sum_congr rfl fun W _ => congrArg _ ?_
    have hP : ∀ w, ∀ p ∈ groupPorts P,
        (Function.update W (port18Equiv x) w) (port18Equiv p) = W (port18Equiv p) := by
      intro w p hp
      have hne : port18Equiv p ≠ port18Equiv x :=
        port18Equiv.injective.ne fun he =>
          hxP ((congrArg Prod.fst he).symm.trans (mem_groupPorts.1 hp))
      simp [Function.update, hne]
    have hQ : ∀ w, ∀ q ∈ groupPorts Q,
        (Function.update W (port18Equiv x) w) (port18Equiv q) = W (port18Equiv q) := by
      intro w q hq
      have hne : port18Equiv q ≠ port18Equiv x :=
        port18Equiv.injective.ne fun he =>
          hxQ ((congrArg Prod.fst he).symm.trans (mem_groupPorts.1 hq))
      simp [Function.update, hne]
    have hcond : ∀ w, (twoDisplay (wordGraph ce z (Function.update W (port18Equiv x) w)) P Q ∧
        hasShiftMatching (wordGraph ce z (Function.update W (port18Equiv x) w)) P Q r) ↔
        (twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r) := by
      intro w
      unfold twoDisplay
      rw [groupDisplay_iff_of_eq ce z (hP w), groupDisplay_iff_of_eq ce z (hQ w),
        hasShiftMatching_iff_of_eq ce z (hP w) (hQ w)]
    by_cases hc : twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r
    · rw [ite_eq_left hc]; unfold signProbAt
      refine sum_congr rfl fun w _ => congrArg _ ?_
      have hc' := (hcond w).2 hc
      simp [hc'.1, hc'.2]
    · rw [ite_eq_right hc]
      exact (sum_eq_zero fun w _ => by
        have hc' := mt (hcond w).1 hc
        have hf : ¬(twoDisplay (wordGraph ce z (Function.update W (port18Equiv x) w)) P Q ∧
            hasShiftMatching (wordGraph ce z (Function.update W (port18Equiv x) w)) P Q r ∧
            selectSign (wordGraph ce z (Function.update W (port18Equiv x) w)) x Q = v) :=
          fun h0 => hc' ⟨h0.1, h0.2.1⟩
        rw [ite_eq_right hf, mul_zero]).symm
  have hdiff : |rulerExp ce (fun z W =>
      if twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r ∧
         hasReport (wordGraph ce z W) x Q {v} then 1 else 0) -
      rulerExp ce (fun z W =>
        if twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r ∧
           selectSign (wordGraph ce z W) x Q = v then 1 else 0)| ≤ 23 * a := by
    rw [← rulerExp_sub]
    refine (abs_rulerExp_le ce ht _).trans ?_
    refine (rulerExp_mono ce ht fun z W => ?_).trans (not_uniqueReport_mass_le h hxQ.symm)
    by_cases hc : twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r
    · by_cases hu : uniqueReport (wordGraph ce z W) x Q
      · have hiff : hasReport (wordGraph ce z W) x Q {v} ↔
            selectSign (wordGraph ce z W) x Q = v := by
          rw [hasReport_iff_selectSign_mem hu, mem_singleton]
        rw [ite_eq_right (not_and_of_not_right _ (not_not.2 hu))]
        by_cases hs : selectSign (wordGraph ce z W) x Q = v
        · rw [ite_eq_left ⟨hc.1, hc.2, hiff.2 hs⟩, ite_eq_left ⟨hc.1, hc.2, hs⟩, sub_self, abs_zero]
        · rw [ite_eq_right (fun h0 => hs (hiff.1 h0.2.2)),
            ite_eq_right (fun h0 => hs h0.2.2), sub_self, abs_zero]
      · have hR1 : (if groupDisplay (wordGraph ce z W) Q ∧ ¬uniqueReport (wordGraph ce z W) x Q
            then (1 : ℝ) else 0) = 1 := ite_eq_left ⟨hc.1.2, hu⟩
        rw [hR1]; split_ifs <;> norm_num
    · rw [ite_eq_right (fun h0 => hc ⟨h0.1, h0.2.1⟩), ite_eq_right (fun h0 => hc ⟨h0.1, h0.2.1⟩),
        sub_self, abs_zero]
      split_ifs <;> norm_num
  rw [hsel_eq]
  have hab1 := abs_le.1 h1; have hab2 := abs_le.1 hdiff
  exact abs_le.2 ⟨by linarith, by linarith⟩

open scoped Classical in
/-- Tie mismatch bound `E[W_x * |e - e'|] ≤ 48 * a`. -/
lemma tie_mismatch_le {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce) (x : Port18) :
    rulerExp ce (fun z W =>
      if oppMatchEvent (wordGraph ce z W) x.1 then
        |tieProbAt ce z W x (opponents x.1).1 - tieProbAt ce z W x (opponents x.1).2|
      else 0) ≤ 48 * a := by
  set P := (opponents x.1).1
  set Q := (opponents x.1).2
  obtain ⟨_, hxP, hxQ⟩ := opponents_spec x.1
  have htp : ∀ _ : Fin 18, 0 < a ^ 2 := fun _ => h.params.t_pos
  have ht : ∀ _ : Fin 18, 0 ≤ a ^ 2 := fun _ => sq_nonneg a
  have h0nu : ({0} : Finset (ZMod 3)) ≠ univ := fun he => by
    have := congrArg Finset.card he; simp [ZMod.card] at this
  have h12δ : 12 * ((2 : ℝ) ^ 24 * a ^ 3) ≤ a := by
    have h1 := rulerParams_delta_le_div h.params (k := 4)
      (le_rulerScaleExp_of_le_pow (m := 5) (by decide) (by decide))
    have hδ0 : 0 ≤ (2 : ℝ) ^ 24 * a ^ 3 := by positivity [h.params.a_pos]
    rw [show (2 : ℝ) ^ 4 = 16 by norm_num] at h1; linarith
  have hU := brU_approx h x 0 h0nu
  have hV := brV_approx h x 0 h0nu
  have hUV := brUV_approx h x 0 h0nu h0nu
  have htm := (abs_le.1 (h.cuts.tieMismatch x)).2
  have hrep_mism : rulerExp ce (fun z W =>
      if oppMatchEvent (wordGraph ce z W) x.1 then
        |(if hasReport (wordGraph ce z W) x P {0} then (1 : ℝ) else 0) -
         (if hasReport (wordGraph ce z W) x Q {0} then 1 else 0)|
      else 0) ≤ 2 * a := by
    have heq : rulerExp ce (fun z W =>
        if oppMatchEvent (wordGraph ce z W) x.1 then
          |(if hasReport (wordGraph ce z W) x P {0} then (1 : ℝ) else 0) -
           (if hasReport (wordGraph ce z W) x Q {0} then 1 else 0)|
        else 0) =
        rulerExp ce (fun z W =>
          if twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q 0 ∧
             hasReport (wordGraph ce z W) x P {0} then 1 else 0) +
        rulerExp ce (fun z W =>
          if twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q 0 ∧
             hasReport (wordGraph ce z W) x Q {0} then 1 else 0) -
        2 * rulerExp ce (fun z W =>
          if twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q 0 ∧
             hasReport (wordGraph ce z W) x P {0} ∧ hasReport (wordGraph ce z W) x Q {0}
          then 1 else 0) := by
      rw [← rulerExp_const_mul, ← rulerExp_add, ← rulerExp_sub]
      congr 1; funext z W
      unfold oppMatchEvent
      by_cases hD : twoDisplay (wordGraph ce z W) P Q <;>
        by_cases hm : hasShiftMatching (wordGraph ce z W) P Q 0 <;>
        by_cases hA : hasReport (wordGraph ce z W) x P {0} <;>
        by_cases hB : hasReport (wordGraph ce z W) x Q {0} <;>
        (simp only [hD, hm, hA, hB, P, Q, and_true, and_false, ↓reduceIte]; norm_num)
    rw [heq]
    have hab1 := abs_le.1 hU; have hab2 := abs_le.1 hV; have hab3 := abs_le.1 hUV
    linarith
  -- Replace `hasReport` with `selectSign`
  have hsel_mism : rulerExp ce (fun z W =>
      if oppMatchEvent (wordGraph ce z W) x.1 then
        |(if selectSign (wordGraph ce z W) x P = 0 then (1 : ℝ) else 0) -
         (if selectSign (wordGraph ce z W) x Q = 0 then 1 else 0)|
      else 0) ≤ 48 * a := by
    have hpt : ∀ z W,
        (if oppMatchEvent (wordGraph ce z W) x.1 then
          |(if selectSign (wordGraph ce z W) x P = 0 then (1 : ℝ) else 0) -
           (if selectSign (wordGraph ce z W) x Q = 0 then 1 else 0)| else 0) ≤
        (if oppMatchEvent (wordGraph ce z W) x.1 then
          |(if hasReport (wordGraph ce z W) x P {0} then (1 : ℝ) else 0) -
           (if hasReport (wordGraph ce z W) x Q {0} then 1 else 0)| else 0) +
        (if groupDisplay (wordGraph ce z W) P ∧ ¬uniqueReport (wordGraph ce z W) x P
         then 1 else 0) +
        (if groupDisplay (wordGraph ce z W) Q ∧ ¬uniqueReport (wordGraph ce z W) x Q
         then 1 else 0) := fun z W => by
      by_cases hc : oppMatchEvent (wordGraph ce z W) x.1
      · rw [ite_eq_left hc, ite_eq_left hc]
        have hDP : groupDisplay (wordGraph ce z W) P := hc.1.1
        have hDQ : groupDisplay (wordGraph ce z W) Q := hc.1.2
        by_cases huP : uniqueReport (wordGraph ce z W) x P <;>
          by_cases huQ : uniqueReport (wordGraph ce z W) x Q
        · have h1 := hasReport_iff_selectSign_mem huP {0}
          have h2 := hasReport_iff_selectSign_mem huQ {0}
          simp only [mem_singleton] at h1 h2
          have hp0 : (if groupDisplay (wordGraph ce z W) P ∧ ¬uniqueReport (wordGraph ce z W) x P
              then (1 : ℝ) else 0) = 0 := ite_eq_right (not_and_of_not_right _ (not_not.2 huP))
          have hq0 : (if groupDisplay (wordGraph ce z W) Q ∧ ¬uniqueReport (wordGraph ce z W) x Q
              then (1 : ℝ) else 0) = 0 := ite_eq_right (not_and_of_not_right _ (not_not.2 huQ))
          rw [hp0, hq0, add_zero, add_zero]
          by_cases hP0 : selectSign (wordGraph ce z W) x P = 0 <;>
            by_cases hQ0 : selectSign (wordGraph ce z W) x Q = 0 <;>
            simp [hP0, hQ0, h1, h2]
        · have hq1 : (if groupDisplay (wordGraph ce z W) Q ∧ ¬uniqueReport (wordGraph ce z W) x Q
              then (1 : ℝ) else 0) = 1 := ite_eq_left ⟨hDQ, huQ⟩
          have hp0 : (0 : ℝ) ≤ if groupDisplay (wordGraph ce z W) P ∧
              ¬uniqueReport (wordGraph ce z W) x P then 1 else 0 := by split_ifs <;> norm_num
          have h1 : |(if selectSign (wordGraph ce z W) x P = 0 then (1 : ℝ) else 0) -
              (if selectSign (wordGraph ce z W) x Q = 0 then 1 else 0)| ≤ 1 := by
            split_ifs <;> norm_num
          linarith [abs_nonneg ((if hasReport (wordGraph ce z W) x P {0} then (1 : ℝ) else 0) -
            (if hasReport (wordGraph ce z W) x Q {0} then 1 else 0))]
        · have hp1 : (if groupDisplay (wordGraph ce z W) P ∧ ¬uniqueReport (wordGraph ce z W) x P
              then (1 : ℝ) else 0) = 1 := ite_eq_left ⟨hDP, huP⟩
          have hq0 : (0 : ℝ) ≤ if groupDisplay (wordGraph ce z W) Q ∧
              ¬uniqueReport (wordGraph ce z W) x Q then 1 else 0 := by split_ifs <;> norm_num
          have h1 : |(if selectSign (wordGraph ce z W) x P = 0 then (1 : ℝ) else 0) -
              (if selectSign (wordGraph ce z W) x Q = 0 then 1 else 0)| ≤ 1 := by
            split_ifs <;> norm_num
          linarith [abs_nonneg ((if hasReport (wordGraph ce z W) x P {0} then (1 : ℝ) else 0) -
            (if hasReport (wordGraph ce z W) x Q {0} then 1 else 0))]
        · have hp1 : (if groupDisplay (wordGraph ce z W) P ∧ ¬uniqueReport (wordGraph ce z W) x P
              then (1 : ℝ) else 0) = 1 := ite_eq_left ⟨hDP, huP⟩
          have hq1 : (if groupDisplay (wordGraph ce z W) Q ∧ ¬uniqueReport (wordGraph ce z W) x Q
              then (1 : ℝ) else 0) = 1 := ite_eq_left ⟨hDQ, huQ⟩
          have h1 : |(if selectSign (wordGraph ce z W) x P = 0 then (1 : ℝ) else 0) -
              (if selectSign (wordGraph ce z W) x Q = 0 then 1 else 0)| ≤ 1 := by
            split_ifs <;> norm_num
          linarith [abs_nonneg ((if hasReport (wordGraph ce z W) x P {0} then (1 : ℝ) else 0) -
            (if hasReport (wordGraph ce z W) x Q {0} then 1 else 0))]
      · rw [ite_eq_right hc, ite_eq_right hc]
        have h1 : (0 : ℝ) ≤ if groupDisplay (wordGraph ce z W) P ∧
            ¬uniqueReport (wordGraph ce z W) x P then 1 else 0 := by split_ifs <;> norm_num
        have h2 : (0 : ℝ) ≤ if groupDisplay (wordGraph ce z W) Q ∧
            ¬uniqueReport (wordGraph ce z W) x Q then 1 else 0 := by split_ifs <;> norm_num
        linarith
    have hstep := rulerExp_mono ce ht hpt
    rw [rulerExp_add, rulerExp_add] at hstep
    linarith [hrep_mism, not_uniqueReport_mass_le h hxP.symm, not_uniqueReport_mass_le h hxQ.symm]
  -- Jensen / triangle inequality over `W(x)`
  have hjensen : rulerExp ce (fun z W =>
      if oppMatchEvent (wordGraph ce z W) x.1 then
        |tieProbAt ce z W x P - tieProbAt ce z W x Q| else 0) ≤
      rulerExp ce (fun z W =>
        if oppMatchEvent (wordGraph ce z W) x.1 then
          |(if selectSign (wordGraph ce z W) x P = 0 then (1 : ℝ) else 0) -
           (if selectSign (wordGraph ce z W) x Q = 0 then 1 else 0)|
        else 0) := by
    have hrhs_upd : rulerExp ce (fun z W =>
        if oppMatchEvent (wordGraph ce z W) x.1 then
          |(if selectSign (wordGraph ce z W) x P = 0 then (1 : ℝ) else 0) -
           (if selectSign (wordGraph ce z W) x Q = 0 then 1 else 0)|
        else 0) =
        rulerExp ce (fun z W =>
          if oppMatchEvent (wordGraph ce z W) x.1 then
            ∑ w, ce.activeWordProb z (port18Equiv x) w *
              |(if selectSign (wordGraph ce z (Function.update W (port18Equiv x) w)) x P = 0
                then (1 : ℝ) else 0) -
               (if selectSign (wordGraph ce z (Function.update W (port18Equiv x) w)) x Q = 0
                then 1 else 0)|
          else 0) := by
      unfold rulerExp
      simp only [fibreMean, LinearMap.coe_mk, AddHom.coe_mk, lawExp_apply]
      refine congrArg ce.envExp (funext fun z => ?_)
      conv_lhs => rw [← sum_tupleProb_update_eq ce htp z (port18Equiv x)]
      refine sum_congr rfl fun W _ => congrArg _ ?_
      have hopp : ∀ w, oppMatchEvent (wordGraph ce z (Function.update W (port18Equiv x) w)) x.1 ↔
          oppMatchEvent (wordGraph ce z W) x.1 := fun w =>
        oppMatchEvent_iff_of_eq ce z fun p hp => by
          have hne : port18Equiv p ≠ port18Equiv x :=
            port18Equiv.injective.ne fun he => hp (congrArg Prod.fst he)
          simp [Function.update, hne]
      by_cases hc : oppMatchEvent (wordGraph ce z W) x.1
      · rw [ite_eq_left hc]
        refine sum_congr rfl fun w _ => congrArg _ ?_
        rw [ite_eq_left ((hopp w).2 hc)]
      · rw [ite_eq_right hc]
        exact sum_eq_zero fun w _ => by rw [ite_eq_right (mt (hopp w).1 hc), mul_zero]
    rw [hrhs_upd]
    refine rulerExp_mono ce ht fun z W => ?_
    by_cases hc : oppMatchEvent (wordGraph ce z W) x.1
    · rw [ite_eq_left hc, ite_eq_left hc]
      unfold tieProbAt
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (ce.activeWordProb_nonneg z _ h.params.t_pos.le w)]
    · rw [ite_eq_right hc, ite_eq_right hc]
  exact hjensen.trans hsel_mism

end Percolation.SiteRuler
