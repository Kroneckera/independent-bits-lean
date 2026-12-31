/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Ruler.Sound.BadMass

/-!
# Forcing the translation matchings

See `GUIDE.md` §10. The tree tests force all six ports of two displayed groups to use the same
shift. Controlling the exceptional mass transfers graph identities to cut probabilities.
-/

@[expose] public section

open Finset Real

namespace Percolation.SiteRuler

/-- On `GoodLocal ∧ twoDisplay P Q ∧ noIsoPair P Q`, a holding `treeEdgeCut P Q e r` forces
`e.1` to have unique neighbor `matePort e.1 Q r` in `Q`, and `e.2` to have unique neighbor
`matePort e.2 Q r` in `Q`. -/
private lemma treeEdgeCut_forces_mates {G : SimpleGraph Port18} (hL : GoodLocal G)
    {P Q : Fin 3} (hPQ : P < Q) (hd : twoDisplay G P Q) (hni : noIsoPair G P Q)
    {e : Port18 × Port18} (he : e ∈ spanningTreeEdges P) {r : ZMod 3}
    (hc : cutHoldsGraph G (treeEdgeCut P Q e r)) :
    (∀ y ∈ groupPorts Q, G.Adj e.1 y ↔ y = matePort e.1 Q r) ∧
    (∀ y ∈ groupPorts Q, G.Adj e.2 y ↔ y = matePort e.2 Q r) := by
  classical
  obtain ⟨h1, hc1, h2, hc2⟩ := mem_spanningTreeEdges_spec he
  have hred_only : ∀ (u : Port18) (huP : u.1 = P) (huR : u ∈ (treeEdgeCut P Q e r).red)
      (hmatch : ∀ y ∈ groupPorts Q, Facing u y → y ∈ (treeEdgeCut P Q e r).red →
        y = matePort u Q r),
      ∀ y ∈ groupPorts Q, G.Adj u y ↔ y = matePort u Q r := by
    intro u huP huR hmatch
    have honly : ∀ y ∈ groupPorts Q, G.Adj u y → y = matePort u Q r := fun y hy hadj => by
      have hf := goodLocal_adj_facing hL (by rw [huP, mem_groupPorts.1 hy]; exact hPQ.ne) hadj
      have hyR : y ∈ (treeEdgeCut P Q e r).red := by
        by_contra hnot
        have hyv : y ∈ (treeEdgeCut P Q e r).view := by
          simp [treeEdgeCut, RulerCut.ofRed, mem_groupPorts.1 hy]
        have hyB : y ∈ (treeEdgeCut P Q e r).blue := mem_sdiff.2 ⟨hyv, hnot⟩
        exact hc u huR y hyB (treeEdgeCut_red_subset he r huR) hyv
          (SimpleGraph.Adj.reachable (show (G.induce _).Adj
            ⟨u, treeEdgeCut_red_subset he r huR⟩ ⟨y, hyv⟩ from hadj))
      exact hmatch y hy hf hyR
    obtain ⟨w, hw, hadjw⟩ := hni u (mem_union_left _ (mem_groupPorts.2 huP))
    have hwQ : w ∈ groupPorts Q := by
      rcases mem_union.1 hw with hwP | hwQ
      · exact absurd hadjw (hd.1 u (mem_groupPorts.2 huP) w hwP)
      · exact hwQ
    have hweq : w = matePort u Q r := honly w hwQ hadjw
    intro y hy
    exact ⟨honly y hy, fun h => h ▸ hweq ▸ hadjw⟩
  refine ⟨hred_only e.1 h1 (by simp [treeEdgeCut, RulerCut.ofRed]) ?_,
    hred_only e.2 h2 (by simp [treeEdgeCut, RulerCut.ofRed]) ?_⟩
  · intro y hy hf hyR
    simp only [treeEdgeCut, RulerCut.ofRed, mem_insert, mem_singleton] at hyR
    rcases hyR with rfl | rfl | rfl | rfl
    · exact absurd (h1.symm.trans (mem_groupPorts.1 hy)) hPQ.ne
    · exact absurd (h2.symm.trans (mem_groupPorts.1 hy)) hPQ.ne
    · rfl
    · exfalso
      have := hf.2
      simp only [matePort_chunk, h1, h2, hc1, hc2] at this
      exact Bool.false_ne_true (facingChunk_injective P Q this)
  · intro y hy hf hyR
    simp only [treeEdgeCut, RulerCut.ofRed, mem_insert, mem_singleton] at hyR
    rcases hyR with rfl | rfl | rfl | rfl
    · exact absurd (h1.symm.trans (mem_groupPorts.1 hy)) hPQ.ne
    · exact absurd (h2.symm.trans (mem_groupPorts.1 hy)) hPQ.ne
    · exfalso
      have := hf.2
      simp only [matePort_chunk, h1, h2, hc1, hc2] at this
      exact Bool.false_ne_true (facingChunk_injective P Q this).symm
    · rfl

open scoped Classical in
private lemma badTreeEdge_mass_le {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce)
    {P Q : Fin 3} (hPQ : P < Q) {e : Port18 × Port18} (he : e ∈ spanningTreeEdges P) :
    rulerExp ce (fun z W =>
      if GoodLocal (wordGraph ce z W) ∧ twoDisplay (wordGraph ce z W) P Q ∧
        noIsoPair (wordGraph ce z W) P Q ∧
        (∀ r : ZMod 3, ¬cutHoldsGraph (wordGraph ce z W) (treeEdgeCut P Q e r))
      then 1 else 0) ≤ 1279 * a ^ 3 := by
  have ht : ∀ _ : Fin 18, 0 ≤ a ^ 2 := fun _ => sq_nonneg a
  have hpt : ∀ G : SimpleGraph Port18,
      (if GoodLocal G ∧ twoDisplay G P Q ∧ noIsoPair G P Q ∧
          (∀ r : ZMod 3, ¬cutHoldsGraph G (treeEdgeCut P Q e r)) then (1 : ℝ) else 0) ≤
        ((if cutHoldsGraph G (twoGroupDisplayCut P Q) then (1 : ℝ) else 0) -
          ∑ r : ZMod 3, if cutHoldsGraph G (treeEdgeCut P Q e r) then (1 : ℝ) else 0) +
        3 * (if GoodLocal G then (0 : ℝ) else 1) +
        3 * (if GoodLocal G ∧ twoDisplay G P Q ∧ ¬noIsoPair G P Q then (1 : ℝ) else 0) :=
    fun G => by
      have hsum_le3 : (∑ r : ZMod 3, if cutHoldsGraph G (treeEdgeCut P Q e r) then (1 : ℝ) else 0) ≤
          3 := by
        calc _ ≤ ∑ _ : ZMod 3, (1 : ℝ) := sum_le_sum fun _ _ => by split_ifs <;> norm_num
          _ = 3 := by simp [ZMod.card]
      by_cases hL : GoodLocal G
      · by_cases hd : twoDisplay G P Q
        · have h2 : cutHoldsGraph G (twoGroupDisplayCut P Q) :=
            (goodLocal_twoGroupDisplayCut_iff hL hPQ).2 hd
          by_cases hni : noIsoPair G P Q
          · by_cases hfail : ∀ r : ZMod 3, ¬cutHoldsGraph G (treeEdgeCut P Q e r)
            · simp [hL, hd, hni, hfail, h2]
            · push Not at hfail
              obtain ⟨r₀, hr₀⟩ := hfail
              have huniq : ∀ r : ZMod 3, cutHoldsGraph G (treeEdgeCut P Q e r) → r = r₀ :=
                fun r hr => by
                  have hm1 := (treeEdgeCut_forces_mates hL hPQ hd hni he hr).1
                  have hm0 := (treeEdgeCut_forces_mates hL hPQ hd hni he hr₀).1
                  have hadj := (hm1 (matePort e.1 Q r) (by simp)).2 rfl
                  exact matePort_injective e.1 Q ((hm0 _ (by simp)).1 hadj)
              have hs1 : (∑ r : ZMod 3,
                  if cutHoldsGraph G (treeEdgeCut P Q e r) then (1 : ℝ) else 0) = 1 := by
                rw [sum_eq_single r₀]
                · exact ite_eq_left hr₀
                · intro r _ hne
                  exact ite_eq_right fun hr => hne (huniq r hr)
                · intro h; exact absurd (mem_univ r₀) h
              have hnotfail : ¬(∀ r : ZMod 3, ¬cutHoldsGraph G (treeEdgeCut P Q e r)) :=
                fun hf => hf r₀ hr₀
              simp [hL, hd, hni, hnotfail, h2, hs1]
          · simp only [hL, hd, hni, h2, false_and, and_false, ite_true, ite_false,
              not_false_eq_true,
              and_self, mul_zero, mul_one, add_zero]
            linarith
        · have h2 : ¬cutHoldsGraph G (twoGroupDisplayCut P Q) :=
            mt (goodLocal_twoGroupDisplayCut_iff hL hPQ).1 hd
          have hsz : (∑ r : ZMod 3,
              if cutHoldsGraph G (treeEdgeCut P Q e r) then (1 : ℝ) else 0) = 0 :=
            sum_eq_zero fun r _ => ite_eq_right fun hc =>
              hd (twoDisplay_of_treeEdgeCut hL hPQ he r hc)
          simp [hL, hd, h2, hsz]
      · simp only [hL, false_and, ite_false, mul_one, mul_zero, add_zero]
        have h2nn : (0 : ℝ) ≤ if cutHoldsGraph G (twoGroupDisplayCut P Q) then 1 else 0 := by
          split_ifs <;> norm_num
        linarith
  have hcut_two : cutProb ce (twoGroupDisplayCut P Q) =
      rulerExp ce (fun z W =>
        if cutHoldsGraph (wordGraph ce z W) (twoGroupDisplayCut P Q) then 1 else 0) := by
    rw [cutProb_eq_rulerExp]; congr 1; funext z W
    exact if_congr (holds_viewObs_iff_cutHoldsGraph ce z W _
      (board_subset_union P Q false) (board_subset_union P Q true)) rfl rfl
  have hcut_tree : ∀ r : ZMod 3, cutProb ce (treeEdgeCut P Q e r) =
      rulerExp ce (fun z W =>
        if cutHoldsGraph (wordGraph ce z W) (treeEdgeCut P Q e r) then 1 else 0) := fun r => by
    rw [cutProb_eq_rulerExp]; congr 1; funext z W
    exact if_congr (holds_viewObs_iff_cutHoldsGraph ce z W _
      (treeEdgeCut_red_subset he r) sdiff_subset) rfl rfl
  have hts := (abs_le.1 (h.cuts.treeSum P Q hPQ e he)).1
  have hbl := badLocal_mass_le h
  have hbi := badIso_mass_le h hPQ
  have hstep := rulerExp_mono ce ht fun z W => hpt (wordGraph ce z W)
  rw [rulerExp_add, rulerExp_add, rulerExp_sub, rulerExp_finset_sum,
    rulerExp_const_mul, rulerExp_const_mul] at hstep
  simp_rw [← hcut_tree] at hstep
  rw [← hcut_two] at hstep
  linarith

private lemma existsUnique_shiftMatching_of_tree {G : SimpleGraph Port18}
    (hL : GoodLocal G) {P Q : Fin 3} (hPQ : P < Q) (hd : twoDisplay G P Q)
    (hni : noIsoPair G P Q)
    (htree : ∀ e ∈ spanningTreeEdges P, ∃ r : ZMod 3, cutHoldsGraph G (treeEdgeCut P Q e r)) :
    ∃! r : ZMod 3, hasShiftMatching G P Q r := by
  classical
  have hxe : ∀ x ∈ groupPorts P, ∃ r : ZMod 3,
      ∀ y ∈ groupPorts Q, G.Adj x y ↔ y = matePort x Q r := fun x hx => by
    obtain ⟨e, he, hxe⟩ := mem_spanningTreeEdges_of_mem_groupPorts hx
    obtain ⟨r, hr⟩ := htree e he
    have hm := treeEdgeCut_forces_mates hL hPQ hd hni he hr
    rcases hxe with rfl | rfl
    · exact ⟨r, hm.1⟩
    · exact ⟨r, hm.2⟩
  let shift : Port18 → ZMod 3 := fun x =>
    if hx : x ∈ groupPorts P then (hxe x hx).choose else 0
  have hshift_spec : ∀ x (hx : x ∈ groupPorts P),
      ∀ y ∈ groupPorts Q, G.Adj x y ↔ y = matePort x Q (shift x) := fun x hx => by
    dsimp only [shift]; rw [dite_eq_left hx]; exact (hxe x hx).choose_spec
  have hconst : ∀ e ∈ spanningTreeEdges P, shift e.1 = shift e.2 := fun e he => by
    obtain ⟨h1, _, h2, _⟩ := mem_spanningTreeEdges_spec he
    obtain ⟨r, hr⟩ := htree e he
    have hm := treeEdgeCut_forces_mates hL hPQ hd hni he hr
    have hs1 : shift e.1 = r := by
      have hadj := (hshift_spec e.1 (mem_groupPorts.2 h1) _ (by simp)).2 rfl
      exact matePort_injective e.1 Q ((hm.1 _ (by simp)).1 hadj)
    have hs2 : shift e.2 = r := by
      have hadj := (hshift_spec e.2 (mem_groupPorts.2 h2) _ (by simp)).2 rfl
      exact matePort_injective e.2 Q ((hm.2 _ (by simp)).1 hadj)
    exact hs1.trans hs2.symm
  let r₀ : ZMod 3 := shift (P, false, 0)
  have hr₀ : hasShiftMatching G P Q r₀ := fun x hx y hy => by
    have hEq : shift x = r₀ := eq_of_spanningTreeEdges hconst (mem_groupPorts.1 hx) rfl
    rw [← hEq]; exact hshift_spec x hx y hy
  exact ⟨r₀, hr₀, fun r' hr' => hasShiftMatching_unique hr' hr₀⟩

open scoped Classical in
private lemma badGraph_mass_le {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce) :
    rulerExp ce (fun z W => if GoodGraph (wordGraph ce z W) then 0 else 1) ≤
      (2 : ℝ) ^ 24 * a ^ 3 := by
  have ht : ∀ _ : Fin 18, 0 ≤ a ^ 2 := fun _ => sq_nonneg a
  have hpair_bad : ∀ P Q : Fin 3, P < Q →
      rulerExp ce (fun z W =>
        if GoodLocal (wordGraph ce z W) ∧ twoDisplay (wordGraph ce z W) P Q ∧
          ¬(∃! r : ZMod 3, hasShiftMatching (wordGraph ce z W) P Q r)
        then 1 else 0) ≤ (12 + 5 * 1279) * a ^ 3 := by
    intro P Q hPQ
    have hpt : ∀ G : SimpleGraph Port18,
        (if GoodLocal G ∧ twoDisplay G P Q ∧
            ¬(∃! r : ZMod 3, hasShiftMatching G P Q r) then (1 : ℝ) else 0) ≤
          (if GoodLocal G ∧ twoDisplay G P Q ∧ ¬noIsoPair G P Q then 1 else 0) +
          ∑ e ∈ (spanningTreeEdges P).toFinset,
            if GoodLocal G ∧ twoDisplay G P Q ∧ noIsoPair G P Q ∧
              (∀ r : ZMod 3, ¬cutHoldsGraph G (treeEdgeCut P Q e r)) then 1 else 0 := fun G => by
      by_cases hc : GoodLocal G ∧ twoDisplay G P Q ∧ ¬(∃! r : ZMod 3, hasShiftMatching G P Q r)
      · rw [ite_eq_left hc]
        obtain ⟨hL, hd, hno⟩ := hc
        by_cases hni : noIsoPair G P Q
        · have hex : ∃ e ∈ spanningTreeEdges P,
              ∀ r : ZMod 3, ¬cutHoldsGraph G (treeEdgeCut P Q e r) := by
            by_contra hall; push Not at hall
            exact hno (existsUnique_shiftMatching_of_tree hL hPQ hd hni hall)
          obtain ⟨e₀, he₀, hf₀⟩ := hex
          have h1 : (1 : ℝ) ≤ ∑ e ∈ (spanningTreeEdges P).toFinset,
              if GoodLocal G ∧ twoDisplay G P Q ∧ noIsoPair G P Q ∧
                (∀ r : ZMod 3, ¬cutHoldsGraph G (treeEdgeCut P Q e r)) then 1 else 0 := by
            have hle := single_le_sum (f := fun e : Port18 × Port18 =>
              if GoodLocal G ∧ twoDisplay G P Q ∧ noIsoPair G P Q ∧
                (∀ r : ZMod 3, ¬cutHoldsGraph G (treeEdgeCut P Q e r)) then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) (List.mem_toFinset.2 he₀)
            rwa [ite_eq_left ⟨hL, hd, hni, hf₀⟩] at hle
          linarith [show (0 : ℝ) ≤ if GoodLocal G ∧ twoDisplay G P Q ∧ ¬noIsoPair G P Q
            then 1 else 0 by split_ifs <;> norm_num]
        · rw [ite_eq_left ⟨hL, hd, hni⟩]
          linarith [sum_nonneg (s := (spanningTreeEdges P).toFinset)
            (f := fun e => if GoodLocal G ∧ twoDisplay G P Q ∧ noIsoPair G P Q ∧
              (∀ r : ZMod 3, ¬cutHoldsGraph G (treeEdgeCut P Q e r)) then (1 : ℝ) else 0)
            fun _ _ => by split_ifs <;> norm_num]
      · rw [ite_eq_right hc]
        exact add_nonneg (by split_ifs <;> norm_num)
          (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    have hcard : (spanningTreeEdges P).toFinset.card ≤ 5 := by
      calc (spanningTreeEdges P).toFinset.card ≤ (spanningTreeEdges P).length :=
            List.toFinset_card_le _
        _ = 5 := rfl
    calc rulerExp ce (fun z W =>
          if GoodLocal (wordGraph ce z W) ∧ twoDisplay (wordGraph ce z W) P Q ∧
            ¬(∃! r : ZMod 3, hasShiftMatching (wordGraph ce z W) P Q r) then 1 else 0)
        ≤ rulerExp ce (fun z W =>
            (if GoodLocal (wordGraph ce z W) ∧ twoDisplay (wordGraph ce z W) P Q ∧
              ¬noIsoPair (wordGraph ce z W) P Q then 1 else 0) +
            ∑ e ∈ (spanningTreeEdges P).toFinset,
              if GoodLocal (wordGraph ce z W) ∧ twoDisplay (wordGraph ce z W) P Q ∧
                noIsoPair (wordGraph ce z W) P Q ∧
                (∀ r : ZMod 3, ¬cutHoldsGraph (wordGraph ce z W) (treeEdgeCut P Q e r))
              then 1 else 0) := rulerExp_mono ce ht fun z W => hpt (wordGraph ce z W)
      _ = rulerExp ce (fun z W =>
            if GoodLocal (wordGraph ce z W) ∧ twoDisplay (wordGraph ce z W) P Q ∧
              ¬noIsoPair (wordGraph ce z W) P Q then 1 else 0) +
          ∑ e ∈ (spanningTreeEdges P).toFinset, rulerExp ce (fun z W =>
            if GoodLocal (wordGraph ce z W) ∧ twoDisplay (wordGraph ce z W) P Q ∧
              noIsoPair (wordGraph ce z W) P Q ∧
              (∀ r : ZMod 3, ¬cutHoldsGraph (wordGraph ce z W) (treeEdgeCut P Q e r))
            then 1 else 0) := by
          rw [rulerExp_add, rulerExp_finset_sum]
      _ ≤ 12 * a ^ 3 + ∑ _ ∈ (spanningTreeEdges P).toFinset, (1279 * a ^ 3) :=
          add_le_add (badIso_mass_le h hPQ)
            (sum_le_sum fun e he => badTreeEdge_mass_le h hPQ (List.mem_toFinset.1 he))
      _ ≤ (12 + 5 * 1279) * a ^ 3 := by
          simp only [sum_const, nsmul_eq_mul]
          have hcard' : ((spanningTreeEdges P).toFinset.card : ℝ) ≤ 5 := by exact_mod_cast hcard
          nlinarith [pow_nonneg h.params.a_pos.le 3]
  have hpt_all : ∀ G : SimpleGraph Port18,
      (if GoodGraph G then (0 : ℝ) else 1) ≤
        (if GoodLocal G then 0 else 1) +
        (if GoodLocal G ∧ twoDisplay G 0 1 ∧ ¬(∃! r, hasShiftMatching G 0 1 r) then 1 else 0) +
        (if GoodLocal G ∧ twoDisplay G 0 2 ∧ ¬(∃! r, hasShiftMatching G 0 2 r) then 1 else 0) +
        (if GoodLocal G ∧ twoDisplay G 1 2 ∧ ¬(∃! r, hasShiftMatching G 1 2 r) then 1 else 0) :=
    fun G => by
      by_cases hG : GoodGraph G
      · rw [ite_eq_left hG]
        have : (0 : ℝ) ≤ if GoodLocal G then 0 else 1 := by split_ifs <;> norm_num
        have h1 : (0 : ℝ) ≤ if GoodLocal G ∧ twoDisplay G 0 1 ∧
            ¬(∃! r, hasShiftMatching G 0 1 r) then 1 else 0 := by split_ifs <;> norm_num
        have h2 : (0 : ℝ) ≤ if GoodLocal G ∧ twoDisplay G 0 2 ∧
            ¬(∃! r, hasShiftMatching G 0 2 r) then 1 else 0 := by split_ifs <;> norm_num
        have h3 : (0 : ℝ) ≤ if GoodLocal G ∧ twoDisplay G 1 2 ∧
            ¬(∃! r, hasShiftMatching G 1 2 r) then 1 else 0 := by split_ifs <;> norm_num
        linarith
      · rw [ite_eq_right hG]
        by_cases hL : GoodLocal G
        · have hex : ∃ P Q : Fin 3, P < Q ∧ twoDisplay G P Q ∧
              ¬(∃! r, hasShiftMatching G P Q r) := by
            by_contra hall; push Not at hall
            exact hG ⟨hL.1, hL.2, hall⟩
          obtain ⟨P, Q, hPQ, hd, hno⟩ := hex
          have hcase : (P = 0 ∧ Q = 1) ∨ (P = 0 ∧ Q = 2) ∨ (P = 1 ∧ Q = 2) := by
            fin_cases P <;> fin_cases Q <;> first | exact absurd hPQ (by decide) | decide
          have h1 : (0 : ℝ) ≤ if GoodLocal G ∧ twoDisplay G 0 1 ∧
              ¬(∃! r, hasShiftMatching G 0 1 r) then 1 else 0 := by split_ifs <;> norm_num
          have h2 : (0 : ℝ) ≤ if GoodLocal G ∧ twoDisplay G 0 2 ∧
              ¬(∃! r, hasShiftMatching G 0 2 r) then 1 else 0 := by split_ifs <;> norm_num
          have h3 : (0 : ℝ) ≤ if GoodLocal G ∧ twoDisplay G 1 2 ∧
              ¬(∃! r, hasShiftMatching G 1 2 r) then 1 else 0 := by split_ifs <;> norm_num
          rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have h0 : (if GoodLocal G ∧ twoDisplay G 0 1 ∧
                ¬(∃! r, hasShiftMatching G 0 1 r) then (1 : ℝ) else 0) = 1 :=
              ite_eq_left ⟨hL, hd, hno⟩
            rw [ite_eq_left hL, h0]; linarith
          · have h0 : (if GoodLocal G ∧ twoDisplay G 0 2 ∧
                ¬(∃! r, hasShiftMatching G 0 2 r) then (1 : ℝ) else 0) = 1 :=
              ite_eq_left ⟨hL, hd, hno⟩
            rw [ite_eq_left hL, h0]; linarith
          · have h0 : (if GoodLocal G ∧ twoDisplay G 1 2 ∧
                ¬(∃! r, hasShiftMatching G 1 2 r) then (1 : ℝ) else 0) = 1 :=
              ite_eq_left ⟨hL, hd, hno⟩
            rw [ite_eq_left hL, h0]; linarith
        · rw [ite_eq_right hL]
          have h1 : (0 : ℝ) ≤ if GoodLocal G ∧ twoDisplay G 0 1 ∧
              ¬(∃! r, hasShiftMatching G 0 1 r) then 1 else 0 := by split_ifs <;> norm_num
          have h2 : (0 : ℝ) ≤ if GoodLocal G ∧ twoDisplay G 0 2 ∧
              ¬(∃! r, hasShiftMatching G 0 2 r) then 1 else 0 := by split_ifs <;> norm_num
          have h3 : (0 : ℝ) ≤ if GoodLocal G ∧ twoDisplay G 1 2 ∧
              ¬(∃! r, hasShiftMatching G 1 2 r) then 1 else 0 := by split_ifs <;> norm_num
          linarith
  have hcomb := rulerExp_mono ce ht fun z W => hpt_all (wordGraph ce z W)
  rw [rulerExp_add, rulerExp_add, rulerExp_add] at hcomb
  have hbL := badLocal_mass_le h
  have hb01 := hpair_bad 0 1 (by decide)
  have hb02 := hpair_bad 0 2 (by decide)
  have hb12 := hpair_bad 1 2 (by decide)
  have hcoef : (414 + 3 * (12 + 5 * 1279) : ℝ) ≤ (2 : ℝ) ^ 24 := by
    calc (414 + 3 * (12 + 5 * 1279) : ℝ) ≤ (2 : ℝ) ^ 15 := by norm_num
      _ ≤ (2 : ℝ) ^ 24 := pow_le_pow_right₀ (by norm_num) (by decide)
  have ha3 : 0 ≤ a ^ 3 := pow_nonneg h.params.a_pos.le 3
  have hsum : rulerExp ce (fun z W => if GoodGraph (wordGraph ce z W) then 0 else 1) ≤
      (414 + 3 * (12 + 5 * 1279)) * a ^ 3 := by
    linarith only [hcomb, hbL, hb01, hb02, hb12]
  exact hsum.trans (mul_le_mul_of_nonneg_right hcoef ha3)

open scoped Classical in
/-- An identity on good graphs gives an estimate for the corresponding cut reading. -/
lemma cut_approx_of_goodGraph {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce)
    (c : RulerCut) (hred : c.red ⊆ c.view) (hblue : c.blue ⊆ c.view)
    (P : SimpleGraph Port18 → Prop) [∀ G, Decidable (P G)]
    (heq : ∀ G : SimpleGraph Port18, GoodGraph G → (cutHoldsGraph G c ↔ P G)) :
    |cutProb ce c - rulerExp ce (fun z W => if P (wordGraph ce z W) then 1 else 0)| ≤
      (2 : ℝ) ^ 24 * a ^ 3 := by
  have ht : ∀ _ : Fin 18, 0 ≤ a ^ 2 := fun _ => sq_nonneg a
  rw [cutProb_eq_rulerExp, ← rulerExp_sub]
  refine (abs_rulerExp_le ce ht _).trans ?_
  refine (rulerExp_mono ce ht fun z W => ?_).trans (badGraph_mass_le h)
  rw [holds_viewObs_iff_cutHoldsGraph ce z W c hred hblue]
  by_cases hG : GoodGraph (wordGraph ce z W)
  · rw [ite_eq_left hG]
    have hiff := heq _ hG
    by_cases hP : P (wordGraph ce z W)
    · rw [ite_eq_left (hiff.2 hP), ite_eq_left hP, sub_self, abs_zero]
    · rw [ite_eq_right (mt hiff.1 hP), ite_eq_right hP, sub_self, abs_zero]
  · rw [ite_eq_right hG]
    by_cases h1 : cutHoldsGraph (wordGraph ce z W) c <;>
      by_cases h2 : P (wordGraph ce z W) <;> simp [h1, h2]

open scoped Classical in
/-- **Graph forcing.** under `RulerHyp ce`, the bad-graph mass is at most
`2 ^ 24 * a ^ 3`, and the cuts `m_r`, `fullAgreeCut`, `oneOppCut`, and `twoOppCut` agree with the
corresponding graph-event expectations up to `2 ^ 24 * a ^ 3`. -/
theorem ruler_graph_forcing {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce) :
    rulerExp ce (fun z W => if GoodGraph (wordGraph ce z W) then 0 else 1) ≤ (2 : ℝ) ^ 24 * a ^ 3 ∧
    (∀ P Q : Fin 3, P < Q → ∀ r : ZMod 3,
      |cutMr (cutProb ce) P Q r -
        rulerExp ce (fun z W => if twoDisplay (wordGraph ce z W) P Q ∧
          hasShiftMatching (wordGraph ce z W) P Q r then 1 else 0)| ≤ (2 : ℝ) ^ 24 * a ^ 3) ∧
    |cutProb ce fullAgreeCut -
      rulerExp ce (fun z W => if fullAgreeEvent (wordGraph ce z W) then 1 else 0)| ≤
        (2 : ℝ) ^ 24 * a ^ 3 ∧
    (∀ (x : Port18) (P : Fin 3), P ≠ x.1 →
      ∀ S : Finset (ZMod 3), S.Nonempty → S ≠ univ →
        |cutProb ce (oneOppCut x P S) -
          rulerExp ce (fun z W => if groupDisplay (wordGraph ce z W) P ∧
            ¬hasReport (wordGraph ce z W) x P S then 1 else 0)| ≤ (2 : ℝ) ^ 24 * a ^ 3) ∧
    (∀ (x : Port18) (r : ZMod 3) (S T : Finset (ZMod 3)),
      S ≠ univ → T ≠ univ →
        |cutKr (cutProb ce) x r S T -
          rulerExp ce (fun z W =>
            if twoDisplay (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 ∧
               hasShiftMatching (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 r ∧
               ¬hasReport (wordGraph ce z W) x (opponents x.1).1 S ∧
               ¬hasReport (wordGraph ce z W) x (opponents x.1).2 T then 1 else 0)| ≤
          (2 : ℝ) ^ 24 * a ^ 3) := by
  refine ⟨badGraph_mass_le h, ?_, ?_, ?_, ?_⟩
  · intro P Q hPQ r
    exact cut_approx_of_goodGraph h (treeEdgeCut P Q (fixedTreeEdge P) r)
      (treeEdgeCut_red_subset (fixedTreeEdge_mem P) r) sdiff_subset
      (fun G => twoDisplay G P Q ∧ hasShiftMatching G P Q r)
      fun G hG => goodGraph_treeEdgeCut_iff hG hPQ (fixedTreeEdge_mem P) r
  · exact cut_approx_of_goodGraph h fullAgreeCut (fun _ _ => mem_univ _) sdiff_subset
      fullAgreeEvent fun G hG => goodGraph_fullAgreeCut_iff hG
  · intro x P hPx S hSne hSnu
    exact cut_approx_of_goodGraph h (oneOppCut x P S)
      (oneOppCut_red_subset x P S) sdiff_subset
      (fun G => groupDisplay G P ∧ ¬hasReport G x P S)
      fun G hG => goodGraph_oneOppCut_iff hG hPx hSne hSnu
  · intro x r S T hSnu hTnu
    unfold cutKr
    by_cases hst : S = ∅ ∧ T = ∅
    · rcases hst with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, hasReport, notMem_empty, false_and, exists_false,
        not_false_eq_true, and_true]
      exact cut_approx_of_goodGraph h
        (treeEdgeCut (opponents x.1).1 (opponents x.1).2 (fixedTreeEdge (opponents x.1).1) r)
        (treeEdgeCut_red_subset (fixedTreeEdge_mem _) r) sdiff_subset
        (fun G => twoDisplay G (opponents x.1).1 (opponents x.1).2 ∧
          hasShiftMatching G (opponents x.1).1 (opponents x.1).2 r)
        fun G hG => goodGraph_treeEdgeCut_iff hG (opponents_spec x.1).1 (fixedTreeEdge_mem _) r
    · rw [ite_eq_right hst]
      have hne : S.Nonempty ∨ T.Nonempty := by
        by_contra hall; push Not at hall
        exact hst hall
      exact cut_approx_of_goodGraph h (twoOppCut x r S T)
        (twoOppCut_red_subset x r S T) sdiff_subset
        (fun G => twoDisplay G (opponents x.1).1 (opponents x.1).2 ∧
          hasShiftMatching G (opponents x.1).1 (opponents x.1).2 r ∧
          ¬hasReport G x (opponents x.1).1 S ∧ ¬hasReport G x (opponents x.1).2 T)
        fun G hG => goodGraph_twoOppCut_iff hG x r hne hSnu hTnu

end Percolation.SiteRuler
