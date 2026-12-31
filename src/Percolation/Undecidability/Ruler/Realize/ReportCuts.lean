/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Ruler.Realize.Synchronization

/-!
# Comparison reports and output thresholds

See `GUIDE.md` §10. Characterize the agreement cut and both kinds of opponent tests directly on
name tuples. The one-port views read the lower and upper ranges of the output threshold.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteRuler

open SiteRegister

/-- Full agreement is synchronization of every port on one name. -/
lemma directCutHolds_fullAgreeCut_iff {k : ℕ} {W : (i : Fin 18) → Finset (Fin k)}
    (hW : ∀ i, (W i).Nonempty) :
    directCutHolds W fullAgreeCut ↔ ∃ c : Fin k, ∀ p : Port18, W (port18Equiv p) = {c} := by
  constructor
  · intro hc
    have hgrp : ∀ g : Fin 3, ∃ cg : Fin k, GroupSync W g cg := fun g =>
      syncOn_of_directCutHolds hW hc (fun _ h => mem_groupPorts.1 h) (subset_univ _)
        (r := (g, false, 0)) (b := (g, false, 1))
        (mem_groupPorts.2 rfl) (by simp [fullAgreeCut, RulerCut.ofRed])
        (mem_groupPorts.2 rfl) (by simp [fullAgreeCut, RulerCut.ofRed])
    obtain ⟨c0, h0⟩ := hgrp 0
    obtain ⟨c1, h1⟩ := hgrp 1
    obtain ⟨c2, h2⟩ := hgrp 2
    have hstep : ∀ (g₁ g₂ : Fin 3) (cg₁ cg₂ : Fin k), g₁ ≠ g₂ →
        GroupSync W g₁ cg₁ → GroupSync W g₂ cg₂ → cg₁ = cg₂ := by
      intro g₁ g₂ cg₁ cg₂ hne hg₁ hg₂
      let p : Port18 := (g₁, false, 0)
      let q : Port18 := matePort p g₂ (rankSignZ cg₁ cg₂)
      have hq_red : q ∈ fullAgreeCut.red := by
        by_contra hq_not
        have hq_blue : q ∈ fullAgreeCut.blue := mem_sdiff.2 ⟨mem_univ _, hq_not⟩
        have hadj : (rulerDirectGraph W).Adj p q := by
          rw [rulerDirectGraph_adj_iff]
          refine .inr ⟨⟨hne, rfl⟩, cg₁, ?_, cg₂, ?_, rfl⟩
          · rw [hg₁ p (mem_groupPorts.2 rfl)]; exact mem_singleton_self _
          · rw [hg₂ q (mem_groupPorts.2 rfl)]; exact mem_singleton_self _
        exact hc p (by simp [fullAgreeCut, RulerCut.ofRed, p]) q hq_blue
          (.rel _ _ ⟨hadj, by simp [fullAgreeCut, RulerCut.ofRed],
            by simp [fullAgreeCut, RulerCut.ofRed]⟩)
      simp only [fullAgreeCut, RulerCut.ofRed, mem_filter, mem_univ, true_and, q,
        matePort_pos, p, zero_add] at hq_red
      exact rankSignZ_eq_zero_iff.1 hq_red
    have heq01 : c0 = c1 := hstep 0 1 c0 c1 (by decide) h0 h1
    have heq12 : c1 = c2 := hstep 1 2 c1 c2 (by decide) h1 h2
    refine ⟨c0, fun p => ?_⟩
    match hp : p.1 with
    | 0 => exact h0 p (mem_groupPorts.2 hp)
    | 1 => rw [heq01]; exact h1 p (mem_groupPorts.2 hp)
    | 2 => rw [heq01, heq12]; exact h2 p (mem_groupPorts.2 hp)
  · rintro ⟨c, hall⟩
    refine directCutHolds_of_edge_preserves (fun p => p.2.2 = 0) ?_
      (fun r hr => by simpa [fullAgreeCut, RulerCut.ofRed] using hr)
      (fun b hb => by simpa [fullAgreeCut, RulerCut.ofRed] using hb)
    intro a b hab _ _
    rw [rulerDirectGraph_adj_iff] at hab
    rcases hab with ⟨_, _, c₁, hc₁, c₂, hc₂, hcc⟩ | ⟨_, c₁, hc₁, c₂, hc₂, hm⟩
    · rw [hall a, mem_singleton] at hc₁
      rw [hall b, mem_singleton] at hc₂
      exact absurd (hc₁.trans hc₂.symm) hcc
    · rw [hall a, mem_singleton] at hc₁
      rw [hall b, mem_singleton] at hc₂
      rw [hc₁, hc₂, rankSignZ_self] at hm
      have hpos := congrArg (fun p : Port18 => p.2.2) hm
      simp only [matePort_pos, add_zero] at hpos
      rw [hpos]

/-- A one-opponent cut detects absence of selected comparisons. -/
lemma directCutHolds_oneOppCut_iff {k : ℕ} {W : (i : Fin 18) → Finset (Fin k)}
    (hW : ∀ i, (W i).Nonempty) {x : Port18} {P : Fin 3} (hP : P ≠ x.1)
    {S : Finset (ZMod 3)} (hSne : S.Nonempty) :
    directCutHolds W (oneOppCut x P S) ↔
      ∃ cP : Fin k, GroupSync W P cP ∧ ∀ c ∈ W (port18Equiv x), rankSignZ c cP ∉ S := by
  set cut := oneOppCut x P S
  have hred_spec : ∀ p, p ∈ cut.red ↔ ∃ u ∈ S, matePort x P u = p := fun p => by
    simp [cut, oneOppCut, RulerCut.ofRed]
  constructor
  · intro hc
    obtain ⟨u₀, hu₀⟩ := hSne
    let bP : Port18 := (P, !(facingChunk x.1 P x.2.1), 0)
    have hbP_not : bP ∉ cut.red := by
      intro hmem
      obtain ⟨u, _, hu⟩ := (hred_spec bP).1 hmem
      have hch := congrArg (fun p : Port18 => p.2.1) hu
      simp only [matePort_chunk, bP] at hch
      exact (Bool.not_eq_self (facingChunk x.1 P x.2.1)).1 hch.symm
    obtain ⟨cP, hsync⟩ := syncOn_of_directCutHolds hW hc (fun _ h => mem_groupPorts.1 h)
      (subset_insert x (groupPorts P))
      (r := matePort x P u₀) (b := bP)
      (mem_groupPorts.2 rfl) ((hred_spec _).2 ⟨u₀, hu₀, rfl⟩)
      (mem_groupPorts.2 rfl)
      (mem_sdiff.2 ⟨mem_insert_of_mem (mem_groupPorts.2 rfl), hbP_not⟩)
    refine ⟨cP, hsync, fun c hcW huS => ?_⟩
    let q := matePort x P (rankSignZ c cP)
    have hq_red : q ∈ cut.red := (hred_spec q).2 ⟨rankSignZ c cP, huS, rfl⟩
    have hx_not : x ∉ cut.red := by
      intro hmem
      obtain ⟨u, _, hu⟩ := (hred_spec x).1 hmem
      exact hP (congrArg Prod.fst hu)
    have hx_blue : x ∈ cut.blue := mem_sdiff.2 ⟨mem_insert_self _ _, hx_not⟩
    have hadj : (rulerDirectGraph W).Adj q x := by
      rw [rulerDirectGraph_adj_iff]
      refine .inr ⟨Facing.symm ⟨hP.symm, rfl⟩, cP, ?_, c, hcW, ?_⟩
      · rw [hsync q (mem_groupPorts.2 rfl)]; exact mem_singleton_self _
      · rw [rankSignZ_comm c cP]; exact (matePort_matePort x P (rankSignZ c cP)).symm
    have hconn : siteConn (rulerDirectGraph W) (fun p => decide (p ∈ cut.view)) q x :=
      .rel _ _ ⟨hadj, by simp [cut, oneOppCut, RulerCut.ofRed, q],
        by simp [cut, oneOppCut, RulerCut.ofRed]⟩
    exact hc q hq_red x hx_blue hconn
  · rintro ⟨cP, hsync, hmiss⟩
    refine directCutHolds_of_edge_preserves (fun p => p ∈ cut.red) ?_ (fun _ h => h)
      (fun b hb => (mem_sdiff.1 hb).2)
    intro a b hab ha hb
    simp only [cut, oneOppCut, RulerCut.ofRed, mem_insert, mem_groupPorts] at ha hb
    rw [rulerDirectGraph_adj_iff] at hab
    have hx_not : x ∉ cut.red := by
      intro hmem
      obtain ⟨u, _, hu⟩ := (hred_spec x).1 hmem
      exact hP (congrArg Prod.fst hu)
    have hxp_not : ∀ p : Port18, p.1 = P →
        (∃ c ∈ W (port18Equiv x), p = matePort x P (rankSignZ c cP)) → p ∉ cut.red := by
      rintro p _ ⟨c, hcW, rfl⟩ hmem
      obtain ⟨u, huS, hu⟩ := (hred_spec _).1 hmem
      have heq := matePort_injective x P hu
      exact hmiss c hcW (heq ▸ huS)
    rcases hab with ⟨hgab, hne, c₁, hc₁, c₂, hc₂, hcc⟩ | ⟨hf, c₁, hc₁, c₂, hc₂, hm⟩
    · exfalso
      rcases ha with hax | haP <;> rcases hb with hbx | hbP
      · exact hne (hax.trans hbx.symm)
      · exact hP (hbP.symm.trans (hgab.symm.trans (congrArg Prod.fst hax)))
      · exact hP (haP.symm.trans (hgab.trans (congrArg Prod.fst hbx)))
      · rw [hsync a (mem_groupPorts.2 haP), mem_singleton] at hc₁
        rw [hsync b (mem_groupPorts.2 hbP), mem_singleton] at hc₂
        exact hcc (hc₁.trans hc₂.symm)
    · rcases ha with hax | haP <;> rcases hb with hbx | hbP
      · exact absurd (congrArg Prod.fst (hax.trans hbx.symm)) hf.1
      · rw [hax] at hm hc₁ ⊢
        rw [hsync b (mem_groupPorts.2 hbP), mem_singleton] at hc₂
        rw [hbP, hc₂] at hm
        have hb_not := hxp_not b hbP ⟨c₁, hc₁, hm⟩
        exact ⟨fun h => absurd h hx_not, fun h => absurd h hb_not⟩
      · rw [hbx] at hm hc₂ ⊢
        rw [hsync a (mem_groupPorts.2 haP), mem_singleton] at hc₁
        have hm' : a = matePort x P (rankSignZ c₂ cP) := by
          rw [hc₁, rankSignZ_comm c₂ cP] at hm
          have h' : matePort (matePort a x.1 (-rankSignZ c₂ cP)) P (-(-rankSignZ c₂ cP)) = a := by
            rw [← haP]; exact matePort_matePort a x.1 (-rankSignZ c₂ cP)
          rw [neg_neg, ← hm] at h'
          exact h'.symm
        have ha_not := hxp_not a haP ⟨c₂, hc₂, hm'⟩
        exact ⟨fun h => absurd h ha_not, fun h => absurd h hx_not⟩
      · exact absurd (haP.trans hbP.symm) hf.1

private lemma zmod3_shift_not_invariant (S : Finset (ZMod 3)) (d : ZMod 3)
    (hSne : S.Nonempty) (hSu : S ≠ univ) (hd : d ≠ 0) :
    ∃ u ∈ S, u + d ∉ S := by
  revert S d hSne hSu hd
  decide

private lemma twoOppCut_red_spec (x : Port18) (r : ZMod 3) (S T : Finset (ZMod 3)) :
    let P := (opponents x.1).1
    let Q := (opponents x.1).2
    let cut := twoOppCut x r S T
    (∀ p : Port18, p ∈ cut.red ↔
      (∃ u ∈ S, matePort x P u = p) ∨
      (∃ u ∈ S, matePort (matePort x P u) Q r = p) ∨
      (∃ v ∈ T, matePort x Q v = p) ∨
      (∃ v ∈ T, matePort (matePort x Q v) P (-r) = p)) ∧
    (∀ u : ZMod 3, matePort x P u ∈ cut.red ↔ u ∈ S) ∧
    (∀ v : ZMod 3, matePort x Q v ∈ cut.red ↔ v ∈ T) ∧
    x ∉ cut.red := by
  dsimp only
  set P := (opponents x.1).1
  set Q := (opponents x.1).2
  obtain ⟨hPQ, hxP, hxQ⟩ := opponents_spec x.1
  have hnePQ : P ≠ Q := ne_of_lt hPQ
  have hred_iff : ∀ p : Port18, p ∈ (twoOppCut x r S T).red ↔
      (∃ u ∈ S, matePort x P u = p) ∨
      (∃ u ∈ S, matePort (matePort x P u) Q r = p) ∨
      (∃ v ∈ T, matePort x Q v = p) ∨
      (∃ v ∈ T, matePort (matePort x Q v) P (-r) = p) := fun p => by
    simp only [twoOppCut, RulerCut.ofRed, mem_union, mem_image, or_assoc]
    rfl
  have hsixP : facingChunk Q P (facingChunk x.1 Q x.2.1) ≠ facingChunk x.1 P x.2.1 :=
    facingChunk_six_cycle hxQ hxP hnePQ.symm x.2.1
  have hsixQ : facingChunk P Q (facingChunk x.1 P x.2.1) ≠ facingChunk x.1 Q x.2.1 :=
    facingChunk_six_cycle hxP hxQ hnePQ x.2.1
  refine ⟨hred_iff, fun u => ?_, fun v => ?_, ?_⟩
  · rw [hred_iff]
    constructor
    · rintro (⟨u', hu', h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩)
      · exact matePort_injective x P h ▸ hu'
      · exact absurd (congrArg Prod.fst h) hnePQ.symm
      · exact absurd (congrArg Prod.fst h) hnePQ.symm
      · exact absurd (congrArg (fun p : Port18 => p.2.1) h) hsixP
    · intro hu; exact .inl ⟨u, hu, rfl⟩
  · rw [hred_iff]
    constructor
    · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨v', hv', h⟩ | ⟨_, _, h⟩)
      · exact absurd (congrArg Prod.fst h) hnePQ
      · exact absurd (congrArg (fun p : Port18 => p.2.1) h) hsixQ
      · exact matePort_injective x Q h ▸ hv'
      · exact absurd (congrArg Prod.fst h) hnePQ
    · intro hv; exact .inr (.inr (.inl ⟨v, hv, rfl⟩))
  · intro hm
    rcases (hred_iff x).1 hm with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact hxP (congrArg Prod.fst h).symm
    · exact hxQ (congrArg Prod.fst h).symm
    · exact hxQ (congrArg Prod.fst h).symm
    · exact hxP (congrArg Prod.fst h).symm

private lemma directCutHolds_twoOppCut_mp {k : ℕ} {W : (i : Fin 18) → Finset (Fin k)}
    (hW : ∀ i, (W i).Nonempty) (x : Port18) (r : ZMod 3)
    {S T : Finset (ZMod 3)} (hS : S ≠ univ) (hT : T ≠ univ) (hST : S.Nonempty ∨ T.Nonempty)
    (hc : directCutHolds W (twoOppCut x r S T)) :
    let P := (opponents x.1).1
    let Q := (opponents x.1).2
    ∃ cP cQ : Fin k, GroupSync W P cP ∧ GroupSync W Q cQ ∧ rankSignZ cP cQ = r ∧
      (∀ c ∈ W (port18Equiv x), rankSignZ c cP ∉ S) ∧
      (∀ c ∈ W (port18Equiv x), rankSignZ c cQ ∉ T) := by
  dsimp only
  set P := (opponents x.1).1
  set Q := (opponents x.1).2
  obtain ⟨hPQ, hxP, hxQ⟩ := opponents_spec x.1
  have hnePQ : P ≠ Q := ne_of_lt hPQ
  obtain ⟨hred_iff, hmemP_iff, hmemQ_iff, hx_not⟩ := twoOppCut_red_spec x r S T
  have hsixP : facingChunk Q P (facingChunk x.1 Q x.2.1) ≠ facingChunk x.1 P x.2.1 :=
    facingChunk_six_cycle hxQ hxP hnePQ.symm x.2.1
  have hsixQ : facingChunk P Q (facingChunk x.1 P x.2.1) ≠ facingChunk x.1 Q x.2.1 :=
    facingChunk_six_cycle hxP hxQ hnePQ x.2.1
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : ZMod 3, u₀ ∉ S := by
    by_contra h; push Not at h; exact hS (eq_univ_iff_forall.2 h)
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : ZMod 3, v₀ ∉ T := by
    by_contra h; push Not at h; exact hT (eq_univ_iff_forall.2 h)
  have hredP_ne : ∃ rP ∈ groupPorts P, rP ∈ (twoOppCut x r S T).red := by
    rcases hST with ⟨u, hu⟩ | ⟨v, hv⟩
    · exact ⟨matePort x P u, mem_groupPorts.2 rfl, (hred_iff _).2 (.inl ⟨u, hu, rfl⟩)⟩
    · exact ⟨matePort (matePort x Q v) P (-r), mem_groupPorts.2 rfl,
        (hred_iff _).2 (.inr (.inr (.inr ⟨v, hv, rfl⟩)))⟩
  have hredQ_ne : ∃ rQ ∈ groupPorts Q, rQ ∈ (twoOppCut x r S T).red := by
    rcases hST with ⟨u, hu⟩ | ⟨v, hv⟩
    · exact ⟨matePort (matePort x P u) Q r, mem_groupPorts.2 rfl,
        (hred_iff _).2 (.inr (.inl ⟨u, hu, rfl⟩))⟩
    · exact ⟨matePort x Q v, mem_groupPorts.2 rfl, (hred_iff _).2 (.inr (.inr (.inl ⟨v, hv, rfl⟩)))⟩
  obtain ⟨rP, hrP, hrPred⟩ := hredP_ne
  obtain ⟨rQ, hrQ, hrQred⟩ := hredQ_ne
  obtain ⟨cP, hP⟩ := syncOn_of_directCutHolds hW hc (fun _ h => mem_groupPorts.1 h)
    (subset_union_left.trans (subset_insert x _))
    (r := rP) (b := matePort x P u₀) hrP hrPred (mem_groupPorts.2 rfl)
    (mem_sdiff.2 ⟨mem_insert_of_mem (mem_union_left _ (mem_groupPorts.2 rfl)),
      fun h => hu₀ ((hmemP_iff u₀).1 h)⟩)
  obtain ⟨cQ, hQ⟩ := syncOn_of_directCutHolds hW hc (fun _ h => mem_groupPorts.1 h)
    (subset_union_right.trans (subset_insert x _))
    (r := rQ) (b := matePort x Q v₀) hrQ hrQred (mem_groupPorts.2 rfl)
    (mem_sdiff.2 ⟨mem_insert_of_mem (mem_union_right _ (mem_groupPorts.2 rfl)),
      fun h => hv₀ ((hmemQ_iff v₀).1 h)⟩)
  have hr_eq : rankSignZ cP cQ = r := by
    by_contra hne_r
    set r' := rankSignZ cP cQ
    rcases hST with hSne | hTne
    · obtain ⟨u, huS, hud⟩ := zmod3_shift_not_invariant S (r' - r) hSne hS (sub_ne_zero.2 hne_r)
      let p := matePort x P u
      let q := matePort p Q r'
      have hq_not : q ∉ (twoOppCut x r S T).red := by
        intro hq
        rcases (hred_iff q).1 hq with ⟨_, _, h⟩ | ⟨u', hu', h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact hnePQ (congrArg Prod.fst h)
        · have hpos := congrArg (fun z : Port18 => z.2.2) h
          simp only [q, p, matePort_pos] at hpos
          have hu'eq : u' = u + (r' - r) := by
            calc u' = (x.2.2 + u' + r) - x.2.2 - r := by ring
              _ = (x.2.2 + u + r') - x.2.2 - r := by rw [hpos]
              _ = u + (r' - r) := by ring
          exact hud (hu'eq ▸ hu')
        · exact hsixQ (congrArg (fun z : Port18 => z.2.1) h).symm
        · exact hnePQ (congrArg Prod.fst h)
      have hadj : (rulerDirectGraph W).Adj p q := by
        rw [rulerDirectGraph_adj_iff]
        refine .inr ⟨⟨hnePQ, rfl⟩, cP, ?_, cQ, ?_, rfl⟩
        · rw [hP p (mem_groupPorts.2 rfl)]; exact mem_singleton_self _
        · rw [hQ q (mem_groupPorts.2 rfl)]; exact mem_singleton_self _
      exact hc p ((hmemP_iff u).2 huS) q
        (mem_sdiff.2 ⟨mem_insert_of_mem (mem_union_right _ (mem_groupPorts.2 rfl)), hq_not⟩)
        (.rel _ _ ⟨hadj, by simp [twoOppCut, RulerCut.ofRed, p, P],
          by simp [twoOppCut, RulerCut.ofRed, q, Q]⟩)
    · obtain ⟨v, hvT, hvd⟩ :=
        zmod3_shift_not_invariant T (r - r') hTne hT (sub_ne_zero.2 (Ne.symm hne_r))
      let q := matePort x Q v
      let p := matePort q P (-r')
      have hp_not : p ∉ (twoOppCut x r S T).red := by
        intro hp
        rcases (hred_iff p).1 hp with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨v', hv', h⟩
        · exact hsixP (congrArg (fun z : Port18 => z.2.1) h).symm
        · exact hnePQ.symm (congrArg Prod.fst h)
        · exact hnePQ.symm (congrArg Prod.fst h)
        · have hpos := congrArg (fun z : Port18 => z.2.2) h
          simp only [p, q, matePort_pos] at hpos
          have hv'eq : v' = v + (r - r') := by
            calc v' = (x.2.2 + v' + (-r)) - x.2.2 + r := by ring
              _ = (x.2.2 + v + (-r')) - x.2.2 + r := by rw [hpos]
              _ = v + (r - r') := by ring
          exact hvd (hv'eq ▸ hv')
      have hadj : (rulerDirectGraph W).Adj q p := by
        rw [rulerDirectGraph_adj_iff]
        refine .inr ⟨⟨hnePQ.symm, rfl⟩, cQ, ?_, cP, ?_, ?_⟩
        · rw [hQ q (mem_groupPorts.2 rfl)]; exact mem_singleton_self _
        · rw [hP p (mem_groupPorts.2 rfl)]; exact mem_singleton_self _
        · simp only [p, matePort_fst, rankSignZ_comm cP cQ, r']
      exact hc q ((hmemQ_iff v).2 hvT) p
        (mem_sdiff.2 ⟨mem_insert_of_mem (mem_union_left _ (mem_groupPorts.2 rfl)), hp_not⟩)
        (.rel _ _ ⟨hadj, by simp [twoOppCut, RulerCut.ofRed, q, Q],
          by simp [twoOppCut, RulerCut.ofRed, p, P]⟩)
  refine ⟨cP, cQ, hP, hQ, hr_eq, ?_, ?_⟩
  · intro c hcW huS
    let p := matePort x P (rankSignZ c cP)
    have hadj : (rulerDirectGraph W).Adj p x := by
      rw [rulerDirectGraph_adj_iff]
      refine .inr ⟨Facing.symm ⟨hxP, rfl⟩, cP, ?_, c, hcW, ?_⟩
      · rw [hP p (mem_groupPorts.2 rfl)]; exact mem_singleton_self _
      · rw [rankSignZ_comm c cP]; exact (matePort_matePort x P (rankSignZ c cP)).symm
    exact hc p ((hmemP_iff _).2 huS) x (mem_sdiff.2 ⟨mem_insert_self _ _, hx_not⟩)
      (.rel _ _ ⟨hadj, by simp [twoOppCut, RulerCut.ofRed, p, P],
        by simp [twoOppCut, RulerCut.ofRed]⟩)
  · intro c hcW hvT
    let q := matePort x Q (rankSignZ c cQ)
    have hadj : (rulerDirectGraph W).Adj q x := by
      rw [rulerDirectGraph_adj_iff]
      refine .inr ⟨Facing.symm ⟨hxQ, rfl⟩, cQ, ?_, c, hcW, ?_⟩
      · rw [hQ q (mem_groupPorts.2 rfl)]; exact mem_singleton_self _
      · rw [rankSignZ_comm c cQ]; exact (matePort_matePort x Q (rankSignZ c cQ)).symm
    exact hc q ((hmemQ_iff _).2 hvT) x (mem_sdiff.2 ⟨mem_insert_self _ _, hx_not⟩)
      (.rel _ _ ⟨hadj, by simp [twoOppCut, RulerCut.ofRed, q, Q],
        by simp [twoOppCut, RulerCut.ofRed]⟩)

private lemma directCutHolds_twoOppCut_mpr {k : ℕ} {W : (i : Fin 18) → Finset (Fin k)}
    (x : Port18) (r : ZMod 3) (S T : Finset (ZMod 3)) {cP cQ : Fin k}
    (hP : GroupSync W (opponents x.1).1 cP) (hQ : GroupSync W (opponents x.1).2 cQ)
    (hr_eq : rankSignZ cP cQ = r)
    (hmissP : ∀ c ∈ W (port18Equiv x), rankSignZ c cP ∉ S)
    (hmissQ : ∀ c ∈ W (port18Equiv x), rankSignZ c cQ ∉ T) :
    directCutHolds W (twoOppCut x r S T) := by
  set P := (opponents x.1).1
  set Q := (opponents x.1).2
  obtain ⟨hPQ, hxP, hxQ⟩ := opponents_spec x.1
  have hnePQ : P ≠ Q := ne_of_lt hPQ
  obtain ⟨hred_iff, hmemP_iff, hmemQ_iff, hx_not⟩ := twoOppCut_red_spec x r S T
  refine directCutHolds_of_edge_preserves (fun p => p ∈ (twoOppCut x r S T).red) ?_
    (fun _ h => h) (fun b hb => (mem_sdiff.1 hb).2)
  have hpairPQ : ∀ p : Port18, p.1 = P →
      (p ∈ (twoOppCut x r S T).red ↔ matePort p Q r ∈ (twoOppCut x r S T).red) := by
    intro p hp
    constructor
    · intro hpm
      rcases (hred_iff p).1 hpm with ⟨u, hu, rfl⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨v, hv, rfl⟩
      · exact (hred_iff _).2 (.inr (.inl ⟨u, hu, rfl⟩))
      · exact absurd (hp.symm.trans (congrArg Prod.fst h).symm) hnePQ
      · exact absurd (hp.symm.trans (congrArg Prod.fst h).symm) hnePQ
      · have heq : matePort (matePort (matePort x Q v) P (-r)) Q r = matePort x Q v := by
          have h' := matePort_matePort (matePort x Q v) P (-r)
          simpa only [matePort_fst, neg_neg] using h'
        rw [heq]; exact (hmemQ_iff v).2 hv
    · intro hqm
      rcases (hred_iff _).1 hqm with ⟨_, _, h⟩ | ⟨u, hu, h⟩ | ⟨v, hv, h⟩ | ⟨_, _, h⟩
      · exact absurd (congrArg Prod.fst h) hnePQ
      · rw [← matePort_inj_on_group rfl hp h]; exact (hmemP_iff u).2 hu
      · have heq : p = matePort (matePort x Q v) P (-r) := by
          have h' : matePort (matePort p Q r) P (-r) = p := by
            rw [← hp]; exact matePort_matePort p Q r
          rw [← h', ← h]
        rw [heq]; exact (hred_iff _).2 (.inr (.inr (.inr ⟨v, hv, rfl⟩)))
      · exact absurd (congrArg Prod.fst h) hnePQ
  intro a b hab ha hb
  simp only [twoOppCut, RulerCut.ofRed, mem_insert, mem_union, mem_groupPorts] at ha hb
  rw [rulerDirectGraph_adj_iff] at hab
  rcases hab with ⟨hgab, hne, c₁, hc₁, c₂, hc₂, hcc⟩ | ⟨hf, c₁, hc₁, c₂, hc₂, hm⟩
  · exfalso
    rcases ha with hax | haP | haQ <;> rcases hb with hbx | hbP | hbQ
    · exact hne (hax.trans hbx.symm)
    · exact hxP ((congrArg Prod.fst hax).symm.trans (hgab.trans hbP))
    · exact hxQ ((congrArg Prod.fst hax).symm.trans (hgab.trans hbQ))
    · exact hxP ((congrArg Prod.fst hbx).symm.trans (hgab.symm.trans haP))
    · rw [hP a (mem_groupPorts.2 haP), mem_singleton] at hc₁
      rw [hP b (mem_groupPorts.2 hbP), mem_singleton] at hc₂
      exact hcc (hc₁.trans hc₂.symm)
    · exact hnePQ (haP.symm.trans (hgab.trans hbQ))
    · exact hxQ ((congrArg Prod.fst hbx).symm.trans (hgab.symm.trans haQ))
    · exact hnePQ (hbP.symm.trans (hgab.symm.trans haQ))
    · rw [hQ a (mem_groupPorts.2 haQ), mem_singleton] at hc₁
      rw [hQ b (mem_groupPorts.2 hbQ), mem_singleton] at hc₂
      exact hcc (hc₁.trans hc₂.symm)
  · rcases ha with hax | haP | haQ <;> rcases hb with hbx | hbP | hbQ
    · exact absurd (congrArg Prod.fst (hax.trans hbx.symm)) hf.1
    · rw [hax] at hm hc₁ ⊢
      rw [hP b (mem_groupPorts.2 hbP), mem_singleton] at hc₂
      rw [hbP, hc₂] at hm
      have hb_not : b ∉ (twoOppCut x r S T).red := by rw [hm, hmemP_iff]; exact hmissP c₁ hc₁
      exact ⟨fun h => absurd h hx_not, fun h => absurd h hb_not⟩
    · rw [hax] at hm hc₁ ⊢
      rw [hQ b (mem_groupPorts.2 hbQ), mem_singleton] at hc₂
      rw [hbQ, hc₂] at hm
      have hb_not : b ∉ (twoOppCut x r S T).red := by rw [hm, hmemQ_iff]; exact hmissQ c₁ hc₁
      exact ⟨fun h => absurd h hx_not, fun h => absurd h hb_not⟩
    · rw [hbx] at hm hc₂ ⊢
      rw [hP a (mem_groupPorts.2 haP), mem_singleton] at hc₁
      have hm' : a = matePort x P (rankSignZ c₂ cP) := by
        rw [hc₁, rankSignZ_comm c₂ cP] at hm
        have haP' : a.1 = P := haP
        have h' : matePort (matePort a x.1 (-rankSignZ c₂ cP)) P (-(-rankSignZ c₂ cP)) = a := by
          rw [← haP']; exact matePort_matePort a x.1 (-rankSignZ c₂ cP)
        rw [neg_neg, ← hm] at h'
        exact h'.symm
      have ha_not : a ∉ (twoOppCut x r S T).red := by rw [hm', hmemP_iff]; exact hmissP c₂ hc₂
      exact ⟨fun h => absurd h ha_not, fun h => absurd h hx_not⟩
    · exact absurd (haP.trans hbP.symm) hf.1
    · rw [hP a (mem_groupPorts.2 haP), mem_singleton] at hc₁
      rw [hQ b (mem_groupPorts.2 hbQ), mem_singleton] at hc₂
      rw [hbQ, hc₁, hc₂, hr_eq] at hm
      rw [hm]
      exact hpairPQ a haP
    · rw [hbx] at hm hc₂ ⊢
      rw [hQ a (mem_groupPorts.2 haQ), mem_singleton] at hc₁
      have hm' : a = matePort x Q (rankSignZ c₂ cQ) := by
        rw [hc₁, rankSignZ_comm c₂ cQ] at hm
        have haQ' : a.1 = Q := haQ
        have h' : matePort (matePort a x.1 (-rankSignZ c₂ cQ)) Q (-(-rankSignZ c₂ cQ)) = a := by
          rw [← haQ']; exact matePort_matePort a x.1 (-rankSignZ c₂ cQ)
        rw [neg_neg, ← hm] at h'
        exact h'.symm
      have ha_not : a ∉ (twoOppCut x r S T).red := by rw [hm', hmemQ_iff]; exact hmissQ c₂ hc₂
      exact ⟨fun h => absurd h ha_not, fun h => absurd h hx_not⟩
    · rw [hQ a (mem_groupPorts.2 haQ), mem_singleton] at hc₁
      rw [hP b (mem_groupPorts.2 hbP), mem_singleton] at hc₂
      have hm' : a = matePort b Q r := by
        rw [hc₁, hc₂, hbP, rankSignZ_comm cP cQ, hr_eq] at hm
        have haQ' : a.1 = Q := haQ
        have h' : matePort (matePort a P (-r)) Q (-(-r)) = a := by
          rw [← haQ']; exact matePort_matePort a P (-r)
        rw [neg_neg, ← hm] at h'
        exact h'.symm
      rw [hm']
      exact (hpairPQ b hbP).symm
    · exact absurd (haQ.trans hbQ.symm) hf.1

/-- A two-opponent cut detects the shift and two forbidden sign sets. -/
lemma directCutHolds_twoOppCut_iff {k : ℕ} {W : (i : Fin 18) → Finset (Fin k)}
    (hW : ∀ i, (W i).Nonempty) (x : Port18) (r : ZMod 3)
    {S T : Finset (ZMod 3)} (hS : S ≠ univ) (hT : T ≠ univ) (hST : S.Nonempty ∨ T.Nonempty) :
    let P := (opponents x.1).1
    let Q := (opponents x.1).2
    directCutHolds W (twoOppCut x r S T) ↔
      ∃ cP cQ : Fin k, GroupSync W P cP ∧ GroupSync W Q cQ ∧ rankSignZ cP cQ = r ∧
        (∀ c ∈ W (port18Equiv x), rankSignZ c cP ∉ S) ∧
        (∀ c ∈ W (port18Equiv x), rankSignZ c cQ ∉ T) :=
  ⟨directCutHolds_twoOppCut_mp hW x r hS hT hST,
    fun ⟨_, _, hP, hQ, hr, hmP, hmQ⟩ => directCutHolds_twoOppCut_mpr x r S T hP hQ hr hmP hmQ⟩

/-- The first output view detects a name below the threshold. -/
lemma ruler_viewObs_outputHit_x₀_iff (k : ℕ) (hk : 0 < k) {L : Type} {x₀ y₀ : Port18}
    (hxy : x₀ ≠ y₀) (thresh : L → Fin (k + 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (W : (i : Fin 18) → Finset (Fin k)) (l : L) :
    let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
    (ce.viewObs () {port18Equiv x₀} W).2 (.inl l) (.inr (port18Equiv x₀)) ↔
      ∃ c ∈ W (port18Equiv x₀), c.val < (thresh l).val := by
  dsimp only
  set ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
  rw [ce.viewObs_rel_iff () {port18Equiv x₀} W]
  set openV : L ⊕ Fin 18 → Bool :=
    Sum.elim (fun _ => true) (fun i => decide (i ∈ ({port18Equiv x₀} : Finset (Fin 18))))
  constructor
  · intro hconn
    by_contra hnot
    have hpres := siteConn_preserves_pred (P := fun u : L ⊕ Fin 18 => u = .inl l) ?_ hconn
    · exact Sum.inl_ne_inr (hpres.1 rfl).symm
    · intro a b hab ha hb
      have hno : ∀ v : L ⊕ Fin 18, openV v = true → ¬(ce.contactGraph () W).Adj (.inl l) v := by
        intro v hv hadj
        match v with
        | .inl l₂ => exact ruler_contactGraph_adj_inl_inl k hk x₀ y₀ thresh ht0 ht1 W l l₂ hadj
        | .inr i =>
          have hi : i = port18Equiv x₀ := by simpa [openV] using hv
          subst hi
          obtain ⟨c, hcW, hcond⟩ :=
            (ruler_contactGraph_adj_inl_inr_iff k hk x₀ y₀ thresh ht0 ht1 W l _).1 hadj
          rw [Equiv.symm_apply_apply] at hcond
          rcases hcond with ⟨_, hlt⟩ | ⟨heq, _⟩
          · exact hnot ⟨c, hcW, hlt⟩
          · exact hxy heq
      constructor
      · rintro rfl; exact absurd hab (hno b hb)
      · rintro rfl; exact absurd hab.symm (hno a ha)
  · rintro ⟨c, hcW, hlt⟩
    have hadj : (ce.contactGraph () W).Adj (.inl l) (.inr (port18Equiv x₀)) :=
      (ruler_contactGraph_adj_inl_inr_iff k hk x₀ y₀ thresh ht0 ht1 W l (port18Equiv x₀)).2
        ⟨c, hcW, .inl ⟨Equiv.symm_apply_apply _ _, hlt⟩⟩
    exact .rel _ _ ⟨hadj, rfl, by simp [openV]⟩

/-- The second output view detects a name at or above the threshold. -/
lemma ruler_viewObs_outputHit_y₀_iff (k : ℕ) (hk : 0 < k) {L : Type} {x₀ y₀ : Port18}
    (hxy : x₀ ≠ y₀) (thresh : L → Fin (k + 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (W : (i : Fin 18) → Finset (Fin k)) (l : L) :
    let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
    (ce.viewObs () {port18Equiv y₀} W).2 (.inl l) (.inr (port18Equiv y₀)) ↔
      ∃ c ∈ W (port18Equiv y₀), (thresh l).val ≤ c.val := by
  dsimp only
  set ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
  rw [ce.viewObs_rel_iff () {port18Equiv y₀} W]
  set openV : L ⊕ Fin 18 → Bool :=
    Sum.elim (fun _ => true) (fun i => decide (i ∈ ({port18Equiv y₀} : Finset (Fin 18))))
  constructor
  · intro hconn
    by_contra hnot
    have hpres := siteConn_preserves_pred (P := fun u : L ⊕ Fin 18 => u = .inl l) ?_ hconn
    · exact Sum.inl_ne_inr (hpres.1 rfl).symm
    · intro a b hab ha hb
      have hno : ∀ v : L ⊕ Fin 18, openV v = true → ¬(ce.contactGraph () W).Adj (.inl l) v := by
        intro v hv hadj
        match v with
        | .inl l₂ => exact ruler_contactGraph_adj_inl_inl k hk x₀ y₀ thresh ht0 ht1 W l l₂ hadj
        | .inr i =>
          have hi : i = port18Equiv y₀ := by simpa [openV] using hv
          subst hi
          obtain ⟨c, hcW, hcond⟩ :=
            (ruler_contactGraph_adj_inl_inr_iff k hk x₀ y₀ thresh ht0 ht1 W l _).1 hadj
          rw [Equiv.symm_apply_apply] at hcond
          rcases hcond with ⟨heq, _⟩ | ⟨_, hle⟩
          · exact hxy heq.symm
          · exact hnot ⟨c, hcW, hle⟩
      constructor
      · rintro rfl; exact absurd hab (hno b hb)
      · rintro rfl; exact absurd hab.symm (hno a ha)
  · rintro ⟨c, hcW, hle⟩
    have hadj : (ce.contactGraph () W).Adj (.inl l) (.inr (port18Equiv y₀)) :=
      (ruler_contactGraph_adj_inl_inr_iff k hk x₀ y₀ thresh ht0 ht1 W l (port18Equiv y₀)).2
        ⟨c, hcW, .inr ⟨Equiv.symm_apply_apply _ _, hle⟩⟩
    exact .rel _ _ ⟨hadj, rfl, by simp [openV]⟩

end Percolation.SiteRuler
