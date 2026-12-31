/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.WeakPair
public import Percolation.Undecidability.Chain.WeakRows.TwoBreakRecords

/-!
# Identifying a lone middle block

See `GUIDE.md` §10. One break can produce a middle block only by a free pair, with all
other stages intact and empty. With two breaks and no free pair the projection is exact:
the outside segments miss and the middle segment hits the specified probes.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.NeutralCtx

private lemma two_break_middleEvent_iff {m : ℕ} {r : Fin m → StageOutcome (Fin 6)}
    {s t : Fin m} (hst : s < t) (hbrk : ∀ z, (r z).isBroken = decide (z = s ∨ z = t))
    (hfp : NoFreePairs r) {B : Finset (Fin 4)} (hB : 2 ≤ B.card) :
    (StageOutcome.projectChain r).map terminalEquiv ∈ middleEvent B ↔
      leftSegHits r s = ∅ ∧ midSegHits r s t = B.image weakProbe ∧ rightSegHits r t = ∅ := by
  have hcard : 2 ≤ (B.image weakProbe).card := by
    rwa [card_image_of_injective B weakProbe_injective]
  have hproj := projectChain_two_breaks_disjoint_iff hfp hst hbrk hcard
    (disjoint_empty_left _) (disjoint_empty_right _) (disjoint_empty_right _)
  dsimp only at hproj
  rw [← hproj]
  set σ := StageOutcome.projectChain r
  have hrel := map_terminalEquiv_apply σ
  have himg : ∀ p : Fin 6, probeIdx p ∈ B.image weakIdx ↔ p ∈ B.image weakProbe := fun p => by
    simp only [mem_image]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, probeIdx_injective h⟩,
      fun ⟨i, hi, h⟩ => ⟨i, hi, congrArg probeIdx h⟩⟩
  simp only [middleEvent, Set.mem_ofPred_eq, IsExactBlock, IsSingleton, notMem_empty,
    iff_false]
  constructor
  · rintro ⟨⟨hBrel, hBclo⟩, hsing⟩
    refine ⟨?_, fun p => ?_, fun p => ?_, fun p hp q hq => ?_, fun p hp x hpx => ?_,
      fun p _ _ hp x hpx => ?_⟩
    · intro h
      have h0 : (σ.map terminalEquiv) anchorA anchorB := (hrel (.inl false) (.inl true)).2 h
      have ha_not : anchorA ∉ B.image weakIdx := fun hm => by
        obtain ⟨i, _, hi⟩ := mem_image.1 hm; exact probeIdx_ne_anchorA (weakProbe i) hi
      have heq := hsing anchorA ha_not anchorB h0
      simp [anchorA, anchorB] at heq
    · intro h
      have h0 : (σ.map terminalEquiv) anchorA (probeIdx p) := (hrel (.inl false) (.inr p)).2 h
      have ha_not : anchorA ∉ B.image weakIdx := fun hm => by
        obtain ⟨i, _, hi⟩ := mem_image.1 hm; exact probeIdx_ne_anchorA (weakProbe i) hi
      exact probeIdx_ne_anchorA p (hsing anchorA ha_not (probeIdx p) h0)
    · intro h
      have h0 : (σ.map terminalEquiv) anchorB (probeIdx p) := (hrel (.inl true) (.inr p)).2 h
      have hb_not : anchorB ∉ B.image weakIdx := fun hm => by
        obtain ⟨i, _, hi⟩ := mem_image.1 hm; exact probeIdx_ne_anchorB (weakProbe i) hi
      exact probeIdx_ne_anchorB p (hsing anchorB hb_not (probeIdx p) h0)
    · exact (hrel (.inr p) (.inr q)).1 (hBrel _ ((himg p).2 hp) _ ((himg q).2 hq))
    · have hm := hBclo _ ((himg p).2 hp) (terminalEquiv x) ((hrel (.inr p) x).2 hpx)
      obtain ⟨i, hi, heq⟩ := mem_image.1 hm
      exact ⟨weakProbe i, mem_image_of_mem weakProbe hi,
        terminalEquiv.injective (by simpa [terminalEquiv] using heq.symm)⟩
    · have hnot : probeIdx p ∉ B.image weakIdx := mt (himg p).1 hp
      have heq := hsing (probeIdx p) hnot (terminalEquiv x) ((hrel (.inr p) x).2 hpx)
      exact terminalEquiv.injective heq
  · rintro ⟨hAB, hL, hR, hJrel, hJclo, hJsing⟩
    refine ⟨⟨fun x hx y hy => ?_, fun x hx y hxy => ?_⟩, fun x hx y hxy => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
      exact (hrel (.inr (weakProbe i)) (.inr (weakProbe j))).2
        (hJrel _ (mem_image_of_mem weakProbe hi) _ (mem_image_of_mem weakProbe hj))
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      have hxy' : (σ.map terminalEquiv) (terminalEquiv (.inr (weakProbe i)))
          (terminalEquiv (terminalEquiv.symm y)) := by
        rw [Equiv.apply_symm_apply]; exact hxy
      obtain ⟨q, hq, heq⟩ := hJclo _ (mem_image_of_mem weakProbe hi) (terminalEquiv.symm y)
        ((hrel (.inr (weakProbe i)) (terminalEquiv.symm y)).1 hxy')
      have hyq : y = probeIdx q := by
        have h1 := congrArg terminalEquiv heq
        rw [Equiv.apply_symm_apply] at h1; exact h1
      rw [hyq]; exact (himg q).2 hq
    · have hrel' : σ (terminalEquiv.symm x) (terminalEquiv.symm y) :=
        (hrel (terminalEquiv.symm x) (terminalEquiv.symm y)).1 (by
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hxy)
      rcases hx' : terminalEquiv.symm x with (b | p) <;>
        rcases hy' : terminalEquiv.symm y with (b' | q)
      · rw [hx', hy'] at hrel'
        cases b <;> cases b'
        · exact terminalEquiv.symm.injective (hy'.trans hx'.symm)
        · exact absurd hrel' hAB
        · exact absurd (σ.symm' hrel') hAB
        · exact terminalEquiv.symm.injective (hy'.trans hx'.symm)
      · rw [hx', hy'] at hrel'
        cases b
        · exact absurd hrel' (hL q)
        · exact absurd hrel' (hR q)
      · rw [hx', hy'] at hrel'
        have hp : p ∉ B.image weakProbe := fun hm => hx (by
          have h1 := congrArg terminalEquiv hx'
          rw [Equiv.apply_symm_apply] at h1
          rw [h1]; exact (himg p).2 hm)
        have := hJsing p id id hp (.inl b') hrel'; cases this
      · rw [hx', hy'] at hrel'
        have hp : p ∉ B.image weakProbe := fun hm => hx (by
          have h1 := congrArg terminalEquiv hx'
          rw [Equiv.apply_symm_apply] at h1
          rw [h1]; exact (himg p).2 hm)
        have heq := hJsing p id id hp (.inr q) hrel'
        exact terminalEquiv.symm.injective (hy'.trans (heq.trans hx'.symm))

/-- All true layer weights are nonnegative. -/
lemma trueLayer_nonneg (C : SerialChain (Fin 6)) (k : ℕ)
    (r : Fin C.len → StageOutcome (Fin 6)) : 0 ≤ C.trueLayer k r := by
  simp only [SerialChain.trueLayer]
  split_ifs
  · refine prod_nonneg fun z _ => ?_
    split_ifs <;> simp only [SerialStage.trueBreakWeight, SerialStage.trueIntactWeight] <;>
      split_ifs <;> exact bernProb_nonneg (C.stages z).isBias _
  · exact le_rfl

private lemma middleEvent_k1_struct (ctx : NeutralCtx) {B : Finset (Fin 4)} (hB : 2 ≤ B.card)
    (r : Fin ctx.C.len → StageOutcome (Fin 6))
    (hrE : (StageOutcome.projectChain r).map terminalEquiv ∈ middleEvent B)
    (hne : ctx.C.trueLayer 1 r ≠ 0) :
    ∃ (s : Fin ctx.C.len) (e : Sym2 (Fin 6)),
      B.card = 2 ∧
      (∀ i ∈ B, weakProbe i ∈ e) ∧
      r s = .broken ∅ ∅ (some e) ∧
      ∀ z : Fin ctx.C.len, z ≠ s → r z = .intact ∅ := by
  have hcnt : (univ.filter fun z : Fin ctx.C.len => (r z).isBroken = true).card = 1 := by
    by_contra h1; simp [SerialChain.trueLayer, h1] at hne
  have hrel := map_terminalEquiv_apply (StageOutcome.projectChain r)
  have hblk : ∀ p ∈ B.image weakProbe, ∀ q ∈ B.image weakProbe,
      StageOutcome.projectChain r (.inr p) (.inr q) := fun p hp q hq => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hp; obtain ⟨j, hj, rfl⟩ := mem_image.1 hq
    exact (hrel _ _).1 (hrE.1.1 _ (mem_image_of_mem weakIdx hi) _
      (mem_image_of_mem weakIdx hj))
  have hnoA : ∀ p : Fin 6, ¬StageOutcome.projectChain r (.inl false) (.inr p) := fun p h => by
    have ha_not : anchorA ∉ B.image weakIdx := fun hm => by
      obtain ⟨i, _, hi⟩ := mem_image.1 hm; exact probeIdx_ne_anchorA (weakProbe i) hi
    exact probeIdx_ne_anchorA p (hrE.2 anchorA ha_not (probeIdx p) ((hrel _ _).2 h))
  have hnoB : ∀ p : Fin 6, ¬StageOutcome.projectChain r (.inl true) (.inr p) := fun p h => by
    have hb_not : anchorB ∉ B.image weakIdx := fun hm => by
      obtain ⟨i, _, hi⟩ := mem_image.1 hm; exact probeIdx_ne_anchorB (weakProbe i) hi
    exact probeIdx_ne_anchorB p (hrE.2 anchorB hb_not (probeIdx p) ((hrel _ _).2 h))
  have hcard_img : 2 ≤ (B.image weakProbe).card := by
    rwa [card_image_of_injective B weakProbe_injective]
  obtain ⟨s, L, R, e, hrs, he⟩ := projectChain_no_free_block_of_le_one_break hcnt.le hcard_img
    hblk (fun p _ => hnoA p) (fun p _ => hnoB p)
  have hB2 : B.card = 2 := by
    have hsub : B.image weakProbe ⊆ e.toFinset := fun p hp => Sym2.mem_toFinset.2 (he p hp)
    have he_le : e.toFinset.card ≤ 2 :=
      Sym2.ind (fun _ _ => by simpa [Sym2.toFinset_mk_eq] using card_le_two) e
    have hle : B.card ≤ 2 := by
      calc B.card = (B.image weakProbe).card :=
            (card_image_of_injective B weakProbe_injective).symm
        _ ≤ e.toFinset.card := card_le_card hsub
        _ ≤ 2 := he_le
    omega
  have hs_mem : s ∈ univ.filter fun z : Fin ctx.C.len => (r z).isBroken = true :=
    mem_filter.2 ⟨mem_univ s, by simp [hrs, StageOutcome.isBroken]⟩
  have hsing_s : (univ.filter fun z : Fin ctx.C.len => (r z).isBroken = true) = {s} := by
    obtain ⟨s', hs'⟩ := card_eq_one.1 hcnt
    have hss' : s = s' := mem_singleton.1 (hs' ▸ hs_mem)
    rwa [← hss'] at hs'
  have hbrk : ∀ z : Fin ctx.C.len, (r z).isBroken = decide (z = s) := fun z => by
    have hm : (r z).isBroken = true ↔ z = s := by
      have := Finset.ext_iff.1 hsing_s z
      simpa only [mem_filter, mem_univ, true_and, mem_singleton] using this
    by_cases hzs : z = s
    · rw [hm.2 hzs, decide_eq_true hzs]
    · rw [Bool.eq_false_iff.2 (mt hm.1 hzs), decide_eq_false hzs]
  have hP0_le : ∀ k : Fin (ctx.C.len + 1), k.val ≤ s.val →
      (⨆ z, StageOutcome.stagePart z (r z)) (.inl 0) (.inl k) := fun k hk => by
    exact iSup_stagePart_intact_range (r := r) (a := 0) (b := s.val) s.isLt.le
      (fun z _ hz => by simp [hbrk z, Fin.ne_of_lt hz]) ⟨le_rfl, Nat.zero_le _⟩ ⟨Nat.zero_le _, hk⟩
  have hP1_ge : ∀ k : Fin (ctx.C.len + 1), s.val < k.val →
      (⨆ z, StageOutcome.stagePart z (r z)) (.inl (Fin.last ctx.C.len)) (.inl k) := fun k hk => by
    exact iSup_stagePart_intact_range (r := r) (a := s.val + 1) (b := ctx.C.len) le_rfl
      (fun z hz _ => by simp [hbrk z, Fin.ne_of_gt (show s < z from hz)])
      ⟨s.isLt, le_rfl⟩ ⟨hk, Nat.le_of_lt_succ k.isLt⟩
  have hL0 : L = ∅ := eq_empty_iff_forall_notMem.2 fun p hp => hnoA p <|
    (⨆ w, StageOutcome.stagePart w (r w)).trans' (hP0_le s.castSucc le_rfl)
      (le_iSup (fun w => StageOutcome.stagePart w (r w)) s (by
        rw [hrs]; exact (le_sup_left.trans le_sup_left : Setoid.block _ ≤ _)
          (Or.inr ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _
            (mem_coe.2 (mem_image_of_mem Sum.inr hp))⟩)))
  have hR0 : R = ∅ := eq_empty_iff_forall_notMem.2 fun p hp => hnoB p <|
    (⨆ w, StageOutcome.stagePart w (r w)).trans' (hP1_ge s.succ (Nat.lt_succ_self _))
      (le_iSup (fun w => StageOutcome.stagePart w (r w)) s (by
        rw [hrs]; exact (le_sup_right.trans le_sup_left : Setoid.block _ ≤ _)
          (Or.inr ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _
            (mem_coe.2 (mem_image_of_mem Sum.inr hp))⟩)))
  refine ⟨s, e, hB2, fun i hi => he _ (mem_image_of_mem weakProbe hi), by rwa [hL0, hR0]
                                                                                 at hrs,
    fun z hzs => ?_⟩
  have hnb : (r z).isBroken = false := by simp [hbrk z, hzs]
  cases hrz : r z with
  | broken _ _ _ => simp [hrz, StageOutcome.isBroken] at hnb
  | intact H =>
    congr 1; refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
    have hzx : (⨆ w, StageOutcome.stagePart w (r w)) (.inl z.castSucc) (.inr p) :=
      le_iSup (fun w => StageOutcome.stagePart w (r w)) z (by
        rw [hrz]; exact Or.inr ⟨Set.mem_insert _ _,
          Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (mem_coe.2 (mem_image_of_mem Sum.inr hp)))⟩)
    rcases lt_or_gt_of_ne hzs with hlt | hgt
    · exact hnoA p ((⨆ w,
        StageOutcome.stagePart w (r w)).trans' (hP0_le z.castSucc (Nat.le_of_lt hlt)) hzx)
    · exact hnoB p ((⨆ w, StageOutcome.stagePart w (r w)).trans' (hP1_ge z.castSucc hgt) hzx)

private lemma prod_trueIntact_empty_le_massA (ctx : NeutralCtx) :
    ∏ z : Fin ctx.C.len, (ctx.C.stages z).trueIntactWeight (.intact ∅) ≤ massA ctx.μ := by
  have h0 : ctx.C.trueLayer 0 (fun _ => .intact ∅) =
      ∏ z : Fin ctx.C.len, (ctx.C.stages z).trueIntactWeight (.intact ∅) := by
    simp [SerialChain.trueLayer, StageOutcome.isBroken]
  have hprob := bernProb_record_eq_trueLayer ctx.C (fun _ => .intact ∅) 0
    (by simp [StageOutcome.isBroken])
  rw [h0] at hprob
  rw [massA_eq_bernProb ctx.hC, ← hprob]
  refine bernProb_mono ctx.C.isBias_toBias fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [ctx.C.termPartition_eq_projectChain ω, hω]
  have hproj : StageOutcome.projectChain
      (fun _ : Fin ctx.C.len => StageOutcome.intact (∅ : Finset (Fin 6))) =
      serialAnchorBlock (Fin 6) := by
    ext x y
    have hcon := projectChain_zero_breaks_rel_anchors
      (r := fun _ : Fin ctx.C.len => StageOutcome.intact (∅ : Finset (Fin 6)))
      (by simp [StageOutcome.isBroken])
    have hP : (⨆ z : Fin ctx.C.len, StageOutcome.stagePart z (.intact (∅ : Finset (Fin 6)))) ≤
        Setoid.block (Set.range (Sum.inl : Fin (ctx.C.len + 1) → Fin (ctx.C.len + 1) ⊕ Fin 6)) :=
      iSup_le fun z => Setoid.block_mono fun w hw => by
        simp only [image_empty, coe_empty, Set.mem_insert_iff,
          Set.mem_empty_iff_false, or_false] at hw
        rcases hw with rfl | rfl <;> exact ⟨_, rfl⟩
    constructor
    · intro hxy
      rcases Setoid.block_rel.1 (hP hxy) with h | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      · exact Or.inl (by
          rcases x with b1 | p1 <;> rcases y with b2 | p2
          · cases b1 <;> cases b2 <;>
              simp_all [Fin.ext_iff, ctx.C.len_pos.ne', ctx.C.len_pos.ne]
          · simp at h
          · simp at h
          · simpa using h)
      · rcases x with b1 | p1 <;> rcases y with b2 | p2
        · exact Or.inr ⟨by cases b1 <;> simp, by cases b2 <;> simp⟩
        · simp at hb
        · simp at ha
        · simp at ha
    · rintro (rfl | ⟨hx, hy⟩)
      · exact (StageOutcome.projectChain _).refl' _
      · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (StageOutcome.projectChain _).refl' _
        · exact hcon
        · exact (StageOutcome.projectChain _).symm' hcon
        · exact (StageOutcome.projectChain _).refl' _
  exact hproj

open scoped Classical in
private lemma middleEvent_k1_stage_le (ctx : NeutralCtx) {i j : Fin 4} (s : Fin ctx.C.len) :
    ctx.C.trueLayer 1 (fun z : Fin ctx.C.len =>
        if z = s then .broken ∅ ∅ (some s(weakProbe i, weakProbe j)) else .intact ∅) ≤
      2 * massA ctx.μ * (ctx.C.stages s).freePairProb (weakProbe i) (weakProbe j) := by
  let r_s : Fin ctx.C.len → StageOutcome (Fin 6) :=
    fun z => if z = s then .broken ∅ ∅ (some s(weakProbe i, weakProbe j)) else .intact ∅
  change ctx.C.trueLayer 1 r_s ≤ _
  have hfilt : (univ.filter fun z : Fin ctx.C.len => (r_s z).isBroken = true) = {s} := by
    ext z; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    by_cases hzs : z = s <;> simp [r_s, hzs, StageOutcome.isBroken]
  have hlayer : ctx.C.trueLayer 1 r_s =
      (ctx.C.stages s).trueBreakWeight (.broken ∅ ∅ (some s(weakProbe i, weakProbe j))) *
      ∏ z ∈ univ.erase s, (ctx.C.stages z).trueIntactWeight (.intact ∅) := by
    simp only [SerialChain.trueLayer, hfilt, card_singleton, ↓reduceIte]
    rw [← mul_prod_erase univ _ (mem_univ s)]
    congr 1
    · simp [r_s, StageOutcome.isBroken]
    · exact prod_congr rfl fun z hz => by
        simp [r_s, (mem_erase.1 hz).1, StageOutcome.isBroken]
  rw [hlayer]
  have hbw_le : (ctx.C.stages s).trueBreakWeight (.broken ∅ ∅ (some s(weakProbe i, weakProbe j))) ≤
      (ctx.C.stages s).freePairProb (weakProbe i) (weakProbe j) := by
    simp only [SerialStage.trueBreakWeight, StageOutcome.isBroken, ↓reduceIte,
      SerialStage.freePairProb]
    refine bernProb_mono (ctx.C.stages s).isBias fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, SerialStage.outcome] at hω
    split_ifs at hω with hbrk hfp
    · simp only [StageOutcome.broken.injEq, Option.some.injEq] at hω
      have hpair := hfp.choose_spec.choose_spec
      rcases Sym2.eq_iff.1 hω.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [← h1, ← h2]
      · rw [← h1, ← h2]; exact freePair_symm hpair
    · simp at hω
  by_cases hfp0 : (ctx.C.stages s).freePairProb (weakProbe i) (weakProbe j) = 0
  · have h0 : (ctx.C.stages s).trueBreakWeight (.broken ∅ ∅ (some s(weakProbe i, weakProbe j))) =
      0 :=
      le_antisymm (hbw_le.trans_eq hfp0) (bernProb_nonneg (ctx.C.stages s).isBias _)
    rw [h0, hfp0, zero_mul, mul_zero]
  · have hfp_pos : 0 < (ctx.C.stages s).freePairProb (weakProbe i) (weakProbe j) :=
      lt_of_le_of_ne (bernProb_nonneg (ctx.C.stages s).isBias _) (Ne.symm hfp0)
    have hother_no : ∀ p : Fin 6, p ≠ weakProbe i → p ≠ weakProbe j →
        ∀ ω, ¬(ctx.C.stages s).hitsEnd p ω := by
      obtain ⟨ω, hw⟩ : ∃ ω, (ctx.C.stages s).isFreePair (weakProbe i) (weakProbe j) ω := by
        by_contra! hnever
        exact hfp0 (by simp only
          [SerialStage.freePairProb, hnever, Set.ofPred_false, bernProb_empty])
      exact fun p hi hj _ => (pairSupport_of_freePair ctx.C s hw).no_hit hi hj
    have hws_ge : (1 / 2 : ℝ) ≤ (ctx.C.stages s).trueIntactWeight (.intact ∅) := by
      have heq : (ctx.C.stages s).trueIntactWeight (.intact ∅) =
          bernProb (ctx.C.stages s).bias {ω | ω ∉ (ctx.C.stages s).breakEvent ∧
            ¬(ctx.C.stages s).hitsEnd (weakProbe i) ω ∧
            ¬(ctx.C.stages s).hitsEnd (weakProbe j) ω} := by
        simp only [SerialStage.trueIntactWeight, StageOutcome.isBroken, Bool.false_eq_true,
          ↓reduceIte]
        congr 1; ext ω; simp only [Set.mem_ofPred_eq, SerialStage.outcome]
        by_cases hb : ω ∈ (ctx.C.stages s).breakEvent
        · simp only [hb, ↓reduceIte, not_true_eq_false, false_and]; split_ifs <;> simp
        · simp only [hb, ↓reduceIte, StageOutcome.intact.injEq, not_false_eq_true, true_and]
          exact ⟨fun h => ⟨fun hc => (filter_eq_empty_iff.1 h) (mem_univ _) hc,
            fun hc => (filter_eq_empty_iff.1 h) (mem_univ _) hc⟩,
            fun ⟨hi, hj⟩ => filter_eq_empty_iff.2 fun p _ hc => by
              by_cases h1 : p = weakProbe i
              · exact hi (h1 ▸ hc)
              · by_cases h2 : p = weakProbe j
                · exact hj (h2 ▸ hc)
                · exact hother_no p h1 h2 ω hc⟩
      have hcomp : 1 - (ctx.C.stages s).trueIntactWeight (.intact ∅) ≤
          (ctx.C.stages s).breakProb + (ctx.C.stages s).hitProb (weakProbe i) +
          (ctx.C.stages s).hitProb (weakProbe j) := by
        rw [heq, ← bernProb_compl (ctx.C.stages s).bias]
        have hsub : {ω | ω ∉ (ctx.C.stages s).breakEvent ∧
            ¬(ctx.C.stages s).hitsEnd (weakProbe i) ω ∧
            ¬(ctx.C.stages s).hitsEnd (weakProbe j) ω}ᶜ ⊆
          ({ω | ω ∈ (ctx.C.stages s).breakEvent} ∪ {ω | (ctx.C.stages s).hitsEnd (weakProbe i) ω}) ∪
            {ω | (ctx.C.stages s).hitsEnd (weakProbe j) ω} := fun ω hω => by
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_not, Set.mem_union]
            at hω ⊢
          tauto
        calc _ ≤ bernProb (ctx.C.stages s).bias
              (({ω | ω ∈ (ctx.C.stages s).breakEvent} ∪
                {ω | (ctx.C.stages s).hitsEnd (weakProbe i) ω}) ∪
                {ω | (ctx.C.stages s).hitsEnd (weakProbe j) ω}) :=
              bernProb_mono (ctx.C.stages s).isBias hsub
          _ ≤ bernProb (ctx.C.stages s).bias
                ({ω | ω ∈ (ctx.C.stages s).breakEvent} ∪
                  {ω | (ctx.C.stages s).hitsEnd (weakProbe i) ω})
                  +
              (ctx.C.stages s).hitProb (weakProbe j) :=
                bernProb_union_le (ctx.C.stages s).isBias _ _
          _ ≤ (ctx.C.stages s).breakProb + (ctx.C.stages s).hitProb (weakProbe i) +
              (ctx.C.stages s).hitProb (weakProbe j) :=
              add_le_add (bernProb_union_le (ctx.C.stages s).isBias _ _) le_rfl
      have hd_le : (ctx.C.stages s).breakProb ≤ ratioRho ctx.μ :=
        (single_le_sum (f := fun z => (ctx.C.stages z).breakProb)
          (fun z _ => bernProb_nonneg (ctx.C.stages z).isBias _) (mem_univ s)).trans
          (sum_breakProb_le_rho ctx.hC ctx.hW.massA_pos)
      have hρ16 : ratioRho ctx.μ ≤ 1 / 16 :=
        ctx.ρ_le_y2.trans (by nlinarith only [ctx.hW.y_pos, ctx.bounds.hy16])
      have hh16 : scaleH ctx.μ ≤ 1 / 16 := ctx.h_le_rpow23.trans
        (ctx.rpow23_le_sqrt_ρ.trans (ctx.sqrt_ρ_le_y.trans ctx.bounds.hy16))
      linarith only [hcomp, hd_le, hρ16, hh16, ctx.hitProb_le_three_h s i,
        ctx.hitProb_le_three_h s j]
    have hti_nn : ∀ z : Fin ctx.C.len, 0 ≤ (ctx.C.stages z).trueIntactWeight (.intact ∅) := fun z =>
      by
      simp only [SerialStage.trueIntactWeight, StageOutcome.isBroken, Bool.false_eq_true,
        ↓reduceIte]
      exact bernProb_nonneg (ctx.C.stages z).isBias _
    have hprod_le : (∏ z ∈ univ.erase s, (ctx.C.stages z).trueIntactWeight (.intact ∅)) ≤
        2 * massA ctx.μ := by
      have hmul : (1 / 2 : ℝ) *
          (∏ z ∈ univ.erase s, (ctx.C.stages z).trueIntactWeight (.intact ∅)) ≤
          massA ctx.μ := by
        calc _ ≤ (ctx.C.stages s).trueIntactWeight (.intact ∅) *
              (∏ z ∈ univ.erase s, (ctx.C.stages z).trueIntactWeight (.intact ∅)) :=
            mul_le_mul_of_nonneg_right hws_ge (prod_nonneg fun z _ => hti_nn z)
          _ = ∏ z : Fin ctx.C.len, (ctx.C.stages z).trueIntactWeight (.intact ∅) :=
              mul_prod_erase univ
                (fun z => (ctx.C.stages z).trueIntactWeight (.intact ∅)) (mem_univ s)
          _ ≤ massA ctx.μ := ctx.prod_trueIntact_empty_le_massA
      linarith only [hmul]
    calc _ ≤ (ctx.C.stages s).freePairProb (weakProbe i) (weakProbe j) * (2 * massA ctx.μ) :=
          mul_le_mul hbw_le hprod_le (prod_nonneg fun z _ => hti_nn z) hfp_pos.le
      _ = 2 * massA ctx.μ * (ctx.C.stages s).freePairProb (weakProbe i) (weakProbe j) := by ring

open scoped Classical in
/-- The one-break term vanishes for larger blocks and is small for pairs. -/
lemma middleEvent_k1_bound (ctx : NeutralCtx) {B : Finset (Fin 4)} (hB : 2 ≤ B.card) :
    (∑ r : Fin ctx.C.len → StageOutcome (Fin 6),
      if (StageOutcome.projectChain r).map terminalEquiv ∈ middleEvent B then
        ctx.C.trueLayer 1 r else 0) ≤
    if B.card = 2 then 4 * ctx.y * massO ctx.μ * ratioRho ctx.μ * scaleH ctx.μ ^ 2 else 0 := by
  set E := middleEvent B
  by_cases hB2 : B.card = 2
  · rw [ite_eq_left_iff.2 fun h => absurd hB2 h]
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 hB2
    let r_s (s : Fin ctx.C.len) (z : Fin ctx.C.len) : StageOutcome (Fin 6) :=
      if z = s then .broken ∅ ∅ (some s(weakProbe i, weakProbe j)) else .intact ∅
    have hsum_le : (∑ r : Fin ctx.C.len → StageOutcome (Fin 6),
        if (StageOutcome.projectChain r).map terminalEquiv ∈ E then ctx.C.trueLayer 1 r else 0) ≤
      ∑ s : Fin ctx.C.len, ctx.C.trueLayer 1 (r_s s) := by
      have h1 : ∀ r,
        (if (StageOutcome.projectChain r).map terminalEquiv ∈ E then ctx.C.trueLayer 1 r else 0) ≤
          ∑ s : Fin ctx.C.len, if r = r_s s then ctx.C.trueLayer 1 (r_s s) else 0 := fun r => by
        by_cases hE : (StageOutcome.projectChain r).map terminalEquiv ∈ E
        · simp only [hE, ↓reduceIte]
          by_cases h0 : ctx.C.trueLayer 1 r = 0
          · rw [h0]; exact sum_nonneg fun s _ => by
              split_ifs <;> [exact trueLayer_nonneg ctx.C 1 (r_s s); exact le_rfl]
          · obtain ⟨s, e, _, he, hrs, hrest⟩ := ctx.middleEvent_k1_struct hB r hE h0
            have he_eq : e = s(weakProbe i, weakProbe j) := by
              have hi := he i (mem_insert_self i {j})
              have hj := he j (mem_insert_of_mem (mem_singleton_self j))
              rcases Sym2.mem_iff_exists.1 hi with ⟨b, rfl⟩
              have hne : weakProbe j ≠ weakProbe i := fun h => hij (weakProbe_injective h.symm)
              simp only [Sym2.mem_iff, hne, false_or] at hj; subst hj; rfl
            have hr_eq : r = r_s s := funext fun z => by
              by_cases hzs : z = s
              · subst hzs; simp [r_s, hrs, he_eq]
              · simp [r_s, hzs, hrest z hzs]
            rw [sum_eq_single s]
            · simp [hr_eq]
            · intro s' _ hne
              have : r ≠ r_s s' := fun h => by
                have := congrFun (hr_eq.symm.trans h) s
                simp [r_s, Ne.symm hne] at this
              simp [this]
            · intro h; exact absurd (mem_univ s) h
        · simp only [hE, ↓reduceIte]
          exact sum_nonneg fun s _ => by
            split_ifs <;> [exact trueLayer_nonneg ctx.C 1 (r_s s); exact le_rfl]
      calc _ ≤ ∑ r, ∑ s : Fin ctx.C.len, if r = r_s s then ctx.C.trueLayer 1 (r_s s) else 0 :=
            sum_le_sum fun r _ => h1 r
        _ = ∑ s : Fin ctx.C.len, ∑ r, if r = r_s s then ctx.C.trueLayer 1 (r_s s) else 0 :=
            sum_comm
        _ = ∑ s : Fin ctx.C.len, ctx.C.trueLayer 1 (r_s s) :=
            sum_congr rfl fun s _ => by simp
    have hwk_ne : weakProbe i ≠ weakProbe j := fun h => hij (weakProbe_injective h)
    have hfp_sum := ctx.sum_weak_freePair_le i j
    have hU := ctx.hW.exactPair_le (weakProbe i) (weakProbe j) hwk_ne
    simp only [weakWeight_weakProbe, and_self, ↓reduceIte] at hU
    have hA_pos : 0 < massA ctx.μ := ctx.hW.massA_pos
    have hAρ : massA ctx.μ * ratioRho ctx.μ = massO ctx.μ := by
      rw [ratioRho, mul_div_cancel₀ _ hA_pos.ne']
    calc _ ≤ ∑ s : Fin ctx.C.len, ctx.C.trueLayer 1 (r_s s) := hsum_le
      _ ≤ ∑ s : Fin ctx.C.len, 2 * massA ctx.μ *
            (ctx.C.stages s).freePairProb (weakProbe i) (weakProbe j) :=
          sum_le_sum fun s _ => ctx.middleEvent_k1_stage_le s
      _ = 2 * massA ctx.μ * ∑ s : Fin ctx.C.len,
            (ctx.C.stages s).freePairProb (weakProbe i) (weakProbe j) := (mul_sum _ _ _).symm
      _ ≤ 2 * massA ctx.μ * (2 * exactPairProb ctx.μ (weakProbe i) (weakProbe j)) :=
          mul_le_mul_of_nonneg_left hfp_sum (by positivity)
      _ ≤ 2 * massA ctx.μ * (2 * (ctx.y * ratioRho ctx.μ ^ 2 * scaleH ctx.μ ^ (1 + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU (by norm_num)) (by positivity)
      _ = 4 * ctx.y * (massA ctx.μ * ratioRho ctx.μ) * ratioRho ctx.μ * scaleH ctx.μ ^ 2 := by ring
      _ = 4 * ctx.y * massO ctx.μ * ratioRho ctx.μ * scaleH ctx.μ ^ 2 := by rw [hAρ]
  · rw [ite_eq_right_iff.2 fun h => absurd h hB2]
    refine le_of_eq (sum_eq_zero fun r _ => ?_)
    by_cases hr : (StageOutcome.projectChain r).map terminalEquiv ∈ E
    · simp only [hr, ↓reduceIte]
      by_contra hne
      obtain ⟨_, _, h2, _, _, _⟩ := ctx.middleEvent_k1_struct hB r hr hne
      exact hB2 h2
    · simp [hr]

open scoped Classical in
/-- The middle-block projection counts exactly the two-break comparison records. -/
lemma middleEvent_comp_eq (ctx : NeutralCtx) {B : Finset (Fin 4)} (hB : 2 ≤ B.card) :
    (∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
      if s < t then twoBreakMidWeight ctx.C s t B else 0) =
    ∑ r : Fin ctx.C.len → StageOutcome (Fin 6),
      if (StageOutcome.projectChain r).map terminalEquiv ∈ middleEvent B then
        ctx.C.compLayer 2 r else 0 := by
  have hcomp_fp : ∀ r : Fin ctx.C.len → StageOutcome (Fin 6), ctx.C.compLayer 2 r ≠ 0 →
      NoFreePairs r ∧ ∃ s t : Fin ctx.C.len, s < t ∧
        ∀ z, (r z).isBroken = decide (z = s ∨ z = t) := by
    intro r hne
    simp only [SerialChain.compLayer] at hne
    by_cases h2 : (univ.filter fun z : Fin ctx.C.len => (r z).isBroken = true).card = 2
    · simp only [h2, ↓reduceIte] at hne
      obtain ⟨a, b, hab, hs⟩ := card_eq_two.1 h2
      have hfp : NoFreePairs r := fun z => by
        cases hrz : r z with
        | intact _ => trivial
        | broken Ls Rs fp =>
          cases fp with
          | none => trivial
          | some e =>
            exfalso; apply hne
            exact prod_eq_zero (mem_univ z)
              (by simp [hrz, StageOutcome.isBroken, SerialStage.compBreakWeight])
      have hpair : ∀ s t : Fin ctx.C.len,
          (univ.filter fun z : Fin ctx.C.len => (r z).isBroken = true) = {s, t} →
          ∀ z, (r z).isBroken = decide (z = s ∨ z = t) := fun s t hst z => by
        have hm : z ∈ univ.filter (fun z : Fin ctx.C.len => (r z).isBroken = true) ↔
            z = s ∨ z = t := by rw [hst, mem_insert, mem_singleton]
        simp only [mem_filter, mem_univ, true_and] at hm
        by_cases hzt : z = s ∨ z = t
        · simp [hzt, hm.2 hzt]
        · simp [hzt, Bool.eq_false_iff.2 (mt hm.1 hzt)]
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨hfp, a, b, hlt, hpair a b hs⟩
      · exact ⟨hfp, b, a, hgt, hpair b a (hs.trans (pair_comm a b))⟩
    · simp [h2] at hne
  rw [sum_twoBreakMidWeight_eq]
  refine sum_congr rfl fun r _ => ?_
  by_cases h0 : ctx.C.compLayer 2 r = 0
  · simp [h0]
  refine record_ite_congr ⟨?_, ?_⟩ _ _
  · rintro ⟨s, t, hst, hbrk, hfp, hL, hR, hM⟩
    exact (two_break_middleEvent_iff hst hbrk hfp hB).mpr ⟨hL, hM, hR⟩
  · intro he
    obtain ⟨hfp, s, t, hst, hbrk⟩ := hcomp_fp r h0
    obtain ⟨hL, hM, hR⟩ := (two_break_middleEvent_iff hst hbrk hfp hB).mp he
    exact ⟨s, t, hst, hbrk, hfp, hL, hR, hM⟩

end Percolation.BondChain.NeutralCtx
