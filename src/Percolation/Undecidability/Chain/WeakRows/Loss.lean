/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.MiddleRow

/-!
# Locally active probes with discrete projection

See `GUIDE.md` §10. If both outer segments are empty and the middle contains one probe,
none of the three segment blocks joins two observed terminals. The singleton middle row
therefore gives a lower bound on the locally active but globally hidden event.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.NeutralCtx

/-- A two-break free-pair-free record with empty left/right segments and singleton middle hit
`{weakProbe i}` projects to the discrete partition `⊥`. -/
private lemma projectChain_two_breaks_single_mid_eq_bot {m : ℕ}
    {r : Fin m → StageOutcome (Fin 6)} {s t : Fin m} (hst : s < t)
    (hbrk : ∀ z, (r z).isBroken = decide (z = s ∨ z = t)) (hfp : NoFreePairs r)
    {i : Fin 4} (hL : leftSegHits r s = ∅) (hR : rightSegHits r t = ∅)
    (hM : midSegHits r s t = {weakProbe i}) :
    StageOutcome.projectChain r = ⊥ := by
  let f : Bool ⊕ Fin 6 → Fin (m + 1) ⊕ Fin 6 :=
    Sum.map (fun b => if b then Fin.last m else 0) id
  have h0 : (0 : Fin (m + 1)) ≠ Fin.last m := by
    intro he
    have h := congrArg Fin.val he
    simp only [Fin.val_zero, Fin.val_last] at h
    omega
  have hf : Function.Injective f := by
    intro x y he
    rcases x with (a | p) <;> rcases y with (b | q)
    · cases a <;> cases b
      · rfl
      · exact (h0 (Sum.inl.inj he)).elim
      · exact (h0 (Sum.inl.inj he).symm).elim
      · rfl
    · cases he
    · cases he
    · exact congrArg Sum.inr (Sum.inr.inj he)
  have hL' (x) : f x ∈ leftSegSet s ∅ → x = .inl false := by
    rcases x with (b | p)
    · cases b
      · exact fun _ => rfl
      · exact fun hx => (s.isLt.not_ge hx).elim
    · exact fun hx => (notMem_empty p hx).elim
  have hR' (x) : f x ∈ rightSegSet t ∅ → x = .inl true := by
    rcases x with (b | p)
    · cases b
      · exact fun hx => (Nat.not_lt_zero _ hx).elim
      · exact fun _ => rfl
    · exact fun hx => (notMem_empty p hx).elim
  have hM' (x) : f x ∈ midSegSet s t {weakProbe i} → x = .inr (weakProbe i) := by
    rcases x with (b | p)
    · cases b
      · exact fun hx => (Nat.not_lt_zero _ hx.1).elim
      · exact fun hx => (t.isLt.not_ge hx.2).elim
    · exact fun hx => congrArg Sum.inr (mem_singleton.mp hx)
  apply le_bot_iff.mp
  intro x y hxy
  change (⨆ z, StageOutcome.stagePart z (r z)) (f x) (f y) at hxy
  rw [iSup_stagePart_two_breaks hfp hst hbrk, hL, hR, hM,
    block3_rel_iff_of_pairwiseDisjoint (disjoint_leftSeg_midSeg (disjoint_empty_right _))
      (disjoint_leftSeg_rightSeg hst.le (disjoint_empty_left _))
      (disjoint_midSeg_rightSeg (disjoint_empty_right _))] at hxy
  rcases hxy with he | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact hf he
  · exact (hL' x hx).trans (hL' y hy).symm
  · exact (hM' x hx).trans (hM' y hy).symm
  · exact (hR' x hx).trans (hR' y hy).symm

/-- Harris lower bound `1 - 2 h ≤ massO μ / sepOtherProb μ i` and positivity of `sepOtherProb`. -/
lemma massO_div_sepOtherProb_ge (ctx : NeutralCtx) (i : Fin 4) :
    0 < sepOtherProb ctx.μ i ∧ 1 - 2 * scaleH ctx.μ ≤ massO ctx.μ / sepOtherProb ctx.μ i := by
  have hsep_ge_O : massO ctx.μ ≤ sepOtherProb ctx.μ i :=
    massO_le_sepOtherProb (by rw [← ctx.hC]; exact chainLawEight_nonneg ctx.C) i
  have hsep_pos : 0 < sepOtherProb ctx.μ i := ctx.hW.massO_pos.trans_le hsep_ge_O
  have hE_low : IsLowerSet {ω | chainSepOther ctx.C (weakProbe i) ω} :=
    fun _ _ hle hω x y hx hy hxy => hω x y hx hy (ctx.C.toNetwork.conn_mono hle hxy)
  have hG_up : IsUpperSet {ω | chainGlobalHit ctx.C (weakProbe i) ω} :=
    fun _ _ hle ⟨x, hne, hxy⟩ => ⟨x, hne, ctx.C.toNetwork.conn_mono hle hxy⟩
  have hFKG : hitAndSepOtherProb ctx.μ i ≤ sepOtherProb ctx.μ i *
    probeHitProb ctx.μ (weakProbe i) := by
    rw [hitAndSepOtherProb_eq_bernProb ctx.hC, sepOtherProb_eq_bernProb ctx.hC,
      probeHitProb_eq_bernProb ctx.hC]
    have hh := bernProb_inter_le_mul_of_isLowerSet_isUpperSet ctx.C.isBias_toBias hE_low hG_up
    rw [Set.inter_comm] at hh
    exact hh
  have hdiff_eq : sepOtherProb ctx.μ i - hitAndSepOtherProb ctx.μ i = massO ctx.μ := by
    rw [sepOtherProb, hitAndSepOtherProb, lawProb, lawProb, ← sum_sub_distrib]
    rw [sum_eq_single ⊥]
    · have hbotE := sepOtherEvent_bot (weakProbe i)
      have hbotG : (⊥ : Setoid (Fin 8)) ∉ probeHitEvent (weakProbe i) := fun h => h fun _ hy =>
        hy.symm
      simp [hbotE, hbotG, massO]
    · intro π _ hne
      by_cases hE : π ∈ sepOtherEvent (weakProbe i)
      · have hG : π ∈ probeHitEvent (weakProbe i) := by
          intro hsing; apply hne; ext x y; simp only [Setoid.bot_def]
          constructor
          · intro hxy
            by_cases hx : x = probeIdx (weakProbe i)
            · subst hx; exact (hsing y hxy).symm
            · by_cases hy : y = probeIdx (weakProbe i)
              · subst hy; exact hsing x (π.symm' hxy)
              · exact hE x y hx hy hxy
          · rintro rfl; exact π.refl' _
        simp [hE, hG]
      · simp [hE]
    · intro h; exact absurd (mem_univ ⊥) h
  have hp_le : probeHitProb ctx.μ (weakProbe i) ≤ 2 * scaleH ctx.μ :=
    (ctx.hW.toStageHyp ctx.massA_le_one).weak_hit_le i
  refine ⟨hsep_pos, (le_div_iff₀ hsep_pos).2 ?_⟩
  nlinarith only [hFKG, hdiff_eq, hp_le, hsep_pos]

/-- Singleton middle hits are hidden activity: the projection is discrete, yet the
probe hits a local end. The weighted layer error costs one additional weak factor. -/
lemma weak_rows_loss_two_break_lower (ctx : NeutralCtx) (i : Fin 4) :
    (∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
        if s < t then twoBreakMidWeight ctx.C s t {i} else 0) -
      scaleH ctx.μ * ctx.C₃ * (ratioRho ctx.μ) ^ (11 / 4 : ℝ) ≤
    bernProb ctx.C.toBias {ω | chainLocalActivity ctx.C (weakProbe i) ω ∧
      ¬chainGlobalHit ctx.C (weakProbe i) ω ∧ chainSepOther ctx.C (weakProbe i) ω} := by
  classical
  let R_loss := middleRecords ctx.C {weakProbe i}
  have hR_cnt2 : ∀ r ∈ R_loss,
      (univ.filter fun z : Fin ctx.C.len => (r z).isBroken = true).card = 2 := by
    rintro r ⟨s, t, hst, hbrk, _⟩
    have hfilt : (univ.filter fun z : Fin ctx.C.len => (r z).isBroken = true) = {s, t} := by
      ext z; simp only [mem_filter, mem_univ, true_and, mem_insert,
        mem_singleton, hbrk z, decide_eq_true_eq]
    rw [hfilt, card_pair hst.ne]
  have hR_wc1 : ∀ r ∈ R_loss, 1 ≤ recordWeakCount ctx.C r := by
    rintro r ⟨s, t, _, _, _, _, _, hM⟩
    have hmem : weakProbe i ∈ midSegHits r s t := by rw [hM]; exact mem_singleton_self _
    have hex : ∃ z : Fin ctx.C.len, weakProbe i ∈ stageWeakSupp (r z) := by
      rcases (mem_filter.1 hmem).2 with h1 | ⟨z, _, _, h2⟩ | h3
      · refine ⟨s, ?_⟩
        cases hrs : r s with
        | intact _ => simp [hrs] at h1
        | broken Ls Rs fp =>
          simp only [hrs] at h1
          cases fp <;> simp [stageWeakSupp, h1, weakProbe_mem_weakProbeSet i]
      · refine ⟨z, ?_⟩
        cases hrz : r z with
        | intact H =>
          simp only [hrz] at h2; simp only [stageWeakSupp, mem_inter]
          exact ⟨h2, weakProbe_mem_weakProbeSet i⟩
        | broken _ _ _ => simp [hrz] at h2
      · refine ⟨t, ?_⟩
        cases hrt : r t with
        | intact _ => simp [hrt] at h3
        | broken Lt Rt fp =>
          simp only [hrt] at h3
          cases fp <;> simp [stageWeakSupp, h3, weakProbe_mem_weakProbeSet i]
    obtain ⟨z, hz⟩ := hex
    have h1 : 1 ≤ (stageWeakSupp (r z)).card := card_pos.2 ⟨_, hz⟩
    calc 1 ≤ (r z).incidenceCount weakProbeSet := by rwa [← card_stageWeakSupp]
      _ ≤ recordWeakCount ctx.C r :=
          single_le_sum (f := fun z => (r z).incidenceCount weakProbeSet)
            (fun _ _ => Nat.zero_le _) (mem_univ z)
  have hsub_loss : (∑ r : Fin ctx.C.len → StageOutcome (Fin 6),
      if r ∈ R_loss then ctx.C.trueLayer 2 r else 0) ≤
      bernProb ctx.C.toBias {ω | chainLocalActivity ctx.C (weakProbe i) ω ∧
        ¬chainGlobalHit ctx.C (weakProbe i) ω ∧ chainSepOther ctx.C (weakProbe i) ω} := by
    let recOf (ω : ctx.C.Edge → Bool) : Fin ctx.C.len → StageOutcome (Fin 6) :=
      fun z => (ctx.C.stages z).outcome fun e => ω ⟨z, e⟩
    have hsum_prob : (∑ r : Fin ctx.C.len → StageOutcome (Fin 6),
        if r ∈ R_loss then ctx.C.trueLayer 2 r else 0) =
        bernProb ctx.C.toBias {ω | recOf ω ∈ R_loss} := by
      have hpt : ∀ ω : ctx.C.Edge → Bool,
          (if recOf ω ∈ R_loss then (1 : ℝ) else 0) =
          ∑ r : Fin ctx.C.len → StageOutcome (Fin 6),
            if r ∈ R_loss then (if recOf ω = r then (1 : ℝ) else 0) else 0 := fun ω => by
        rw [sum_eq_single (recOf ω)]
        · by_cases hmem : recOf ω ∈ R_loss <;> simp [hmem]
        · intro r _ hne; split_ifs with h1 h2
          · exact absurd h2.symm hne
          · rfl
          · rfl
        · intro h; exact absurd (mem_univ _) h
      rw [← bernExp_ite_one, bernExp_congr ctx.C.toBias hpt, bernExp_finset_sum]
      refine sum_congr rfl fun r _ => ?_
      by_cases hr : r ∈ R_loss
      · simp only [hr, ↓reduceIte]; rw [bernExp_ite_one]
        exact (bernProb_record_eq_trueLayer ctx.C r 2 (hR_cnt2 r hr)).symm
      · simp only [hr, ↓reduceIte]; rw [bernExp]; exact (sum_eq_zero fun _ _ => by simp).symm
    rw [hsum_prob]
    refine bernProb_mono ctx.C.isBias_toBias fun ω hω => ?_
    obtain ⟨s, t, hst, hbrk, hfp, hL, hR, hM⟩ := hω
    have hbot : ctx.C.toNetwork.termPartition ctx.C.termMap ω = ⊥ := by
      rw [ctx.C.termPartition_eq_projectChain ω]
      exact projectChain_two_breaks_single_mid_eq_bot hst hbrk hfp hL hR hM
    refine ⟨?_, ?_, ?_⟩
    · have hmem : weakProbe i ∈ midSegHits (recOf ω) s t := by
        rw [hM]; exact mem_singleton_self _
      rcases (mem_filter.1 hmem).2 with h1 | ⟨z, hsz, hzt, h2⟩ | h3
      · refine ⟨s, Or.inl ?_⟩
        have hbr : (recOf ω s).isBroken = true := by simp [hbrk s]
        dsimp only [recOf, SerialStage.outcome] at h1 hbr
        split_ifs at h1 hbr with hb
        · dsimp only at h1; exact Or.inr (mem_filter.1 h1).2
        · dsimp only at h1; exact Or.inr (mem_filter.1 h1).2
        · simp [StageOutcome.isBroken] at hbr
      · refine ⟨z, Or.inl ?_⟩
        have hnb : (recOf ω z).isBroken = false := by simp [hbrk z, hsz.ne', hzt.ne]
        dsimp only [recOf, SerialStage.outcome] at h2 hnb
        split_ifs at h2 hnb with hb
        · simp [StageOutcome.isBroken] at hnb
        · simp [StageOutcome.isBroken] at hnb
        · dsimp only at h2; exact (mem_filter.1 h2).2
      · refine ⟨t, Or.inl ?_⟩
        have hbr : (recOf ω t).isBroken = true := by simp [hbrk t]
        dsimp only [recOf, SerialStage.outcome] at h3 hbr
        split_ifs at h3 hbr with hb
        · dsimp only at h3; exact Or.inl (mem_filter.1 h3).2
        · dsimp only at h3; exact Or.inl (mem_filter.1 h3).2
        · simp [StageOutcome.isBroken] at hbr
    · rintro ⟨x, hne, hrel⟩; rw [hbot] at hrel; exact hne hrel.symm
    · intro x y _ _ hrel; rw [hbot] at hrel; exact hrel
  have hcomp_sum : (∑ r : Fin ctx.C.len → StageOutcome (Fin 6),
      if r ∈ R_loss then ctx.C.compLayer 2 r else 0) =
      ∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
        if s < t then twoBreakMidWeight ctx.C s t {i} else 0 := by
    simpa only [image_singleton, R_loss] using (sum_twoBreakMidWeight_eq ctx.C {i}).symm
  have hdiff_R : |(∑ r, if r ∈ R_loss then ctx.C.trueLayer 2 r else 0) -
      (∑ r, if r ∈ R_loss then ctx.C.compLayer 2 r else 0)| ≤
      scaleH ctx.μ * ctx.C₃ * (ratioRho ctx.μ) ^ (11 / 4 : ℝ) := by
    have hrew : (∑ r, if r ∈ R_loss then ctx.C.trueLayer 2 r else 0) -
        (∑ r, if r ∈ R_loss then ctx.C.compLayer 2 r else 0) =
      ∑ r, @ite ℝ (r ∈ R_loss) (Classical.propDecidable _)
        ((ctx.C.trueLayer 2 - ctx.C.compLayer 2) r) 0 := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun r _ => ?_
      exact (by by_cases hr : r ∈ R_loss <;> simp [hr] :
        (if r ∈ R_loss then ctx.C.trueLayer 2 r else 0) -
          (if r ∈ R_loss then ctx.C.compLayer 2 r else 0) =
        if r ∈ R_loss then (ctx.C.trueLayer 2 - ctx.C.compLayer 2) r else 0).trans
        (record_ite_congr Iff.rfl _ _)
    rw [hrew]
    have hn := abs_sum_le_pow_mul_chainHNorm ctx.C ctx.h_pos ctx.h_le_one
      (ctx.C.trueLayer 2 - ctx.C.compLayer 2) R_loss 1 hR_wc1
    rw [pow_one] at hn
    exact (hn.trans (mul_le_mul_of_nonneg_left ctx.bounds.hdiff2 ctx.h_pos.le)).trans_eq
      (mul_assoc _ _ _).symm
  have hd := (abs_le.1 hdiff_R).1; rw [hcomp_sum] at hd
  linarith only [hd, hsub_loss]

end Percolation.BondChain.NeutralCtx
