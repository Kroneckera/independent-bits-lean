/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.LocalRates

/-!
# Projection of a single break onto the anchors

See `GUIDE.md` §10. An exact pair of disjoint anchor blocks identifies the two segment
hit sets. The incidence lower bound controls the true-law error, and the empty permission
specializes the one-break counting rule to the oriented row.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.NeutralCtx

/-- One-break projection equivalence for `orientedEvent L R`. -/
private lemma one_break_orientedEvent_iff {m : ℕ} {r : Fin m → StageOutcome (Fin 6)}
    {s : Fin m} (hbrk : ∀ z, (r z).isBroken = decide (z = s)) (hfp : NoFreePairs r)
    {L R : Finset (Fin 4)} (hLR : Disjoint L R) :
    (StageOutcome.projectChain r).map terminalEquiv ∈ orientedEvent L R ↔
      (∀ i : Fin 4, weakProbe i ∈ leftSegHits r s ↔ i ∈ L) ∧
      (∀ i : Fin 4, weakProbe i ∈ rightSegHits r s ↔ i ∈ R) ∧
      (∀ sc : Fin 2, screenProbe sc ∉ rightSegHits r s ∧ screenProbe sc ∉ leftSegHits r s) := by
  have hdisj6 : Disjoint (L.image weakProbe) (R.image weakProbe) :=
    disjoint_left.2 fun p hpL hpR => by
      obtain ⟨i, hiL, rfl⟩ := mem_image.1 hpL
      obtain ⟨j, hjR, hij⟩ := mem_image.1 hpR
      exact disjoint_left.1 hLR hiL (weakProbe_injective hij ▸ hjR)
  have h1 := projectChain_one_break_iff hfp hbrk hdisj6
  dsimp only at h1
  have hseg_iff : (leftSegHits r s = L.image weakProbe ∧ rightSegHits r s = R.image weakProbe) ↔
      ((∀ i : Fin 4, weakProbe i ∈ leftSegHits r s ↔ i ∈ L) ∧
       (∀ i : Fin 4, weakProbe i ∈ rightSegHits r s ↔ i ∈ R) ∧
       (∀ sc : Fin 2, screenProbe sc ∉ rightSegHits r s ∧ screenProbe sc ∉ leftSegHits r s)) := by
    constructor
    · rintro ⟨hL, hR⟩
      refine ⟨fun i => by
          rw [hL, mem_image]
          exact ⟨fun ⟨j, hj, heq⟩ => weakProbe_injective heq ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩,
        fun i => by
          rw [hR, mem_image]
          exact ⟨fun ⟨j, hj, heq⟩ => weakProbe_injective heq ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩,
        fun sc => ⟨by rw [hR, mem_image]; rintro ⟨i, _,
                      heq⟩; exact weakProbe_ne_screenProbe i sc heq,
          by rw [hL, mem_image]; rintro ⟨i, _,
             heq⟩; exact weakProbe_ne_screenProbe i sc heq⟩⟩
    · rintro ⟨hL, hR, hsc⟩
      constructor <;> ext p
      · by_cases hp : p.val < 4
        · have heq : weakProbe ⟨p.val, hp⟩ = p := Fin.ext rfl
          rw [← heq, hL, mem_image]
          exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨j, hj, h⟩ => weakProbe_injective h ▸ hj⟩
        · have heq : screenProbe ⟨p.val - 4, by omega⟩ = p := by ext; simp [screenProbe]; omega
          rw [← heq]; simp only [(hsc _).2, false_iff, mem_image]
          rintro ⟨i, _, h⟩; exact weakProbe_ne_screenProbe i _ h
      · by_cases hp : p.val < 4
        · have heq : weakProbe ⟨p.val, hp⟩ = p := Fin.ext rfl
          rw [← heq, hR, mem_image]
          exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨j, hj, h⟩ => weakProbe_injective h ▸ hj⟩
        · have heq : screenProbe ⟨p.val - 4, by omega⟩ = p := by ext; simp [screenProbe]; omega
          rw [← heq]; simp only [(hsc _).1, false_iff, mem_image]
          rintro ⟨i, _, h⟩; exact weakProbe_ne_screenProbe i _ h
  rw [← hseg_iff, ← h1]
  set π := StageOutcome.projectChain r
  constructor
  · intro hπ
    refine ⟨fun h => hπ.1 ((map_terminalEquiv_apply π (.inl false) (.inl true)).2 h),
      fun p => ?_, fun p => ?_,
      fun p q hpL hpR hpq => ?_⟩
    · rw [← map_terminalEquiv_apply π (.inl false) (.inr p)]
      constructor
      · intro hrel
        have hmem := hπ.2.1.2 anchorA (mem_insert_self _ _) (probeIdx p) hrel
        rcases mem_insert.1 hmem with hA | hmem
        · exact absurd hA (probeIdx_ne_anchorA p)
        · obtain ⟨i, hi, heq⟩ := mem_image.1 hmem
          exact mem_image.2 ⟨i, hi, probeIdx_injective heq⟩
      · intro hp
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
        exact hπ.2.1.1 anchorA (mem_insert_self _ _) (weakIdx i)
          (mem_insert_of_mem (mem_image_of_mem _ hi))
    · rw [← map_terminalEquiv_apply π (.inl true) (.inr p)]
      constructor
      · intro hrel
        have hmem := hπ.2.2.1.2 anchorB (mem_insert_self _ _) (probeIdx p) hrel
        rcases mem_insert.1 hmem with hB | hmem
        · exact absurd hB (probeIdx_ne_anchorB p)
        · obtain ⟨i, hi, heq⟩ := mem_image.1 hmem
          exact mem_image.2 ⟨i, hi, probeIdx_injective heq⟩
      · intro hp
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
        exact hπ.2.2.1.1 anchorB (mem_insert_self _ _) (weakIdx i)
          (mem_insert_of_mem (mem_image_of_mem _ hi))
    · have hniL : probeIdx p ∉ L.image weakIdx := fun h => by
        obtain ⟨i, hi, heq⟩ := mem_image.1 h
        exact hpL (mem_image.2 ⟨i, hi, probeIdx_injective heq⟩)
      have hniR : probeIdx p ∉ R.image weakIdx := fun h => by
        obtain ⟨i, hi, heq⟩ := mem_image.1 h
        exact hpR (mem_image.2 ⟨i, hi, probeIdx_injective heq⟩)
      have hsing := hπ.2.2.2 (probeIdx p) (probeIdx_ne_anchorA p) (probeIdx_ne_anchorB p) hniL hniR
      exact probeIdx_injective (hsing (probeIdx q)
        ((map_terminalEquiv_apply π (.inr p) (.inr q)).2 hpq)).symm
  · rintro ⟨hAB, hL, hR, hsing⟩
    have hL_img : ∀ x : Fin 8, x ∈ insert anchorA (L.image weakIdx) →
        (π.map terminalEquiv) anchorA x := by
      intro x hx; rcases mem_insert.1 hx with rfl | hx
      · exact (π.map terminalEquiv).refl' _
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
        exact (map_terminalEquiv_apply π (.inl false) (.inr (weakProbe i))).2
          ((hL _).2 (mem_image_of_mem _ hi))
    have hR_img : ∀ x : Fin 8, x ∈ insert anchorB (R.image weakIdx) →
        (π.map terminalEquiv) anchorB x := by
      intro x hx; rcases mem_insert.1 hx with rfl | hx
      · exact (π.map terminalEquiv).refl' _
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
        exact (map_terminalEquiv_apply π (.inl true) (.inr (weakProbe i))).2
          ((hR _).2 (mem_image_of_mem _ hi))
    refine ⟨fun h => hAB ((map_terminalEquiv_apply π (.inl false) (.inl true)).1 h),
      ⟨fun x hx y hy => (π.map terminalEquiv).trans' ((π.map terminalEquiv).symm' (hL_img x hx))
        (hL_img y hy), fun x hx y hxy => ?_⟩,
      ⟨fun x hx y hy => (π.map terminalEquiv).trans' ((π.map terminalEquiv).symm' (hR_img x hx))
        (hR_img y hy), fun x hx y hxy => ?_⟩,
      fun x hxA hxB hxL hxR y hxy => ?_⟩
    · have hAy : (π.map terminalEquiv) anchorA y := (π.map terminalEquiv).trans' (hL_img x hx) hxy
      obtain ⟨t, rfl⟩ := terminalEquiv.surjective y
      rcases t with b | p
      · cases b
        · exact mem_insert_self _ _
        · exact absurd ((map_terminalEquiv_apply π (.inl false) (.inl true)).1 hAy) hAB
      · obtain ⟨i, hi, rfl⟩ := mem_image.1
          ((hL p).1 ((map_terminalEquiv_apply π (.inl false) (.inr p)).1 hAy))
        exact mem_insert_of_mem (mem_image_of_mem _ hi)
    · have hBy : (π.map terminalEquiv) anchorB y := (π.map terminalEquiv).trans' (hR_img x hx) hxy
      obtain ⟨t, rfl⟩ := terminalEquiv.surjective y
      rcases t with b | p
      · cases b
        · exact absurd (π.symm' ((map_terminalEquiv_apply π (.inl true) (.inl false)).1 hBy)) hAB
        · exact mem_insert_self _ _
      · obtain ⟨i, hi, rfl⟩ := mem_image.1
          ((hR p).1 ((map_terminalEquiv_apply π (.inl true) (.inr p)).1 hBy))
        exact mem_insert_of_mem (mem_image_of_mem _ hi)
    · obtain ⟨tx, rfl⟩ := terminalEquiv.surjective x
      obtain ⟨ty, rfl⟩ := terminalEquiv.surjective y
      rcases tx with bx | px
      · cases bx <;> [exact absurd rfl hxA; exact absurd rfl hxB]
      · have hpxL : px ∉ L.image weakProbe := fun hp => by
          obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
          exact hxL (mem_image_of_mem _ hi)
        have hpxR : px ∉ R.image weakProbe := fun hp => by
          obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
          exact hxR (mem_image_of_mem _ hi)
        have hxy' : π (.inr px) ty := (map_terminalEquiv_apply π (.inr px) ty).1 hxy
        rcases ty with by_ | py
        · cases by_
          · exact absurd ((hL px).1 (π.symm' hxy')) hpxL
          · exact absurd ((hR px).1 (π.symm' hxy')) hpxR
        · exact congrArg probeIdx (hsing px py hpxL hpxR hxy').symm

open scoped Classical in
/-- Layer comparison for `orientedEvent L R`: `lawProb μ (orientedEvent L R)` equals the sum of
single-break comparison weights up to `2 C₃ h^(|L|+|R|) ρ^(7/4)`. -/
lemma orientedEvent_comp_err (ctx : NeutralCtx) {L R : Finset (Fin 4)} (hLR : Disjoint L R)
  :
    let h := scaleH ctx.μ
    let ρ := ratioRho ctx.μ
    let d := L.card + R.card
    |lawProb ctx.μ (orientedEvent L R) - ∑ s : Fin ctx.C.len,
      ∑ r : Fin ctx.C.len → StageOutcome (Fin 6),
        if (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r ∧
           (∀ i : Fin 4, weakProbe i ∈ leftSegHits r s ↔ i ∈ L) ∧
           (∀ i : Fin 4, weakProbe i ∈ rightSegHits r s ↔ i ∈ R) ∧
           (∀ sc : Fin 2, screenProbe sc ∉ rightSegHits r s ∧ screenProbe sc ∉ leftSegHits r s) then
          ctx.C.compLayer 1 r else 0| ≤ 2 * ctx.C₃ * h ^ d * ρ ^ (7 / 4 : ℝ) := by
  intro h ρ d
  set E : Set (Setoid (Fin 8)) := orientedEvent L R
  have hE_wc : ∀ r : Fin ctx.C.len → StageOutcome (Fin 6),
      (StageOutcome.projectChain r).map terminalEquiv ∈ E → d ≤ recordWeakCount ctx.C r := by
    intro r hr
    have hU_card : (L ∪ R).card = d := card_union_of_disjoint hLR
    rw [← hU_card]
    refine recordWeakCount_ge_card_nonsingleton ctx.C r (L ∪ R) fun i hi hsing => ?_
    rcases mem_union.1 hi with hiL | hiR
    · have hrel : (StageOutcome.projectChain r).map terminalEquiv anchorA (weakIdx i) :=
        hr.2.1.1 anchorA (mem_insert_self _ _) (weakIdx i)
          (mem_insert_of_mem (mem_image_of_mem _ hiL))
      have heq := hsing (.inl false) ((StageOutcome.projectChain r).symm'
        ((map_terminalEquiv_apply _ (.inl false) (.inr (weakProbe i))).1 hrel))
      cases heq
    · have hrel : (StageOutcome.projectChain r).map terminalEquiv anchorB (weakIdx i) :=
        hr.2.2.1.1 anchorB (mem_insert_self _ _) (weakIdx i)
          (mem_insert_of_mem (mem_image_of_mem _ hiR))
      have heq := hsing (.inl true) ((StageOutcome.projectChain r).symm'
        ((map_terminalEquiv_apply _ (.inl true) (.inr (weakProbe i))).1 hrel))
      cases heq
  have hk0 : ∑ r : Fin ctx.C.len → StageOutcome (Fin 6),
      (if (StageOutcome.projectChain r).map terminalEquiv ∈ E then ctx.C.trueLayer 0 r else 0) =
        0 := by
    refine sum_eq_zero fun r _ => ?_
    split_ifs with hr
    · simp only [SerialChain.trueLayer]
      split_ifs with h0
      · exact absurd ((map_terminalEquiv_apply _ (.inl false) (.inl true)).2
          (projectChain_zero_breaks_rel_anchors h0)) hr.1
      · rfl
    · rfl
  have hcomp_eq : (∑ r : Fin ctx.C.len → StageOutcome (Fin 6),
      if (StageOutcome.projectChain r).map terminalEquiv ∈ E then ctx.C.compLayer 1 r else 0) =
      ∑ s : Fin ctx.C.len, ∑ r : Fin ctx.C.len → StageOutcome (Fin 6),
        if (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r ∧
           (∀ i : Fin 4, weakProbe i ∈ leftSegHits r s ↔ i ∈ L) ∧
           (∀ i : Fin 4, weakProbe i ∈ rightSegHits r s ↔ i ∈ R) ∧
           (∀ sc : Fin 2, screenProbe sc ∉ rightSegHits r s ∧ screenProbe sc ∉ leftSegHits r s) then
          ctx.C.compLayer 1 r else 0 := by
    have hcomp_fp : ∀ r, ctx.C.compLayer 1 r ≠ 0 →
        NoFreePairs r ∧ ∃ s : Fin ctx.C.len, ∀ z, (r z).isBroken = decide (z = s) := by
      intro r hne
      simp only [SerialChain.compLayer] at hne
      by_cases h1 : (univ.filter fun z : Fin ctx.C.len => (r z).isBroken = true).card = 1
      · simp only [h1, ↓reduceIte] at hne
        obtain ⟨s, hs⟩ := card_eq_one.1 h1
        refine ⟨fun z => ?_, s, fun z => ?_⟩
        · cases hrz : r z with
          | intact _ => trivial
          | broken Ls Rs fp =>
            cases fp with
            | none => trivial
            | some e =>
              exfalso; apply hne
              exact prod_eq_zero (mem_univ z)
                (by simp [hrz, StageOutcome.isBroken, SerialStage.compBreakWeight])
        · by_cases hzs : z = s
          · subst hzs
            have hz : z ∈ univ.filter fun z : Fin ctx.C.len => (r z).isBroken = true :=
              hs ▸ mem_singleton_self z
            simp [(mem_filter.1 hz).2]
          · have hz : z ∉ univ.filter fun z : Fin ctx.C.len => (r z).isBroken = true := by
              rw [hs, mem_singleton]; exact hzs
            simp only [mem_filter, mem_univ, true_and] at hz
            simp [hzs, Bool.eq_false_iff.2 hz]
      · simp [h1] at hne
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    by_cases h0 : ctx.C.compLayer 1 r = 0
    · simp [h0]
    · obtain ⟨hfp, s, hbrk⟩ := hcomp_fp r h0
      rw [sum_eq_single s]
      · exact record_ite_congr
          ⟨fun hr => ⟨hbrk, hfp, (one_break_orientedEvent_iff hbrk hfp hLR).1 hr⟩,
          fun h => (one_break_orientedEvent_iff hbrk hfp hLR).2 h.2.2⟩ _ _
      · intro s' _ hne
        have hnot : ¬∀ z, (r z).isBroken = decide (z = s') := fun h' => by
          have := (hbrk s).symm.trans (h' s); simp [Ne.symm hne] at this
        simp [hnot]
      · intro h; exact absurd (mem_univ s) h
  rw [← hcomp_eq, lawProb_chainLawEight_eq_sum_trueLayer ctx.hC E]
  have hsplit_range : ∀ f : ℕ → ℝ, f 0 = 0 →
      ∑ k ∈ range (ctx.C.len + 1), f k = f 1 + ∑ k ∈ Ico 2 (ctx.C.len + 1), f k := by
    intro f hf0
    have hlen : 1 ≤ ctx.C.len := ctx.C.len_pos
    rcases Nat.eq_or_lt_of_le hlen with h1 | hgt
    · rw [← h1, sum_range_succ, sum_range_one, hf0, zero_add]; simp
    · rw [← Nat.Ico_zero_eq_range,
        ← sum_Ico_consecutive f (by omega : 0 ≤ 2) (by omega : 2 ≤ ctx.C.len + 1)]
      have h02 : Ico 0 2 = {0, 1} := by decide
      rw [h02, sum_pair (by omega), hf0, zero_add]
  rw [hsplit_range _ hk0]
  have herr1 : |(∑ r, if (StageOutcome.projectChain r).map terminalEquiv ∈ E then
        ctx.C.trueLayer 1 r else 0) -
      (∑ r, if (StageOutcome.projectChain r).map terminalEquiv ∈ E then
        ctx.C.compLayer 1 r else 0)| ≤ h ^ d * (ctx.C₃ * ρ ^ (7 / 4 : ℝ)) := by
    rw [← sum_sub_distrib]
    have hcon : (∑ r, ((if (StageOutcome.projectChain r).map terminalEquiv ∈ E then
          ctx.C.trueLayer 1 r else 0) -
        (if (StageOutcome.projectChain r).map terminalEquiv ∈ E then
          ctx.C.compLayer 1 r else 0))) =
        ∑ r, if r ∈ {r | (StageOutcome.projectChain r).map terminalEquiv ∈ E} then
          (ctx.C.trueLayer 1 - ctx.C.compLayer 1) r else 0 :=
      sum_congr rfl fun r _ => by
        by_cases hr : (StageOutcome.projectChain r).map terminalEquiv ∈ E <;> simp [hr]
    rw [hcon]
    exact (abs_sum_le_pow_mul_chainHNorm ctx.C ctx.h_pos ctx.h_le_one _ _ d hE_wc).trans
      (mul_le_mul_of_nonneg_left ctx.bounds.hdiff1 (pow_nonneg ctx.h_pos.le d))
  have htail2 : |∑ k ∈ Ico 2 (ctx.C.len + 1), ∑ r,
      if (StageOutcome.projectChain r).map terminalEquiv ∈ E then ctx.C.trueLayer k r else 0| ≤
      h ^ d * (ctx.C₃ * ρ ^ 2) := by
    calc _ ≤ ∑ k ∈ Ico 2 (ctx.C.len + 1), |∑ r,
          if (StageOutcome.projectChain r).map terminalEquiv ∈ E then ctx.C.trueLayer k r else 0| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Ico 2 (ctx.C.len + 1), h ^ d * chainHNorm ctx.C h (ctx.C.trueLayer k) :=
        sum_le_sum fun k _ => abs_sum_le_pow_mul_chainHNorm ctx.C ctx.h_pos ctx.h_le_one
          (ctx.C.trueLayer k) {r | (StageOutcome.projectChain r).map terminalEquiv ∈ E} d hE_wc
      _ = h ^ d * ∑ k ∈ Ico 2 (ctx.C.len + 1), chainHNorm ctx.C h (ctx.C.trueLayer k) :=
        (mul_sum _ _ _).symm
      _ ≤ h ^ d * ∑ k ∈ Ico 2 (ctx.C.len + 1),
          (chainHNorm ctx.C h (ctx.C.trueLayer k) + chainHNorm ctx.C h (ctx.C.compLayer k)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun k _ =>
          le_add_of_nonneg_right (chainHNorm_nonneg ctx.C ctx.h_pos _)) (pow_nonneg ctx.h_pos.le d)
      _ ≤ h ^ d * (ctx.C₃ * ρ ^ 2) :=
        mul_le_mul_of_nonneg_left (ctx.bounds.htail 2 (by norm_num)) (pow_nonneg ctx.h_pos.le d)
  have hρ2 : ρ ^ 2 ≤ ρ ^ (7 / 4 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ctx.ρ_pos ctx.ρ_le_one (by norm_num : (7 / 4 : ℝ) ≤
                                                                            2)
  have hrew : (∑ r, if (StageOutcome.projectChain r).map terminalEquiv ∈ E then
        ctx.C.trueLayer 1 r else 0) +
      (∑ k ∈ Ico 2 (ctx.C.len + 1), ∑ r,
        if (StageOutcome.projectChain r).map terminalEquiv ∈ E then ctx.C.trueLayer k r else 0) -
      (∑ r, if (StageOutcome.projectChain r).map terminalEquiv ∈ E then
        ctx.C.compLayer 1 r else 0) =
      ((∑ r, if (StageOutcome.projectChain r).map terminalEquiv ∈ E then
          ctx.C.trueLayer 1 r else 0) -
        (∑ r, if (StageOutcome.projectChain r).map terminalEquiv ∈ E then
          ctx.C.compLayer 1 r else 0)) +
      (∑ k ∈ Ico 2 (ctx.C.len + 1), ∑ r,
        if (StageOutcome.projectChain r).map terminalEquiv ∈ E then ctx.C.trueLayer k r else 0) :=
          by
    ring
  rw [hrew]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ h ^ d * (ctx.C₃ * ρ ^ (7 / 4 : ℝ)) + h ^ d * (ctx.C₃ * ρ ^ 2) := add_le_add herr1 htail2
    _ ≤ h ^ d * (ctx.C₃ * ρ ^ (7 / 4 : ℝ)) + h ^ d * (ctx.C₃ * ρ ^ (7 / 4 : ℝ)) :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ2 ctx.bounds.hC₃.le)
          (pow_nonneg ctx.h_pos.le d))
    _ = 2 * ctx.C₃ * h ^ d * ρ ^ (7 / 4 : ℝ) := by ring

open scoped Classical in
/-- Bridge from `orientedRow μ L R` to `chainAvg C` via `stage_layers` and
`comp_one_break_count_rule`. -/
lemma orientedRow_per_stage (ctx : NeutralCtx) {L R : Finset (Fin 4)} (hLR : Disjoint L R)
    (s : Fin ctx.C.len) :
    let h := scaleH ctx.μ
    let d := L.card + R.card
    let covSum (s : Fin ctx.C.len) : ℝ :=
      ∑ i ∈ L, ∑ j ∈ L, (if i < j then |localOrientCov ctx.C h s i j false false| else 0) +
      ∑ i ∈ R, ∑ j ∈ R, (if i < j then |localOrientCov ctx.C h s i j true true| else 0) +
      ∑ i ∈ L, ∑ j ∈ R, |localOrientCov ctx.C h s i j false true|
    let numW (s : Fin ctx.C.len) : ℝ :=
      ∑ r : Fin ctx.C.len → StageOutcome (Fin 6),
        if (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r ∧
           (∀ i : Fin 4, weakProbe i ∈ leftSegHits r s ↔ i ∈ L) ∧
           (∀ i : Fin 4, weakProbe i ∈ rightSegHits r s ↔ i ∈ R) ∧
           (∀ sc : Fin 2, screenProbe sc ∉ rightSegHits r s ∧ screenProbe sc ∉ leftSegHits r s) then
          ctx.C.compLayer 1 r else 0
    |numW s - ctx.C.aStar * ctx.C.sigma * h ^ d * stageWeightPi ctx.C s *
        ((∏ i ∈ L, cumX ctx.C h i s) * (∏ j ∈ R, cumY ctx.C h j s))| ≤
      ctx.C.aStar * ctx.C.sigma * h ^ d * stageWeightPi ctx.C s * (ctx.Ccnt * (h + covSum s)) ∧
    (∀ i j : Fin 4, i ≠ j → L = {i, j} → R = ∅ →
      |numW s - ctx.C.aStar * ctx.C.sigma * h ^ 2 * stageWeightPi ctx.C s *
        (cumX ctx.C h i s * cumX ctx.C h j s + localOrientCov ctx.C h s i j false false)| ≤
        ctx.C.aStar * ctx.C.sigma * h ^ 2 * stageWeightPi ctx.C s * (ctx.Ccnt * h)) ∧
    (∀ i j : Fin 4, i ≠ j → L = {i} → R = {j} →
      |numW s - ctx.C.aStar * ctx.C.sigma * h ^ 2 * stageWeightPi ctx.C s *
        (cumX ctx.C h i s * cumY ctx.C h j s + localOrientCov ctx.C h s i j false true)| ≤
        ctx.C.aStar * ctx.C.sigma * h ^ 2 * stageWeightPi ctx.C s * (ctx.Ccnt * h)) ∧
    (∀ i j : Fin 4, i ≠ j → L = ∅ → R = {i, j} →
      |numW s - ctx.C.aStar * ctx.C.sigma * h ^ 2 * stageWeightPi ctx.C s *
        (cumY ctx.C h i s * cumY ctx.C h j s + localOrientCov ctx.C h s i j true true)| ≤
        ctx.C.aStar * ctx.C.sigma * h ^ 2 * stageWeightPi ctx.C s * (ctx.Ccnt * h)) := by
  intro h d covSum numW
  by_cases hs : 0 < (ctx.C.stages s).breakNoHitsProb
  · have hrule := ctx.bounds.hcnt_rule s hs false ∅ L R hLR
    dsimp only at hrule
    simp only [Bool.false_eq_true, ↓reduceIte, notMem_empty, not_false_eq_true,
      forall_true_left] at hrule
    have hden_eq : (∑ r : Fin ctx.C.len → StageOutcome (Fin 6),
        if (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r ∧
           (∀ i : Fin 4, weakProbe i ∉ leftSegHits r s ∧ weakProbe i ∉ rightSegHits r s) ∧
           (∀ sc : Fin 2, screenProbe sc ∉ rightSegHits r s ∧ screenProbe sc ∉ leftSegHits r s) then
          ctx.C.compLayer 1 r else 0) =
        ctx.C.aStar * ctx.C.sigma * stageWeightPi ctx.C s := by
      rw [denW_empty_eq_aStar_alpha ctx.C s h ctx.h_pos, stageWeightPi]
      field_simp [ctx.bounds.hsigma_pos.ne']
    have hX_eq (i : Fin 4) :
        (∑ z ∈ univ.filter (· < s), stageRateM ctx.C (scaleH ctx.μ) z i) +
          bernProb (ctx.C.stages s).bias {ω | stagePerm (ctx.C.stages s) false ∅ ω ∧
            ω ∈ (ctx.C.stages s).hitEvent false (weakProbe i)} /
          (breakScreenPermProb ctx.C s false ∅ * scaleH ctx.μ) = cumX ctx.C (scaleH ctx.μ) i s := by
      simp only [cumX, localLeftRate, localOrientRate, breakNoScreensProb,
        breakScreenPermProb, stagePerm_empty_iff, Bool.false_eq_true, ↓reduceIte, and_assoc]
    have hY_eq (i : Fin 4) :
        (∑ z ∈ univ.filter (s < ·), stageRateM ctx.C (scaleH ctx.μ) z i) +
          bernProb (ctx.C.stages s).bias {ω | stagePerm (ctx.C.stages s) false ∅ ω ∧
            ω ∈ (ctx.C.stages s).hitEvent true (weakProbe i)} /
          (breakScreenPermProb ctx.C s false ∅ * scaleH ctx.μ) = cumY ctx.C (scaleH ctx.μ) i s := by
      simp only [cumY, localRightRate, localOrientRate, breakNoScreensProb,
        breakScreenPermProb, stagePerm_empty_iff, ↓reduceIte, and_assoc]
    unfold breakScreenPermProb at hX_eq hY_eq
    have hfac_pos : 0 < ctx.C.aStar * ctx.C.sigma * h ^ d * stageWeightPi ctx.C s :=
      mul_pos (mul_pos (mul_pos ctx.C.aStar_pos ctx.bounds.hsigma_pos) (pow_pos ctx.h_pos d))
        ((ctx.breakNoHits_pos_iff_pi_pos s).2 hs)
    have hfac2_pos : 0 < ctx.C.aStar * ctx.C.sigma * h ^ 2 * stageWeightPi ctx.C s :=
      mul_pos (mul_pos (mul_pos ctx.C.aStar_pos ctx.bounds.hsigma_pos) (sq_pos_of_pos ctx.h_pos))
        ((ctx.breakNoHits_pos_iff_pi_pos s).2 hs)
    have hmul_abs : ∀ (K a b E_bd : ℝ), 0 < K → |a / K - b| ≤ E_bd →
        |a - K * b| ≤ K * E_bd := fun K a b E_bd hK hle => by
      have h1 : a - K * b = K * (a / K - b) := by field_simp [hK.ne']
      rw [h1, abs_mul, abs_of_pos hK]; exact mul_le_mul_of_nonneg_left hle hK.le
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h2 := hrule.2.1; rw [hden_eq] at h2; simp only [hX_eq, hY_eq] at h2
      rw [show ctx.C.aStar * ctx.C.sigma * stageWeightPi ctx.C s * h ^ d =
        ctx.C.aStar * ctx.C.sigma * h ^ d * stageWeightPi ctx.C s by ring] at h2
      exact hmul_abs _ _ _ _ hfac_pos h2
    · intro i j hij hL hR
      have h2 := hrule.2.2.1 i j hij hL hR; rw [hden_eq, hX_eq, hX_eq] at h2
      rw [show ctx.C.aStar * ctx.C.sigma * stageWeightPi ctx.C s * h ^ 2 =
        ctx.C.aStar * ctx.C.sigma * h ^ 2 * stageWeightPi ctx.C s by ring] at h2
      exact hmul_abs _ _ _ _ hfac2_pos h2
    · intro i j hij hL hR
      have h2 := hrule.2.2.2.1 i j hij hL hR; rw [hden_eq, hX_eq, hY_eq] at h2
      rw [show ctx.C.aStar * ctx.C.sigma * stageWeightPi ctx.C s * h ^ 2 =
        ctx.C.aStar * ctx.C.sigma * h ^ 2 * stageWeightPi ctx.C s by ring] at h2
      exact hmul_abs _ _ _ _ hfac2_pos h2
    · intro i j hij hL hR
      have h2 := hrule.2.2.2.2 i j hij hL hR; rw [hden_eq, hY_eq, hY_eq] at h2
      rw [show ctx.C.aStar * ctx.C.sigma * stageWeightPi ctx.C s * h ^ 2 =
        ctx.C.aStar * ctx.C.sigma * h ^ 2 * stageWeightPi ctx.C s by ring] at h2
      exact hmul_abs _ _ _ _ hfac2_pos h2
  · have hB0 : (ctx.C.stages s).breakNoHitsProb = 0 :=
      le_antisymm (not_lt.1 hs) (bernProb_nonneg (ctx.C.stages s).isBias _)
    have hpi0 : stageWeightPi ctx.C s = 0 := by simp [stageWeightPi, SerialStage.alpha, hB0]
    have hnum0 : numW s = 0 := sum_eq_zero fun r _ => by
      split_ifs with hr
      · simp only [SerialChain.compLayer]
        split_ifs
        · refine prod_eq_zero (mem_univ s) ?_
          have hsb : (r s).isBroken = true := by simp [hr.1 s]
          simp [hsb, compBreakWeight_eq_zero_of_breakNoHits_eq_zero ctx.C s hB0]
        · rfl
      · rfl
    simp [hpi0, hnum0]

end Percolation.BondChain.NeutralCtx
