/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Screens.ArmEvent
public import Percolation.Undecidability.Chain.Screens.ForwardEvent

/-!
# Main terms of the arm and middle-triple layers

See `GUIDE.md` §10. Regrouping by the position of the break gives the arm average. The
two-break sum for the middle triple is the negative of the forward triangle.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.Screens

open scoped Classical in
/-- The first comparison layer is a normalized weighted sum of left-arm coefficients. -/
theorem sum_compLayer1_screenArmLeft_eq (C : SerialChain (Fin 6)) {h : ℝ} (hh : 0 < h)
    (hσ : 0 < C.sigma) (B : Finset (Fin 4)) (T : Finset (Fin 2)) (jOpt : Option (Fin 4))
    (hjB : ∀ j, jOpt = some j → j ∉ B) :
    (∑ r : Fin C.len → StageOutcome (Fin 6),
      if (StageOutcome.projectChain r).map terminalEquiv ∈ screenArmLeftEvent B T jOpt then
        C.compLayer 1 r
      else 0) =
      C.aStar * C.sigma * h ^ (B.card + if jOpt.isSome then 1 else 0) *
        ∑ s : Fin C.len, stageWeightPi C s * armLComp C h s B T jOpt := by
  classical
  set R_j : Finset (Fin 4) := match jOpt with | none => ∅ | some j => {j}
  have hterm : ∀ r : Fin C.len → StageOutcome (Fin 6),
      (if (StageOutcome.projectChain r).map terminalEquiv ∈ screenArmLeftEvent B T jOpt then
        C.compLayer 1 r else 0) =
      ∑ s : Fin C.len,
        if (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r ∧
           (∀ i : Fin 4, weakProbe i ∈ leftSegHits r s ↔ i ∈ B) ∧
           (∀ i : Fin 4, weakProbe i ∈ rightSegHits r s ↔ i ∈ R_j) ∧
           (∀ sc : Fin 2, screenProbe sc ∉ leftSegHits r s ∧
             (sc ∉ T → screenProbe sc ∉ rightSegHits r s)) then
          C.compLayer 1 r
        else 0 := by
    intro r
    by_cases hcard : (Finset.univ.filter fun z => (r z).isBroken = true).card = 1
    · obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.1 hcard
      have hbrk : ∀ z : Fin C.len, (r z).isBroken = decide (z = s) := by
        intro z
        have hmem : z ∈ Finset.univ.filter (fun w => (r w).isBroken = true) ↔ z = s := by
          rw [hs_eq, Finset.mem_singleton]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        by_cases hzs : z = s
        · rw [hmem.2 hzs]; simp [hzs]
        · simp [hzs, Bool.eq_false_iff.2 (mt hmem.1 hzs)]
      rw [Finset.sum_eq_single s]
      · by_cases hfp : NoFreePairs r
        · have hiff := screenArmLeftEvent_one_break_iff hfp hbrk B T jOpt hjB
          have hRj_iff : ∀ i : Fin 4, (jOpt = some i) ↔ i ∈ R_j := fun i => by
            cases jOpt with
            | none => simp [R_j]
            | some j => simp [R_j, eq_comm]
          split_ifs with h1 h2 h2
          · rfl
          · exfalso
            obtain ⟨a, b, c⟩ := hiff.1 h1
            exact h2 ⟨hbrk, hfp, a, fun i => (b i).trans (hRj_iff i), c⟩
          · exfalso
            exact h1 (hiff.2 ⟨h2.2.2.1, fun i => (h2.2.2.2.1 i).trans (hRj_iff i).symm,
              h2.2.2.2.2⟩)
          · rfl
        · rw [compLayer_eq_zero_of_not_noFreePairs C 1 hfp]
          simp
      · intro s' _ hne
        have hnot : ¬∀ z, (r z).isBroken = decide (z = s') := fun h => by
          have h1 := hbrk s; have h2 := h s
          rw [decide_eq_true rfl] at h1
          rw [decide_eq_false hne.symm] at h2
          rw [h1] at h2; cases h2
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have h0 : C.compLayer 1 r = 0 := by simp [SerialChain.compLayer, hcard]
      simp [h0]
  rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hsum_s :
      (∑ r : Fin C.len → StageOutcome (Fin 6),
        if (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r ∧
           (∀ i : Fin 4, weakProbe i ∈ leftSegHits r s ↔ i ∈ B) ∧
           (∀ i : Fin 4, weakProbe i ∈ rightSegHits r s ↔ i ∈ R_j) ∧
           (∀ sc : Fin 2, screenProbe sc ∉ leftSegHits r s ∧
             (sc ∉ T → screenProbe sc ∉ rightSegHits r s)) then
          C.compLayer 1 r
        else 0) = oneBreakNumW C s true T B R_j := by
    unfold oneBreakNumW
    refine Finset.sum_congr rfl fun r _ => by simp only [↓reduceIte]
  rw [hsum_s]
  by_cases hs : 0 < (C.stages s).breakNoHitsProb
  · have hα : 0 < (C.stages s).alpha := div_pos hs (C.allMissProd_pos s)
    have hAα : 0 < C.aStar * (C.stages s).alpha := mul_pos C.aStar_pos hα
    cases jOpt with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero, R_j, armLComp,
        stageWeightPi]
      field_simp [hσ.ne', C.aStar_pos.ne', hα.ne', (pow_pos hh B.card).ne']
    | some j =>
      simp only [Option.isSome_some, ↓reduceIte, R_j, armLComp, stageWeightPi]
      field_simp [hσ.ne', C.aStar_pos.ne', hα.ne', (pow_pos hh (B.card + 1)).ne']
  · have hpi0 := stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos C hs
    rw [hpi0, zero_mul, mul_zero]
    unfold oneBreakNumW
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [↓reduceIte]
    split_ifs with hr
    · have hcard : (Finset.univ.filter fun z => (r z).isBroken = true).card = 1 := by
        have hf : (Finset.univ.filter fun z => (r z).isBroken = true) = {s} := by
          ext z; simp [hr.1]
        rw [hf, Finset.card_singleton]
      simp only [SerialChain.compLayer, hcard, ↓reduceIte]
      refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
      have hsb : (r s).isBroken = true := by simp [hr.1 s]
      simp only [hsb, ↓reduceIte]
      exact compBreakWeight_eq_zero_of_breakNoHits_eq_zero C s
          (le_antisymm (not_lt.mp hs) (bernProb_nonneg (C.stages s).isBias _)) (r s)
    · rfl

open scoped Classical in
/-- The two-break comparison mass cancels the strictly forward part of the bilinear sum. -/
theorem sum_compLayer2_screenForward_eq (C : SerialChain (Fin 6)) {h : ℝ} (hh : 0 < h)
    (hσ : 0 < C.sigma) {j : Fin 4} {B K : Finset (Fin 4)} (hV : ValidExt j B K) :
    (∑ r : Fin C.len → StageOutcome (Fin 6),
      if (StageOutcome.projectChain r).map terminalEquiv ∈ screenForwardEvent j B K then
        C.compLayer 2 r
      else 0) =
      -(C.aStar * C.sigma ^ 2 * h ^ (B.card + K.card + 1) *
        ∑ s : Fin C.len, ∑ t : Fin C.len,
          if s < t then stageWeightPi C s * stageWeightPi C t * screenCompP C h j B K s t
          else 0) := by
  classical
  have hterm : ∀ r : Fin C.len → StageOutcome (Fin 6),
      (if (StageOutcome.projectChain r).map terminalEquiv ∈ screenForwardEvent j B K then
        C.compLayer 2 r else 0) =
      ∑ s : Fin C.len, ∑ t : Fin C.len,
        if s < t then
          if (∀ z, (r z).isBroken = decide (z = s ∨ z = t)) ∧ NoFreePairs r ∧
             leftSegHits r s = B.image weakProbe ∧
             midSegHits r s t = screenTriple j ∧
             rightSegHits r t = K.image weakProbe then
            C.compLayer 2 r
          else 0
        else 0 := by
    intro r
    by_cases hcard : (Finset.univ.filter fun z => (r z).isBroken = true).card = 2
    · obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.1 hcard
      let s := min a b
      let t := max a b
      have hst : s < t := by
        rcases lt_or_gt_of_ne hab with h1 | h2
        · simp [s, t, h1.le, h1]
        · simp [s, t, h2.le, h2]
      have hbrk : ∀ z : Fin C.len, (r z).isBroken = decide (z = s ∨ z = t) := by
        intro z
        have hmem : z ∈ Finset.univ.filter (fun w => (r w).isBroken = true) ↔
            z = s ∨ z = t := by
          rw [hab_eq, Finset.mem_insert, Finset.mem_singleton]
          rcases lt_or_gt_of_ne hab with h1 | h2
          · simp [s, t, h1.le]
          · simp [s, t, h2.le, or_comm]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        by_cases hzs : z = s ∨ z = t
        · rw [hmem.2 hzs]; simp [hzs]
        · simp [hzs, Bool.eq_false_iff.2 (mt hmem.1 hzs)]
      have huniq : ∀ s' t' : Fin C.len, s' < t' →
          (∀ z, (r z).isBroken = decide (z = s' ∨ z = t')) → s' = s ∧ t' = t := by
        intro s' t' hs't' hbrk'
        have h1 : s' = s ∨ s' = t := by
          have := hbrk s'; rw [hbrk' s'] at this; simpa using this
        have h2 : t' = s ∨ t' = t := by
          have := hbrk t'; rw [hbrk' t'] at this; simpa using this
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact absurd hs't' (lt_irrefl _)
        · exact ⟨rfl, rfl⟩
        · exact absurd (lt_trans hs't' hst) (lt_irrefl _)
        · exact absurd hs't' (lt_irrefl _)
      rw [Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single t]
        · rw [ite_eq_left hst]
          by_cases hfp : NoFreePairs r
          · have hiff := screenForwardEvent_two_breaks_iff hfp hst hbrk hV
            split_ifs with h1 h2 h2
            · rfl
            · exfalso; obtain ⟨a1, a2, a3⟩ := hiff.1 h1; exact h2 ⟨hbrk, hfp, a1, a2, a3⟩
            · exfalso; exact h1 (hiff.2 ⟨h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩)
            · rfl
          · rw [compLayer_eq_zero_of_not_noFreePairs C 2 hfp]; simp
        · intro t' _ ht'
          split_ifs with hlt hcond
          · exact absurd (huniq s t' hlt hcond.1).2 ht'
          · rfl
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro s' _ hs'
        refine Finset.sum_eq_zero fun t' _ => ?_
        split_ifs with hlt hcond
        · exact absurd (huniq s' t' hlt hcond.1).1 hs'
        · rfl
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · have h0 : C.compLayer 2 r = 0 := by simp [SerialChain.compLayer, hcard]
      simp [h0]
  rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_comm]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hst : s < t
  · simp only [hst, ↓reduceIte]
    by_cases hs : 0 < (C.stages s).breakNoHitsProb
    · by_cases ht : 0 < (C.stages t).breakNoHitsProb
      · rw [screenCompP_eq_neg_twoBreak C hh hst hs ht j B K]
        simp only [stageWeightPi]
        field_simp [hσ.ne']
      · have hpit := stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos C ht
        rw [hpit, mul_zero, zero_mul, mul_zero, neg_zero]
        refine Finset.sum_eq_zero fun r _ => ?_
        split_ifs with hr
        · have hcard : (Finset.univ.filter fun z => (r z).isBroken = true).card = 2 := by
            have hf : (Finset.univ.filter fun z => (r z).isBroken = true) = {s, t} := by
              ext z; simp [hr.1]
            rw [hf, Finset.card_pair hst.ne]
          simp only [SerialChain.compLayer, hcard, ↓reduceIte]
          refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
          have htb : (r t).isBroken = true := by simp [hr.1 t]
          simp only [htb, ↓reduceIte]
          exact compBreakWeight_eq_zero_of_breakNoHits_eq_zero C t
            (le_antisymm (not_lt.mp ht) (bernProb_nonneg (C.stages t).isBias _)) (r t)
        · rfl
    · have hpis := stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos C hs
      rw [hpis, zero_mul, zero_mul, mul_zero, neg_zero]
      refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with hr
      · have hcard : (Finset.univ.filter fun z => (r z).isBroken = true).card = 2 := by
          have hf : (Finset.univ.filter fun z => (r z).isBroken = true) = {s, t} := by
            ext z; simp [hr.1]
          rw [hf, Finset.card_pair hst.ne]
        simp only [SerialChain.compLayer, hcard, ↓reduceIte]
        refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
        have hsb : (r s).isBroken = true := by simp [hr.1 s]
        simp only [hsb, ↓reduceIte]
        exact compBreakWeight_eq_zero_of_breakNoHits_eq_zero C s
          (le_antisymm (not_lt.mp hs) (bernProb_nonneg (C.stages s).isBias _)) (r s)
      · rfl
  · simp [hst]

end Percolation.BondChain.Screens
