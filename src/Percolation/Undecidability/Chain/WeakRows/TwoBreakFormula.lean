/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.TwoBreakRecords

/-!
# Exact two-break middle weight

See `GUIDE.md` §10. Sum out the intact stages and integrate independently at the two
breaks. A hit from either inward-facing end counts only once, even when both ends hit.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain

private lemma comp_two_break_mid_intact_sum (C : SerialChain (Fin 6)) (h : ℝ) (hh : 0 < h)
    {s t : Fin C.len} (hst : s < t) (B : Finset (Fin 4)) (Ls Rs Lt Rt : Finset (Fin 6)) :
    let U : Finset (Fin C.len) := (univ.erase s).erase t
    let U_M : Finset (Fin C.len) := univ.filter fun z => s < z ∧ z < t
    let Q_M (p : Fin 6) : ℝ := ∏ z ∈ U_M, (C.stages z).missProb p
    let β (i : Fin 4) : ℝ := (1 - Q_M (weakProbe i)) / (Q_M (weakProbe i) * h)
    let mkRec2 (H : {z : Fin C.len // z ∈ U} → Finset (Fin 6)) (z : Fin C.len) :
        StageOutcome (Fin 6) :=
      if hz : z = s then .broken Ls Rs none
      else if hz' : z = t then .broken Lt Rt none
      else .intact (H ⟨z, mem_erase.2 ⟨hz', mem_erase.2 ⟨hz, mem_univ z⟩⟩⟩)
    (∑ H : {z : Fin C.len // z ∈ U} → Finset (Fin 6),
      if leftSegHits (mkRec2 H) s = ∅ ∧ rightSegHits (mkRec2 H) t = ∅ ∧
         midSegHits (mkRec2 H) s t = B.image weakProbe then
        ∏ z : {z : Fin C.len // z ∈ U}, (C.stages z.val).compIntactWeight (.intact (H z))
      else 0) =
    (C.aStar / ((C.stages s).allMissProd * (C.stages t).allMissProd)) * h ^ B.card *
      if (∀ sc : Fin 2, screenProbe sc ∉ Ls ∧ screenProbe sc ∉ Rs ∧
            screenProbe sc ∉ Lt ∧ screenProbe sc ∉ Rt) ∧
         (∀ i ∈ B, weakProbe i ∉ Ls ∧ weakProbe i ∉ Rt) ∧
         (∀ k : Fin 4, k ∉ B → weakProbe k ∉ Ls ∧ weakProbe k ∉ Rs ∧
            weakProbe k ∉ Lt ∧ weakProbe k ∉ Rt) then
        ∏ i ∈ B, (β i + (if weakProbe i ∈ Rs ∨ weakProbe i ∈ Lt then (1 : ℝ) else 0) / h)
      else 0 := by
  intro U U_M Q_M β mkRec2
  set U_O : Finset (Fin C.len) := univ.filter fun z => z < s ∨ t < z
  set Q_O : Fin 6 → ℝ := fun p => ∏ z ∈ U_O, (C.stages z).missProb p
  have hU_eq : U = U_M ∪ U_O := by
    ext z
    simp only [U, U_M, U_O, mem_erase, mem_univ, and_true, mem_union,
      mem_filter, true_and]
    constructor
    · rintro ⟨hzt, hzs⟩
      rcases lt_or_gt_of_ne hzs with h1 | h1
      · exact Or.inr (Or.inl h1)
      · rcases lt_or_gt_of_ne hzt with h2 | h2
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Or.inr h2)
    · rintro (⟨h1, h2⟩ | h1 | h2)
      · exact ⟨h2.ne, h1.ne'⟩
      · exact ⟨(h1.trans hst).ne, h1.ne⟩
      · exact ⟨h2.ne', (hst.trans h2).ne'⟩
  have hU_disj : Disjoint U_M U_O := disjoint_left.2 fun z h1 h2 => by
    simp only [U_M, U_O, mem_filter, mem_univ, true_and] at h1 h2
    rcases h2 with h2 | h2
    · exact lt_asymm h1.1 h2
    · exact lt_asymm h1.2 h2
  have hprod_Q : (∏ p : Fin 6, Q_M p * Q_O p) =
      C.aStar / ((C.stages s).allMissProd * (C.stages t).allMissProd) := by
    have h1 : ∀ p : Fin 6, Q_M p * Q_O p = ∏ z ∈ U, (C.stages z).missProb p := fun p => by
      rw [hU_eq, prod_union hU_disj]
    simp only [h1]; rw [prod_comm]
    have h2 : ∏ z ∈ U, (C.stages z).allMissProd =
        C.aStar / ((C.stages s).allMissProd * (C.stages t).allMissProd) := by
      have hs_pos := C.allMissProd_pos s; have ht_pos := C.allMissProd_pos t
      rw [eq_div_iff (mul_pos hs_pos ht_pos).ne', SerialChain.aStar,
        ← mul_prod_erase univ _ (mem_univ s),
        ← mul_prod_erase (univ.erase s) _
          (mem_erase.2 ⟨hst.ne', mem_univ t⟩)]
      ring
    simpa [SerialStage.allMissProd] using h2
  let Φ (p : Fin 6) (f : {z : Fin C.len // z ∈ U} → Bool) : Prop :=
    ((∀ z : {z // z ∈ U}, (z.val < s ∨ t < z.val) → f z = false) ∧ p ∉ Ls ∧ p ∉ Rt) ∧
    (((∃ z : {z // z ∈ U}, s < z.val ∧ z.val < t ∧ f z = true) ∨ p ∈ Rs ∨ p ∈ Lt) ↔
      p ∈ B.image weakProbe)
  have hstep0 : (∑ H : {z : Fin C.len // z ∈ U} → Finset (Fin 6),
      if leftSegHits (mkRec2 H) s = ∅ ∧ rightSegHits (mkRec2 H) t = ∅ ∧
         midSegHits (mkRec2 H) s t = B.image weakProbe then
        ∏ z : {z : Fin C.len // z ∈ U}, (C.stages z.val).compIntactWeight (.intact (H z)) else 0) =
      ∑ H : {z : Fin C.len // z ∈ U} → Finset (Fin 6),
        @ite ℝ (∀ p : Fin 6, Φ p fun z => decide (p ∈ H z)) (Classical.propDecidable _)
          (∏ z : {z : Fin C.len // z ∈ U}, (C.stages z.val).compIntactWeight (.intact (H z))) 0 :=
    sum_congr rfl fun H _ =>
      record_ite_congr (comp_two_break_mid_Phi_iff C hst B Ls Rs Lt Rt H) _ _
  refine hstep0.trans ((@sum_intact_stages_prod_probes C U Φ
    (fun _ => Classical.propDecidable _) (fun _ _ => Classical.propDecidable _)).trans ?_)
  have hcongr_p : (∏ p : Fin 6, ∑ b : {z : Fin C.len // z ∈ U} → Bool,
      @ite ℝ (Φ p b) (Classical.propDecidable _)
        (∏ z : {z : Fin C.len // z ∈ U},
          if b z then (C.stages z.val).hitProb p else (C.stages z.val).missProb p) 0) =
      ∏ p : Fin 6, if p ∉ Ls ∧ p ∉ Rt then
        if p ∈ B.image weakProbe then
          Q_M p * Q_O p * h *
            ((1 - Q_M p) / (Q_M p * h) + (if p ∈ Rs ∨ p ∈ Lt then (1 : ℝ) else 0) / h)
        else if p ∉ Rs ∧ p ∉ Lt then Q_M p * Q_O p else 0
      else 0 :=
    prod_congr rfl fun p _ =>
      (sum_congr rfl fun b _ => record_ite_congr Iff.rfl _ _).trans
        (comp_two_break_mid_probe_eval C h hh hst B Ls Rs Lt Rt p)
  rw [hcongr_p, ← hprod_Q]
  by_cases hcond :
      (∀ sc : Fin 2, screenProbe sc ∉ Ls ∧ screenProbe sc ∉ Rs ∧
          screenProbe sc ∉ Lt ∧ screenProbe sc ∉ Rt) ∧
      (∀ i ∈ B, weakProbe i ∉ Ls ∧ weakProbe i ∉ Rt) ∧
      (∀ k : Fin 4, k ∉ B → weakProbe k ∉ Ls ∧ weakProbe k ∉ Rs ∧
          weakProbe k ∉ Lt ∧ weakProbe k ∉ Rt)
  · rw [ite_eq_left_iff.2 fun hc => absurd hcond hc,
      ← prod_mul_prod_compl (B.image weakProbe)]
    have hB_prod : (∏ p ∈ B.image weakProbe,
        if p ∉ Ls ∧ p ∉ Rt then
          if p ∈ B.image weakProbe then
            Q_M p * Q_O p * h *
              ((1 - Q_M p) / (Q_M p * h) + (if p ∈ Rs ∨ p ∈ Lt then (1 : ℝ) else 0) / h)
          else if p ∉ Rs ∧ p ∉ Lt then Q_M p * Q_O p else 0
        else 0) =
        (∏ p ∈ B.image weakProbe, Q_M p * Q_O p) * h ^ B.card *
          ∏ i ∈ B, (β i + (if weakProbe i ∈ Rs ∨ weakProbe i ∈ Lt then (1 : ℝ) else 0) / h) := by
      have hcard : (B.image weakProbe).card = B.card :=
        card_image_of_injective B weakProbe_injective
      rw [← hcard, ← prod_const (b := h), ← prod_mul_distrib,
        prod_image (g := weakProbe) (fun _ _ _ _ heq => weakProbe_injective heq),
        prod_image (g := weakProbe) (fun _ _ _ _ heq => weakProbe_injective heq),
        ← prod_mul_distrib]
      refine prod_congr rfl fun i hiB => ?_
      have hp : weakProbe i ∈ B.image weakProbe := mem_image_of_mem weakProbe hiB
      simp [hp, hcond.2.1 i hiB, β]
    have hBc_prod : (∏ p ∈ (B.image weakProbe)ᶜ,
        if p ∉ Ls ∧ p ∉ Rt then
          if p ∈ B.image weakProbe then
            Q_M p * Q_O p * h *
              ((1 - Q_M p) / (Q_M p * h) + (if p ∈ Rs ∨ p ∈ Lt then (1 : ℝ) else 0) / h)
          else if p ∉ Rs ∧ p ∉ Lt then Q_M p * Q_O p else 0
        else 0) =
        ∏ p ∈ (B.image weakProbe)ᶜ, Q_M p * Q_O p := by
      refine prod_congr rfl fun p hp => ?_
      have hp_not : p ∉ B.image weakProbe := mem_compl.1 hp
      have hall : p ∉ Ls ∧ p ∉ Rs ∧ p ∉ Lt ∧ p ∉ Rt := by
        by_cases hlt : p.val < 4
        · let k : Fin 4 := ⟨p.val, hlt⟩
          have hk : weakProbe k = p := Fin.ext rfl
          have hkB : k ∉ B := fun hm => hp_not (hk ▸ mem_image_of_mem weakProbe hm)
          exact hk ▸ hcond.2.2 k hkB
        · let sc : Fin 2 := ⟨p.val - 4, by omega⟩
          have hsc : screenProbe sc = p := Fin.ext (by simp [screenProbe, sc]; omega)
          exact hsc ▸ hcond.1 sc
      simp [hp_not, hall.1, hall.2.1, hall.2.2.1, hall.2.2.2]
    rw [hB_prod, hBc_prod]
    have hQ : (∏ p ∈ B.image weakProbe, Q_M p * Q_O p) *
        (∏ p ∈ (B.image weakProbe)ᶜ, Q_M p * Q_O p) = ∏ p : Fin 6, Q_M p * Q_O p :=
      prod_mul_prod_compl _ _
    rw [← hQ]; ring
  · rw [ite_eq_right_iff.2 fun hc => absurd hc hcond, mul_zero]
    have hex : ∃ p : Fin 6, ¬(p ∉ Ls ∧ p ∉ Rt) ∨
        (p ∉ B.image weakProbe ∧ ¬(p ∉ Rs ∧ p ∉ Lt)) := by
      by_contra hall; push Not at hall
      apply hcond; refine ⟨fun sc => ?_, fun i _ => (hall (weakProbe i)).1, fun k hk => ?_⟩
      · have h1 := hall (screenProbe sc)
        have hnot : screenProbe sc ∉ B.image weakProbe := fun hm => by
          obtain ⟨i, _, hi⟩ := mem_image.1 hm
          exact weakProbe_ne_screenProbe i sc hi
        have h2 := h1.2 hnot; exact ⟨h1.1.1, h2.1, h2.2, h1.1.2⟩
      · have h1 := hall (weakProbe k)
        have hnot : weakProbe k ∉ B.image weakProbe := fun hm => by
          obtain ⟨i, hi, heq⟩ := mem_image.1 hm
          exact hk (weakProbe_injective heq ▸ hi)
        have h2 := h1.2 hnot; exact ⟨h1.1.1, h2.1, h2.2, h1.1.2⟩
    obtain ⟨p, hp⟩ := hex
    refine prod_eq_zero (mem_univ p) ?_
    rcases hp with h1 | ⟨h1, h2⟩
    · simp [h1]
    · by_cases hLR : p ∉ Ls ∧ p ∉ Rt <;> simp [hLR, h1, h2]

open scoped Classical in
/-- The exact middle weight is a double expectation on the two broken stages. -/
lemma comp_two_break_mid_exact (C : SerialChain (Fin 6)) (h : ℝ) (hh : 0 < h)
    {s t : Fin C.len} (hst : s < t) (B : Finset (Fin 4)) :
    let S_s := C.stages s
    let S_t := C.stages t
    let U_M : Finset (Fin C.len) := univ.filter fun z => s < z ∧ z < t
    let Q_M (p : Fin 6) : ℝ := ∏ z ∈ U_M, (C.stages z).missProb p
    let β (i : Fin 4) : ℝ := (1 - Q_M (weakProbe i)) / (Q_M (weakProbe i) * h)
    let E0_s (ω : Fin S_s.numEdges → Bool) : Prop :=
      ω ∈ S_s.breakEvent ∧ ∀ sc : Fin 2, ¬S_s.hitsEnd (screenProbe sc) ω
    let E0_t (ω : Fin S_t.numEdges → Bool) : Prop :=
      ω ∈ S_t.breakEvent ∧ ∀ sc : Fin 2, ¬S_t.hitsEnd (screenProbe sc) ω
    let A_s (ω : Fin S_s.numEdges → Bool) : Prop :=
      (∀ i ∈ B, ω ∉ S_s.hitEvent false (weakProbe i)) ∧
      (∀ k : Fin 4, k ∉ B → ¬S_s.hitsEnd (weakProbe k) ω)
    let A_t (ω : Fin S_t.numEdges → Bool) : Prop :=
      (∀ i ∈ B, ω ∉ S_t.hitEvent true (weakProbe i)) ∧
      (∀ k : Fin 4, k ∉ B → ¬S_t.hitsEnd (weakProbe k) ω)
    let η_s (i : Fin 4) (ω : Fin S_s.numEdges → Bool) : ℝ :=
      (if ω ∈ S_s.hitEvent true (weakProbe i) then (1 : ℝ) else 0) / h
    let ξ_t (i : Fin 4) (ω : Fin S_t.numEdges → Bool) : ℝ :=
      (if ω ∈ S_t.hitEvent false (weakProbe i) then (1 : ℝ) else 0) / h
    twoBreakMidWeight C s t B =
      (C.aStar / (S_s.allMissProd * S_t.allMissProd)) * h ^ B.card *
        bernExp S_s.bias fun ω_s => bernExp S_t.bias fun ω_t =>
          if E0_s ω_s ∧ A_s ω_s ∧ E0_t ω_t ∧ A_t ω_t then
            ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t - h * η_s i ω_s * ξ_t i ω_t)
          else 0 := by
  intro S_s S_t U_M Q_M β E0_s E0_t A_s A_t η_s ξ_t
  rw [twoBreakMidWeight, sum_two_break_records C hst]
  have h1 : ∀ Ls Rs Lt Rt : Finset (Fin 6),
      (C.stages s).compBreakWeight (.broken Ls Rs none) *
      (C.stages t).compBreakWeight (.broken Lt Rt none) *
      (∑ H : {z : Fin C.len // z ∈ (univ.erase s).erase t} → Finset (Fin 6),
        if leftSegHits (fun z => if hz : z = s then .broken Ls Rs none
            else if hz' : z = t then .broken Lt Rt none
            else .intact (H ⟨z, mem_erase.2 ⟨hz',
              mem_erase.2 ⟨hz, mem_univ z⟩⟩⟩)) s = ∅ ∧
           rightSegHits (fun z => if hz : z = s then .broken Ls Rs none
            else if hz' : z = t then .broken Lt Rt none
            else .intact (H ⟨z, mem_erase.2 ⟨hz',
              mem_erase.2 ⟨hz, mem_univ z⟩⟩⟩)) t = ∅ ∧
           midSegHits (fun z => if hz : z = s then .broken Ls Rs none
            else if hz' : z = t then .broken Lt Rt none
            else .intact (H ⟨z, mem_erase.2 ⟨hz',
              mem_erase.2 ⟨hz, mem_univ z⟩⟩⟩)) s t =
              B.image weakProbe then
          ∏ z : {z : Fin C.len // z ∈ (univ.erase s).erase t},
            (C.stages z.val).compIntactWeight (.intact (H z)) else 0) =
      (C.aStar / (S_s.allMissProd * S_t.allMissProd)) * h ^ B.card *
        (S_s.compBreakWeight (.broken Ls Rs none) *
          (S_t.compBreakWeight (.broken Lt Rt none) *
            if (∀ sc : Fin 2, screenProbe sc ∉ Ls ∧ screenProbe sc ∉ Rs ∧
                  screenProbe sc ∉ Lt ∧ screenProbe sc ∉ Rt) ∧
               (∀ i ∈ B, weakProbe i ∉ Ls ∧ weakProbe i ∉ Rt) ∧
               (∀ k : Fin 4, k ∉ B → weakProbe k ∉ Ls ∧ weakProbe k ∉ Rs ∧
                  weakProbe k ∉ Lt ∧ weakProbe k ∉ Rt) then
              ∏ i ∈ B, (β i + (if weakProbe i ∈ Rs ∨ weakProbe i ∈ Lt then (1 : ℝ) else 0) / h)
            else 0)) := fun Ls Rs Lt Rt => by
    rw [comp_two_break_mid_intact_sum C h hh hst B Ls Rs Lt Rt]; ring
  simp only [h1, ← mul_sum]
  congr 1
  simp only [sum_compBreakWeight_mul]
  refine bernExp_congr S_s.bias fun ω_s => ?_
  by_cases hbrks : ω_s ∈ S_s.breakEvent
  · simp only [hbrks, ↓reduceIte]
    refine bernExp_congr S_t.bias fun ω_t => ?_
    have hmLs : ∀ p, p ∈ (univ.filter fun p => ω_s ∈ S_s.hitEvent false p) ↔
      ω_s ∈ S_s.hitEvent false p :=
      fun p => by simp
    have hmRs : ∀ p, p ∈ (univ.filter fun p => ω_s ∈ S_s.hitEvent true p) ↔
      ω_s ∈ S_s.hitEvent true p :=
      fun p => by simp
    have hmLt : ∀ p, p ∈ (univ.filter fun p => ω_t ∈ S_t.hitEvent false p) ↔
      ω_t ∈ S_t.hitEvent false p :=
      fun p => by simp
    have hmRt : ∀ p, p ∈ (univ.filter fun p => ω_t ∈ S_t.hitEvent true p) ↔
      ω_t ∈ S_t.hitEvent true p :=
      fun p => by simp
    by_cases hbrkt : ω_t ∈ S_t.breakEvent
    · simp only [hbrkt, ↓reduceIte, hmLs, hmRs, hmLt, hmRt]
      have hiff : ((∀ sc : Fin 2, ω_s ∉ S_s.hitEvent false (screenProbe sc) ∧
            ω_s ∉ S_s.hitEvent true (screenProbe sc) ∧ ω_t ∉ S_t.hitEvent false (screenProbe sc) ∧
            ω_t ∉ S_t.hitEvent true (screenProbe sc)) ∧
          (∀ i ∈ B, ω_s ∉ S_s.hitEvent false (weakProbe i) ∧
            ω_t ∉ S_t.hitEvent true (weakProbe i)) ∧
          (∀ k : Fin 4, k ∉ B → ω_s ∉ S_s.hitEvent false (weakProbe k) ∧
            ω_s ∉ S_s.hitEvent true (weakProbe k) ∧ ω_t ∉ S_t.hitEvent false (weakProbe k) ∧
            ω_t ∉ S_t.hitEvent true (weakProbe k))) ↔
          (E0_s ω_s ∧ A_s ω_s ∧ E0_t ω_t ∧ A_t ω_t) := by
        simp only [E0_s, E0_t, A_s, A_t, hbrks, hbrkt, true_and, SerialStage.hitsEnd, not_or]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨fun sc => ⟨(h1 sc).1, (h1 sc).2.1⟩,
            ⟨fun i hi => (h2 i hi).1, fun k hk => ⟨(h3 k hk).1, (h3 k hk).2.1⟩⟩,
            fun sc => ⟨(h1 sc).2.2.1, (h1 sc).2.2.2⟩,
            ⟨fun i hi => (h2 i hi).2, fun k hk => ⟨(h3 k hk).2.2.1, (h3 k hk).2.2.2⟩⟩⟩
        · rintro ⟨h1, ⟨h2a, h2b⟩, h3, ⟨h4a, h4b⟩⟩
          exact ⟨fun sc => ⟨(h1 sc).1, (h1 sc).2, (h3 sc).1, (h3 sc).2⟩,
            fun i hi => ⟨h2a i hi, h4a i hi⟩,
            fun k hk => ⟨(h2b k hk).1, (h2b k hk).2, (h4b k hk).1, (h4b k hk).2⟩⟩
      by_cases hcond : E0_s ω_s ∧ A_s ω_s ∧ E0_t ω_t ∧ A_t ω_t
      · have hcond' := hiff.2 hcond
        rw [ite_eq_left_iff.2 fun hc => absurd hcond' hc,
          ite_eq_left_iff.2 fun hc => absurd hcond hc]
        refine prod_congr rfl fun i _ => ?_
        dsimp only [η_s, ξ_t]
        by_cases h1 : ω_s ∈ S_s.hitEvent true (weakProbe i) <;>
          by_cases h2 : ω_t ∈ S_t.hitEvent false (weakProbe i) <;>
          simp only [h1, h2, or_true, or_false, ↓reduceIte] <;>
          field_simp [hh.ne'] <;> ring
      · have hcond' : ¬((∀ sc : Fin 2, ω_s ∉ S_s.hitEvent false (screenProbe sc) ∧
            ω_s ∉ S_s.hitEvent true (screenProbe sc) ∧ ω_t ∉ S_t.hitEvent false (screenProbe sc) ∧
            ω_t ∉ S_t.hitEvent true (screenProbe sc)) ∧
          (∀ i ∈ B, ω_s ∉ S_s.hitEvent false (weakProbe i) ∧
            ω_t ∉ S_t.hitEvent true (weakProbe i)) ∧
          (∀ k : Fin 4, k ∉ B → ω_s ∉ S_s.hitEvent false (weakProbe k) ∧
            ω_s ∉ S_s.hitEvent true (weakProbe k) ∧ ω_t ∉ S_t.hitEvent false (weakProbe k) ∧
            ω_t ∉ S_t.hitEvent true (weakProbe k))) := mt hiff.1 hcond
        rw [ite_eq_right_iff.2 fun hc => absurd hc hcond',
          ite_eq_right_iff.2 fun hc => absurd hc hcond]
    · simp only [hbrkt, ↓reduceIte, E0_t, false_and, and_false]
  · rw [ite_eq_right_iff.2 fun hc => absurd hc hbrks]
    symm; rw [bernExp]
    exact sum_eq_zero fun _ _ => by
      simp only [E0_s, hbrks, false_and, ↓reduceIte, mul_zero]

end Percolation.BondChain
