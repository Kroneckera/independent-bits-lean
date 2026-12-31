/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.OneBreakRecords

/-!
# Records with exactly two ordered breaks

See `GUIDE.md` §10. The outside segments must miss every probe. The two inner ends and
the intervening intact stages together determine the exact middle hit set.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain

open scoped Classical in
/-- Comparison weight on two breaks `s < t` with no free pairs, empty left and right segment hits,
and middle-segment hits equal to `B.image weakProbe`. -/
noncomputable def twoBreakMidWeight (C : SerialChain (Fin 6))
    (s t : Fin C.len) (B : Finset (Fin 4)) : ℝ :=
  ∑ r : Fin C.len → StageOutcome (Fin 6),
    if (∀ z, (r z).isBroken = decide (z = s ∨ z = t)) ∧ NoFreePairs r ∧
       leftSegHits r s = ∅ ∧ rightSegHits r t = ∅ ∧
       midSegHits r s t = B.image weakProbe then
      C.compLayer 2 r else 0

open scoped Classical in
/-- Sum by the two pairs of break hit sets and the intact coordinates. -/
lemma sum_two_break_records (C : SerialChain (Fin 6)) {s t : Fin C.len} (hst : s < t)
    (P : (Fin C.len → StageOutcome (Fin 6)) → Prop) [DecidablePred P] :
    let U : Finset (Fin C.len) := (univ.erase s).erase t
    let mkRec2 (Ls Rs Lt Rt : Finset (Fin 6))
        (H : {z : Fin C.len // z ∈ U} → Finset (Fin 6)) (z : Fin C.len) : StageOutcome (Fin 6) :=
      if hz : z = s then .broken Ls Rs none
      else if hz' : z = t then .broken Lt Rt none
      else .intact (H ⟨z, mem_erase.2 ⟨hz', mem_erase.2 ⟨hz, mem_univ z⟩⟩⟩)
    (∑ r : Fin C.len → StageOutcome (Fin 6),
      if (∀ z, (r z).isBroken = decide (z = s ∨ z = t)) ∧ NoFreePairs r ∧ P r then
        C.compLayer 2 r else 0) =
    ∑ Ls : Finset (Fin 6), ∑ Rs : Finset (Fin 6),
      ∑ Lt : Finset (Fin 6), ∑ Rt : Finset (Fin 6),
        (C.stages s).compBreakWeight (.broken Ls Rs none) *
        (C.stages t).compBreakWeight (.broken Lt Rt none) *
        ∑ H : {z : Fin C.len // z ∈ U} → Finset (Fin 6),
          if P (mkRec2 Ls Rs Lt Rt H) then
            ∏ z : {z : Fin C.len // z ∈ U}, (C.stages z.val).compIntactWeight (.intact (H z))
          else 0 := by
  intro U mkRec2
  have hne_st : s ≠ t := hst.ne
  set S_rec : Finset (Fin C.len → StageOutcome (Fin 6)) :=
    univ.filter fun r => (∀ z, (r z).isBroken = decide (z = s ∨ z = t)) ∧ NoFreePairs r
  have h1 : (∑ r : Fin C.len → StageOutcome (Fin 6),
      if (∀ z, (r z).isBroken = decide (z = s ∨ z = t)) ∧ NoFreePairs r ∧ P r then
        C.compLayer 2 r else 0) =
      ∑ r ∈ S_rec, if P r then C.compLayer 2 r else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun r _ => ?_
    by_cases hA : (∀ z, (r z).isBroken = decide (z = s ∨ z = t)) ∧ NoFreePairs r <;>
      by_cases hP : P r <;> simp [hA, hP]
  have hcomp_mk : ∀ Ls Rs Lt Rt H, C.compLayer 2 (mkRec2 Ls Rs Lt Rt H) =
      (C.stages s).compBreakWeight (.broken Ls Rs none) *
      (C.stages t).compBreakWeight (.broken Lt Rt none) *
        ∏ z : {z : Fin C.len // z ∈ U}, (C.stages z.val).compIntactWeight (.intact (H z)) := by
    intro Ls Rs Lt Rt H
    have hfilt : (univ.filter fun z : Fin C.len => (mkRec2 Ls Rs Lt Rt H z).isBroken =
      true) =
        {s, t} := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_insert,
        mem_singleton, mkRec2]
      by_cases hz : z = s
      · subst hz; simp [StageOutcome.isBroken]
      · by_cases hz' : z = t
        · subst hz'; simp [hz, StageOutcome.isBroken]
        · simp [hz, hz', StageOutcome.isBroken]
    simp only [SerialChain.compLayer, hfilt, card_pair hne_st, ↓reduceIte]
    rw [← mul_prod_erase univ _ (mem_univ s),
      ← mul_prod_erase (univ.erase s) _
        (mem_erase.2 ⟨hne_st.symm, mem_univ t⟩), ← mul_assoc]
    congr 1
    · congr 1
      · simp [mkRec2, StageOutcome.isBroken]
      · simp [mkRec2, hne_st.symm, StageOutcome.isBroken]
    · rw [← prod_coe_sort U]
      refine prod_congr rfl fun z _ => ?_
      have hzt : z.val ≠ t := (mem_erase.1 z.property).1
      have hzs : z.val ≠ s := (mem_erase.1 (mem_erase.1 z.property).2).1
      simp [mkRec2, hzs, hzt, StageOutcome.isBroken]
  rw [h1]
  simp only [mul_sum, mul_ite, mul_zero]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type']
  symm
  refine sum_nbij
    (fun x : (((Finset (Fin 6) × Finset (Fin 6)) × Finset (Fin 6)) × Finset (Fin 6)) ×
        ({z : Fin C.len // z ∈ U} → Finset (Fin 6)) =>
      mkRec2 x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2)
    ?_ ?_ ?_ ?_
  · rintro ⟨⟨⟨⟨Ls, Rs⟩, Lt⟩, Rt⟩, H⟩ _
    simp only [S_rec, mem_filter, mem_univ, true_and]
    refine ⟨fun z => ?_, fun z => ?_⟩
    · by_cases hz : z = s
      · subst hz; simp [mkRec2, StageOutcome.isBroken]
      · by_cases hz' : z = t
        · subst hz'; simp [mkRec2, hz, StageOutcome.isBroken]
        · simp [mkRec2, hz, hz', StageOutcome.isBroken]
    · by_cases hz : z = s
      · subst hz; simp [mkRec2]
      · by_cases hz' : z = t
        · subst hz'; simp [mkRec2, hz]
        · simp [mkRec2, hz, hz']
  · rintro ⟨⟨⟨⟨L1, R1⟩, L1'⟩, R1'⟩, H1⟩ _ ⟨⟨⟨⟨L2, R2⟩, L2'⟩, R2'⟩, H2⟩ _ hEq
    have hsEq := congrFun hEq s
    simp only [mkRec2, ↓reduceDIte, StageOutcome.broken.injEq, and_true] at hsEq
    have htEq := congrFun hEq t
    simp only [mkRec2, hne_st.symm, ↓reduceDIte, StageOutcome.broken.injEq, and_true] at htEq
    have hHEq : H1 = H2 := funext fun z => by
      have hz := congrFun hEq z.val
      have hzt : z.val ≠ t := (mem_erase.1 z.property).1
      have hzs : z.val ≠ s := (mem_erase.1 (mem_erase.1 z.property).2).1
      simp only [mkRec2, hzs, hzt, ↓reduceDIte, StageOutcome.intact.injEq] at hz
      exact hz
    rcases hsEq with ⟨rfl, rfl⟩; rcases htEq with ⟨rfl, rfl⟩; subst hHEq; rfl
  · intro r hr
    simp only [mem_coe, S_rec, mem_filter, mem_univ, true_and] at hr
    obtain ⟨hbrk, hfp⟩ := hr
    have hrs_b : (r s).isBroken = true := by simp [hbrk s]
    have hrt_b : (r t).isBroken = true := by simp [hbrk t]
    cases hrs : r s with
    | intact _ => simp [hrs, StageOutcome.isBroken] at hrs_b
    | broken Ls Rs fps =>
      cases fps with
      | some e => have := hfp s; simp [hrs] at this
      | none =>
        cases hrt : r t with
        | intact _ => simp [hrt, StageOutcome.isBroken] at hrt_b
        | broken Lt Rt fpt =>
          cases fpt with
          | some e => have := hfp t; simp [hrt] at this
          | none =>
            let H : {z : Fin C.len // z ∈ U} → Finset (Fin 6) := fun z =>
              match r z.val with | .intact hits => hits | _ => ∅
            refine ⟨⟨⟨⟨⟨Ls, Rs⟩, Lt⟩, Rt⟩, H⟩, by simp, funext fun z => ?_⟩
            by_cases hzs : z = s
            · subst hzs; simp [mkRec2, hrs]
            · by_cases hzt : z = t
              · subst hzt; simp [mkRec2, hzs, hrt]
              · simp only [mkRec2, hzs, hzt, ↓reduceDIte, H]
                have hnb : (r z).isBroken = false := by simp [hbrk z, hzs, hzt]
                cases hrz : r z with
                | intact hits => rfl
                | broken _ _ _ => simp [hrz, StageOutcome.isBroken] at hnb
  · rintro ⟨⟨⟨⟨Ls, Rs⟩, Lt⟩, Rt⟩, H⟩ _
    by_cases hP : P (mkRec2 Ls Rs Lt Rt H) <;> simp [hP, hcomp_mk]

/-- The two-break restrictions separate by probe. -/
lemma comp_two_break_mid_Phi_iff (C : SerialChain (Fin 6))
    {s t : Fin C.len} (hst : s < t) (B : Finset (Fin 4)) (Ls Rs Lt Rt : Finset (Fin 6))
    (H : {z : Fin C.len // z ∈ (univ.erase s).erase t} → Finset (Fin 6)) :
    let U : Finset (Fin C.len) := (univ.erase s).erase t
    let mkRec2 (H : {z : Fin C.len // z ∈ U} → Finset (Fin 6)) (z : Fin C.len) :
        StageOutcome (Fin 6) :=
      if hz : z = s then .broken Ls Rs none
      else if hz' : z = t then .broken Lt Rt none
      else .intact (H ⟨z, mem_erase.2 ⟨hz', mem_erase.2 ⟨hz, mem_univ z⟩⟩⟩)
    (leftSegHits (mkRec2 H) s = ∅ ∧ rightSegHits (mkRec2 H) t = ∅ ∧
      midSegHits (mkRec2 H) s t = B.image weakProbe) ↔
    (∀ p : Fin 6,
      ((∀ z : {z // z ∈ U}, (z.val < s ∨ t < z.val) → decide (p ∈ H z) = false) ∧ p ∉ Ls ∧ p ∉ Rt) ∧
      (((∃ z : {z // z ∈ U}, s < z.val ∧ z.val < t ∧ decide (p ∈ H z) = true) ∨ p ∈ Rs ∨ p ∈ Lt) ↔
        p ∈ B.image weakProbe)) := by
  intro U mkRec2
  have hL : ∀ p, p ∈ leftSegHits (mkRec2 H) s ↔
      (∃ z : {z // z ∈ U}, z.val < s ∧ p ∈ H z) ∨ p ∈ Ls := fun p => by
    simp only [leftSegHits, mem_filter, mem_univ, true_and, mkRec2, ↓reduceDIte]
    refine or_congr ⟨?_, ?_⟩ Iff.rfl
    · rintro ⟨z, hzs, hz⟩
      have hzt : z ≠ t := (hzs.trans hst).ne
      simp only [hzs.ne, hzt, ↓reduceDIte] at hz
      exact ⟨⟨z, mem_erase.2 ⟨hzt, mem_erase.2 ⟨hzs.ne, mem_univ z⟩⟩⟩, hzs, hz⟩
    · rintro ⟨z, hzs, hz⟩
      have hzt : z.val ≠ t := (hzs.trans hst).ne
      exact ⟨z.val, hzs, by simp only [hzs.ne, hzt, ↓reduceDIte]; exact hz⟩
  have hR : ∀ p, p ∈ rightSegHits (mkRec2 H) t ↔
      (∃ z : {z // z ∈ U}, t < z.val ∧ p ∈ H z) ∨ p ∈ Rt := fun p => by
    simp only [rightSegHits, mem_filter, mem_univ, true_and, mkRec2, hst.ne',
      ↓reduceDIte]
    refine or_congr ⟨?_, ?_⟩ Iff.rfl
    · rintro ⟨z, htz, hz⟩
      have hzs : z ≠ s := (hst.trans htz).ne'
      simp only [hzs, htz.ne', ↓reduceDIte] at hz
      exact ⟨⟨z, mem_erase.2 ⟨htz.ne', mem_erase.2 ⟨hzs, mem_univ z⟩⟩⟩, htz,
        hz⟩
    · rintro ⟨z, htz, hz⟩
      have hzs : z.val ≠ s := (hst.trans htz).ne'
      exact ⟨z.val, htz, by simp only [hzs, htz.ne', ↓reduceDIte]; exact hz⟩
  have hM : ∀ p, p ∈ midSegHits (mkRec2 H) s t ↔
      (∃ z : {z // z ∈ U}, s < z.val ∧ z.val < t ∧ p ∈ H z) ∨ p ∈ Rs ∨ p ∈ Lt := fun p => by
    simp only [midSegHits, mem_filter, mem_univ, true_and]
    have hs_eq : mkRec2 H s = .broken Ls Rs none := by simp [mkRec2]
    have ht_eq : mkRec2 H t = .broken Lt Rt none := by simp [mkRec2, hst.ne']
    rw [hs_eq, ht_eq]
    constructor
    · rintro (hRs | ⟨z, hsz, hzt, hz⟩ | hLt)
      · exact Or.inr (Or.inl hRs)
      · simp only [mkRec2, hsz.ne', hzt.ne, ↓reduceDIte] at hz
        exact Or.inl ⟨⟨z, mem_erase.2 ⟨hzt.ne,
          mem_erase.2 ⟨hsz.ne', mem_univ z⟩⟩⟩,
          hsz, hzt, hz⟩
      · exact Or.inr (Or.inr hLt)
    · rintro (⟨z, hsz, hzt, hz⟩ | hRs | hLt)
      · exact Or.inr (Or.inl ⟨z.val, hsz, hzt,
          by simp only [mkRec2, hsz.ne', hzt.ne, ↓reduceDIte]; exact hz⟩)
      · exact Or.inl hRs
      · exact Or.inr (Or.inr hLt)
  rw [eq_empty_iff_forall_notMem, eq_empty_iff_forall_notMem, Finset.ext_iff]
  simp only [hL, hR, hM]
  constructor
  · rintro ⟨h1, h2, h3⟩ p
    refine ⟨⟨fun z hz => ?_, fun hp => h1 p (Or.inr hp), fun hp => h2 p (Or.inr hp)⟩, ?_⟩
    · rcases hz with hzs | htz
      · exact decide_eq_false fun hp => h1 p (Or.inl ⟨z, hzs, hp⟩)
      · exact decide_eq_false fun hp => h2 p (Or.inl ⟨z, htz, hp⟩)
    · simpa using h3 p
  · intro hΦ
    refine ⟨fun p hp => ?_, fun p hp => ?_, fun p => ?_⟩
    · rcases hp with ⟨z, hzs, hmem⟩ | hmem
      · have := (hΦ p).1.1 z (Or.inl hzs); simp [hmem] at this
      · exact (hΦ p).1.2.1 hmem
    · rcases hp with ⟨z, htz, hmem⟩ | hmem
      · have := (hΦ p).1.1 z (Or.inr htz); simp [hmem] at this
      · exact (hΦ p).1.2.2 hmem
    · simpa using (hΦ p).2

private lemma comp_two_break_mid_probe_split (C : SerialChain (Fin 6))
    {s t : Fin C.len} (hst : s < t) (B : Finset (Fin 4)) (Ls Rs Lt Rt : Finset (Fin 6))
    (p : Fin 6) :
    let U : Finset (Fin C.len) := (univ.erase s).erase t
    let U_M : Finset (Fin C.len) := univ.filter fun z => s < z ∧ z < t
    let U_O : Finset (Fin C.len) := univ.filter fun z => z < s ∨ t < z
    let Q_O : ℝ := ∏ z ∈ U_O, (C.stages z).missProb p
    (∑ b : {z : Fin C.len // z ∈ U} → Bool,
      if ((∀ z : {z // z ∈ U}, (z.val < s ∨ t < z.val) → b z = false) ∧ p ∉ Ls ∧ p ∉ Rt) ∧
         (((∃ z : {z // z ∈ U}, s < z.val ∧ z.val < t ∧ b z = true) ∨ p ∈ Rs ∨ p ∈ Lt) ↔
           p ∈ B.image weakProbe) then
        ∏ z : {z : Fin C.len // z ∈ U},
          if b z then (C.stages z.val).hitProb p else (C.stages z.val).missProb p else 0) =
    (∑ bM : {z : Fin C.len // z ∈ U_M} → Bool,
      if ((∃ x, bM x = true) ∨ p ∈ Rs ∨ p ∈ Lt) ↔ p ∈ B.image weakProbe then
        ∏ x : {z : Fin C.len // z ∈ U_M},
          if bM x then (C.stages x.val).hitProb p else 1 - (C.stages x.val).hitProb p else 0) *
    (if p ∉ Ls ∧ p ∉ Rt then Q_O else 0) := by
  intro U U_M U_O Q_O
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
  have hΦ_split : ∀ b : {z : Fin C.len // z ∈ U} → Bool,
      (((∀ z : {z // z ∈ U}, (z.val < s ∨ t < z.val) → b z = false) ∧ p ∉ Ls ∧ p ∉ Rt) ∧
        (((∃ z : {z // z ∈ U}, s < z.val ∧ z.val < t ∧ b z = true) ∨ p ∈ Rs ∨ p ∈ Lt) ↔
          p ∈ B.image weakProbe)) ↔
      (((∃ x : {z // z ∈ U_M}, b ⟨x.val, hU_eq ▸ mem_union_left U_O x.property⟩ = true) ∨
          p ∈ Rs ∨ p ∈ Lt) ↔ p ∈ B.image weakProbe) ∧
      ((∀ y : {z // z ∈ U_O}, b ⟨y.val, hU_eq ▸ mem_union_right U_M y.property⟩ = false) ∧
          p ∉ Ls ∧ p ∉ Rt) := fun b => by
    rw [and_comm]
    refine and_congr (iff_congr (or_congr ⟨?_, ?_⟩ Iff.rfl) Iff.rfl) (and_congr ⟨?_, ?_⟩ Iff.rfl)
    · rintro ⟨z, h1, h2, hbz⟩
      exact ⟨⟨z.val, mem_filter.2 ⟨mem_univ _, h1, h2⟩⟩, hbz⟩
    · rintro ⟨x, hbx⟩
      have hx := (mem_filter.1 x.property).2
      exact ⟨⟨x.val, hU_eq ▸ mem_union_left U_O x.property⟩, hx.1, hx.2, hbx⟩
    · intro hf y
      exact hf ⟨y.val, hU_eq ▸ mem_union_right U_M y.property⟩
        (mem_filter.1 y.property).2
    · intro hf z hz; exact hf ⟨z.val, mem_filter.2 ⟨mem_univ _, hz⟩⟩
  have hstep1 : (∑ b : {z : Fin C.len // z ∈ U} → Bool,
      if ((∀ z : {z // z ∈ U}, (z.val < s ∨ t < z.val) → b z = false) ∧ p ∉ Ls ∧ p ∉ Rt) ∧
         (((∃ z : {z // z ∈ U}, s < z.val ∧ z.val < t ∧ b z = true) ∨ p ∈ Rs ∨ p ∈ Lt) ↔
           p ∈ B.image weakProbe) then
        ∏ z : {z : Fin C.len // z ∈ U},
          if b z then (C.stages z.val).hitProb p else (C.stages z.val).missProb p else 0) =
    (∑ bM : {z : Fin C.len // z ∈ U_M} → Bool,
      if ((∃ x, bM x = true) ∨ p ∈ Rs ∨ p ∈ Lt) ↔ p ∈ B.image weakProbe then
        ∏ x : {z : Fin C.len // z ∈ U_M},
          if bM x then (C.stages x.val).hitProb p else 1 - (C.stages x.val).hitProb p else 0) *
    (∑ bO : {z : Fin C.len // z ∈ U_O} → Bool,
      if (∀ y, bO y = false) ∧ p ∉ Ls ∧ p ∉ Rt then
        ∏ y : {z : Fin C.len // z ∈ U_O},
          if bO y then (C.stages y.val).hitProb p else 1 - (C.stages y.val).hitProb p else 0) := by
    simp only [SerialStage.missProb]
    exact (sum_congr rfl fun b _ => @ite_cond_congr _ _ _ _ _ _ _ (propext (hΦ_split b))).trans
      (sum_bool_split_disj hU_eq hU_disj (fun z => (C.stages z).hitProb p)
        (fun bM => ((∃ x, bM x = true) ∨ p ∈ Rs ∨ p ∈ Lt) ↔ p ∈ B.image weakProbe)
        (fun bO => (∀ y, bO y = false) ∧ p ∉ Ls ∧ p ∉ Rt))
  rw [hstep1]; congr 1
  have hprod_QO : (∏ y : {z : Fin C.len // z ∈ U_O}, (1 - (C.stages y.val).hitProb p)) = Q_O := by
    dsimp only [Q_O]; simp only [SerialStage.missProb]
    exact prod_coe_sort U_O (fun z => 1 - (C.stages z).hitProb p)
  by_cases hLR : p ∉ Ls ∧ p ∉ Rt
  · have h1 : (∑ bO : {z : Fin C.len // z ∈ U_O} → Bool,
        if (∀ y, bO y = false) ∧ p ∉ Ls ∧ p ∉ Rt then
          ∏ y : {z : Fin C.len // z ∈ U_O},
            if bO y then (C.stages y.val).hitProb p else 1 - (C.stages y.val).hitProb p else 0) =
        ∑ bO : {z : Fin C.len // z ∈ U_O} → Bool,
          if ∀ y, bO y = false then
            ∏ y : {z : Fin C.len // z ∈ U_O},
              if bO y then (C.stages y.val).hitProb p else 1 - (C.stages y.val).hitProb p else 0 :=
      sum_congr rfl fun bO _ => by
        by_cases hall : ∀ y, bO y = false <;> simp [hall, hLR]
    rw [h1, ite_eq_left_iff.2 fun hc => absurd hLR hc, ← hprod_QO]
    exact sum_bool_prod_none (fun y : {z // z ∈ U_O} => (C.stages y.val).hitProb p)
  · simp [hLR]

/-- Evaluate a single probe column using its middle-segment miss odds. -/
lemma comp_two_break_mid_probe_eval (C : SerialChain (Fin 6)) (h : ℝ) (hh : 0 < h)
    {s t : Fin C.len} (hst : s < t) (B : Finset (Fin 4)) (Ls Rs Lt Rt : Finset (Fin 6))
    (p : Fin 6) :
    let U : Finset (Fin C.len) := (univ.erase s).erase t
    let U_M : Finset (Fin C.len) := univ.filter fun z => s < z ∧ z < t
    let U_O : Finset (Fin C.len) := univ.filter fun z => z < s ∨ t < z
    let Q_M : ℝ := ∏ z ∈ U_M, (C.stages z).missProb p
    let Q_O : ℝ := ∏ z ∈ U_O, (C.stages z).missProb p
    (∑ b : {z : Fin C.len // z ∈ U} → Bool,
      if ((∀ z : {z // z ∈ U}, (z.val < s ∨ t < z.val) → b z = false) ∧ p ∉ Ls ∧ p ∉ Rt) ∧
         (((∃ z : {z // z ∈ U}, s < z.val ∧ z.val < t ∧ b z = true) ∨ p ∈ Rs ∨ p ∈ Lt) ↔
           p ∈ B.image weakProbe) then
        ∏ z : {z : Fin C.len // z ∈ U},
          if b z then (C.stages z.val).hitProb p else (C.stages z.val).missProb p else 0) =
    if p ∉ Ls ∧ p ∉ Rt then
      if p ∈ B.image weakProbe then
        Q_M * Q_O * h *
          ((1 - Q_M) / (Q_M * h) + (if p ∈ Rs ∨ p ∈ Lt then (1 : ℝ) else 0) / h)
      else if p ∉ Rs ∧ p ∉ Lt then Q_M * Q_O else 0
    else 0 := by
  intro U U_M U_O Q_M Q_O
  rw [comp_two_break_mid_probe_split C hst B Ls Rs Lt Rt p]
  have hQM_pos : 0 < Q_M := prod_pos fun z _ => C.missProb_pos z p
  have hprod_QM : (∏ x : {z : Fin C.len // z ∈ U_M}, (1 - (C.stages x.val).hitProb p)) = Q_M := by
    dsimp only [Q_M]; simp only [SerialStage.missProb]
    exact prod_coe_sort U_M (fun z => 1 - (C.stages z).hitProb p)
  by_cases hLR : p ∉ Ls ∧ p ∉ Rt
  · rw [ite_eq_left_iff.2 fun hc => absurd hLR hc, ite_eq_left_iff.2 fun hc => absurd hLR hc]
    by_cases hpB : p ∈ B.image weakProbe
    · simp only [hpB, iff_true, ↓reduceIte]
      by_cases hRL : p ∈ Rs ∨ p ∈ Lt
      · have h1 : (∑ bM : {z : Fin C.len // z ∈ U_M} → Bool,
            if (∃ x, bM x = true) ∨ p ∈ Rs ∨ p ∈ Lt then
              ∏ x : {z : Fin C.len // z ∈ U_M},
                if bM x then (C.stages x.val).hitProb p
                else 1 - (C.stages x.val).hitProb p else 0) =
                  1 := by
          simpa [hRL, bernWeight] using
            sum_bernWeight (fun x : {z // z ∈ U_M} => (C.stages x.val).hitProb p)
        rw [h1, ite_eq_left_iff.2 fun hc => absurd hRL hc, one_mul]
        field_simp [hQM_pos.ne', hh.ne']; ring
      · have hcon : (∑ bM : {z : Fin C.len // z ∈ U_M} → Bool,
            if (∃ x, bM x = true) ∨ p ∈ Rs ∨ p ∈ Lt then
              ∏ x : {z : Fin C.len // z ∈ U_M},
                if bM x then (C.stages x.val).hitProb p
                else 1 - (C.stages x.val).hitProb p else 0) =
          ∑ bM : {z : Fin C.len // z ∈ U_M} → Bool,
            if ∃ x, bM x = true then
              ∏ x : {z : Fin C.len // z ∈ U_M},
                if bM x then (C.stages x.val).hitProb p
                else 1 - (C.stages x.val).hitProb p else 0 :=
          sum_congr rfl fun bM _ => @ite_cond_congr _ _ _ _ _ _ _ (by simp only [hRL, or_false])
        rw [hcon, sum_bool_prod_some, hprod_QM, ite_eq_right_iff.2 fun hc => absurd hc hRL]
        field_simp [hQM_pos.ne', hh.ne']; ring
    · simp only [hpB, iff_false, ↓reduceIte]
      by_cases hRL : p ∉ Rs ∧ p ∉ Lt
      · have hnot : ¬(p ∈ Rs ∨ p ∈ Lt) := by tauto
        have hcon : (∑ bM : {z : Fin C.len // z ∈ U_M} → Bool,
            if ¬((∃ x, bM x = true) ∨ p ∈ Rs ∨ p ∈ Lt) then
              ∏ x : {z : Fin C.len // z ∈ U_M},
                if bM x then (C.stages x.val).hitProb p
                else 1 - (C.stages x.val).hitProb p else 0) =
          ∑ bM : {z : Fin C.len // z ∈ U_M} → Bool,
            if ∀ x, bM x = false then
              ∏ x : {z : Fin C.len // z ∈ U_M},
                if bM x then (C.stages x.val).hitProb p
                else 1 - (C.stages x.val).hitProb p else 0 :=
          sum_congr rfl fun bM _ =>
            @ite_cond_congr _ _ _ _ _ _ _
              (by simp only [hnot, or_false, not_exists, Bool.not_eq_true])
        rw [hcon, sum_bool_prod_none, hprod_QM, ite_eq_left_iff.2 fun hc => absurd hRL hc]
      · have hor : p ∈ Rs ∨ p ∈ Lt := by tauto
        simp [hRL, hor]
  · simp [hLR]

/-- Records with two ordered breaks, no outside hits and exactly the indicated middle hits. -/
def middleRecords (C : SerialChain (Fin 6)) (J : Finset (Fin 6)) :
    Set (Fin C.len → StageOutcome (Fin 6)) :=
  {r | ∃ s t, s < t ∧ (∀ z, (r z).isBroken = decide (z = s ∨ z = t)) ∧ NoFreePairs r ∧
    leftSegHits r s = ∅ ∧ rightSegHits r t = ∅ ∧ midSegHits r s t = J}

private lemma ordered_breaks_unique {m : ℕ} {r : Fin m → StageOutcome (Fin 6)}
    {s t a b : Fin m} (hst : s < t) (hab : a < b)
    (h : ∀ z, (r z).isBroken = decide (z = s ∨ z = t))
    (h' : ∀ z, (r z).isBroken = decide (z = a ∨ z = b)) : s = a ∧ t = b := by
  have h1 : s = a ∨ s = b := by simpa only [true_or, decide_true, eq_comm (a := true),
    decide_eq_true_eq] using (h s).symm.trans (h' s)
  have h2 : t = a ∨ t = b := by simpa only [or_true, decide_true, eq_comm (a := true),
    decide_eq_true_eq] using (h t).symm.trans (h' t)
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> omega

open scoped Classical in
/-- Every admissible record has a unique ordered pair of breaks. -/
lemma sum_twoBreakMidWeight_eq (C : SerialChain (Fin 6)) (B : Finset (Fin 4)) :
    (∑ s, ∑ t, if s < t then twoBreakMidWeight C s t B else 0) =
      ∑ r, if r ∈ middleRecords C (B.image weakProbe) then C.compLayer 2 r else 0 := by
  let P (r : Fin C.len → StageOutcome (Fin 6)) (s t : Fin C.len) :=
    (∀ z, (r z).isBroken = decide (z = s ∨ z = t)) ∧ NoFreePairs r ∧
      leftSegHits r s = ∅ ∧ rightSegHits r t = ∅ ∧ midSegHits r s t = B.image weakProbe
  have he (s t) : (if s < t then twoBreakMidWeight C s t B else 0) =
      ∑ r, if s < t ∧ P r s t then C.compLayer 2 r else 0 := by
    by_cases hst : s < t <;> simp only [hst, ↓reduceIte, true_and, false_and, sum_const_zero,
      twoBreakMidWeight, P]
  simp_rw [he]
  rw [sum_congr rfl fun s _ => sum_comm, sum_comm]
  refine sum_congr rfl fun r _ => ?_
  by_cases hr : r ∈ middleRecords C (B.image weakProbe)
  · rw [ite_eq_left hr]
    obtain ⟨s, t, hst, hp⟩ := hr
    rw [sum_eq_single_of_mem s (mem_univ _)]
    · rw [sum_eq_single_of_mem t (mem_univ _)]
      · exact ite_eq_left ⟨hst, hp⟩
      · intro b _ hb
        exact ite_eq_right fun h => hb (ordered_breaks_unique h.1 hst h.2.1 hp.1).2
    · intro a _ ha
      exact sum_eq_zero fun b _ => ite_eq_right fun h =>
        ha (ordered_breaks_unique h.1 hst h.2.1 hp.1).1
  · rw [ite_eq_right hr]
    exact sum_eq_zero fun s _ => sum_eq_zero fun t _ =>
      ite_eq_right fun h => hr ⟨s, t, h.1, h.2⟩

end Percolation.BondChain
