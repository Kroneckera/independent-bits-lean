/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Screens.Multiplier

/-!
# Single-break allowance sums

See `GUIDE.md` §10. Factoring the sum over records gives the two intact products and a
local break ratio. The empty weak hit sets determine the normalizing mass for any screen
permission.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.Screens

open scoped Classical in
/-- Unnormalized single-break comparison allowance sum at break `s`. -/
noncomputable def oneBreakAllowSum (C : SerialChain (Fin 6)) (s : Fin C.len)
    (L R : Finset (Fin 6)) : ℝ :=
  ∑ r : Fin C.len → StageOutcome (Fin 6),
    if (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r ∧
       leftSegHits r s ⊆ L ∧ rightSegHits r s ⊆ R then
      C.compLayer 1 r
    else 0

private theorem oneBreakAllowSum_term (C : SerialChain (Fin 6)) (s : Fin C.len)
    (L R : Finset (Fin 6)) (r : Fin C.len → StageOutcome (Fin 6)) :
    let sf : Fin C.len → StageOutcome (Fin 6) → ℝ := fun z o =>
      if z < s then
        match o with
        | .intact H => if H ⊆ L then (C.stages z).compIntactWeight (.intact H) else 0
        | .broken _ _ _ => 0
      else if z = s then
        match o with
        | .broken Ls Rs none =>
            if Ls ⊆ L ∧ Rs ⊆ R then (C.stages z).compBreakWeight (.broken Ls Rs none) else 0
        | _ => 0
      else
        match o with
        | .intact H => if H ⊆ R then (C.stages z).compIntactWeight (.intact H) else 0
        | .broken _ _ _ => 0
    (open scoped Classical in
      if (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r ∧
          leftSegHits r s ⊆ L ∧ rightSegHits r s ⊆ R then C.compLayer 1 r else 0) =
      ∏ z : Fin C.len, sf z (r z) := by
  classical
  intro sf
  split_ifs with hcond
  · obtain ⟨hbrk, hfp, hLsub, hRsub⟩ := hcond
    have hcard : (Finset.univ.filter fun z => (r z).isBroken = true).card = 1 := by
      have hfilt : (Finset.univ.filter fun z => (r z).isBroken = true) = {s} := by
        ext z; simp [hbrk]
      rw [hfilt, Finset.card_singleton]
    simp only [SerialChain.compLayer, hcard, ↓reduceIte]
    refine Finset.prod_congr rfl fun z _ => ?_
    dsimp only [sf]
    rcases lt_trichotomy z s with hzs | heq | hsz
    · have hnb : (r z).isBroken = false := by simp [hbrk z, hzs.ne]
      cases hrz : r z with
      | broken _ _ _ => simp [hrz, StageOutcome.isBroken] at hnb
      | intact H =>
        have hH : H ⊆ L := fun i hi => hLsub (by
          simp only [leftSegHits, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inl ⟨z, hzs, by simp [hrz, hi]⟩)
        simp [hzs, hH, StageOutcome.isBroken]
    · subst heq
      have hb : (r z).isBroken = true := by simp [hbrk z]
      cases hrs : r z with
      | intact _ => simp [hrs, StageOutcome.isBroken] at hb
      | broken Ls Rs fp =>
        cases fp with
        | some _ => have := hfp z; simp [hrs] at this
        | none =>
          have hLs : Ls ⊆ L := fun i hi => hLsub (by
            simp only [leftSegHits, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inr (by simp [hrs, hi]))
          have hRs : Rs ⊆ R := fun i hi => hRsub (by
            simp only [rightSegHits, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inr (by simp [hrs, hi]))
          simp [hLs, hRs, StageOutcome.isBroken]
    · have hnb : (r z).isBroken = false := by simp [hbrk z, hsz.ne']
      have hnlt : ¬z < s := not_lt_of_gt hsz
      have hne : z ≠ s := hsz.ne'
      cases hrz : r z with
      | broken _ _ _ => simp [hrz, StageOutcome.isBroken] at hnb
      | intact H =>
        have hH : H ⊆ R := fun i hi => hRsub (by
          simp only [rightSegHits, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inl ⟨z, hsz, by simp [hrz, hi]⟩)
        simp [hnlt, hne, hH, StageOutcome.isBroken]
  · symm
    refine Finset.prod_eq_zero_iff.2 ?_
    by_contra hnz
    push Not at hnz
    refine hcond ⟨?_, ?_, ?_, ?_⟩
    · intro z
      have hne := hnz z (Finset.mem_univ z)
      dsimp only [sf] at hne
      rcases lt_trichotomy z s with hzs | heq | hsz
      · simp only [hzs, ↓reduceIte] at hne
        cases hrz : r z with
        | intact _ => simp [StageOutcome.isBroken, hzs.ne]
        | broken _ _ _ => simp [hrz] at hne
      · subst heq
        simp only [lt_irrefl, ↓reduceIte] at hne
        cases hrs : r z with
        | intact _ => simp [hrs] at hne
        | broken _ _ _ => simp [StageOutcome.isBroken]
      · simp only [not_lt_of_gt hsz, hsz.ne', ↓reduceIte] at hne
        cases hrz : r z with
        | intact _ => simp [StageOutcome.isBroken, hsz.ne']
        | broken _ _ _ => simp [hrz] at hne
    · intro z
      have hne := hnz z (Finset.mem_univ z)
      dsimp only [sf] at hne
      rcases lt_trichotomy z s with hzs | heq | hsz
      · simp only [hzs, ↓reduceIte] at hne
        cases hrz : r z with
        | intact _ => trivial
        | broken _ _ _ => simp [hrz] at hne
      · subst heq
        simp only [lt_irrefl, ↓reduceIte] at hne
        cases hrs : r z with
        | intact _ => simp [hrs] at hne
        | broken _ _ fp => cases fp with
          | none => trivial
          | some _ => simp [hrs] at hne
      · simp only [not_lt_of_gt hsz, hsz.ne', ↓reduceIte] at hne
        cases hrz : r z with
        | intact _ => trivial
        | broken _ _ _ => simp [hrz] at hne
    · intro i hi
      simp only [leftSegHits, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi with ⟨z, hzs, hz⟩ | hs'
      · have hne := hnz z (Finset.mem_univ z)
        dsimp only [sf] at hne
        simp only [hzs, ↓reduceIte] at hne
        cases hrz : r z with
        | broken _ _ _ => simp [hrz] at hz
        | intact H =>
          rw [hrz] at hz hne
          have hH : H ⊆ L := by by_contra h; simp [h] at hne
          exact hH hz
      · have hne := hnz s (Finset.mem_univ s)
        dsimp only [sf] at hne
        simp only [lt_irrefl, ↓reduceIte] at hne
        cases hrs : r s with
        | intact _ => simp [hrs] at hs'
        | broken Ls Rs fp =>
          cases fp with
          | some _ => simp [hrs] at hne
          | none =>
            rw [hrs] at hs' hne
            have hLR : Ls ⊆ L ∧ Rs ⊆ R := by by_contra h; simp [h] at hne
            exact hLR.1 hs'
    · intro i hi
      simp only [rightSegHits, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi with ⟨z, hsz, hz⟩ | hs'
      · have hne := hnz z (Finset.mem_univ z)
        dsimp only [sf] at hne
        simp only [not_lt_of_gt hsz, hsz.ne', ↓reduceIte] at hne
        cases hrz : r z with
        | broken _ _ _ => simp [hrz] at hz
        | intact H =>
          rw [hrz] at hz hne
          have hH : H ⊆ R := by by_contra h; simp [h] at hne
          exact hH hz
      · have hne := hnz s (Finset.mem_univ s)
        dsimp only [sf] at hne
        simp only [lt_irrefl, ↓reduceIte] at hne
        cases hrs : r s with
        | intact _ => simp [hrs] at hs'
        | broken Ls Rs fp =>
          cases fp with
          | some _ => simp [hrs] at hne
          | none =>
            rw [hrs] at hs' hne
            have hLR : Ls ⊆ L ∧ Rs ⊆ R := by by_contra h; simp [h] at hne
            exact hLR.2 hs'

/-- The single-break allowance factors into its reference mass and the normalized allowance. -/
theorem oneBreakAllowSum_eq (C : SerialChain (Fin 6)) {s : Fin C.len}
    (hs : 0 < (C.stages s).breakNoHitsProb) (L R : Finset (Fin 6)) :
    oneBreakAllowSum C s L R =
      C.aStar * (C.stages s).alpha * C.singleBreakAllowance s L R := by
  classical
  let sf : Fin C.len → StageOutcome (Fin 6) → ℝ := fun z o =>
    if z < s then
      match o with
      | .intact H => if H ⊆ L then (C.stages z).compIntactWeight (.intact H) else 0
      | .broken _ _ _ => 0
    else if z = s then
      match o with
      | .broken Ls Rs none =>
          if Ls ⊆ L ∧ Rs ⊆ R then (C.stages z).compBreakWeight (.broken Ls Rs none) else 0
      | _ => 0
    else
      match o with
      | .intact H => if H ⊆ R then (C.stages z).compIntactWeight (.intact H) else 0
      | .broken _ _ _ => 0
  have hsum_z : ∀ z : Fin C.len, ∑ o : StageOutcome (Fin 6), sf z o =
      if z < s then (C.stages z).allMissProd * ∏ i ∈ L, ((C.stages z).missProb i)⁻¹
      else if z = s then (C.stages z).allMissProd * (C.stages z).alpha * C.localBreakRatio s L R
      else (C.stages z).allMissProd * ∏ i ∈ R, ((C.stages z).missProb i)⁻¹ := by
    intro z
    rcases lt_trichotomy z s with hz | rfl | hz
    · simp only [sf, hz, ↓reduceIte]
      refine (sum_congr rfl ?_).trans (C.sum_stageOutcome_intact_subset z L)
      rintro (H | ⟨X, Y, _ | p⟩) _ <;> rfl
    · simp only [sf, lt_irrefl, ↓reduceIte]
      refine (sum_congr rfl ?_).trans (C.sum_stageOutcome_broken_subset z L R hs)
      rintro (H | ⟨X, Y, _ | p⟩) _ <;> rfl
    · simp only [sf, not_lt_of_gt hz, hz.ne', ↓reduceIte]
      refine (sum_congr rfl ?_).trans (C.sum_stageOutcome_intact_subset z R)
      rintro (H | ⟨X, Y, _ | p⟩) _ <;> rfl
  rw [oneBreakAllowSum, Finset.sum_congr rfl fun r _ => oneBreakAllowSum_term C s L R r]
  change (∑ r : Fin C.len → StageOutcome (Fin 6), ∏ z : Fin C.len, sf z (r z)) = _
  rw [← Fintype.prod_sum]
  simp_rw [hsum_z]
  have hpart : (Finset.univ : Finset (Fin C.len)) =
      Finset.univ.filter (· < s) ∪ ({s} ∪ Finset.univ.filter (s < ·)) := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
      true_and, true_iff]
    rcases lt_trichotomy z s with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  have hd1 : Disjoint (Finset.univ.filter (· < s)) ({s} ∪ Finset.univ.filter (s < ·)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton] at hz1 hz2
    rcases hz2 with rfl | hgt
    · exact lt_irrefl _ hz1
    · exact lt_asymm hz1 hgt
  have hd2 : Disjoint ({s} : Finset (Fin C.len)) (Finset.univ.filter (s < ·)) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_filter]
    exact fun h => lt_irrefl _ h.2
  have hprodA : C.aStar =
      (∏ z ∈ Finset.univ.filter (· < s), (C.stages z).allMissProd) *
      (C.stages s).allMissProd *
      (∏ z ∈ Finset.univ.filter (s < ·), (C.stages z).allMissProd) := by
    rw [SerialChain.aStar]
    conv_lhs => rw [hpart]
    rw [Finset.prod_union hd1, Finset.prod_union hd2, Finset.prod_singleton]
    ring
  conv_lhs => rw [hpart]
  rw [Finset.prod_union hd1, Finset.prod_union hd2, Finset.prod_singleton]
  have hlt_p :
      (∏ z ∈ Finset.univ.filter (· < s),
        if z < s then (C.stages z).allMissProd * ∏ i ∈ L, ((C.stages z).missProb i)⁻¹
        else if z = s then (C.stages z).allMissProd * (C.stages z).alpha * C.localBreakRatio s L R
        else (C.stages z).allMissProd * ∏ i ∈ R, ((C.stages z).missProb i)⁻¹) =
      (∏ z ∈ Finset.univ.filter (· < s), (C.stages z).allMissProd) *
        ∏ z ∈ Finset.univ.filter (· < s), ∏ i ∈ L, ((C.stages z).missProb i)⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun z hz => by simp [(Finset.mem_filter.1 hz).2]
  have hgt_p :
      (∏ z ∈ Finset.univ.filter (s < ·),
        if z < s then (C.stages z).allMissProd * ∏ i ∈ L, ((C.stages z).missProb i)⁻¹
        else if z = s then (C.stages z).allMissProd * (C.stages z).alpha * C.localBreakRatio s L R
        else (C.stages z).allMissProd * ∏ i ∈ R, ((C.stages z).missProb i)⁻¹) =
      (∏ z ∈ Finset.univ.filter (s < ·), (C.stages z).allMissProd) *
        ∏ z ∈ Finset.univ.filter (s < ·), ∏ i ∈ R, ((C.stages z).missProb i)⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun z hz => ?_
    have hsz : s < z := (Finset.mem_filter.1 hz).2
    simp [not_lt_of_gt hsz, hsz.ne']
  rw [hlt_p, hgt_p, hprodA, SerialChain.singleBreakAllowance]
  simp only [lt_irrefl, ↓reduceIte]
  ring

open scoped Classical in
/-- Exact single-break comparison weight `numW` matching `comp_one_break_count_rule`. -/
noncomputable def oneBreakNumW (C : SerialChain (Fin 6)) (s : Fin C.len) (side : Bool)
    (T : Finset (Fin 2)) (L R : Finset (Fin 4)) : ℝ :=
  ∑ r : Fin C.len → StageOutcome (Fin 6),
    if (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r ∧
       (∀ i : Fin 4, weakProbe i ∈ leftSegHits r s ↔ i ∈ L) ∧
       (∀ i : Fin 4, weakProbe i ∈ rightSegHits r s ↔ i ∈ R) ∧
       (∀ sc : Fin 2,
         if side then screenProbe sc ∉ leftSegHits r s ∧
             (sc ∉ T → screenProbe sc ∉ rightSegHits r s)
         else screenProbe sc ∉ rightSegHits r s ∧
             (sc ∉ T → screenProbe sc ∉ leftSegHits r s)) then
      C.compLayer 1 r
    else 0

/-- With no weak hits the permission multiplier gives the relative mass. -/
theorem oneBreakNumW_empty_eq_allow (C : SerialChain (Fin 6)) {s : Fin C.len}
    (hs : 0 < (C.stages s).breakNoHitsProb) (side : Bool) (T : Finset (Fin 2)) :
    oneBreakNumW C s side T ∅ ∅ =
      C.aStar * (C.stages s).alpha *
        (if side then screenMultR C s T else screenMultL C s T) := by
  classical
  have hcond : ∀ r : Fin C.len → StageOutcome (Fin 6),
      ((∀ i : Fin 4, weakProbe i ∈ leftSegHits r s ↔ i ∈ (∅ : Finset (Fin 4))) ∧
        (∀ i : Fin 4, weakProbe i ∈ rightSegHits r s ↔ i ∈ (∅ : Finset (Fin 4))) ∧
        (∀ sc : Fin 2,
          if side then screenProbe sc ∉ leftSegHits r s ∧
              (sc ∉ T → screenProbe sc ∉ rightSegHits r s)
          else screenProbe sc ∉ rightSegHits r s ∧
              (sc ∉ T → screenProbe sc ∉ leftSegHits r s))) ↔
      (if side then leftSegHits r s ⊆ ∅ ∧ rightSegHits r s ⊆ T.image screenProbe
        else leftSegHits r s ⊆ T.image screenProbe ∧ rightSegHits r s ⊆ ∅) := by
    intro r
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty, iff_false,
        Finset.subset_empty]
      constructor
      · rintro ⟨hL, hR, hsc⟩
        refine ⟨fun p hp => ?_, Finset.eq_empty_iff_forall_notMem.2 fun p hp => ?_⟩
        · rcases probe_eq_weak_or_screen p with ⟨i, rfl⟩ | ⟨sc, rfl⟩
          · exact absurd hp (hL i)
          · refine Finset.mem_image_of_mem _ ?_
            by_contra hnot
            exact (hsc sc).2 hnot hp
        · rcases probe_eq_weak_or_screen p with ⟨i, rfl⟩ | ⟨sc, rfl⟩
          · exact hR i hp
          · exact (hsc sc).1 hp
      · rintro ⟨hL, hR⟩
        refine ⟨fun i hi => ?_, fun i hi => by rw [hR] at hi; simp at hi,
          fun sc => ⟨?_, fun hT hi => ?_⟩⟩
        · obtain ⟨sc, _, hsc⟩ := Finset.mem_image.1 (hL hi)
          exact weakProbe_ne_screenProbe i sc hsc.symm
        · rw [hR]; simp
        · obtain ⟨sc', hsc'T, hsc'⟩ := Finset.mem_image.1 (hL hi)
          exact hT (screenProbe_injective hsc' ▸ hsc'T)
    · simp only [↓reduceIte, Finset.notMem_empty, iff_false, Finset.subset_empty]
      constructor
      · rintro ⟨hL, hR, hsc⟩
        refine ⟨Finset.eq_empty_iff_forall_notMem.2 fun p hp => ?_, fun p hp => ?_⟩
        · rcases probe_eq_weak_or_screen p with ⟨i, rfl⟩ | ⟨sc, rfl⟩
          · exact hL i hp
          · exact (hsc sc).1 hp
        · rcases probe_eq_weak_or_screen p with ⟨i, rfl⟩ | ⟨sc, rfl⟩
          · exact absurd hp (hR i)
          · refine Finset.mem_image_of_mem _ ?_
            by_contra hnot
            exact (hsc sc).2 hnot hp
      · rintro ⟨hL, hR⟩
        refine ⟨fun i hi => by rw [hL] at hi; simp at hi, fun i hi => ?_,
          fun sc => ⟨?_, fun hT hi => ?_⟩⟩
        · obtain ⟨sc, _, hsc⟩ := Finset.mem_image.1 (hR hi)
          exact weakProbe_ne_screenProbe i sc hsc.symm
        · rw [hL]; simp
        · obtain ⟨sc', hsc'T, hsc'⟩ := Finset.mem_image.1 (hR hi)
          exact hT (screenProbe_injective hsc' ▸ hsc'T)
  cases side
  · have heq :
        oneBreakNumW C s false T ∅ ∅ = oneBreakAllowSum C s (T.image screenProbe) ∅ := by
      unfold oneBreakNumW oneBreakAllowSum
      refine Finset.sum_congr rfl fun r _ => ?_
      have h := hcond r
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases h1 : (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r
      · by_cases h2 : leftSegHits r s ⊆ T.image screenProbe ∧ rightSegHits r s ⊆ ∅
        · rw [ite_eq_left ⟨h1.1, h1.2, h.2 h2⟩, ite_eq_left ⟨h1.1, h1.2, h2⟩]
        · rw [ite_eq_right (fun hx => h2 (h.1 hx.2.2)), ite_eq_right (fun hx => h2 hx.2.2)]
      · rw [ite_eq_right (fun hx => h1 ⟨hx.1, hx.2.1⟩),
          ite_eq_right (fun hx => h1 ⟨hx.1, hx.2.1⟩)]
    rw [heq, oneBreakAllowSum_eq C hs]
    rfl
  · have heq :
        oneBreakNumW C s true T ∅ ∅ = oneBreakAllowSum C s ∅ (T.image screenProbe) := by
      unfold oneBreakNumW oneBreakAllowSum
      refine Finset.sum_congr rfl fun r _ => ?_
      have h := hcond r
      simp only [↓reduceIte] at h
      by_cases h1 : (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r
      · by_cases h2 : leftSegHits r s ⊆ ∅ ∧ rightSegHits r s ⊆ T.image screenProbe
        · rw [ite_eq_left ⟨h1.1, h1.2, h.2 h2⟩, ite_eq_left ⟨h1.1, h1.2, h2⟩]
        · rw [ite_eq_right (fun hx => h2 (h.1 hx.2.2)), ite_eq_right (fun hx => h2 hx.2.2)]
      · rw [ite_eq_right (fun hx => h1 ⟨hx.1, hx.2.1⟩),
          ite_eq_right (fun hx => h1 ⟨hx.1, hx.2.1⟩)]
    rw [heq, oneBreakAllowSum_eq C hs]
    rfl

end Percolation.BondChain.Screens
