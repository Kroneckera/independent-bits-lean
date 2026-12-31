/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Screens.Reflection

/-!
# Inclusion-exclusion on the weak exterior

See `GUIDE.md` §10. Möbius inversion selects the exact exterior hit set. Adding the
primed arm permits a hit of the distinguished weak probe on the other segment. Reflection
gives the two identities for the second arm.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.Screens

/-- Möbius inversion on subsets expresses exact equality using containment indicators. -/
theorem finset_eq_indicator_ie {ι : Type*} [DecidableEq ι] (A A₀ : Finset ι) :
    (if A = A₀ then (1 : ℝ) else 0) =
      ∑ A' ∈ A₀.powerset,
        (-1 : ℝ) ^ (A₀.card - A'.card) * (if A ⊆ A' then 1 else 0) := by
  by_cases hsub : A ⊆ A₀
  · have hfilt :
        (∑ A' ∈ A₀.powerset,
          (-1 : ℝ) ^ (A₀.card - A'.card) * (if A ⊆ A' then 1 else 0)) =
        ∑ D ∈ (A₀ \ A).powerset, (-1 : ℝ) ^ D.card := by
      simp only [mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun A' _ => A₀ \ A') ?_ ?_ ?_ ?_
      · intro A' hA'
        simp only [Finset.mem_filter, Finset.mem_powerset] at hA' ⊢
        intro x hx
        rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨hx.1, fun hxA => hx.2 (hA'.2 hxA)⟩
      · intro A₁ hA₁ A₂ hA₂ heq
        simp only [Finset.mem_filter, Finset.mem_powerset] at hA₁ hA₂
        rw [← Finset.sdiff_sdiff_eq_self hA₁.1, ← Finset.sdiff_sdiff_eq_self hA₂.1, heq]
      · intro D hD
        rw [Finset.mem_powerset] at hD
        refine ⟨A₀ \ D, ?_, Finset.sdiff_sdiff_eq_self (hD.trans Finset.sdiff_subset)⟩
        simp only [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.sdiff_subset, fun x hx =>
          Finset.mem_sdiff.2 ⟨hsub hx, fun hxD => ?_⟩⟩
        exact (Finset.mem_sdiff.1 (hD hxD)).2 hx
      · intro A' hA'
        simp only [Finset.mem_filter, Finset.mem_powerset] at hA'
        rw [Finset.card_sdiff_of_subset hA'.1]
    rw [hfilt]
    have hbinom : (∑ D ∈ (A₀ \ A).powerset, (-1 : ℝ) ^ D.card) =
        ∏ _i ∈ A₀ \ A, ((-1 : ℝ) + (1 : ℝ)) := by
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun D _ => ?_
      simp [Finset.prod_const]
    rw [hbinom]
    by_cases heq : A = A₀
    · subst heq; simp
    · have hne : (A₀ \ A).Nonempty := Finset.sdiff_nonempty.2 fun h => heq (hsub.antisymm h)
      obtain ⟨x, hx⟩ := hne
      rw [ite_eq_right heq, Finset.prod_eq_zero hx (by norm_num)]
  · have hne : A ≠ A₀ := fun h => hsub (h ▸ Finset.Subset.refl A)
    rw [ite_eq_right hne]
    symm
    refine Finset.sum_eq_zero fun A' hA' => ?_
    have hnot : ¬(A ⊆ A') := fun h => hsub (h.trans (Finset.mem_powerset.1 hA'))
    simp [hnot]

/-- Invert the exterior permission to prescribe the exact weak set on the left. -/
theorem armL_ie_empty (C : SerialChain (Fin 6)) (h : ℝ)
    {s : Fin C.len} (hs : 0 < (C.stages s).breakNoHitsProb)
    (B : Finset (Fin 4)) (T : Finset (Fin 2)) :
    armLComp C h s B T none =
      (∑ L' ∈ (B.image weakProbe).powerset,
        (-1 : ℝ) ^ (B.card - L'.card) * C.singleBreakAllowance s L' (T.image screenProbe)) /
        h ^ B.card := by
  classical
  have hα : 0 < (C.stages s).alpha := div_pos hs (C.allMissProd_pos s)
  have hAα : 0 < C.aStar * (C.stages s).alpha := mul_pos C.aStar_pos hα
  have hcardB : (B.image weakProbe).card = B.card :=
    Finset.card_image_of_injective B weakProbe_injective
  have hnum : oneBreakNumW C s true T B ∅ =
      ∑ L' ∈ (B.image weakProbe).powerset,
        (-1 : ℝ) ^ (B.card - L'.card) * oneBreakAllowSum C s L' (T.image screenProbe) := by
    unfold oneBreakNumW oneBreakAllowSum
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [↓reduceIte]
    by_cases hbase : (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r
    · have hR_iff :
          ((∀ i : Fin 4, weakProbe i ∈ rightSegHits r s ↔ i ∈ (∅ : Finset (Fin 4))) ∧
          (∀ sc : Fin 2, sc ∉ T → screenProbe sc ∉ rightSegHits r s)) ↔
          rightSegHits r s ⊆ T.image screenProbe := by
        simp only [Finset.notMem_empty, iff_false]
        constructor
        · rintro ⟨hW, hS⟩ p hp
          rcases probe_eq_weak_or_screen p with ⟨i, rfl⟩ | ⟨sc, rfl⟩
          · exact absurd hp (hW i)
          · refine Finset.mem_image_of_mem _ ?_
            by_contra hnot; exact hS sc hnot hp
        · intro hsub
          refine ⟨fun i hi => ?_, fun sc hT hi => ?_⟩
          · obtain ⟨sc, _, hsc⟩ := Finset.mem_image.1 (hsub hi)
            exact weakProbe_ne_screenProbe i sc hsc.symm
          · obtain ⟨sc', hsc'T, hsc'⟩ := Finset.mem_image.1 (hsub hi)
            exact hT (screenProbe_injective hsc' ▸ hsc'T)
      have hL_iff : ((∀ i : Fin 4, weakProbe i ∈ leftSegHits r s ↔ i ∈ B) ∧
          (∀ sc : Fin 2, screenProbe sc ∉ leftSegHits r s)) ↔
          leftSegHits r s = B.image weakProbe := by
        constructor
        · rintro ⟨hW, hS⟩
          ext p
          rcases probe_eq_weak_or_screen p with ⟨i, rfl⟩ | ⟨sc, rfl⟩
          · simp [hW i, weakProbe_injective.eq_iff]
          · simp only [hS sc, false_iff, Finset.mem_image]
            rintro ⟨i, _, h⟩; exact weakProbe_ne_screenProbe i sc h
        · intro heq
          rw [heq]
          refine ⟨fun i => ?_, fun sc h => ?_⟩
          · simp [weakProbe_injective.eq_iff]
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h
            exact weakProbe_ne_screenProbe i sc hi
      by_cases hR : rightSegHits r s ⊆ T.image screenProbe
      · have hfull : ((∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r ∧
            (∀ i : Fin 4, weakProbe i ∈ leftSegHits r s ↔ i ∈ B) ∧
            (∀ i : Fin 4, weakProbe i ∈ rightSegHits r s ↔ i ∈ (∅ : Finset (Fin 4))) ∧
            (∀ sc : Fin 2, screenProbe sc ∉ leftSegHits r s ∧
              (sc ∉ T → screenProbe sc ∉ rightSegHits r s))) ↔
            leftSegHits r s = B.image weakProbe := by
          have hR' := hR_iff.2 hR
          constructor
          · intro hx
            exact hL_iff.1 ⟨hx.2.2.1, fun sc => (hx.2.2.2.2 sc).1⟩
          · intro hL
            have hL' := hL_iff.2 hL
            exact ⟨hbase.1, hbase.2, hL'.1, hR'.1, fun sc => ⟨hL'.2 sc, hR'.2 sc⟩⟩
        have hie := finset_eq_indicator_ie (leftSegHits r s) (B.image weakProbe)
        rw [hcardB] at hie
        calc (if (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r ∧
                (∀ i : Fin 4, weakProbe i ∈ leftSegHits r s ↔ i ∈ B) ∧
                (∀ i : Fin 4,
                  weakProbe i ∈ rightSegHits r s ↔ i ∈ (∅ : Finset (Fin 4))) ∧
                (∀ sc : Fin 2, screenProbe sc ∉ leftSegHits r s ∧
                  (sc ∉ T → screenProbe sc ∉ rightSegHits r s)) then C.compLayer 1 r else 0)
            = (if leftSegHits r s = B.image weakProbe then (1 : ℝ) else 0) * C.compLayer 1 r := by
              by_cases hL : leftSegHits r s = B.image weakProbe
              · rw [ite_eq_left (hfull.2 hL), ite_eq_left hL, one_mul]
              · rw [ite_eq_right (mt hfull.1 hL), ite_eq_right hL, zero_mul]
          _ = ∑ L' ∈ (B.image weakProbe).powerset,
                (-1 : ℝ) ^ (B.card - L'.card) *
                  if (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r ∧
                      leftSegHits r s ⊆ L' ∧ rightSegHits r s ⊆ T.image screenProbe then
                    C.compLayer 1 r else 0 := by
              rw [hie, Finset.sum_mul]
              refine Finset.sum_congr rfl fun L' _ => ?_
              by_cases hsub : leftSegHits r s ⊆ L'
              · rw [ite_eq_left hsub, ite_eq_left ⟨hbase.1, hbase.2, hsub, hR⟩]; ring
              · rw [ite_eq_right hsub, ite_eq_right (fun hx => hsub hx.2.2.1)]; ring
      · rw [ite_eq_right (fun hx => hR (hR_iff.1 ⟨hx.2.2.2.1, fun sc => (hx.2.2.2.2 sc).2⟩))]
        symm
        refine Finset.sum_eq_zero fun L' _ => ?_
        rw [ite_eq_right (fun hx => hR hx.2.2.2), mul_zero]
    · rw [ite_eq_right (fun hx => hbase ⟨hx.1, hx.2.1⟩)]
      symm
      refine Finset.sum_eq_zero fun L' _ => ?_
      rw [ite_eq_right (fun hx => hbase ⟨hx.1, hx.2.1⟩), mul_zero]
  simp only [armLComp, hnum, oneBreakAllowSum_eq C hs]
  have hpull : (∑ L' ∈ (B.image weakProbe).powerset,
        (-1 : ℝ) ^ (B.card - L'.card) *
          (C.aStar * (C.stages s).alpha * C.singleBreakAllowance s L' (T.image screenProbe))) =
      (C.aStar * (C.stages s).alpha) *
        ∑ L' ∈ (B.image weakProbe).powerset,
          (-1 : ℝ) ^ (B.card - L'.card) * C.singleBreakAllowance s L' (T.image screenProbe) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L' _ => by ring
  rw [hpull, mul_div_mul_left _ _ hAα.ne']

/-- Adding the primed arm allows the distinguished probe on the right. -/
theorem armL_ie_add_prime (C : SerialChain (Fin 6)) {h : ℝ} (hh : 0 < h)
    {s : Fin C.len} (hs : 0 < (C.stages s).breakNoHitsProb)
    (j : Fin 4) (B : Finset (Fin 4)) (T : Finset (Fin 2)) :
    armLComp C h s B T none + h * armLComp C h s B T (some j) =
      (∑ L' ∈ (B.image weakProbe).powerset,
        (-1 : ℝ) ^ (B.card - L'.card) *
          C.singleBreakAllowance s L' (insert (weakProbe j) (T.image screenProbe))) /
        h ^ B.card := by
  classical
  have hα : 0 < (C.stages s).alpha := div_pos hs (C.allMissProd_pos s)
  have hAα : 0 < C.aStar * (C.stages s).alpha := mul_pos C.aStar_pos hα
  have hcardB : (B.image weakProbe).card = B.card :=
    Finset.card_image_of_injective B weakProbe_injective
  have hsum_num : oneBreakNumW C s true T B ∅ + oneBreakNumW C s true T B {j} =
      ∑ L' ∈ (B.image weakProbe).powerset,
        (-1 : ℝ) ^ (B.card - L'.card) *
          oneBreakAllowSum C s L' (insert (weakProbe j) (T.image screenProbe)) := by
    unfold oneBreakNumW oneBreakAllowSum
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [↓reduceIte]
    by_cases hbase : (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r
    · have hL_iff : ((∀ i : Fin 4, weakProbe i ∈ leftSegHits r s ↔ i ∈ B) ∧
          (∀ sc : Fin 2, screenProbe sc ∉ leftSegHits r s)) ↔
          leftSegHits r s = B.image weakProbe := by
        constructor
        · rintro ⟨hW, hS⟩
          ext p
          rcases probe_eq_weak_or_screen p with ⟨i, rfl⟩ | ⟨sc, rfl⟩
          · simp [hW i, weakProbe_injective.eq_iff]
          · simp only [hS sc, false_iff, Finset.mem_image]
            rintro ⟨i, _, h⟩; exact weakProbe_ne_screenProbe i sc h
        · intro heq
          rw [heq]
          refine ⟨fun i => ?_, fun sc h => ?_⟩
          · simp [weakProbe_injective.eq_iff]
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h
            exact weakProbe_ne_screenProbe i sc hi
      have hR_iff :
          (((∀ i : Fin 4, weakProbe i ∈ rightSegHits r s ↔ i ∈ (∅ : Finset (Fin 4))) ∨
            (∀ i : Fin 4, weakProbe i ∈ rightSegHits r s ↔ i ∈ ({j} : Finset (Fin 4)))) ∧
            (∀ sc : Fin 2, sc ∉ T → screenProbe sc ∉ rightSegHits r s)) ↔
          rightSegHits r s ⊆ insert (weakProbe j) (T.image screenProbe) := by
        simp only [Finset.notMem_empty, iff_false, Finset.mem_singleton]
        constructor
        · rintro ⟨hW | hW, hS⟩ p hp
          · rcases probe_eq_weak_or_screen p with ⟨i, rfl⟩ | ⟨sc, rfl⟩
            · exact absurd hp (hW i)
            · refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ?_)
              by_contra hnot; exact hS sc hnot hp
          · rcases probe_eq_weak_or_screen p with ⟨i, rfl⟩ | ⟨sc, rfl⟩
            · rw [(hW i).1 hp]; exact Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ?_)
              by_contra hnot; exact hS sc hnot hp
        · intro hsub
          refine ⟨?_, fun sc hT hi => ?_⟩
          · by_cases hj_in : weakProbe j ∈ rightSegHits r s
            · right
              intro i
              refine ⟨fun hi => ?_, fun hij => hij ▸ hj_in⟩
              rcases Finset.mem_insert.1 (hsub hi) with h | h
              · exact weakProbe_injective h
              · obtain ⟨sc, _, hsc⟩ := Finset.mem_image.1 h
                exact absurd hsc.symm (weakProbe_ne_screenProbe i sc)
            · left
              intro i hi
              rcases Finset.mem_insert.1 (hsub hi) with h | h
              · exact hj_in (h ▸ hi)
              · obtain ⟨sc, _, hsc⟩ := Finset.mem_image.1 h
                exact weakProbe_ne_screenProbe i sc hsc.symm
          · rcases Finset.mem_insert.1 (hsub hi) with h | h
            · exact weakProbe_ne_screenProbe j sc h.symm
            · obtain ⟨sc', hsc'T, hsc'⟩ := Finset.mem_image.1 h
              exact hT (screenProbe_injective hsc' ▸ hsc'T)
      by_cases hR : rightSegHits r s ⊆ insert (weakProbe j) (T.image screenProbe)
      · have hdisj :
            ¬((∀ i : Fin 4,
                weakProbe i ∈ rightSegHits r s ↔ i ∈ (∅ : Finset (Fin 4))) ∧
            (∀ i : Fin 4,
              weakProbe i ∈ rightSegHits r s ↔ i ∈ ({j} : Finset (Fin 4)))) := by
          rintro ⟨h1, h2⟩
          have hj1 := (h1 j).1 ((h2 j).2 (Finset.mem_singleton_self j))
          simp at hj1
        have hlhs :
            (if (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r ∧
                (∀ i : Fin 4, weakProbe i ∈ leftSegHits r s ↔ i ∈ B) ∧
                (∀ i : Fin 4,
                  weakProbe i ∈ rightSegHits r s ↔ i ∈ (∅ : Finset (Fin 4))) ∧
                (∀ sc : Fin 2, screenProbe sc ∉ leftSegHits r s ∧
                  (sc ∉ T → screenProbe sc ∉ rightSegHits r s)) then C.compLayer 1 r else 0) +
            (if (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r ∧
                (∀ i : Fin 4, weakProbe i ∈ leftSegHits r s ↔ i ∈ B) ∧
                (∀ i : Fin 4,
                  weakProbe i ∈ rightSegHits r s ↔ i ∈ ({j} : Finset (Fin 4))) ∧
                (∀ sc : Fin 2, screenProbe sc ∉ leftSegHits r s ∧
                  (sc ∉ T → screenProbe sc ∉ rightSegHits r s)) then C.compLayer 1 r else 0) =
            (if leftSegHits r s = B.image weakProbe then (1 : ℝ) else 0) * C.compLayer 1 r := by
          by_cases hL : leftSegHits r s = B.image weakProbe
          · have hL' := hL_iff.2 hL
            have hR' := hR_iff.2 hR
            rw [ite_eq_left hL, one_mul]
            rcases hR'.1 with hW0 | hWj
            · have hnotj :
                  ¬(∀ i : Fin 4,
                    weakProbe i ∈ rightSegHits r s ↔ i ∈ ({j} : Finset (Fin 4))) :=
                fun h => hdisj ⟨hW0, h⟩
              rw [ite_eq_left
                  ⟨hbase.1, hbase.2, hL'.1, hW0, fun sc => ⟨hL'.2 sc, hR'.2 sc⟩⟩,
                ite_eq_right (fun hx => hnotj hx.2.2.2.1), add_zero]
            · have hnot0 :
                  ¬(∀ i : Fin 4,
                    weakProbe i ∈ rightSegHits r s ↔ i ∈ (∅ : Finset (Fin 4))) :=
                fun h => hdisj ⟨h, hWj⟩
              rw [ite_eq_right (fun hx => hnot0 hx.2.2.2.1),
                ite_eq_left ⟨hbase.1, hbase.2, hL'.1, hWj, fun sc => ⟨hL'.2 sc, hR'.2 sc⟩⟩,
                zero_add]
          · rw [ite_eq_right hL, zero_mul,
              ite_eq_right (fun hx => hL (hL_iff.1 ⟨hx.2.2.1, fun sc => (hx.2.2.2.2 sc).1⟩)),
              ite_eq_right (fun hx => hL (hL_iff.1 ⟨hx.2.2.1, fun sc => (hx.2.2.2.2 sc).1⟩)),
              add_zero]
        have hie := finset_eq_indicator_ie (leftSegHits r s) (B.image weakProbe)
        rw [hcardB] at hie
        rw [hlhs, hie, Finset.sum_mul]
        refine Finset.sum_congr rfl fun L' _ => ?_
        by_cases hsub : leftSegHits r s ⊆ L'
        · rw [ite_eq_left hsub, ite_eq_left ⟨hbase.1, hbase.2, hsub, hR⟩]; ring
        · rw [ite_eq_right hsub, ite_eq_right (fun hx => hsub hx.2.2.1)]; ring
      · rw [ite_eq_right
            (fun hx => hR (hR_iff.1 ⟨Or.inl hx.2.2.2.1, fun sc => (hx.2.2.2.2 sc).2⟩)),
          ite_eq_right
            (fun hx => hR (hR_iff.1 ⟨Or.inr hx.2.2.2.1, fun sc => (hx.2.2.2.2 sc).2⟩)),
          add_zero]
        symm
        refine Finset.sum_eq_zero fun L' _ => ?_
        rw [ite_eq_right (fun hx => hR hx.2.2.2), mul_zero]
    · rw [ite_eq_right (fun hx => hbase ⟨hx.1, hx.2.1⟩),
        ite_eq_right (fun hx => hbase ⟨hx.1, hx.2.1⟩), add_zero]
      symm
      refine Finset.sum_eq_zero fun L' _ => ?_
      rw [ite_eq_right (fun hx => hbase ⟨hx.1, hx.2.1⟩), mul_zero]
  have hcombine : armLComp C h s B T none + h * armLComp C h s B T (some j) =
      (oneBreakNumW C s true T B ∅ + oneBreakNumW C s true T B {j}) /
        (C.aStar * (C.stages s).alpha * h ^ B.card) := by
    simp only [armLComp, pow_succ]
    field_simp [hAα.ne', hh.ne']
  rw [hcombine, hsum_num]
  simp_rw [oneBreakAllowSum_eq C hs]
  have hpull : (∑ L' ∈ (B.image weakProbe).powerset,
        (-1 : ℝ) ^ (B.card - L'.card) *
          (C.aStar * (C.stages s).alpha *
            C.singleBreakAllowance s L' (insert (weakProbe j) (T.image screenProbe)))) =
      (C.aStar * (C.stages s).alpha) *
        ∑ L' ∈ (B.image weakProbe).powerset,
          (-1 : ℝ) ^ (B.card - L'.card) *
            C.singleBreakAllowance s L' (insert (weakProbe j) (T.image screenProbe)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L' _ => by ring
  rw [hpull, mul_div_mul_left _ _ hAα.ne']

/-- The right arm selects an exact exterior by reflected inclusion-exclusion. -/
theorem armR_ie_empty (C : SerialChain (Fin 6)) (h : ℝ)
    {t : Fin C.len} (ht : 0 < (C.stages t).breakNoHitsProb)
    (K : Finset (Fin 4)) (T : Finset (Fin 2)) :
    armRComp C h t K T none =
      (∑ R' ∈ (K.image weakProbe).powerset,
        (-1 : ℝ) ^ (K.card - R'.card) * C.singleBreakAllowance t (T.image screenProbe) R') /
        h ^ K.card := by
  have hr : 0 < (C.reverse.stages t.rev).breakNoHitsProb := by
    rw [C.reverse_stages, Fin.rev_rev, SerialStage.reverse_breakNoHitsProb]; exact ht
  rw [armRComp, armL_ie_empty C.reverse h hr]
  simp only [singleBreakAllowance_reverse]

/-- Adding the primed right arm allows the distinguished probe on the left. -/
theorem armR_ie_add_prime (C : SerialChain (Fin 6)) {h : ℝ} (hh : 0 < h)
    {t : Fin C.len} (ht : 0 < (C.stages t).breakNoHitsProb)
    (j : Fin 4) (K : Finset (Fin 4)) (T : Finset (Fin 2)) :
    armRComp C h t K T none + h * armRComp C h t K T (some j) =
      (∑ R' ∈ (K.image weakProbe).powerset,
        (-1 : ℝ) ^ (K.card - R'.card) *
          C.singleBreakAllowance t (insert (weakProbe j) (T.image screenProbe)) R') /
        h ^ K.card := by
  have hr : 0 < (C.reverse.stages t.rev).breakNoHitsProb := by
    rw [C.reverse_stages, Fin.rev_rev, SerialStage.reverse_breakNoHitsProb]; exact ht
  rw [armRComp, armRComp, armL_ie_add_prime C.reverse hh hr j K]
  simp only [singleBreakAllowance_reverse]

end Percolation.BondChain.Screens
