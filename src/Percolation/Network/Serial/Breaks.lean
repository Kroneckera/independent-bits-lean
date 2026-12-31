/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.Serial.Segments

/-!
# Exact projections at one and two breaks

Characterize the projected anchor blocks and middle block in terms of the segment hits,
including the case where a common probe joins both anchors.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

variable {I : Type*} [DecidableEq I] {m : ℕ}

/-- **One-break projection**: without free pairs and with a unique break
at `s`, the anchors stay separate with exact probe sets `L` at `a` and `R` at `b` (disjoint), all
other probes singleton, iff `leftSegHits r s = L` and `rightSegHits r s = R`. -/
theorem projectChain_one_break_iff [Fintype I] {r : Fin m → StageOutcome I} (hfp : NoFreePairs r)
    {s : Fin m} (hbrk : ∀ z, (r z).isBroken = decide (z = s))
    {L R : Finset I} (hLR : Disjoint L R) :
    (let π := StageOutcome.projectChain r;
      ¬π (.inl false) (.inl true) ∧
      (∀ i, π (.inl false) (.inr i) ↔ i ∈ L) ∧
      (∀ i, π (.inl true) (.inr i) ↔ i ∈ R) ∧
      (∀ i j, i ∉ L → i ∉ R → π (.inr i) (.inr j) → i = j)) ↔
    leftSegHits r s = L ∧ rightSegHits r s = R := by
  have hP := iSup_stagePart_one_break hfp hbrk
  set L' := leftSegHits r s
  set R' := rightSegHits r s
  dsimp only
  constructor
  · rintro ⟨_, hL, hR, _⟩
    have hLsub : L' ⊆ L := fun i hi => by
      refine (hL i).1 ?_
      change (⨆ z, StageOutcome.stagePart z (r z)) (.inl 0) (.inr i)
      rw [hP]
      exact (le_sup_left : Setoid.block _ ≤ _) (Or.inr ⟨Nat.zero_le _, hi⟩)
    have hRsub : R' ⊆ R := fun i hi => by
      refine (hR i).1 ?_
      change (⨆ z, StageOutcome.stagePart z (r z)) (.inl (Fin.last m)) (.inr i)
      rw [hP]
      exact (le_sup_right : Setoid.block _ ≤ _) (Or.inr ⟨s.isLt, hi⟩)
    have hdisj : Disjoint (leftSegSet s L') (rightSegSet s R') :=
      disjoint_leftSeg_rightSeg le_rfl (hLR.mono hLsub hRsub)
    refine ⟨Finset.Subset.antisymm hLsub fun i hi => ?_,
      Finset.Subset.antisymm hRsub fun i hi => ?_⟩
    · have hrel : (Setoid.block (leftSegSet s L') ⊔ Setoid.block (rightSegSet s R'))
          (.inl 0) (.inr i) := by
        rw [← hP]; exact (hL i).2 hi
      rcases (block2_rel_iff_of_disjoint hdisj).1 hrel with h | ⟨_, hi'⟩ | ⟨h0, _⟩
      · cases h
      · exact hi'
      · change s.val < 0 at h0; omega
    · have hrel : (Setoid.block (leftSegSet s L') ⊔ Setoid.block (rightSegSet s R'))
          (.inl (Fin.last m)) (.inr i) := by
        rw [← hP]; exact (hR i).2 hi
      rcases (block2_rel_iff_of_disjoint hdisj).1 hrel with h | ⟨hm, _⟩ | ⟨_, hi'⟩
      · cases h
      · change m ≤ s.val at hm; exact absurd s.isLt (not_lt_of_ge hm)
      · exact hi'
  · rintro ⟨rfl, rfl⟩
    have hdisj : Disjoint (leftSegSet s L') (rightSegSet s R') :=
      disjoint_leftSeg_rightSeg le_rfl hLR
    have hrel : ∀ x y : Fin (m + 1) ⊕ I, (⨆ z, StageOutcome.stagePart z (r z)) x y ↔
        x = y ∨ (x ∈ leftSegSet s L' ∧ y ∈ leftSegSet s L') ∨
          (x ∈ rightSegSet s R' ∧ y ∈ rightSegSet s R') := fun x y => by
      rw [hP, block2_rel_iff_of_disjoint hdisj]
    refine ⟨?_, fun i => ?_, fun i => ?_, fun i j hiL hiR hij => ?_⟩
    · intro h
      rcases (hrel _ _).1 h with h | ⟨_, hm⟩ | ⟨h0, _⟩
      · have h0m : (0 : Fin (m + 1)).val = (Fin.last m).val := congrArg Fin.val (Sum.inl.inj h)
        simp only [Fin.val_zero, Fin.val_last] at h0m
        have := s.isLt; omega
      · change m ≤ s.val at hm; exact absurd s.isLt (not_lt_of_ge hm)
      · change s.val < 0 at h0; omega
    · change (⨆ z, StageOutcome.stagePart z (r z)) (.inl 0) (.inr i) ↔ i ∈ L'
      rw [hrel]
      constructor
      · rintro (h | ⟨_, hi⟩ | ⟨h0, _⟩)
        · cases h
        · exact hi
        · change s.val < 0 at h0; omega
      · exact fun hi => Or.inr (Or.inl ⟨Nat.zero_le _, hi⟩)
    · change (⨆ z, StageOutcome.stagePart z (r z)) (.inl (Fin.last m)) (.inr i) ↔ i ∈ R'
      rw [hrel]
      constructor
      · rintro (h | ⟨hm, _⟩ | ⟨_, hi⟩)
        · cases h
        · change m ≤ s.val at hm; exact absurd s.isLt (not_lt_of_ge hm)
        · exact hi
      · exact fun hi => Or.inr (Or.inr ⟨s.isLt, hi⟩)
    · rcases (hrel _ _).1 hij with h | ⟨hi, _⟩ | ⟨hi, _⟩
      · exact Sum.inr.inj h
      · exact (hiL hi).elim
      · exact (hiR hi).elim

/-- **Two-break disjoint projection**: without free pairs and with
breaks at `s < t`, for `2 ≤ J.card` disjoint from `L ∪ R` (`Disjoint L R`), the observed partition
has exact blocks `{a} ∪ L`, `{b} ∪ R`, `J` (all else singleton) iff the three segment hit sets are
exactly `L`, `J`, `R`. -/
theorem projectChain_two_breaks_disjoint_iff [Fintype I] {r : Fin m → StageOutcome I}
    (hfp : NoFreePairs r) {s t : Fin m} (hst : s < t)
    (hbrk : ∀ z, (r z).isBroken = decide (z = s ∨ z = t))
    {L J R : Finset I} (hJ : 2 ≤ J.card) (hLR : Disjoint L R) (hJL : Disjoint J L)
    (hJR : Disjoint J R) :
    (let π := StageOutcome.projectChain r;
      ¬π (.inl false) (.inl true) ∧
      (∀ i, π (.inl false) (.inr i) ↔ i ∈ L) ∧
      (∀ i, π (.inl true) (.inr i) ↔ i ∈ R) ∧
      (∀ i ∈ J, ∀ j ∈ J, π (.inr i) (.inr j)) ∧
      (∀ i ∈ J, ∀ x, π (.inr i) x → ∃ j ∈ J, x = .inr j) ∧
      (∀ i, i ∉ L → i ∉ R → i ∉ J → ∀ x, π (.inr i) x → x = .inr i)) ↔
    leftSegHits r s = L ∧ midSegHits r s t = J ∧ rightSegHits r t = R := by
  have hP := iSup_stagePart_two_breaks hfp hst hbrk
  set L' := leftSegHits r s
  set J' := midSegHits r s t
  set R' := rightSegHits r t
  dsimp only
  constructor
  · rintro ⟨_, hL, hR, hJjoin, hJclosed, _⟩
    have hLsub : L' ⊆ L := fun i hi => by
      refine (hL i).1 ?_
      change (⨆ z, StageOutcome.stagePart z (r z)) (.inl 0) (.inr i)
      rw [hP]
      exact (le_sup_left.trans le_sup_left : Setoid.block _ ≤ _) (Or.inr ⟨Nat.zero_le _, hi⟩)
    have hRsub : R' ⊆ R := fun i hi => by
      refine (hR i).1 ?_
      change (⨆ z, StageOutcome.stagePart z (r z)) (.inl (Fin.last m)) (.inr i)
      rw [hP]
      exact (le_sup_right : Setoid.block _ ≤ _) (Or.inr ⟨t.isLt, hi⟩)
    obtain ⟨j₁, hj₁, j₂, hj₂, hj₁₂⟩ := Finset.one_lt_card.1 (by omega : 1 < J.card)
    have hj₁J' : j₁ ∈ J' := by
      by_contra hnot
      have hrel : (Setoid.block (leftSegSet s L') ⊔ Setoid.block (midSegSet s t J') ⊔
          Setoid.block (rightSegSet t R')) (.inr j₁) (.inr j₂) := by
        rw [← hP]; exact hJjoin j₁ hj₁ j₂ hj₂
      have hniL' : j₁ ∉ L' := fun h => Finset.disjoint_left.1 hJL hj₁ (hLsub h)
      have hniR' : j₁ ∉ R' := fun h => Finset.disjoint_left.1 hJR hj₁ (hRsub h)
      exact hj₁₂ (Sum.inr.inj (block3_eq_of_notMem hniL' hnot hniR' hrel))
    have hJL' : Disjoint J' L' := Finset.disjoint_left.2 fun k hkJ' hkL' => by
      have h1 : StageOutcome.projectChain r (.inl false) (.inr k) := by
        change (⨆ z, StageOutcome.stagePart z (r z)) (.inl 0) (.inr k)
        rw [hP]
        exact (le_sup_left.trans le_sup_left : Setoid.block _ ≤ _)
          (Or.inr ⟨Nat.zero_le _, hkL'⟩)
      have h2 : StageOutcome.projectChain r (.inr k) (.inr j₁) := by
        change (⨆ z, StageOutcome.stagePart z (r z)) (.inr k) (.inr j₁)
        rw [hP]
        exact (le_sup_right.trans le_sup_left : Setoid.block _ ≤ _) (Or.inr ⟨hkJ', hj₁J'⟩)
      have h3 : j₁ ∈ L := (hL j₁).1 ((StageOutcome.projectChain r).trans' h1 h2)
      exact Finset.disjoint_left.1 hJL hj₁ h3
    have hJR' : Disjoint J' R' := Finset.disjoint_left.2 fun k hkJ' hkR' => by
      have h1 : StageOutcome.projectChain r (.inl true) (.inr k) := by
        change (⨆ z, StageOutcome.stagePart z (r z)) (.inl (Fin.last m)) (.inr k)
        rw [hP]
        exact (le_sup_right : Setoid.block _ ≤ _) (Or.inr ⟨t.isLt, hkR'⟩)
      have h2 : StageOutcome.projectChain r (.inr k) (.inr j₁) := by
        change (⨆ z, StageOutcome.stagePart z (r z)) (.inr k) (.inr j₁)
        rw [hP]
        exact (le_sup_right.trans le_sup_left : Setoid.block _ ≤ _) (Or.inr ⟨hkJ', hj₁J'⟩)
      have h3 : j₁ ∈ R := (hR j₁).1 ((StageOutcome.projectChain r).trans' h1 h2)
      exact Finset.disjoint_left.1 hJR hj₁ h3
    have hLR' : Disjoint L' R' := hLR.mono hLsub hRsub
    have hrel : ∀ x y : Fin (m + 1) ⊕ I, (⨆ z, StageOutcome.stagePart z (r z)) x y ↔
        x = y ∨ (x ∈ leftSegSet s L' ∧ y ∈ leftSegSet s L') ∨
          (x ∈ midSegSet s t J' ∧ y ∈ midSegSet s t J') ∨
          (x ∈ rightSegSet t R' ∧ y ∈ rightSegSet t R') := fun x y => by
      rw [hP, block3_rel_iff_of_pairwiseDisjoint (disjoint_leftSeg_midSeg hJL')
        (disjoint_leftSeg_rightSeg (le_of_lt hst) hLR') (disjoint_midSeg_rightSeg hJR')]
    refine ⟨Finset.Subset.antisymm hLsub fun i hi => ?_,
      Finset.ext fun k => ?_,
      Finset.Subset.antisymm hRsub fun i hi => ?_⟩
    · rcases (hrel (.inl 0) (.inr i)).1 ((hL i).2 hi) with
        h | ⟨_, hi'⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
      · cases h
      · exact hi'
      · change s.val < 0 ∧ 0 ≤ t.val at h0; omega
      · change t.val < 0 at h0; omega
    · constructor
      · intro hkJ'
        have hrelk : StageOutcome.projectChain r (.inr j₁) (.inr k) :=
          (hrel (.inr j₁) (.inr k)).2 (Or.inr (Or.inr (Or.inl ⟨hj₁J', hkJ'⟩)))
        obtain ⟨k', hk'J, heq⟩ := hJclosed j₁ hj₁ (.inr k) hrelk
        exact (Sum.inr.inj heq) ▸ hk'J
      · intro hkJ
        rcases (hrel (.inr j₁) (.inr k)).1 (hJjoin j₁ hj₁ k hkJ) with
          h | ⟨h1, _⟩ | ⟨_, hk'⟩ | ⟨h1, _⟩
        · exact (Sum.inr.inj h) ▸ hj₁J'
        · exact (Finset.disjoint_left.1 hJL' hj₁J' h1).elim
        · exact hk'
        · exact (Finset.disjoint_left.1 hJR' hj₁J' h1).elim
    · rcases (hrel (.inl (Fin.last m)) (.inr i)).1 ((hR i).2 hi) with
        h | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, hi'⟩
      · cases h
      · change m ≤ s.val at hm; exact absurd s.isLt (not_lt_of_ge hm)
      · change s.val < m ∧ m ≤ t.val at hm; exact absurd t.isLt (not_lt_of_ge hm.2)
      · exact hi'
  · rintro ⟨rfl, rfl, rfl⟩
    have hrel : ∀ x y : Fin (m + 1) ⊕ I, (⨆ z, StageOutcome.stagePart z (r z)) x y ↔
        x = y ∨ (x ∈ leftSegSet s L' ∧ y ∈ leftSegSet s L') ∨
          (x ∈ midSegSet s t J' ∧ y ∈ midSegSet s t J') ∨
          (x ∈ rightSegSet t R' ∧ y ∈ rightSegSet t R') := fun x y => by
      rw [hP, block3_rel_iff_of_pairwiseDisjoint (disjoint_leftSeg_midSeg hJL)
        (disjoint_leftSeg_rightSeg (le_of_lt hst) hLR) (disjoint_midSeg_rightSeg hJR)]
    refine ⟨?_, fun i => ?_, fun i => ?_, fun i hi j hj => ?_, fun i hi x hix => ?_,
      fun i hiL hiR hiJ x hix => ?_⟩
    · intro h
      rcases (hrel (.inl 0) (.inl (Fin.last m))).1 h with
        h | ⟨_, hm⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
      · have h0m : (0 : Fin (m + 1)).val = (Fin.last m).val := congrArg Fin.val (Sum.inl.inj h)
        simp only [Fin.val_zero, Fin.val_last] at h0m
        have := s.isLt; omega
      · change m ≤ s.val at hm; exact absurd s.isLt (not_lt_of_ge hm)
      · change s.val < 0 ∧ 0 ≤ t.val at h0; omega
      · change t.val < 0 at h0; omega
    · change (⨆ z, StageOutcome.stagePart z (r z)) (.inl 0) (.inr i) ↔ i ∈ L'
      rw [hrel]
      constructor
      · rintro (h | ⟨_, hi⟩ | ⟨h0, _⟩ | ⟨h0, _⟩)
        · cases h
        · exact hi
        · change s.val < 0 ∧ 0 ≤ t.val at h0; omega
        · change t.val < 0 at h0; omega
      · exact fun hi => Or.inr (Or.inl ⟨Nat.zero_le _, hi⟩)
    · change (⨆ z, StageOutcome.stagePart z (r z)) (.inl (Fin.last m)) (.inr i) ↔ i ∈ R'
      rw [hrel]
      constructor
      · rintro (h | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, hi⟩)
        · cases h
        · change m ≤ s.val at hm; exact absurd s.isLt (not_lt_of_ge hm)
        · change s.val < m ∧ m ≤ t.val at hm; exact absurd t.isLt (not_lt_of_ge hm.2)
        · exact hi
      · exact fun hi => Or.inr (Or.inr (Or.inr ⟨t.isLt, hi⟩))
    · exact (hrel (.inr i) (.inr j)).2 (Or.inr (Or.inr (Or.inl ⟨hi, hj⟩)))
    · rcases x with b | j
      · rcases (hrel (.inr i) _).1 hix with h | ⟨hiL, _⟩ | ⟨_, hb⟩ | ⟨hiR, _⟩
        · cases h
        · exact (Finset.disjoint_left.1 hJL hi hiL).elim
        · cases b
          · change s.val < 0 ∧ 0 ≤ t.val at hb; omega
          · change s.val < m ∧ m ≤ t.val at hb; exact absurd t.isLt (not_lt_of_ge hb.2)
        · exact (Finset.disjoint_left.1 hJR hi hiR).elim
      · rcases (hrel (.inr i) (.inr j)).1 hix with h | ⟨hiL, _⟩ | ⟨_, hj⟩ | ⟨hiR, _⟩
        · exact ⟨i, hi, congrArg Sum.inr (Sum.inr.inj h).symm⟩
        · exact (Finset.disjoint_left.1 hJL hi hiL).elim
        · exact ⟨j, hj, rfl⟩
        · exact (Finset.disjoint_left.1 hJR hi hiR).elim
    · rcases x with b | j
      · rcases (hrel (.inr i) _).1 hix with h | ⟨hi', _⟩ | ⟨hi', _⟩ | ⟨hi', _⟩
        · cases h
        · exact (hiL hi').elim
        · exact (hiJ hi').elim
        · exact (hiR hi').elim
      · rcases (hrel (.inr i) (.inr j)).1 hix with h | ⟨hi', _⟩ | ⟨hi', _⟩ | ⟨hi', _⟩
        · exact congrArg Sum.inr (Sum.inr.inj h).symm
        · exact (hiL hi').elim
        · exact (hiJ hi').elim
        · exact (hiR hi').elim

/-- **Two-break merged projection**: without free pairs and with breaks
at `s < t`, for `2 ≤ J.card` and `i ∉ J`, the observed partition has exact blocks `{a, b, i}` and
`J` (all else singleton) iff the three segment hit sets are `{i}`, `J`, `{i}`. -/
theorem projectChain_two_breaks_merged_iff [Fintype I] {r : Fin m → StageOutcome I}
    (hfp : NoFreePairs r) {s t : Fin m} (hst : s < t)
    (hbrk : ∀ z, (r z).isBroken = decide (z = s ∨ z = t))
    {J : Finset I} (hJ : 2 ≤ J.card) {i : I} (hi : i ∉ J) :
    (let π := StageOutcome.projectChain r;
      π (.inl false) (.inl true) ∧
      (∀ k, π (.inl false) (.inr k) ↔ k = i) ∧
      (∀ k ∈ J, ∀ l ∈ J, π (.inr k) (.inr l)) ∧
      (∀ k ∈ J, ∀ x, π (.inr k) x → ∃ l ∈ J, x = .inr l) ∧
      (∀ k, k ≠ i → k ∉ J → ∀ x, π (.inr k) x → x = .inr k)) ↔
    leftSegHits r s = {i} ∧ midSegHits r s t = J ∧ rightSegHits r t = {i} := by
  have hP := iSup_stagePart_two_breaks hfp hst hbrk
  set L' := leftSegHits r s
  set J' := midSegHits r s t
  set R' := rightSegHits r t
  dsimp only
  have hmerge_rel : ∀ J0 : Finset I, i ∉ J0 → L' = {i} → R' = {i} → J' = J0 →
      ∀ x y : Fin (m + 1) ⊕ I, (⨆ z, StageOutcome.stagePart z (r z)) x y ↔
        x = y ∨ (x ∈ leftSegSet s {i} ∪ rightSegSet t {i} ∧
            y ∈ leftSegSet s {i} ∪ rightSegSet t {i}) ∨
          (x ∈ midSegSet s t J0 ∧ y ∈ midSegSet s t J0) := by
    intro J0 hi0 hLeq hReq hJeq x y
    have hsup : Setoid.block (leftSegSet s {i}) ⊔ Setoid.block (midSegSet s t J0) ⊔
        Setoid.block (rightSegSet t {i}) =
        Setoid.block (leftSegSet s {i} ∪ rightSegSet t {i}) ⊔
          Setoid.block (midSegSet s t J0) := by
      have hinter : (leftSegSet s {i} ∩ rightSegSet t {i}).Nonempty :=
        ⟨.inr i, Finset.mem_singleton_self i, Finset.mem_singleton_self i⟩
      rw [← Setoid.block_sup_block_of_nonempty_inter hinter]
      ac_rfl
    have hdisj : Disjoint (leftSegSet s {i} ∪ rightSegSet t {i}) (midSegSet s t J0) :=
      Set.disjoint_union_left.2
        ⟨disjoint_leftSeg_midSeg (Finset.disjoint_singleton_right.2 hi0),
         (disjoint_midSeg_rightSeg (Finset.disjoint_singleton_right.2 hi0)).symm⟩
    rw [hP, hLeq, hReq, hJeq, hsup, block2_rel_iff_of_disjoint hdisj]
  constructor
  · rintro ⟨hcon, hA, hJjoin, hJclosed, _⟩
    have hLsub : L' ⊆ {i} := fun k hk => Finset.mem_singleton.2 <| (hA k).1 (by
      change (⨆ z, StageOutcome.stagePart z (r z)) (.inl 0) (.inr k)
      rw [hP]
      exact (le_sup_left.trans le_sup_left : Setoid.block _ ≤ _) (Or.inr ⟨Nat.zero_le _, hk⟩))
    have hRsub : R' ⊆ {i} := fun k hk => Finset.mem_singleton.2 <| (hA k).1 (by
      refine (StageOutcome.projectChain r).trans' hcon ?_
      change (⨆ z, StageOutcome.stagePart z (r z)) (.inl (Fin.last m)) (.inr k)
      rw [hP]
      exact (le_sup_right : Setoid.block _ ≤ _) (Or.inr ⟨t.isLt, hk⟩))
    obtain ⟨j₁, hj₁, j₂, hj₂, hj₁₂⟩ := Finset.one_lt_card.1 (by omega : 1 < J.card)
    have hj₁_ne : j₁ ≠ i := fun h => hi (h ▸ hj₁)
    have hj₁J' : j₁ ∈ J' := by
      by_contra hnot
      have hrel : (Setoid.block (leftSegSet s L') ⊔ Setoid.block (midSegSet s t J') ⊔
          Setoid.block (rightSegSet t R')) (.inr j₁) (.inr j₂) := by
        rw [← hP]; exact hJjoin j₁ hj₁ j₂ hj₂
      have hniL' : j₁ ∉ L' := fun h => hj₁_ne (Finset.mem_singleton.1 (hLsub h))
      have hniR' : j₁ ∉ R' := fun h => hj₁_ne (Finset.mem_singleton.1 (hRsub h))
      exact hj₁₂ (Sum.inr.inj (block3_eq_of_notMem hniL' hnot hniR' hrel))
    have hiJ' : i ∉ J' := by
      intro hi'
      have hrel : StageOutcome.projectChain r (.inr j₁) (.inr i) := by
        change (⨆ z, StageOutcome.stagePart z (r z)) (.inr j₁) (.inr i)
        rw [hP]
        exact (le_sup_right.trans le_sup_left : Setoid.block _ ≤ _) (Or.inr ⟨hj₁J', hi'⟩)
      obtain ⟨l, hlJ, heq⟩ := hJclosed j₁ hj₁ (.inr i) hrel
      exact hi ((Sum.inr.inj heq) ▸ hlJ)
    have hJL' : Disjoint J' L' :=
      (Finset.disjoint_singleton_right.2 hiJ').mono_right hLsub
    have hJR' : Disjoint J' R' :=
      (Finset.disjoint_singleton_right.2 hiJ').mono_right hRsub
    have hLeq : L' = {i} := by
      rcases Finset.subset_singleton_iff.1 hLsub with hL0 | hLi
      · exfalso
        have hLR' : Disjoint L' R' := by rw [hL0]; exact Finset.disjoint_empty_left _
        have hrel : (Setoid.block (leftSegSet s L') ⊔ Setoid.block (midSegSet s t J') ⊔
            Setoid.block (rightSegSet t R')) (.inl 0) (.inl (Fin.last m)) := by
          rw [← hP]; exact hcon
        rcases (block3_rel_iff_of_pairwiseDisjoint (disjoint_leftSeg_midSeg hJL')
          (disjoint_leftSeg_rightSeg (le_of_lt hst) hLR')
          (disjoint_midSeg_rightSeg hJR')).1 hrel with h | ⟨_, hm⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        · have h0m : (0 : Fin (m + 1)).val = (Fin.last m).val := congrArg Fin.val (Sum.inl.inj h)
          simp only [Fin.val_zero, Fin.val_last] at h0m
          have := s.isLt; omega
        · change m ≤ s.val at hm; exact absurd s.isLt (not_lt_of_ge hm)
        · change s.val < 0 ∧ 0 ≤ t.val at h0; omega
        · change t.val < 0 at h0; omega
      · exact hLi
    have hReq : R' = {i} := by
      rcases Finset.subset_singleton_iff.1 hRsub with hR0 | hRi
      · exfalso
        have hLR' : Disjoint L' R' := by rw [hR0]; exact Finset.disjoint_empty_right _
        have hrel : (Setoid.block (leftSegSet s L') ⊔ Setoid.block (midSegSet s t J') ⊔
            Setoid.block (rightSegSet t R')) (.inl 0) (.inl (Fin.last m)) := by
          rw [← hP]; exact hcon
        rcases (block3_rel_iff_of_pairwiseDisjoint (disjoint_leftSeg_midSeg hJL')
          (disjoint_leftSeg_rightSeg (le_of_lt hst) hLR')
          (disjoint_midSeg_rightSeg hJR')).1 hrel with h | ⟨_, hm⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        · have h0m : (0 : Fin (m + 1)).val = (Fin.last m).val := congrArg Fin.val (Sum.inl.inj h)
          simp only [Fin.val_zero, Fin.val_last] at h0m
          have := s.isLt; omega
        · change m ≤ s.val at hm; exact absurd s.isLt (not_lt_of_ge hm)
        · change s.val < 0 ∧ 0 ≤ t.val at h0; omega
        · change t.val < 0 at h0; omega
      · exact hRi
    have hrel := hmerge_rel J' hiJ' hLeq hReq rfl
    refine ⟨hLeq, Finset.ext fun k => ?_, hReq⟩
    constructor
    · intro hkJ'
      have hrelk : StageOutcome.projectChain r (.inr j₁) (.inr k) :=
        (hrel (.inr j₁) (.inr k)).2 (Or.inr (Or.inr ⟨hj₁J', hkJ'⟩))
      obtain ⟨l, hlJ, heq⟩ := hJclosed j₁ hj₁ (.inr k) hrelk
      exact (Sum.inr.inj heq) ▸ hlJ
    · intro hkJ
      rcases (hrel (.inr j₁) (.inr k)).1 (hJjoin j₁ hj₁ k hkJ) with
        h | ⟨h1, _⟩ | ⟨_, hk'⟩
      · exact (Sum.inr.inj h) ▸ hj₁J'
      · rcases h1 with h1 | h1
        · exact (hj₁_ne (Finset.mem_singleton.1 h1)).elim
        · exact (hj₁_ne (Finset.mem_singleton.1 h1)).elim
      · exact hk'
  · rintro ⟨hLeq, hJeq, hReq⟩
    have hrel := hmerge_rel J hi hLeq hReq hJeq
    refine ⟨?_, fun k => ?_, fun k hk l hl => ?_, fun k hk x hkx => ?_,
      fun k hki hkJ x hkx => ?_⟩
    · exact (hrel (.inl 0) (.inl (Fin.last m))).2
        (Or.inr (Or.inl ⟨Or.inl (Nat.zero_le _), Or.inr t.isLt⟩))
    · change (⨆ z, StageOutcome.stagePart z (r z)) (.inl 0) (.inr k) ↔ k = i
      rw [hrel]
      constructor
      · rintro (h | ⟨_, hk | hk⟩ | ⟨h0, _⟩)
        · cases h
        · exact Finset.mem_singleton.1 hk
        · exact Finset.mem_singleton.1 hk
        · change s.val < 0 ∧ 0 ≤ t.val at h0; omega
      · rintro rfl
        exact Or.inr (Or.inl ⟨Or.inl (Nat.zero_le _), Or.inl (Finset.mem_singleton_self k)⟩)
    · exact (hrel (.inr k) (.inr l)).2 (Or.inr (Or.inr ⟨hk, hl⟩))
    · rcases x with b | l
      · rcases (hrel (.inr k) _).1 hkx with h | ⟨hk' | hk', _⟩ | ⟨_, hb⟩
        · cases h
        · exact (hi ((Finset.mem_singleton.1 hk') ▸ hk)).elim
        · exact (hi ((Finset.mem_singleton.1 hk') ▸ hk)).elim
        · cases b
          · change s.val < 0 ∧ 0 ≤ t.val at hb; omega
          · change s.val < m ∧ m ≤ t.val at hb; exact absurd t.isLt (not_lt_of_ge hb.2)
      · rcases (hrel (.inr k) (.inr l)).1 hkx with h | ⟨hk' | hk', _⟩ | ⟨_, hl⟩
        · exact ⟨k, hk, congrArg Sum.inr (Sum.inr.inj h).symm⟩
        · exact (hi ((Finset.mem_singleton.1 hk') ▸ hk)).elim
        · exact (hi ((Finset.mem_singleton.1 hk') ▸ hk)).elim
        · exact ⟨l, hl, rfl⟩
    · rcases x with b | l
      · rcases (hrel (.inr k) _).1 hkx with h | ⟨hk' | hk', _⟩ | ⟨hk', _⟩
        · cases h
        · exact (hki (Finset.mem_singleton.1 hk')).elim
        · exact (hki (Finset.mem_singleton.1 hk')).elim
        · exact (hkJ hk').elim
      · rcases (hrel (.inr k) (.inr l)).1 hkx with h | ⟨hk' | hk', _⟩ | ⟨hk', _⟩
        · exact congrArg Sum.inr (Sum.inr.inj h).symm
        · exact (hki (Finset.mem_singleton.1 hk')).elim
        · exact (hki (Finset.mem_singleton.1 hk')).elim
        · exact (hkJ hk').elim

end Percolation
