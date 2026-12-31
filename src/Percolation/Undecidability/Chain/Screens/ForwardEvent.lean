/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Screens.Layers
public import Percolation.Undecidability.Chain.Screens.ForwardAllowance

/-!
# The middle triple as a two-break event

See `GUIDE.md` §10. A free block of size three requires two breaks. On the comparison
layer those breaks isolate its middle segment, with separate or merged anchor blocks as
specified by the exterior probes.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.Screens

/-- A free middle triple cannot occur with fewer than two breaks. -/
theorem screenForwardEvent_le1_notMem {C : SerialChain (Fin 6)}
    {r : Fin C.len → StageOutcome (Fin 6)}
    (hcnt : (Finset.univ.filter fun z => (r z).isBroken = true).card ≤ 1)
    (j : Fin 4) (B K : Finset (Fin 4)) :
    (StageOutcome.projectChain r).map terminalEquiv ∉ screenForwardEvent j B K := by
  intro hmem
  set π := (StageOutcome.projectChain r).map terminalEquiv
  have hJblk : IsExactBlock π {screenC, screenD, weakIdx j} := by
    unfold screenForwardEvent at hmem
    split_ifs at hmem
    · exact hmem.2.1
    · exact hmem.1
  have hJ : 2 ≤ (screenTriple j).card := by rw [card_screenTriple]; omega
  have hmemJ : ∀ p ∈ screenTriple j,
      probeIdx p ∈ ({screenC, screenD, weakIdx j} : Finset (Fin 8)) := by
    intro p hp
    simp only [screenTriple, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> simp [screenC, screenD, weakIdx, probeIdx,
      screenProbe, weakProbe]
  have hblk : ∀ a ∈ screenTriple j, ∀ b ∈ screenTriple j,
      StageOutcome.projectChain r (.inr a) (.inr b) := fun a ha b hb =>
    (map_terminalEquiv_apply _ (.inr a) (.inr b)).1 (hJblk.1 _ (hmemJ a ha) _ (hmemJ b hb))
  have hdisjA : ∀ a ∈ screenTriple j, ¬StageOutcome.projectChain r (.inl false) (.inr a) := by
    intro a ha hrel
    have h1 : π (probeIdx a) anchorA :=
      π.symm' ((map_terminalEquiv_apply _ (.inl false) (.inr a)).2 hrel)
    have h2 := hJblk.2 _ (hmemJ a ha) anchorA h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with h | h | h
    · exact absurd h.symm (by decide : screenC ≠ anchorA)
    · exact absurd h.symm (by decide : screenD ≠ anchorA)
    · exact absurd h.symm (probeIdx_ne_anchorA (weakProbe j))
  have hdisjB : ∀ a ∈ screenTriple j, ¬StageOutcome.projectChain r (.inl true) (.inr a) := by
    intro a ha hrel
    have h1 : π (probeIdx a) anchorB :=
      π.symm' ((map_terminalEquiv_apply _ (.inl true) (.inr a)).2 hrel)
    have h2 := hJblk.2 _ (hmemJ a ha) anchorB h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with h | h | h
    · exact absurd h.symm (by decide : screenC ≠ anchorB)
    · exact absurd h.symm (by decide : screenD ≠ anchorB)
    · exact absurd h.symm (probeIdx_ne_anchorB (weakProbe j))
  obtain ⟨z, L, R, e, _, he⟩ :=
    projectChain_no_free_block_of_le_one_break hcnt hJ hblk hdisjA hdisjB
  have hsub : screenTriple j ⊆ e.toFinset := fun a ha => Sym2.mem_toFinset.2 (he a ha)
  have hle2 : e.toFinset.card ≤ 2 := by
    rcases e with ⟨a, b⟩
    simp only [Sym2.toFinset_mk_eq]
    exact Finset.card_insert_le a {b} |>.trans (by simp)
  have h3 := (Finset.card_le_card hsub).trans hle2
  rw [card_screenTriple] at h3
  omega

private theorem isExactBlock_screenTriple_iff (π₀ : Setoid (Bool ⊕ Fin 6)) (j : Fin 4) :
    IsExactBlock (π₀.map terminalEquiv) ({screenC, screenD, weakIdx j} : Finset (Fin 8)) ↔
      (∀ a ∈ screenTriple j, ∀ b ∈ screenTriple j, π₀ (.inr a) (.inr b)) ∧
      (∀ a ∈ screenTriple j, ∀ x, π₀ (.inr a) x →
        ∃ b ∈ screenTriple j, x = .inr b) := by
  have hJ_img : (screenTriple j).image probeIdx = {screenC, screenD, weakIdx j} := by
    ext x
    simp only [screenTriple, Finset.image_insert, Finset.image_singleton,
      probeIdx_screenProbe, probeIdx_weakProbe, Finset.mem_insert, Finset.mem_singleton]
    rfl
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a ha b hb => (map_terminalEquiv_apply π₀ (.inr a) (.inr b)).1
        (h1 _ (hJ_img ▸ Finset.mem_image_of_mem _ ha) _
          (hJ_img ▸ Finset.mem_image_of_mem _ hb)),
      fun a ha x hax => ?_⟩
    have hx := h2 _ (hJ_img ▸ Finset.mem_image_of_mem _ ha) (terminalEquiv x)
      ((map_terminalEquiv_apply π₀ (.inr a) x).2 hax)
    rw [← hJ_img] at hx
    obtain ⟨b, hb, hbx⟩ := Finset.mem_image.1 hx
    exact ⟨b, hb, terminalEquiv.injective hbx.symm⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx y hy => ?_, fun x hx y hxy => ?_⟩
    · rw [← hJ_img] at hx hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      exact (map_terminalEquiv_apply π₀ (.inr a) (.inr b)).2 (h1 a ha b hb)
    · rw [← hJ_img] at hx ⊢
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      rcases terminalEquiv.surjective y with ⟨u, rfl⟩
      obtain ⟨b, hb, rfl⟩ := h2 a ha u ((map_terminalEquiv_apply π₀ (.inr a) u).1 hxy)
      exact Finset.mem_image_of_mem _ hb

private theorem screenForwardEvent_two_breaks_disjoint_iff {m : ℕ}
    {r : Fin m → StageOutcome (Fin 6)} (hfp : NoFreePairs r) {s t : Fin m} (hst : s < t)
    (hbrk : ∀ z, (r z).isBroken = decide (z = s ∨ z = t))
    {j : Fin 4} {B K : Finset (Fin 4)} (hjB : j ∉ B) (hjK : j ∉ K) (hBK : Disjoint B K) :
    (StageOutcome.projectChain r).map terminalEquiv ∈ screenForwardEvent j B K ↔
      leftSegHits r s = B.image weakProbe ∧
      midSegHits r s t = screenTriple j ∧
      rightSegHits r t = K.image weakProbe := by
  classical
  set π₀ := StageOutcome.projectChain r
  set π := π₀.map terminalEquiv
  set J₈ : Finset (Fin 8) := {screenC, screenD, weakIdx j}
  set J₀ : Finset (Fin 6) := screenTriple j
  have hJ_img : J₀.image probeIdx = J₈ := by
    ext x
    simp only [J₀, J₈, screenTriple, Finset.image_insert, Finset.image_singleton,
      probeIdx_screenProbe, probeIdx_weakProbe, Finset.mem_insert, Finset.mem_singleton]
    rfl
  have hJcard : 2 ≤ J₀.card := by rw [card_screenTriple]; omega
  have hJblk_iff := isExactBlock_screenTriple_iff π₀ j
  have hLR : Disjoint (B.image weakProbe) (K.image weakProbe) := by
    rw [Finset.disjoint_left]
    intro p hpB hpK
    obtain ⟨i, hiB, rfl⟩ := Finset.mem_image.1 hpB
    obtain ⟨k, hkK, hik⟩ := Finset.mem_image.1 hpK
    exact Finset.disjoint_left.1 hBK hiB (weakProbe_injective hik ▸ hkK)
  have hJL : Disjoint J₀ (B.image weakProbe) := disjoint_screenTriple_weakImage hjB
  have hJR : Disjoint J₀ (K.image weakProbe) := disjoint_screenTriple_weakImage hjK
  rw [← projectChain_two_breaks_disjoint_iff hfp hst hbrk hJcard hLR hJL hJR]
  unfold screenForwardEvent
  rw [ite_eq_left hBK]
  change (¬π anchorA anchorB ∧ IsExactBlock π J₈ ∧
      IsExactBlock π (insert anchorA (B.image weakIdx)) ∧
      IsExactBlock π (insert anchorB (K.image weakIdx)) ∧
      ∀ x : Fin 8, x ∉ J₈ → x ≠ anchorA → x ≠ anchorB →
        x ∉ B.image weakIdx → x ∉ K.image weakIdx → IsSingleton π x) ↔ _
  have hBlkA_iff : (¬π anchorA anchorB ∧ IsExactBlock π (insert anchorA (B.image weakIdx))) ↔
      (¬π₀ (.inl false) (.inl true) ∧
        ∀ p : Fin 6, π₀ (.inl false) (.inr p) ↔ p ∈ B.image weakProbe) := by
    constructor
    · rintro ⟨hAB, hBlkA⟩
      refine ⟨fun h => hAB ((map_terminalEquiv_apply π₀ (.inl false) (.inl true)).2 h),
        fun p => ?_⟩
      rw [← map_terminalEquiv_apply π₀ (.inl false) (.inr p)]
      change π anchorA (probeIdx p) ↔ p ∈ B.image weakProbe
      constructor
      · intro h
        rcases Finset.mem_insert.1 (hBlkA.2 anchorA (Finset.mem_insert_self _ _) _ h) with h0 | h1
        · exact absurd h0 (probeIdx_ne_anchorA p)
        · obtain ⟨i, hiB, hi⟩ := Finset.mem_image.1 h1
          have hpeq : p = weakProbe i :=
            probeIdx_injective (show probeIdx p = probeIdx (weakProbe i) from hi.symm)
          exact hpeq ▸ Finset.mem_image_of_mem _ hiB
      · intro hp
        obtain ⟨i, hiB, rfl⟩ := Finset.mem_image.1 hp
        exact hBlkA.1 anchorA (Finset.mem_insert_self _ _) _
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hiB))
    · rintro ⟨hAB, hL⟩
      have hA : ∀ x : Fin 8, π anchorA x ↔ x ∈ insert anchorA (B.image weakIdx) := by
        intro x; rcases terminalEquiv.surjective x with ⟨y, rfl⟩
        rw [show anchorA = terminalEquiv (.inl false) from rfl, map_terminalEquiv_apply]
        rcases y with b | p
        · cases b
          · simp [terminalEquiv]
          · simp only [Finset.mem_insert, Finset.mem_image, hAB, false_iff, not_or]
            exact ⟨by decide, fun ⟨i, _, hi⟩ => probeIdx_ne_anchorB (weakProbe i) hi⟩
        · rw [hL p]
          change p ∈ B.image weakProbe ↔ probeIdx p ∈ insert anchorA (B.image weakIdx)
          rw [Finset.mem_insert, Finset.mem_image, Finset.mem_image]
          constructor
          · rintro ⟨i, hiB, rfl⟩; exact Or.inr ⟨i, hiB, rfl⟩
          · rintro (h0 | ⟨i, hiB, hi⟩)
            · exact absurd h0 (probeIdx_ne_anchorA p)
            · exact ⟨i, hiB,
                probeIdx_injective (show probeIdx (weakProbe i) = probeIdx p from hi)⟩
      exact ⟨fun h => hAB ((map_terminalEquiv_apply π₀ (.inl false) (.inl true)).1 h),
        ⟨fun x hx y hy => π.trans' (π.symm' ((hA x).2 hx)) ((hA y).2 hy),
          fun x hx y hxy => (hA y).1 (π.trans' ((hA x).2 hx) hxy)⟩⟩
  have hBlkB_iff : (¬π anchorA anchorB ∧ IsExactBlock π (insert anchorB (K.image weakIdx))) ↔
      (¬π₀ (.inl false) (.inl true) ∧
        ∀ p : Fin 6, π₀ (.inl true) (.inr p) ↔ p ∈ K.image weakProbe) := by
    constructor
    · rintro ⟨hAB, hBlkB⟩
      refine ⟨fun h => hAB ((map_terminalEquiv_apply π₀ (.inl false) (.inl true)).2 h),
        fun p => ?_⟩
      rw [← map_terminalEquiv_apply π₀ (.inl true) (.inr p)]
      change π anchorB (probeIdx p) ↔ p ∈ K.image weakProbe
      constructor
      · intro h
        rcases Finset.mem_insert.1 (hBlkB.2 anchorB (Finset.mem_insert_self _ _) _ h) with h0 | h1
        · exact absurd h0 (probeIdx_ne_anchorB p)
        · obtain ⟨i, hiK, hi⟩ := Finset.mem_image.1 h1
          have hpeq : p = weakProbe i :=
            probeIdx_injective (show probeIdx p = probeIdx (weakProbe i) from hi.symm)
          exact hpeq ▸ Finset.mem_image_of_mem _ hiK
      · intro hp
        obtain ⟨i, hiK, rfl⟩ := Finset.mem_image.1 hp
        exact hBlkB.1 anchorB (Finset.mem_insert_self _ _) _
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hiK))
    · rintro ⟨hAB, hR⟩
      have hB : ∀ x : Fin 8, π anchorB x ↔ x ∈ insert anchorB (K.image weakIdx) := by
        intro x; rcases terminalEquiv.surjective x with ⟨y, rfl⟩
        rw [show anchorB = terminalEquiv (.inl true) from rfl, map_terminalEquiv_apply]
        rcases y with b | p
        · cases b
          · simp only [Finset.mem_insert, Finset.mem_image]
            constructor
            · intro h; exact absurd (π₀.symm' h) hAB
            · rintro (h0 | ⟨i, _, hi⟩)
              · exact absurd h0 (by decide)
              · exact absurd hi (probeIdx_ne_anchorA (weakProbe i))
          · simp [terminalEquiv]
        · rw [hR p]
          change p ∈ K.image weakProbe ↔ probeIdx p ∈ insert anchorB (K.image weakIdx)
          rw [Finset.mem_insert, Finset.mem_image, Finset.mem_image]
          constructor
          · rintro ⟨i, hiK, rfl⟩; exact Or.inr ⟨i, hiK, rfl⟩
          · rintro (h0 | ⟨i, hiK, hi⟩)
            · exact absurd h0 (probeIdx_ne_anchorB p)
            · exact ⟨i, hiK,
                probeIdx_injective (show probeIdx (weakProbe i) = probeIdx p from hi)⟩
      exact ⟨fun h => hAB ((map_terminalEquiv_apply π₀ (.inl false) (.inl true)).1 h),
        ⟨fun x hx y hy => π.trans' (π.symm' ((hB x).2 hx)) ((hB y).2 hy),
          fun x hx y hxy => (hB y).1 (π.trans' ((hB x).2 hx) hxy)⟩⟩
  have hSing_iff : (∀ x : Fin 8, x ∉ J₈ → x ≠ anchorA → x ≠ anchorB →
        x ∉ B.image weakIdx → x ∉ K.image weakIdx → IsSingleton π x) ↔
      (∀ p : Fin 6, p ∉ B.image weakProbe → p ∉ K.image weakProbe → p ∉ J₀ →
        ∀ u, π₀ (.inr p) u → u = .inr p) := by
    constructor
    · intro h p hpB hpK hpJ u hpu
      have h1 : probeIdx p ∉ J₈ := fun hm => by
        rw [← hJ_img] at hm
        obtain ⟨q, hq, hqp⟩ := Finset.mem_image.1 hm
        exact hpJ (probeIdx_injective hqp ▸ hq)
      have h2 : probeIdx p ∉ B.image weakIdx := fun hm => by
        obtain ⟨i, hi, hip⟩ := Finset.mem_image.1 hm
        have hpeq : weakProbe i = p :=
          probeIdx_injective (show probeIdx (weakProbe i) = probeIdx p from hip)
        exact hpB (hpeq ▸ Finset.mem_image_of_mem _ hi)
      have h3 : probeIdx p ∉ K.image weakIdx := fun hm => by
        obtain ⟨i, hi, hip⟩ := Finset.mem_image.1 hm
        have hpeq : weakProbe i = p :=
          probeIdx_injective (show probeIdx (weakProbe i) = probeIdx p from hip)
        exact hpK (hpeq ▸ Finset.mem_image_of_mem _ hi)
      have heq := h (probeIdx p) h1 (probeIdx_ne_anchorA p) (probeIdx_ne_anchorB p) h2 h3
        (terminalEquiv u) ((map_terminalEquiv_apply π₀ (.inr p) u).2 hpu)
      exact terminalEquiv.injective heq
    · intro h x hxJ hxA hxB hxBk hxKk y hxy
      rcases terminalEquiv.surjective x with ⟨ux, rfl⟩
      rcases terminalEquiv.surjective y with ⟨uy, rfl⟩
      rcases ux with b | p
      · cases b
        · exact absurd rfl hxA
        · exact absurd rfl hxB
      · have hpJ : p ∉ J₀ := fun hp => hxJ (hJ_img ▸ Finset.mem_image_of_mem _ hp)
        have hpB : p ∉ B.image weakProbe := fun hp => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
          exact hxBk (Finset.mem_image_of_mem _ hi)
        have hpK : p ∉ K.image weakProbe := fun hp => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
          exact hxKk (Finset.mem_image_of_mem _ hi)
        have heq := h p hpB hpK hpJ uy ((map_terminalEquiv_apply π₀ (.inr p) uy).1 hxy)
        exact congrArg terminalEquiv heq
  constructor
  · rintro ⟨hAB, hJ, hA, hB, hS⟩
    obtain ⟨hAB', hL⟩ := hBlkA_iff.1 ⟨hAB, hA⟩
    obtain ⟨_, hR⟩ := hBlkB_iff.1 ⟨hAB, hB⟩
    obtain ⟨hJ1, hJ2⟩ := hJblk_iff.1 hJ
    exact ⟨hAB', hL, hR, hJ1, hJ2, hSing_iff.1 hS⟩
  · rintro ⟨hAB', hL, hR, hJ1, hJ2, hS⟩
    obtain ⟨hAB, hA⟩ := hBlkA_iff.2 ⟨hAB', hL⟩
    obtain ⟨_, hB⟩ := hBlkB_iff.2 ⟨hAB', hR⟩
    exact ⟨hAB, hJblk_iff.2 ⟨hJ1, hJ2⟩, hA, hB, hSing_iff.2 hS⟩

private theorem screenForwardEvent_two_breaks_merged_iff {m : ℕ}
    {r : Fin m → StageOutcome (Fin 6)} (hfp : NoFreePairs r) {s t : Fin m} (hst : s < t)
    (hbrk : ∀ z, (r z).isBroken = decide (z = s ∨ z = t))
    {j i : Fin 4} (hij : i ≠ j) :
    (StageOutcome.projectChain r).map terminalEquiv ∈ screenForwardEvent j {i} {i} ↔
      leftSegHits r s = ({i} : Finset (Fin 4)).image weakProbe ∧
      midSegHits r s t = screenTriple j ∧
      rightSegHits r t = ({i} : Finset (Fin 4)).image weakProbe := by
  classical
  set π₀ := StageOutcome.projectChain r
  set π := π₀.map terminalEquiv
  set J₈ : Finset (Fin 8) := {screenC, screenD, weakIdx j}
  set J₀ : Finset (Fin 6) := screenTriple j
  have hJ_img : J₀.image probeIdx = J₈ := by
    ext x
    simp only [J₀, J₈, screenTriple, Finset.image_insert, Finset.image_singleton,
      probeIdx_screenProbe, probeIdx_weakProbe, Finset.mem_insert, Finset.mem_singleton]
    rfl
  have hJcard : 2 ≤ J₀.card := by rw [card_screenTriple]; omega
  have hJblk_iff := isExactBlock_screenTriple_iff π₀ j
  have hiJ₀ : weakProbe i ∉ J₀ := by
    intro h
    simp only [J₀, screenTriple, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact weakProbe_ne_screenProbe i 0 h
    · exact weakProbe_ne_screenProbe i 1 h
    · exact hij (weakProbe_injective h)
  have hnd : ¬Disjoint ({i} : Finset (Fin 4)) {i} := by simp
  rw [Finset.image_singleton]
  rw [← projectChain_two_breaks_merged_iff hfp hst hbrk hJcard hiJ₀]
  unfold screenForwardEvent
  rw [ite_eq_right hnd, Finset.union_self, Finset.image_singleton]
  change (IsExactBlock π J₈ ∧ IsExactBlock π {anchorA, anchorB, weakIdx i} ∧
      ∀ x : Fin 8, x ∉ J₈ → x ≠ anchorA → x ≠ anchorB →
        x ∉ ({weakIdx i} : Finset (Fin 8)) → IsSingleton π x) ↔ _
  have hBlkM_iff : IsExactBlock π {anchorA, anchorB, weakIdx i} ↔
      (π₀ (.inl false) (.inl true) ∧
        ∀ p : Fin 6, π₀ (.inl false) (.inr p) ↔ p = weakProbe i) := by
    constructor
    · intro hM
      refine ⟨(map_terminalEquiv_apply π₀ (.inl false) (.inl true)).1
          (hM.1 anchorA (by simp) anchorB (by simp)), fun p => ?_⟩
      rw [← map_terminalEquiv_apply π₀ (.inl false) (.inr p)]
      change π anchorA (probeIdx p) ↔ p = weakProbe i
      constructor
      · intro h
        have hm := hM.2 anchorA (by simp) (probeIdx p) h
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h0 | h1 | h2
        · exact absurd h0 (probeIdx_ne_anchorA p)
        · exact absurd h1 (probeIdx_ne_anchorB p)
        · exact probeIdx_injective h2
      · rintro rfl
        exact hM.1 anchorA (by simp) (weakIdx i) (by simp)
    · rintro ⟨hAB, hL⟩
      have hA : ∀ x : Fin 8, π anchorA x ↔
          x ∈ ({anchorA, anchorB, weakIdx i} : Finset (Fin 8)) := by
        intro x; rcases terminalEquiv.surjective x with ⟨y, rfl⟩
        rw [show anchorA = terminalEquiv (.inl false) from rfl, map_terminalEquiv_apply]
        rcases y with b | p
        · cases b
          · simp [terminalEquiv]
          · simp [terminalEquiv, anchorB, hAB]
        · rw [hL p]
          simp only [terminalEquiv, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro rfl; exact Or.inr (Or.inr rfl)
          · rintro (h0 | h1 | h2)
            · exact absurd h0 (probeIdx_ne_anchorA p)
            · exact absurd h1 (probeIdx_ne_anchorB p)
            · exact probeIdx_injective h2
      exact ⟨fun x hx y hy => π.trans' (π.symm' ((hA x).2 hx)) ((hA y).2 hy),
        fun x hx y hxy => (hA y).1 (π.trans' ((hA x).2 hx) hxy)⟩
  have hSing_iff : (∀ x : Fin 8, x ∉ J₈ → x ≠ anchorA → x ≠ anchorB →
        x ∉ ({weakIdx i} : Finset (Fin 8)) → IsSingleton π x) ↔
      (∀ p : Fin 6, p ≠ weakProbe i → p ∉ J₀ →
        ∀ u, π₀ (.inr p) u → u = .inr p) := by
    constructor
    · intro h p hpi hpJ u hpu
      have h1 : probeIdx p ∉ J₈ := fun hm => by
        rw [← hJ_img] at hm
        obtain ⟨q, hq, hqp⟩ := Finset.mem_image.1 hm
        exact hpJ (probeIdx_injective hqp ▸ hq)
      have h2 : probeIdx p ∉ ({weakIdx i} : Finset (Fin 8)) := by
        simp only [Finset.mem_singleton]
        intro heq; exact hpi (probeIdx_injective heq)
      have heq := h (probeIdx p) h1 (probeIdx_ne_anchorA p) (probeIdx_ne_anchorB p) h2
        (terminalEquiv u) ((map_terminalEquiv_apply π₀ (.inr p) u).2 hpu)
      exact terminalEquiv.injective heq
    · intro h x hxJ hxA hxB hxi y hxy
      rcases terminalEquiv.surjective x with ⟨ux, rfl⟩
      rcases terminalEquiv.surjective y with ⟨uy, rfl⟩
      rcases ux with b | p
      · cases b
        · exact absurd rfl hxA
        · exact absurd rfl hxB
      · have hpJ : p ∉ J₀ := fun hp => hxJ (hJ_img ▸ Finset.mem_image_of_mem _ hp)
        have hpi : p ≠ weakProbe i := fun hp => hxi (by rw [hp]; simp [terminalEquiv])
        have heq := h p hpi hpJ uy ((map_terminalEquiv_apply π₀ (.inr p) uy).1 hxy)
        exact congrArg terminalEquiv heq
  constructor
  · rintro ⟨hJ, hM, hS⟩
    obtain ⟨hAB, hL⟩ := hBlkM_iff.1 hM
    obtain ⟨hJ1, hJ2⟩ := hJblk_iff.1 hJ
    exact ⟨hAB, hL, hJ1, hJ2, hSing_iff.1 hS⟩
  · rintro ⟨hAB, hL, hJ1, hJ2, hS⟩
    exact ⟨hJblk_iff.2 ⟨hJ1, hJ2⟩, hBlkM_iff.2 ⟨hAB, hL⟩, hSing_iff.2 hS⟩

/-- At two breaks the forward event prescribes the three segment hit sets exactly. -/
theorem screenForwardEvent_two_breaks_iff {m : ℕ} {r : Fin m → StageOutcome (Fin 6)}
    (hfp : NoFreePairs r) {s t : Fin m} (hst : s < t)
    (hbrk : ∀ z, (r z).isBroken = decide (z = s ∨ z = t))
    {j : Fin 4} {B K : Finset (Fin 4)} (hV : ValidExt j B K) :
    (StageOutcome.projectChain r).map terminalEquiv ∈ screenForwardEvent j B K ↔
      leftSegHits r s = B.image weakProbe ∧
      midSegHits r s t = screenTriple j ∧
      rightSegHits r t = K.image weakProbe := by
  by_cases hBK : Disjoint B K
  · exact screenForwardEvent_two_breaks_disjoint_iff hfp hst hbrk hV.1 hV.2.1 hBK
  · rcases hV.2.2 with rfl | ⟨hBc, hKc⟩
    · exact absurd (Finset.disjoint_empty_right B) hBK
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hBc
    obtain ⟨k, rfl⟩ := Finset.card_eq_one.1 hKc
    have hik : i = k := by by_contra hne; exact hBK (Finset.disjoint_singleton.2 hne)
    subst hik
    have hij : i ≠ j := fun h => hV.1 (h ▸ Finset.mem_singleton_self i)
    exact screenForwardEvent_two_breaks_merged_iff hfp hst hbrk hij

/-- A merged exterior uses its weak probe twice, retaining the full forward degree. -/
theorem screenForwardEvent_weakCount (C : SerialChain (Fin 6))
    {r : Fin C.len → StageOutcome (Fin 6)} (hdisj : HasDisjBreaks r)
    (hbrk : ∃ z, (r z).isBroken = true)
    {j : Fin 4} {B K : Finset (Fin 4)} (hV : ValidExt j B K)
    (hmem : (StageOutcome.projectChain r).map terminalEquiv ∈ screenForwardEvent j B K) :
    B.card + K.card + 1 ≤ recordWeakCount C r := by
  by_cases hBK : Disjoint B K
  · unfold screenForwardEvent at hmem
    rw [ite_eq_left hBK] at hmem
    let Sw : Finset (Fin 4) := insert j (B ∪ K)
    have hjBK : j ∉ B ∪ K := by
      simp only [Finset.mem_union, not_or]; exact ⟨hV.1, hV.2.1⟩
    have hSw_card : Sw.card = B.card + K.card + 1 := by
      rw [Finset.card_insert_of_notMem hjBK, Finset.card_union_of_disjoint hBK]
    rw [← hSw_card]
    refine recordWeakCount_ge_card_nonsingleton C r Sw fun i hi hiSingle => ?_
    have hrel : ∃ x : Bool ⊕ Fin 6, x ≠ .inr (weakProbe i) ∧
        StageOutcome.projectChain r (.inr (weakProbe i)) x := by
      rcases Finset.mem_insert.1 hi with rfl | hiBK
      · have hJ := hmem.2.1.1 (weakIdx i) (by simp) screenC (by simp)
        refine ⟨.inr (screenProbe 0), ?_,
          (map_terminalEquiv_apply _ (.inr (weakProbe i)) (.inr (screenProbe 0))).1 hJ⟩
        intro h; exact weakProbe_ne_screenProbe i 0 (Sum.inr.inj h).symm
      · rcases Finset.mem_union.1 hiBK with hiB | hiK
        · have hA := hmem.2.2.1.1 (weakIdx i)
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hiB)) anchorA
            (Finset.mem_insert_self _ _)
          exact ⟨.inl false, by simp, (map_terminalEquiv_apply _ (.inr (weakProbe i))
            (.inl false)).1 hA⟩
        · have hB := hmem.2.2.2.1.1 (weakIdx i)
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hiK)) anchorB
            (Finset.mem_insert_self _ _)
          exact ⟨.inl true, by simp, (map_terminalEquiv_apply _ (.inr (weakProbe i))
            (.inl true)).1 hB⟩
    obtain ⟨x, hne, hr⟩ := hrel
    exact hne (hiSingle x hr)
  · rcases hV.2.2 with rfl | ⟨hBc, hKc⟩
    · exact absurd (Finset.disjoint_empty_right B) hBK
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hBc
    obtain ⟨k, rfl⟩ := Finset.card_eq_one.1 hKc
    have hik : i = k := by
      by_contra hne; exact hBK (Finset.disjoint_singleton.2 hne)
    subst hik
    have hij : i ≠ j := fun h => hV.1 (h ▸ Finset.mem_singleton_self i)
    unfold screenForwardEvent at hmem
    rw [ite_eq_right hBK, Finset.union_self, Finset.image_singleton] at hmem
    have hcon : StageOutcome.projectChain r (.inl false) (.inl true) :=
      (map_terminalEquiv_apply _ (.inl false) (.inl true)).1
        (hmem.2.1.1 anchorA (by simp) anchorB (by simp))
    have honly : ∀ p : Fin 6, StageOutcome.projectChain r (.inl false) (.inr p) →
        p = weakProbe i := by
      intro p hp
      have hm := hmem.2.1.2 anchorA (by simp) (probeIdx p)
        ((map_terminalEquiv_apply _ (.inl false) (.inr p)).2 hp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h0 | h1 | h2
      · exact absurd h0 (probeIdx_ne_anchorA p)
      · exact absurd h1 (probeIdx_ne_anchorB p)
      · exact probeIdx_injective h2
    obtain ⟨z₁, z₂, hz12, hz1, hz2⟩ :=
      projectChain_anchor_probe_two_stages hdisj hbrk hcon honly
    have hi_ge2 : 2 ≤ ∑ z : Fin C.len, (r z).incidenceCount {weakProbe i} := by
      calc 2 = (r z₁).incidenceCount {weakProbe i} + (r z₂).incidenceCount {weakProbe i} := by
            omega
        _ = ∑ z ∈ ({z₁, z₂} : Finset (Fin C.len)), (r z).incidenceCount {weakProbe i} := by
            rw [Finset.sum_pair hz12]
        _ ≤ ∑ z : Fin C.len, (r z).incidenceCount {weakProbe i} :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hj_ge1 : 1 ≤ ∑ z : Fin C.len, (r z).incidenceCount {weakProbe j} := by
      have hJ := hmem.1.1 (weakIdx j) (by simp) screenC (by simp)
      have hne : (Sum.inr (screenProbe 0) : Bool ⊕ Fin 6) ≠ .inr (weakProbe j) := fun h =>
        weakProbe_ne_screenProbe j 0 (Sum.inr.inj h).symm
      obtain ⟨z, hz⟩ := exists_incidence_of_not_singleton hne
        ((map_terminalEquiv_apply _ (.inr (weakProbe j)) (.inr (screenProbe 0))).1 hJ)
      calc 1 = (r z).incidenceCount {weakProbe j} := hz.symm
        _ ≤ ∑ w : Fin C.len, (r w).incidenceCount {weakProbe j} :=
            Finset.single_le_sum (f := fun w => (r w).incidenceCount {weakProbe j})
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)
    have hsub : ({weakProbe i, weakProbe j} : Finset (Fin 6)) ⊆ weakProbeSet := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hne_ij : weakProbe i ≠ weakProbe j := fun h => hij (weakProbe_injective h)
    calc ({i} : Finset (Fin 4)).card + ({i} : Finset (Fin 4)).card + 1 = 2 + 1 := by simp
      _ ≤ (∑ z : Fin C.len, (r z).incidenceCount {weakProbe i}) +
            (∑ z : Fin C.len, (r z).incidenceCount {weakProbe j}) := Nat.add_le_add hi_ge2 hj_ge1
      _ = ∑ p ∈ ({weakProbe i, weakProbe j} : Finset (Fin 6)),
            ∑ z : Fin C.len, (r z).incidenceCount {p} :=
          (Finset.sum_pair (f := fun p => ∑ z : Fin C.len, (r z).incidenceCount {p}) hne_ij).symm
      _ ≤ recordWeakCount C r := sum_incidenceCount_le_recordWeakCount C r hsub

end Percolation.BondChain.Screens
