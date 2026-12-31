/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Screens.Layers

/-!
# The arm event in the first two layers

See `GUIDE.md` §10. A left arm cannot occur without a break. With one break its exact
weak sets and the permissions on the right segment characterize it. The weak sets give a
lower bound for the degree in the weighted norm.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.Screens

/-- At one break, the two weak hit sets and the screen permission characterize a left arm. -/
theorem screenArmLeftEvent_one_break_iff {m : ℕ} {r : Fin m → StageOutcome (Fin 6)}
    (hfp : NoFreePairs r) {s : Fin m} (hbrk : ∀ z, (r z).isBroken = decide (z = s))
    (B : Finset (Fin 4)) (T : Finset (Fin 2)) (jOpt : Option (Fin 4))
    (hjB : ∀ j, jOpt = some j → j ∉ B) :
    (StageOutcome.projectChain r).map terminalEquiv ∈ screenArmLeftEvent B T jOpt ↔
      (∀ i : Fin 4, weakProbe i ∈ leftSegHits r s ↔ i ∈ B) ∧
      (∀ i : Fin 4, weakProbe i ∈ rightSegHits r s ↔ jOpt = some i) ∧
      (∀ sc : Fin 2, screenProbe sc ∉ leftSegHits r s ∧
        (sc ∉ T → screenProbe sc ∉ rightSegHits r s)) := by
  classical
  set π₀ := StageOutcome.projectChain r
  set π := π₀.map terminalEquiv
  constructor
  · intro hmem
    obtain ⟨hAB, hBlkA, hjReq, hBlkB, hSing⟩ := hmem
    set L₀ : Finset (Fin 6) := B.image weakProbe
    set R₀ : Finset (Fin 6) := Finset.univ.filter fun p => π₀ (.inl true) (.inr p)
    have hL0_iff : ∀ p : Fin 6, π₀ (.inl false) (.inr p) ↔ p ∈ L₀ := by
      intro p
      rw [← map_terminalEquiv_apply π₀ (.inl false) (.inr p)]
      change π anchorA (probeIdx p) ↔ p ∈ B.image weakProbe
      constructor
      · intro h
        have hmemA := hBlkA.2 anchorA (Finset.mem_insert_self _ _) (probeIdx p) h
        rcases Finset.mem_insert.1 hmemA with h0 | h1
        · exact absurd h0 (probeIdx_ne_anchorA p)
        · obtain ⟨i, hiB, hi⟩ := Finset.mem_image.1 h1
          have hpeq : p = weakProbe i := probeIdx_injective hi.symm
          exact hpeq ▸ Finset.mem_image_of_mem _ hiB
      · intro hp
        obtain ⟨i, hiB, rfl⟩ := Finset.mem_image.1 hp
        exact hBlkA.1 anchorA (Finset.mem_insert_self _ _) (weakIdx i)
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hiB))
    have hR0_iff : ∀ p : Fin 6, π₀ (.inl true) (.inr p) ↔ p ∈ R₀ :=
      fun p => by simp [R₀]
    have hLR : Disjoint L₀ R₀ := by
      rw [Finset.disjoint_left]
      intro p hpL hpR
      exact hAB ((map_terminalEquiv_apply π₀ (.inl false) (.inl true)).2
        (π₀.trans' ((hL0_iff p).2 hpL) (π₀.symm' ((hR0_iff p).2 hpR))))
    have hproj := (projectChain_one_break_iff hfp hbrk hLR).1
      ⟨fun h => hAB ((map_terminalEquiv_apply π₀ (.inl false) (.inl true)).2 h),
        hL0_iff, hR0_iff, fun p q hpL hpR hpq => by
          have hnotA : ¬π anchorA (probeIdx p) := fun h =>
            hpL ((hL0_iff p).1 ((map_terminalEquiv_apply π₀ (.inl false) (.inr p)).1 h))
          have hnotB : ¬π anchorB (probeIdx p) := fun h =>
            hpR ((hR0_iff p).1 ((map_terminalEquiv_apply π₀ (.inl true) (.inr p)).1 h))
          have hq := hSing (probeIdx p) hnotA hnotB (probeIdx q)
            ((map_terminalEquiv_apply π₀ (.inr p) (.inr q)).2 hpq)
          exact (probeIdx_injective hq).symm⟩
    rw [hproj.1, hproj.2]
    refine ⟨fun i => ?_, fun i => ?_, fun sc => ⟨?_, fun hT hsc => ?_⟩⟩
    · simp [L₀, weakProbe_injective.eq_iff]
    · rw [← hR0_iff, ← map_terminalEquiv_apply π₀ (.inl true) (.inr (weakProbe i))]
      change π anchorB (weakIdx i) ↔ jOpt = some i
      constructor
      · intro h
        rcases hBlkB (weakIdx i) h with h0 | ⟨j, hj, hij⟩ | hsc
        · exact absurd h0 (probeIdx_ne_anchorB (weakProbe i))
        · rw [hj, weakIdx_injective hij]
        · obtain ⟨sc, _, hsc⟩ := Finset.mem_image.1 hsc
          exact absurd hsc.symm (weakIdx_ne_screenIdx i sc)
      · intro hj; exact hjReq i hj
    · intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h
      exact weakProbe_ne_screenProbe i sc hi
    · have hrel : π anchorB (screenIdx sc) :=
        (map_terminalEquiv_apply π₀ (.inl true) (.inr (screenProbe sc))).2
          ((hR0_iff _).2 hsc)
      rcases hBlkB (screenIdx sc) hrel with h0 | ⟨j, _, hj⟩ | hsc'
      · exact absurd h0 (probeIdx_ne_anchorB (screenProbe sc))
      · exact absurd hj (weakIdx_ne_screenIdx j sc).symm
      · obtain ⟨sc', hsc'T, hsc'⟩ := Finset.mem_image.1 hsc'
        exact hT (screenIdx_injective hsc' ▸ hsc'T)
  · rintro ⟨hL, hR, hsc⟩
    set L₀ := leftSegHits r s
    set R₀ := rightSegHits r s
    have hLR : Disjoint L₀ R₀ := by
      rw [Finset.disjoint_left]
      intro p hpL hpR
      rcases probe_eq_weak_or_screen p with ⟨i, rfl⟩ | ⟨sc, rfl⟩
      · exact hjB i ((hR i).1 hpR) ((hL i).1 hpL)
      · exact (hsc sc).1 hpL
    obtain ⟨hAB, hLA, hRB, hSing⟩ := (projectChain_one_break_iff hfp hbrk hLR).2 ⟨rfl, rfl⟩
    have hA_iff : ∀ x : Fin 8, π anchorA x ↔ x ∈ insert anchorA (B.image weakIdx) := by
      intro x
      rcases terminalEquiv.surjective x with ⟨y, rfl⟩
      rw [show anchorA = terminalEquiv (.inl false) from rfl, map_terminalEquiv_apply]
      rcases y with b | p
      · cases b
        · simp [terminalEquiv]
        · simp only [Finset.mem_insert, Finset.mem_image, hAB, false_iff, not_or]
          exact ⟨by decide, fun ⟨i, _, hi⟩ => probeIdx_ne_anchorB (weakProbe i) hi⟩
      · rw [hLA p]
        rcases probe_eq_weak_or_screen p with ⟨i, rfl⟩ | ⟨sc, rfl⟩
        · change weakProbe i ∈ L₀ ↔ weakIdx i ∈ insert anchorA (B.image weakIdx)
          rw [hL i, Finset.mem_insert, Finset.mem_image]
          constructor
          · exact fun hi => Or.inr ⟨i, hi, rfl⟩
          · rintro (h0 | ⟨k, hkB, hk⟩)
            · exact absurd h0 (probeIdx_ne_anchorA (weakProbe i))
            · exact weakIdx_injective hk ▸ hkB
        · change screenProbe sc ∈ L₀ ↔ screenIdx sc ∈ insert anchorA (B.image weakIdx)
          simp only [(hsc sc).1, false_iff, Finset.mem_insert, Finset.mem_image, not_or]
          exact ⟨probeIdx_ne_anchorA (screenProbe sc),
            fun ⟨i, _, hi⟩ => weakIdx_ne_screenIdx i sc hi⟩
    refine ⟨fun h => hAB ((map_terminalEquiv_apply π₀ (.inl false) (.inl true)).1 h),
      ⟨fun x hx y hy => π.trans' (π.symm' ((hA_iff x).2 hx)) ((hA_iff y).2 hy),
        fun x hx y hxy => (hA_iff y).1 (π.trans' ((hA_iff x).2 hx) hxy)⟩,
      fun j hj => (map_terminalEquiv_apply π₀ (.inl true) (.inr (weakProbe j))).2
        ((hRB (weakProbe j)).2 ((hR j).2 hj)),
      fun x hx => ?_, fun x hxA hxB y hxy => ?_⟩
    · rcases terminalEquiv.surjective x with ⟨y, rfl⟩
      have hy := (map_terminalEquiv_apply π₀ (.inl true) y).1 hx
      rcases y with b | p
      · cases b
        · exact absurd (π₀.symm' hy) hAB
        · exact Or.inl rfl
      · have hpR : p ∈ R₀ := (hRB p).1 hy
        rcases probe_eq_weak_or_screen p with ⟨i, rfl⟩ | ⟨sc, rfl⟩
        · exact Or.inr (Or.inl ⟨i, (hR i).1 hpR, rfl⟩)
        · refine Or.inr (Or.inr (Finset.mem_image_of_mem _ ?_))
          by_contra hT; exact (hsc sc).2 hT hpR
    · rcases terminalEquiv.surjective x with ⟨ux, rfl⟩
      rcases terminalEquiv.surjective y with ⟨uy, rfl⟩
      have hux_uy := (map_terminalEquiv_apply π₀ ux uy).1 hxy
      rcases ux with bx | px
      · cases bx
        · exact absurd (π.refl' anchorA) hxA
        · exact absurd (π.refl' anchorB) hxB
      · have hpxL : px ∉ L₀ := fun h =>
          hxA ((map_terminalEquiv_apply π₀ (.inl false) (.inr px)).2 ((hLA px).2 h))
        have hpxR : px ∉ R₀ := fun h =>
          hxB ((map_terminalEquiv_apply π₀ (.inl true) (.inr px)).2 ((hRB px).2 h))
        rcases uy with by_ | py
        · cases by_
          · exact absurd ((map_terminalEquiv_apply π₀ (.inl false) (.inr px)).2
              (π₀.symm' hux_uy)) hxA
          · exact absurd ((map_terminalEquiv_apply π₀ (.inl true) (.inr px)).2
              (π₀.symm' hux_uy)) hxB
        · exact congrArg terminalEquiv (congrArg Sum.inr (hSing px py hpxL hpxR hux_uy).symm)

/-- Each required weak hit contributes one degree to the arm event. -/
theorem screenArmLeftEvent_weakCount (C : SerialChain (Fin 6))
    {r : Fin C.len → StageOutcome (Fin 6)} {B : Finset (Fin 4)} {T : Finset (Fin 2)}
    {jOpt : Option (Fin 4)} (hjB : ∀ j, jOpt = some j → j ∉ B)
    (hmem : (StageOutcome.projectChain r).map terminalEquiv ∈ screenArmLeftEvent B T jOpt) :
    B.card + (if jOpt.isSome then 1 else 0) ≤ recordWeakCount C r := by
  let Sw : Finset (Fin 4) := match jOpt with | none => B | some j => insert j B
  have hSw_card : Sw.card = B.card + (if jOpt.isSome then 1 else 0) := by
    cases jOpt with
    | none => simp [Sw]
    | some j => simp [Sw, Finset.card_insert_of_notMem (hjB j rfl)]
  rw [← hSw_card]
  refine recordWeakCount_ge_card_nonsingleton C r Sw fun i hi hiSingle => ?_
  have hrel : ∃ x : Bool ⊕ Fin 6, x ≠ .inr (weakProbe i) ∧
      StageOutcome.projectChain r (.inr (weakProbe i)) x := by
    cases jOpt with
    | none =>
      have hA := hmem.2.1.1 (weakIdx i)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)) anchorA
        (Finset.mem_insert_self _ _)
      exact ⟨.inl false, by simp, (map_terminalEquiv_apply _ (.inr (weakProbe i))
        (.inl false)).1 hA⟩
    | some j =>
      rcases Finset.mem_insert.1 hi with rfl | hiB
      · have hB := hmem.2.2.1 i rfl
        exact ⟨.inl true, by simp, (StageOutcome.projectChain r).symm'
          ((map_terminalEquiv_apply _ (.inl true) (.inr (weakProbe i))).1 hB)⟩
      · have hA := hmem.2.1.1 (weakIdx i)
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hiB)) anchorA
          (Finset.mem_insert_self _ _)
        exact ⟨.inl false, by simp, (map_terminalEquiv_apply _ (.inr (weakProbe i))
          (.inl false)).1 hA⟩
  obtain ⟨x, hne, hr⟩ := hrel
  exact hne (hiSingle x hr)

end Percolation.BondChain.Screens
