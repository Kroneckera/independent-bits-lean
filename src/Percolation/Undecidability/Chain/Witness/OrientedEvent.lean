/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.BreakCases

/-!
# Orientation at one break

On the leading layer each specified probe must hit exactly its assigned side.
All other spokes are closed. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

private theorem spokePath_orientedEvent_oneBreak_mp {k : ℕ} (z : Fin k)
    (s : Fin 6 → Fin (k + 1) → Bool) {L R : Finset (Fin 4)}
    (hmem : spokePathPart k (spineOneBreak z) s ∈ orientedEvent L R) :
    ∀ p : Fin 6,
      if h4 : p.val < 4 then
        let i : Fin 4 := ⟨p.val, h4⟩
        if i ∈ L then (∃ w : Fin (k + 1), w.val ≤ z.val ∧ s p w = true) ∧
          ∀ w : Fin (k + 1), z.val < w.val → s p w = false
        else if i ∈ R then (∃ w : Fin (k + 1), z.val < w.val ∧ s p w = true) ∧
          ∀ w : Fin (k + 1), w.val ≤ z.val → s p w = false
        else ∀ w : Fin (k + 1), s p w = false
      else ∀ w : Fin (k + 1), s p w = false := by
  let b := spineOneBreak z
  let ω := Sum.elim b fun pw : Fin 6 × Fin (k + 1) => s pw.1 pw.2
  rcases hmem with ⟨hnotAB, hblkA, hblkB, hsing⟩
  intro p
  have hhitL (p' : Fin 6) {w : Fin (k + 1)} (hw : w.val ≤ z.val) (hsw : s p' w = true) :
      spokePathPart k b s anchorA (probeIdx p') := by
    change (spokePathNetwork k).conn ω (spokePathTerm k anchorA) (spokePathTerm k (probeIdx p'))
    rw [spokePathTerm_anchorA, spokePathTerm_probeIdx]
    exact Relation.EqvGen.trans _ _ _ (spokePath_spineOneBreak_conn_left z s hw)
      (Relation.EqvGen.symm _ _ (spokePath_conn_spoke b s hsw))
  have hhitR (p' : Fin 6) {w : Fin (k + 1)} (hw : z.val < w.val) (hsw : s p' w = true) :
      spokePathPart k b s anchorB (probeIdx p') := by
    change (spokePathNetwork k).conn ω (spokePathTerm k anchorB) (spokePathTerm k (probeIdx p'))
    rw [spokePathTerm_anchorB, spokePathTerm_probeIdx]
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (spokePath_spineOneBreak_conn_right z s hw))
      (Relation.EqvGen.symm _ _ (spokePath_conn_spoke b s hsw))
  by_cases h4 : p.val < 4
  · simp only [h4, ↓reduceDIte]
    by_cases hiL : (⟨p.val, h4⟩ : Fin 4) ∈ L
    · simp only [hiL, ↓reduceIte]
      let i : Fin 4 := ⟨p.val, h4⟩
      have hp_eq : p = weakProbe i := Fin.ext rfl
      have hrel : spokePathPart k b s (probeIdx p) anchorA := by
        rw [hp_eq]
        exact (spokePathPart k b s).symm
          (hblkA.1 anchorA (by simp) (weakIdx i)
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hiL)))
      have hconn : (spokePathNetwork k).conn ω (.inr p) (.inl 0) := by
        change (spokePathNetwork k).conn ω (spokePathTerm k (probeIdx p))
          (spokePathTerm k anchorA) at hrel
        rwa [spokePathTerm_probeIdx, spokePathTerm_anchorA] at hrel
      obtain ⟨w₀, hw₀⟩ := spokePath_exists_spoke_of_conn_probe b s hconn (by simp)
      have hnoR : ∀ w : Fin (k + 1), z.val < w.val → s p w = false := fun w hw => by
        by_contra hsf
        have hst : s p w = true := Bool.eq_true_of_not_eq_false hsf
        exact hnotAB ((spokePathPart k b s).trans ((spokePathPart k b s).symm hrel)
          ((spokePathPart k b s).symm (hhitR p hw hst)))
      refine ⟨⟨w₀, ?_, hw₀⟩, hnoR⟩
      by_contra hgt; push Not at hgt; rw [hnoR w₀ hgt] at hw₀; exact Bool.false_ne_true hw₀
    · simp only [hiL, ↓reduceIte]
      by_cases hiR : (⟨p.val, h4⟩ : Fin 4) ∈ R
      · simp only [hiR, ↓reduceIte]
        let i : Fin 4 := ⟨p.val, h4⟩
        have hp_eq : p = weakProbe i := Fin.ext rfl
        have hrel : spokePathPart k b s (probeIdx p) anchorB := by
          rw [hp_eq]
          exact (spokePathPart k b s).symm
            (hblkB.1 anchorB (by simp) (weakIdx i)
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hiR)))
        have hconn : (spokePathNetwork k).conn ω (.inr p) (.inl (Fin.last k)) := by
          change (spokePathNetwork k).conn ω (spokePathTerm k (probeIdx p))
            (spokePathTerm k anchorB) at hrel
          rwa [spokePathTerm_probeIdx, spokePathTerm_anchorB] at hrel
        obtain ⟨w₀, hw₀⟩ := spokePath_exists_spoke_of_conn_probe b s hconn (by simp)
        have hnoL : ∀ w : Fin (k + 1), w.val ≤ z.val → s p w = false := fun w hw => by
          by_contra hsf
          have hst : s p w = true := Bool.eq_true_of_not_eq_false hsf
          exact hnotAB ((spokePathPart k b s).trans (hhitL p hw hst) hrel)
        refine ⟨⟨w₀, ?_, hw₀⟩, hnoL⟩
        by_contra hle; push Not at hle; rw [hnoL w₀ hle] at hw₀; exact Bool.false_ne_true hw₀
      · simp only [hiR, ↓reduceIte]
        intro w; by_contra hsf
        have hst : s p w = true := Bool.eq_true_of_not_eq_false hsf
        have hnotL : probeIdx p ∉ L.image weakIdx := by
          simp only [Finset.mem_image]; rintro ⟨j, hj, hjeq⟩
          have hval := congrArg Fin.val hjeq
          simp only [weakIdx, probeIdx] at hval
          have : (⟨p.val, h4⟩ : Fin 4) = j := Fin.ext (by dsimp only; omega)
          exact hiL (this ▸ hj)
        have hnotR : probeIdx p ∉ R.image weakIdx := by
          simp only [Finset.mem_image]; rintro ⟨j, hj, hjeq⟩
          have hval := congrArg Fin.val hjeq
          simp only [weakIdx, probeIdx] at hval
          have : (⟨p.val, h4⟩ : Fin 4) = j := Fin.ext (by dsimp only; omega)
          exact hiR (this ▸ hj)
        have hsng := hsing (probeIdx p) (probeIdx_ne_anchorA p) (probeIdx_ne_anchorB p) hnotL hnotR
        rcases le_or_gt w.val z.val with hle | hgt
        · exact probeIdx_ne_anchorA p
            (hsng anchorA ((spokePathPart k b s).symm (hhitL p hle hst))).symm
        · exact probeIdx_ne_anchorB p
            (hsng anchorB ((spokePathPart k b s).symm (hhitR p hgt hst))).symm
  · simp only [h4, ↓reduceDIte]
    intro w; by_contra hsf
    have hst : s p w = true := Bool.eq_true_of_not_eq_false hsf
    have hnotL : probeIdx p ∉ L.image weakIdx := by
      simp only [Finset.mem_image]; rintro ⟨j, _, hjeq⟩
      have := congrArg Fin.val hjeq; simp [probeIdx, weakIdx] at this; omega
    have hnotR : probeIdx p ∉ R.image weakIdx := by
      simp only [Finset.mem_image]; rintro ⟨j, _, hjeq⟩
      have := congrArg Fin.val hjeq; simp [probeIdx, weakIdx] at this; omega
    have hsng := hsing (probeIdx p) (probeIdx_ne_anchorA p) (probeIdx_ne_anchorB p) hnotL hnotR
    rcases le_or_gt w.val z.val with hle | hgt
    · exact probeIdx_ne_anchorA p (hsng anchorA ((spokePathPart k b s).symm (hhitL p hle hst))).symm
    · exact probeIdx_ne_anchorB p (hsng anchorB ((spokePathPart k b s).symm (hhitR p hgt hst))).symm

private theorem spokePath_orientedEvent_oneBreak_mpr {k : ℕ} (z : Fin k)
    (s : Fin 6 → Fin (k + 1) → Bool) {L R : Finset (Fin 4)} (hdisj : Disjoint L R)
    (hcond : ∀ p : Fin 6,
      if h4 : p.val < 4 then
        let i : Fin 4 := ⟨p.val, h4⟩
        if i ∈ L then (∃ w : Fin (k + 1), w.val ≤ z.val ∧ s p w = true) ∧
          ∀ w : Fin (k + 1), z.val < w.val → s p w = false
        else if i ∈ R then (∃ w : Fin (k + 1), z.val < w.val ∧ s p w = true) ∧
          ∀ w : Fin (k + 1), w.val ≤ z.val → s p w = false
        else ∀ w : Fin (k + 1), s p w = false
      else ∀ w : Fin (k + 1), s p w = false) :
    spokePathPart k (spineOneBreak z) s ∈ orientedEvent L R := by
  let b := spineOneBreak z
  let ω := Sum.elim b fun pw : Fin 6 × Fin (k + 1) => s pw.1 pw.2
  have hno_cross : ∀ p : Fin 6, ∀ w₁ w₂ : Fin (k + 1), s p w₁ = true → s p w₂ = true →
      (w₁.val ≤ z.val ↔ w₂.val ≤ z.val) := fun p w₁ w₂ h1 h2 => by
    have hp := hcond p
    by_cases h4 : p.val < 4
    · simp only [h4, ↓reduceDIte] at hp
      by_cases hiL : (⟨p.val, h4⟩ : Fin 4) ∈ L
      · simp only [hiL, ↓reduceIte] at hp
        have hle1 : w₁.val ≤ z.val := by by_contra hgt; push Not at hgt; simp [hp.2 w₁ hgt] at h1
        have hle2 : w₂.val ≤ z.val := by by_contra hgt; push Not at hgt; simp [hp.2 w₂ hgt] at h2
        exact ⟨fun _ => hle2, fun _ => hle1⟩
      · simp only [hiL, ↓reduceIte] at hp
        by_cases hiR : (⟨p.val, h4⟩ : Fin 4) ∈ R
        · simp only [hiR, ↓reduceIte] at hp
          have hgt1 : z.val < w₁.val := by by_contra hle; push Not at hle; simp [hp.2 w₁ hle] at h1
          have hgt2 : z.val < w₂.val := by by_contra hle; push Not at hle; simp [hp.2 w₂ hle] at h2
          exact ⟨fun h => absurd h (not_le.2 hgt1), fun h => absurd h (not_le.2 hgt2)⟩
        · simp only [hiR, ↓reduceIte] at hp; simp [hp w₁] at h1
    · simp only [h4, ↓reduceDIte] at hp; simp [hp w₁] at h1
  have hcut : ∀ {x y : Fin (k + 1) ⊕ Fin 6}, (spokePathNetwork k).conn ω x y →
      ((match x with | .inl w => w.val ≤ z.val | .inr p => ∃ w, w.val ≤ z.val ∧ s p w = true) ↔
       (match y with | .inl w => w.val ≤ z.val | .inr p => ∃ w, w.val ≤ z.val ∧ s p w = true)) :=
    fun hxy => spokePath_cut_invariant b s {w : Fin (k + 1) | w.val ≤ z.val}
      (fun z' hz' => by
        have hne : z' ≠ z := by simpa [b, spineOneBreak] using hz'
        have hval : z'.val ≠ z.val := fun h => hne (Fin.ext h)
        simp only [Set.mem_ofPred_eq, Fin.val_castSucc, Fin.val_succ]; omega)
      hno_cross hxy
  have hconnA (i : Fin 4) (hi : i ∈ L) : spokePathPart k b s anchorA (weakIdx i) := by
    have hp := hcond (weakProbe i)
    simp only [weakProbe, i.isLt, ↓reduceDIte, hi, ↓reduceIte] at hp
    rcases hp.1 with ⟨w, hw, hsw⟩
    change (spokePathNetwork k).conn ω (spokePathTerm k anchorA)
      (spokePathTerm k (probeIdx (weakProbe i)))
    rw [spokePathTerm_anchorA, spokePathTerm_probeIdx]
    exact Relation.EqvGen.trans _ _ _ (spokePath_spineOneBreak_conn_left z s hw)
      (Relation.EqvGen.symm _ _ (spokePath_conn_spoke b s hsw))
  have hconnB (i : Fin 4) (hi : i ∈ R) : spokePathPart k b s anchorB (weakIdx i) := by
    have hp := hcond (weakProbe i)
    have hniL : i ∉ L := Finset.disjoint_right.1 hdisj hi
    simp only [weakProbe, i.isLt, ↓reduceDIte, hniL, hi, ↓reduceIte] at hp
    rcases hp.1 with ⟨w, hw, hsw⟩
    change (spokePathNetwork k).conn ω (spokePathTerm k anchorB)
      (spokePathTerm k (probeIdx (weakProbe i)))
    rw [spokePathTerm_anchorB, spokePathTerm_probeIdx]
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (spokePath_spineOneBreak_conn_right z s hw))
      (Relation.EqvGen.symm _ _ (spokePath_conn_spoke b s hsw))
  have hnotAB : ¬spokePathPart k b s anchorA anchorB := fun h => by
    change (spokePathNetwork k).conn ω (spokePathTerm k anchorA) (spokePathTerm k anchorB) at h
    rw [spokePathTerm_anchorA, spokePathTerm_anchorB] at h
    have := (hcut h).1 (Nat.zero_le z.val)
    simp only [Fin.val_last] at this; omega
  have hsing_other : ∀ x : Fin 8, x ≠ anchorA → x ≠ anchorB →
      x ∉ L.image weakIdx → x ∉ R.image weakIdx → IsSingleton (spokePathPart k b s) x := by
    intro x hxA hxB hxL hxR
    rcases fin8_cases_term x with rfl | rfl | ⟨i, rfl⟩ | ⟨sc, rfl⟩
    · exact absurd rfl hxA
    · exact absurd rfl hxB
    · have hiL : i ∉ L := fun h => hxL (Finset.mem_image_of_mem _ h)
      have hiR : i ∉ R := fun h => hxR (Finset.mem_image_of_mem _ h)
      have hp := hcond (weakProbe i)
      have hlt4 : (weakProbe i).val < 4 := i.isLt
      have hi_eq : (⟨(weakProbe i).val, hlt4⟩ : Fin 4) = i := Fin.ext rfl
      simp only [hlt4, ↓reduceDIte, hi_eq, hiL, hiR, ↓reduceIte] at hp
      exact spokePath_probe_singleton_of_all_false b s (weakProbe i) hp
    · have hp := hcond (screenProbe sc)
      have h4 : ¬(screenProbe sc).val < 4 := by
        have : (screenProbe sc).val = sc.val + 4 := by simp [screenProbe]
        omega
      simp only [h4, ↓reduceDIte] at hp
      exact spokePath_probe_singleton_of_all_false b s (screenProbe sc) hp
  have hsc_notImg (sc : Fin 2) (S : Finset (Fin 4)) : screenIdx sc ∉ S.image weakIdx := by
    simp only [Finset.mem_image]; rintro ⟨i, _, h⟩
    have := congrArg Fin.val h; simp [weakIdx, screenIdx] at this; omega
  refine ⟨hnotAB, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hsing_other⟩
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_image] at hx hy
    have hxA : spokePathPart k b s anchorA x := by
      rcases hx with rfl | ⟨i, hi, rfl⟩
      · exact (spokePathPart k b s).refl _
      · exact hconnA i hi
    have hyA : spokePathPart k b s anchorA y := by
      rcases hy with rfl | ⟨i, hi, rfl⟩
      · exact (spokePathPart k b s).refl _
      · exact hconnA i hi
    exact (spokePathPart k b s).trans ((spokePathPart k b s).symm hxA) hyA
  · intro x hx y hxy
    simp only [Finset.mem_insert, Finset.mem_image] at hx ⊢
    have hxA : spokePathPart k b s anchorA x := by
      rcases hx with rfl | ⟨i, hi, rfl⟩
      · exact (spokePathPart k b s).refl _
      · exact hconnA i hi
    have hyA : spokePathPart k b s anchorA y := (spokePathPart k b s).trans hxA hxy
    rcases fin8_cases_term y with rfl | rfl | ⟨i, rfl⟩ | ⟨sc, rfl⟩
    · exact Or.inl rfl
    · exact absurd hyA hnotAB
    · by_cases hiL : i ∈ L
      · exact Or.inr ⟨i, hiL, rfl⟩
      · by_cases hiR : i ∈ R
        · exact absurd ((spokePathPart k b s).trans hyA
            ((spokePathPart k b s).symm (hconnB i hiR))) hnotAB
        · have hsng := hsing_other (weakIdx i) (probeIdx_ne_anchorA (weakProbe i))
            (probeIdx_ne_anchorB (weakProbe i))
            (by simp [weakIdx_injective.eq_iff, hiL]) (by simp [weakIdx_injective.eq_iff, hiR])
          exact absurd (hsng anchorA ((spokePathPart k b s).symm hyA)).symm
            (probeIdx_ne_anchorA (weakProbe i))
    · have hsng := hsing_other (screenIdx sc) (probeIdx_ne_anchorA (screenProbe sc))
        (probeIdx_ne_anchorB (screenProbe sc)) (hsc_notImg sc L) (hsc_notImg sc R)
      exact absurd (hsng anchorA ((spokePathPart k b s).symm hyA)).symm
        (probeIdx_ne_anchorA (screenProbe sc))
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_image] at hx hy
    have hxB : spokePathPart k b s anchorB x := by
      rcases hx with rfl | ⟨i, hi, rfl⟩
      · exact (spokePathPart k b s).refl _
      · exact hconnB i hi
    have hyB : spokePathPart k b s anchorB y := by
      rcases hy with rfl | ⟨i, hi, rfl⟩
      · exact (spokePathPart k b s).refl _
      · exact hconnB i hi
    exact (spokePathPart k b s).trans ((spokePathPart k b s).symm hxB) hyB
  · intro x hx y hxy
    simp only [Finset.mem_insert, Finset.mem_image] at hx ⊢
    have hxB : spokePathPart k b s anchorB x := by
      rcases hx with rfl | ⟨i, hi, rfl⟩
      · exact (spokePathPart k b s).refl _
      · exact hconnB i hi
    have hyB : spokePathPart k b s anchorB y := (spokePathPart k b s).trans hxB hxy
    rcases fin8_cases_term y with rfl | rfl | ⟨i, rfl⟩ | ⟨sc, rfl⟩
    · exact absurd ((spokePathPart k b s).symm hyB) hnotAB
    · exact Or.inl rfl
    · by_cases hiR : i ∈ R
      · exact Or.inr ⟨i, hiR, rfl⟩
      · by_cases hiL : i ∈ L
        · exact absurd ((spokePathPart k b s).trans (hconnA i hiL)
            ((spokePathPart k b s).symm hyB)) hnotAB
        · have hsng := hsing_other (weakIdx i) (probeIdx_ne_anchorA (weakProbe i))
            (probeIdx_ne_anchorB (weakProbe i))
            (by simp [weakIdx_injective.eq_iff, hiL]) (by simp [weakIdx_injective.eq_iff, hiR])
          exact absurd (hsng anchorB ((spokePathPart k b s).symm hyB)).symm
            (probeIdx_ne_anchorB (weakProbe i))
    · have hsng := hsing_other (screenIdx sc) (probeIdx_ne_anchorA (screenProbe sc))
        (probeIdx_ne_anchorB (screenProbe sc)) (hsc_notImg sc L) (hsc_notImg sc R)
      exact absurd (hsng anchorB ((spokePathPart k b s).symm hyB)).symm
        (probeIdx_ne_anchorB (screenProbe sc))

/-- A single cut turns an oriented event into independent restrictions on the spokes. -/
theorem spokePath_orientedEvent_oneBreak_iff {k : ℕ} (z : Fin k)
    (s : Fin 6 → Fin (k + 1) → Bool) {L R : Finset (Fin 4)} (hdisj : Disjoint L R) :
    spokePathPart k (spineOneBreak z) s ∈ orientedEvent L R ↔
      ∀ p : Fin 6,
        if h4 : p.val < 4 then
          let i : Fin 4 := ⟨p.val, h4⟩
          if i ∈ L then (∃ w : Fin (k + 1), w.val ≤ z.val ∧ s p w = true) ∧
            ∀ w : Fin (k + 1), z.val < w.val → s p w = false
          else if i ∈ R then (∃ w : Fin (k + 1), z.val < w.val ∧ s p w = true) ∧
            ∀ w : Fin (k + 1), w.val ≤ z.val → s p w = false
          else ∀ w : Fin (k + 1), s p w = false
        else ∀ w : Fin (k + 1), s p w = false :=
  ⟨spokePath_orientedEvent_oneBreak_mp z s, spokePath_orientedEvent_oneBreak_mpr z s hdisj⟩

/-- Oriented readings receive no mass from the intact layer. -/
theorem spokePath_not_orientedEvent_of_allOpen {k : ℕ} (s : Fin 6 → Fin (k + 1) → Bool)
    (L R : Finset (Fin 4)) :
    spokePathPart k (spineAllOpen k) s ∉ orientedEvent L R := fun h =>
  h.1 (spokePath_spineAllOpen_conn_anchorA s (Fin.last k))

end Percolation.BondChain.Spokes
