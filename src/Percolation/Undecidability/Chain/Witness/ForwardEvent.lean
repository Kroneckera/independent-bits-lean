/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.BreakCases

/-!
# An isolated triple with both screens

The triple requires two breaks and only middle hits. Every remaining spoke must be
closed when no extra probe is assigned to the anchors. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

/-- The isolated screen triple forces at least two spine breaks. -/
theorem spokePath_screenForward_twoBreaks {k : ℕ} (b : Fin k → Bool)
    (s : Fin 6 → Fin (k + 1) → Bool) (j : Fin 4)
    (hmem : spokePathPart k b s ∈ screenForwardEvent j ∅ ∅) : 2 ≤ numBreaks b := by
  simp only [screenForwardEvent, Finset.disjoint_empty_left, ↓reduceIte, Set.mem_ofPred_eq] at hmem
  rcases hmem with ⟨_, hexJ, _, _, _⟩
  have hrel : spokePathPart k b s (weakIdx j) screenC := hexJ.1 _ (by simp) _ (by simp)
  have hconn : (spokePathNetwork k).conn (Sum.elim b fun pw => s pw.1 pw.2)
      (.inr (weakProbe j)) (.inr screenProbeC) := by
    change (spokePathNetwork k).conn _ (spokePathTerm k (probeIdx (weakProbe j)))
      (spokePathTerm k (probeIdx screenProbeC)) at hrel
    rwa [spokePathTerm_probeIdx, spokePathTerm_probeIdx] at hrel
  have hneJC : (Sum.inr screenProbeC : Fin (k + 1) ⊕ Fin 6) ≠ .inr (weakProbe j) := fun h => by
    have := congrArg Fin.val (Sum.inr.inj h); simp [screenProbeC, weakProbe] at this; omega
  obtain ⟨w, hw⟩ := spokePath_exists_spoke_of_conn_probe b s hconn hneJC
  have hpw := spokePath_conn_spoke b s hw
  have hnotA : ¬spokePathPart k b s (weakIdx j) anchorA := fun h => by
    have hm := hexJ.2 (weakIdx j) (by simp) anchorA h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2 | h3
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · exact probeIdx_ne_anchorA (weakProbe j) h3.symm
  have hnotB : ¬spokePathPart k b s (weakIdx j) anchorB := fun h => by
    have hm := hexJ.2 (weakIdx j) (by simp) anchorB h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2 | h3
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · exact probeIdx_ne_anchorB (weakProbe j) h3.symm
  have hexL : ∃ z₁ : Fin k, z₁.val < w.val ∧ b z₁ = false := by
    by_contra hno; push Not at hno
    have h0w := spokePath_conn_of_spine_range b s (w₁ := 0) (w₂ := w) (Nat.zero_le _)
      fun z' _ hz' => Bool.eq_true_of_not_eq_false (hno z' hz')
    exact hnotA (by
      change (spokePathNetwork k).conn _ (spokePathTerm k (probeIdx (weakProbe j)))
        (spokePathTerm k anchorA)
      rw [spokePathTerm_probeIdx, spokePathTerm_anchorA]
      exact Relation.EqvGen.trans _ _ _ hpw (Relation.EqvGen.symm _ _ h0w))
  have hexR : ∃ z₂ : Fin k, w.val ≤ z₂.val ∧ b z₂ = false := by
    by_contra hno; push Not at hno
    have hwk := spokePath_conn_of_spine_range b s (w₁ := w) (w₂ := Fin.last k)
      (Nat.le_of_lt_succ w.isLt) fun z' hz' _ => Bool.eq_true_of_not_eq_false (hno z' hz')
    exact hnotB (by
      change (spokePathNetwork k).conn _ (spokePathTerm k (probeIdx (weakProbe j)))
        (spokePathTerm k anchorB)
      rw [spokePathTerm_probeIdx, spokePathTerm_anchorB]
      exact Relation.EqvGen.trans _ _ _ hpw hwk)
  rcases hexL with ⟨z₁, hz₁, hb₁⟩; rcases hexR with ⟨z₂, hz₂, hb₂⟩
  have hne : z₁ ≠ z₂ := fun h => by subst h; omega
  rw [numBreaks, ← Finset.card_pair hne]
  exact Finset.card_le_card fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [hb₁, hb₂]

private theorem spokePath_screenForward_empty_twoBreaks_mp {k : ℕ} {z₁ z₂ : Fin k} (hlt : z₁ < z₂)
    (s : Fin 6 → Fin (k + 1) → Bool) (j : Fin 4)
    (hmem : spokePathPart k (spineTwoBreaks z₁ z₂) s ∈ screenForwardEvent j ∅ ∅) :
    ∀ p : Fin 6,
      if p = weakProbe j ∨ p = screenProbe 0 ∨ p = screenProbe 1 then
        (∃ w : Fin (k + 1), z₁.val < w.val ∧ w.val ≤ z₂.val ∧ s p w = true) ∧
        ∀ w : Fin (k + 1), ¬(z₁.val < w.val ∧ w.val ≤ z₂.val) → s p w = false
      else ∀ w : Fin (k + 1), s p w = false := by
  let b := spineTwoBreaks z₁ z₂
  let ω := Sum.elim b fun pw : Fin 6 × Fin (k + 1) => s pw.1 pw.2
  have h12 : z₁.val < z₂.val := hlt
  have hC : probeIdx (screenProbe 0) = screenC := rfl
  have hD : probeIdx (screenProbe 1) = screenD := rfl
  have hJmem (p : Fin 6) : probeIdx p ∈ ({screenC, screenD, weakIdx j} : Finset (Fin 8)) ↔
      p = weakProbe j ∨ p = screenProbe 0 ∨ p = screenProbe 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, ← hC, ← hD, ← probeIdx_weakProbe,
      probeIdx_injective.eq_iff]
    tauto
  simp only [screenForwardEvent, Finset.disjoint_empty_left, ↓reduceIte, Set.mem_ofPred_eq,
    Finset.image_empty, Finset.notMem_empty, not_false_eq_true, forall_const] at hmem
  rcases hmem with ⟨_, hexJ, _, _, hsing⟩
  have hnotA (p : Fin 6) (hp : p = weakProbe j ∨ p = screenProbe 0 ∨ p = screenProbe 1) :
      ¬spokePathPart k b s (probeIdx p) anchorA := fun h => by
    have hm := hexJ.2 (probeIdx p) ((hJmem p).2 hp) anchorA h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2 | h3
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · exact probeIdx_ne_anchorA (weakProbe j) h3.symm
  have hnotB (p : Fin 6) (hp : p = weakProbe j ∨ p = screenProbe 0 ∨ p = screenProbe 1) :
      ¬spokePathPart k b s (probeIdx p) anchorB := fun h => by
    have hm := hexJ.2 (probeIdx p) ((hJmem p).2 hp) anchorB h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2 | h3
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · exact probeIdx_ne_anchorB (weakProbe j) h3.symm
  have hp_mid (p : Fin 6) (hp : p = weakProbe j ∨ p = screenProbe 0 ∨ p = screenProbe 1) :
      (∃ w : Fin (k + 1), z₁.val < w.val ∧ w.val ≤ z₂.val ∧ s p w = true) ∧
      ∀ w : Fin (k + 1), ¬(z₁.val < w.val ∧ w.val ≤ z₂.val) → s p w = false := by
    have hnoOut : ∀ w : Fin (k + 1), ¬(z₁.val < w.val ∧ w.val ≤ z₂.val) → s p w = false :=
      fun w hw => by
        by_contra hsf
        have hst : s p w = true := Bool.eq_true_of_not_eq_false hsf
        have hpw := spokePath_conn_spoke b s hst
        rcases le_or_gt w.val z₁.val with hle | hgt
        · exact hnotA p hp (by
            change (spokePathNetwork k).conn ω (spokePathTerm k (probeIdx p))
              (spokePathTerm k anchorA)
            rw [spokePathTerm_probeIdx, spokePathTerm_anchorA]
            exact Relation.EqvGen.trans _ _ _ hpw
              (Relation.EqvGen.symm _ _ (spokePath_spineTwoBreaks_conn_left hlt s hle)))
        · exact hnotB p hp (by
            change (spokePathNetwork k).conn ω (spokePathTerm k (probeIdx p))
              (spokePathTerm k anchorB)
            rw [spokePathTerm_probeIdx, spokePathTerm_anchorB]
            exact Relation.EqvGen.trans _ _ _ hpw
              (spokePath_spineTwoBreaks_conn_right hlt s (by omega)))
    have hexW : ∃ w : Fin (k + 1), s p w = true := by
      obtain ⟨q', hq', hne⟩ : ∃ q' :
          Fin 6, (q' = weakProbe j ∨ q' = screenProbe 0 ∨ q' = screenProbe 1) ∧ q' ≠ p := by
        rcases hp with rfl | rfl | rfl
        · exact ⟨screenProbe 0, Or.inr (Or.inl rfl), fun h => by
            have := congrArg Fin.val h; simp [screenProbe, weakProbe] at this; omega⟩
        · exact ⟨screenProbe 1, Or.inr (Or.inr rfl), by decide⟩
        · exact ⟨screenProbe 0, Or.inr (Or.inl rfl), by decide⟩
      have hrel : spokePathPart k b s (probeIdx p) (probeIdx q') :=
        hexJ.1 _ ((hJmem p).2 hp) _ ((hJmem q').2 hq')
      change (spokePathNetwork k).conn ω (spokePathTerm k (probeIdx p))
        (spokePathTerm k (probeIdx q')) at hrel
      rw [spokePathTerm_probeIdx, spokePathTerm_probeIdx] at hrel
      exact spokePath_exists_spoke_of_conn_probe b s hrel (fun h => hne (Sum.inr.inj h))
    rcases hexW with ⟨w, hw⟩
    refine ⟨⟨w, ?_, ?_, hw⟩, hnoOut⟩
    · by_contra hle; simp [hnoOut w (by omega)] at hw
    · by_contra hgt; simp [hnoOut w (by omega)] at hw
  intro p
  split_ifs with hp
  · exact hp_mid p hp
  · intro w; by_contra hsf
    have hst : s p w = true := Bool.eq_true_of_not_eq_false hsf
    have hsp := hsing (probeIdx p) (mt (hJmem p).1 hp) (probeIdx_ne_anchorA p)
      (probeIdx_ne_anchorB p)
    have hpw := spokePath_conn_spoke b s hst
    rcases le_or_gt w.val z₁.val with hle | hgt
    · exact probeIdx_ne_anchorA p (hsp anchorA (by
        change (spokePathNetwork k).conn ω (spokePathTerm k (probeIdx p))
          (spokePathTerm k anchorA)
        rw [spokePathTerm_probeIdx, spokePathTerm_anchorA]
        exact Relation.EqvGen.trans _ _ _ hpw
          (Relation.EqvGen.symm _ _ (spokePath_spineTwoBreaks_conn_left hlt s hle)))).symm
    · rcases le_or_gt w.val z₂.val with hle2 | hgt2
      · obtain ⟨⟨wj, hwj1, hwj2, hswj⟩, _⟩ := hp_mid (weakProbe j) (Or.inl rfl)
        have hrel : spokePathPart k b s (probeIdx p) (weakIdx j) := by
          change (spokePathNetwork k).conn ω (spokePathTerm k (probeIdx p))
            (spokePathTerm k (probeIdx (weakProbe j)))
          rw [spokePathTerm_probeIdx, spokePathTerm_probeIdx]
          exact Relation.EqvGen.trans _ _ _ hpw (Relation.EqvGen.trans _ _ _
            (spokePath_spineTwoBreaks_conn_mid s ⟨hgt, hle2⟩ ⟨hwj1, hwj2⟩)
            (Relation.EqvGen.symm _ _ (spokePath_conn_spoke b s hswj)))
        exact hp (Or.inl (probeIdx_injective (hsp (weakIdx j) hrel).symm))
      · exact probeIdx_ne_anchorB p (hsp anchorB (by
          change (spokePathNetwork k).conn ω (spokePathTerm k (probeIdx p))
            (spokePathTerm k anchorB)
          rw [spokePathTerm_probeIdx, spokePathTerm_anchorB]
          exact Relation.EqvGen.trans _ _ _ hpw
            (spokePath_spineTwoBreaks_conn_right hlt s hgt2))).symm

private theorem spokePath_screenForward_empty_twoBreaks_mpr {k : ℕ} {z₁ z₂ : Fin k} (hlt : z₁ < z₂)
    (s : Fin 6 → Fin (k + 1) → Bool) (j : Fin 4)
    (hcond : ∀ p : Fin 6,
      if p = weakProbe j ∨ p = screenProbe 0 ∨ p = screenProbe 1 then
        (∃ w : Fin (k + 1), z₁.val < w.val ∧ w.val ≤ z₂.val ∧ s p w = true) ∧
        ∀ w : Fin (k + 1), ¬(z₁.val < w.val ∧ w.val ≤ z₂.val) → s p w = false
      else ∀ w : Fin (k + 1), s p w = false) :
    spokePathPart k (spineTwoBreaks z₁ z₂) s ∈ screenForwardEvent j ∅ ∅ := by
  let b := spineTwoBreaks z₁ z₂
  let ω := Sum.elim b fun pw : Fin 6 × Fin (k + 1) => s pw.1 pw.2
  have h12 : z₁.val < z₂.val := hlt
  have hC : probeIdx (screenProbe 0) = screenC := rfl
  have hD : probeIdx (screenProbe 1) = screenD := rfl
  have hJmem (p : Fin 6) : probeIdx p ∈ ({screenC, screenD, weakIdx j} : Finset (Fin 8)) ↔
      p = weakProbe j ∨ p = screenProbe 0 ∨ p = screenProbe 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, ← hC, ← hD, ← probeIdx_weakProbe,
      probeIdx_injective.eq_iff]
    tauto
  simp only [screenForwardEvent, Finset.disjoint_empty_left, ↓reduceIte, Set.mem_ofPred_eq,
    Finset.image_empty, Finset.notMem_empty, not_false_eq_true, forall_const]
  have hnoL : ∀ (p : Fin 6) (w : Fin (k + 1)), w.val ≤ z₁.val → s p w = false := fun p w hw => by
    have hp := hcond p
    split_ifs at hp
    · exact hp.2 w (by omega)
    · exact hp w
  have hnoR : ∀ (p : Fin 6) (w : Fin (k + 1)), z₂.val < w.val → s p w = false := fun p w hw => by
    have hp := hcond p
    split_ifs at hp
    · exact hp.2 w (by omega)
    · exact hp w
  have hcutL : ∀ {x y : Fin (k + 1) ⊕ Fin 6}, (spokePathNetwork k).conn ω x y →
      ((match x with
        | .inl w => w.val ≤ z₁.val
        | .inr p => ∃ w, w.val ≤ z₁.val ∧ s p w = true) ↔
       (match y with
        | .inl w => w.val ≤ z₁.val
        | .inr p => ∃ w, w.val ≤ z₁.val ∧ s p w = true)) :=
    fun hxy => spokePath_cut_invariant b s {w : Fin (k + 1) | w.val ≤ z₁.val}
      (fun z' hz' => by
        have hne : z' ≠ z₁ ∧ z' ≠ z₂ := by simpa [b, spineTwoBreaks] using hz'
        have hval : z'.val ≠ z₁.val := fun h => hne.1 (Fin.ext h)
        simp only [Set.mem_ofPred_eq, Fin.val_castSucc, Fin.val_succ]; omega)
      (fun p w₁ w₂ h1 h2 => by
        have : ¬w₁.val ≤ z₁.val := fun h => by simp [hnoL p w₁ h] at h1
        have : ¬w₂.val ≤ z₁.val := fun h => by simp [hnoL p w₂ h] at h2
        tauto) hxy
  have hcutR : ∀ {x y : Fin (k + 1) ⊕ Fin 6}, (spokePathNetwork k).conn ω x y →
      ((match x with
        | .inl w => z₂.val < w.val
        | .inr p => ∃ w, z₂.val < w.val ∧ s p w = true) ↔
       (match y with
        | .inl w => z₂.val < w.val
        | .inr p => ∃ w, z₂.val < w.val ∧ s p w = true)) :=
    fun hxy => spokePath_cut_invariant b s {w : Fin (k + 1) | z₂.val < w.val}
      (fun z' hz' => by
        have hne : z' ≠ z₁ ∧ z' ≠ z₂ := by simpa [b, spineTwoBreaks] using hz'
        have hval : z'.val ≠ z₂.val := fun h => hne.2 (Fin.ext h)
        simp only [Set.mem_ofPred_eq, Fin.val_castSucc, Fin.val_succ]; omega)
      (fun p w₁ w₂ h1 h2 => by
        have : ¬z₂.val < w₁.val := fun h => by simp [hnoR p w₁ h] at h1
        have : ¬z₂.val < w₂.val := fun h => by simp [hnoR p w₂ h] at h2
        tauto) hxy
  have hsingA : IsSingleton (spokePathPart k b s) anchorA := fun y hy => by
    change (spokePathNetwork k).conn ω (spokePathTerm k anchorA) (spokePathTerm k y) at hy
    rw [spokePathTerm_anchorA] at hy
    have hL := (hcutL hy).1 (Nat.zero_le z₁.val)
    rcases fin8_cases_term y with rfl | rfl | ⟨q, rfl⟩ | ⟨sc, rfl⟩
    · rfl
    · rw [spokePathTerm_anchorB] at hL; simp only [Fin.val_last] at hL; omega
    · change ∃ w, w.val ≤ z₁.val ∧ s (weakProbe q) w = true at hL
      rcases hL with ⟨w, hw, hsw⟩; simp [hnoL _ w hw] at hsw
    · change ∃ w, w.val ≤ z₁.val ∧ s (screenProbe sc) w = true at hL
      rcases hL with ⟨w, hw, hsw⟩; simp [hnoL _ w hw] at hsw
  have hsingB : IsSingleton (spokePathPart k b s) anchorB := fun y hy => by
    change (spokePathNetwork k).conn ω (spokePathTerm k anchorB) (spokePathTerm k y) at hy
    rw [spokePathTerm_anchorB] at hy
    have hR := (hcutR hy).1 (by simp only [Fin.val_last]; omega)
    rcases fin8_cases_term y with rfl | rfl | ⟨q, rfl⟩ | ⟨sc, rfl⟩
    · rw [spokePathTerm_anchorA] at hR; simp at hR
    · rfl
    · change ∃ w, z₂.val < w.val ∧ s (weakProbe q) w = true at hR
      rcases hR with ⟨w, hw, hsw⟩; simp [hnoR _ w hw] at hsw
    · change ∃ w, z₂.val < w.val ∧ s (screenProbe sc) w = true at hR
      rcases hR with ⟨w, hw, hsw⟩; simp [hnoR _ w hw] at hsw
  have hsingRest : ∀ x : Fin 8, x ∉ ({screenC, screenD, weakIdx j} : Finset (Fin 8)) →
      IsSingleton (spokePathPart k b s) x := fun x hx => by
    rcases fin8_cases_term x with rfl | rfl | ⟨q, rfl⟩ | ⟨sc, rfl⟩
    · exact hsingA
    · exact hsingB
    · have hnot : ¬(weakProbe q = weakProbe j ∨ weakProbe q = screenProbe 0 ∨ weakProbe q =
        screenProbe 1) :=
        mt (hJmem (weakProbe q)).2 hx
      have hp := hcond (weakProbe q); simp only [hnot, ↓reduceIte] at hp
      exact spokePath_probe_singleton_of_all_false b s (weakProbe q) hp
    · exfalso; apply hx; fin_cases sc <;> simp [screenIdx, screenC, screenD]
  have hconnJ (p₁ p₂ : Fin 6) (h1 : p₁ = weakProbe j ∨ p₁ = screenProbe 0 ∨ p₁ = screenProbe 1)
      (h2 : p₂ = weakProbe j ∨ p₂ = screenProbe 0 ∨ p₂ = screenProbe 1) :
      spokePathPart k b s (probeIdx p₁) (probeIdx p₂) := by
    have hp1 := hcond p₁; simp only [h1, ↓reduceIte] at hp1
    have hp2 := hcond p₂; simp only [h2, ↓reduceIte] at hp2
    rcases hp1.1 with ⟨w₁, ha1, hb1, hw1⟩; rcases hp2.1 with ⟨w₂, ha2, hb2, hw2⟩
    change (spokePathNetwork k).conn ω (spokePathTerm k (probeIdx p₁))
      (spokePathTerm k (probeIdx p₂))
    rw [spokePathTerm_probeIdx, spokePathTerm_probeIdx]
    exact Relation.EqvGen.trans _ _ _ (spokePath_conn_spoke b s hw1)
      (Relation.EqvGen.trans _ _ _ (spokePath_spineTwoBreaks_conn_mid s ⟨ha1, hb1⟩ ⟨ha2, hb2⟩)
        (Relation.EqvGen.symm _ _ (spokePath_conn_spoke b s hw2)))
  refine ⟨fun h => absurd (hsingA anchorB h).symm (by decide), ⟨?_, ?_⟩,
    ⟨fun x hx y hy => by
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx hy
      subst hx; subst hy
      exact (spokePathPart k b s).refl _,
     fun x hx y hxy => by
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx ⊢
      subst hx; exact hsingA y hxy⟩,
    ⟨fun x hx y hy => by
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx hy
      subst hx; subst hy
      exact (spokePathPart k b s).refl _,
     fun x hx y hxy => by
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx ⊢
      subst hx; exact hsingB y hxy⟩,
    fun x hx _ _ => hsingRest x hx⟩
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (spokePathPart k b s).refl _
    · exact hconnJ (screenProbe 0) (screenProbe 1) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    · exact hconnJ (screenProbe 0) (weakProbe j) (Or.inr (Or.inl rfl)) (Or.inl rfl)
    · exact hconnJ (screenProbe 1) (screenProbe 0) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
    · exact (spokePathPart k b s).refl _
    · exact hconnJ (screenProbe 1) (weakProbe j) (Or.inr (Or.inr rfl)) (Or.inl rfl)
    · exact hconnJ (weakProbe j) (screenProbe 0) (Or.inl rfl) (Or.inr (Or.inl rfl))
    · exact hconnJ (weakProbe j) (screenProbe 1) (Or.inl rfl) (Or.inr (Or.inr rfl))
    · exact (spokePathPart k b s).refl _
  · intro x hx y hxy
    by_contra hy
    exact hy ((hsingRest y hy x ((spokePathPart k b s).symm hxy)) ▸ hx)

/-- Two breaks realize the isolated screen triple precisely by middle-only hits. -/
theorem spokePath_screenForward_empty_twoBreaks_iff {k : ℕ} {z₁ z₂ : Fin k} (hlt : z₁ < z₂)
    (s : Fin 6 → Fin (k + 1) → Bool) (j : Fin 4) :
    spokePathPart k (spineTwoBreaks z₁ z₂) s ∈ screenForwardEvent j ∅ ∅ ↔
      ∀ p : Fin 6,
        if p = weakProbe j ∨ p = screenProbe 0 ∨ p = screenProbe 1 then
          (∃ w : Fin (k + 1), z₁.val < w.val ∧ w.val ≤ z₂.val ∧ s p w = true) ∧
          ∀ w : Fin (k + 1), ¬(z₁.val < w.val ∧ w.val ≤ z₂.val) → s p w = false
        else ∀ w : Fin (k + 1), s p w = false :=
  ⟨spokePath_screenForward_empty_twoBreaks_mp hlt s j,
   spokePath_screenForward_empty_twoBreaks_mpr hlt s j⟩

end Percolation.BondChain.Spokes
