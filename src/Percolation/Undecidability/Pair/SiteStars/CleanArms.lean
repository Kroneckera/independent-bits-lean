/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteStars.CleanMonitors
public import Percolation.Undecidability.Pair.SiteStars.Params

/-!
# Connections at an isolated arm

Adding one half of an arm preserves connections away from its anchor. With both the switch and
monitors closed we identify the four mark-to-endpoint readings. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteStars

variable {h lL lR N : ℕ} {T V₀ E₀ : Type*}

/-- Generic preservation: adding an edge `e_add` whose contacts with open edges of `ω0` all
connect to `anchor` preserves connectivity between any `p, q` whose membership in `e_add` forces
equality with `anchor`. -/
private lemma cleanStar_add_edge_pres
    (G : Network V₀ E₀) (ω0 ω1 : E₀ → Bool) (e_add : E₀) (anchor : V₀)
    (hle : ω0 ≤ ω1) (hne : ∀ e ≠ e_add, ω1 e = ω0 e)
    (htouch : ∀ e, ω0 e = true → ∀ w ∈ G.members e, w ∈ G.members e_add → G.conn ω0 anchor w)
    (p q : V₀) (hp : p ∈ G.members e_add → p = anchor)
    (hq : q ∈ G.members e_add → q = anchor) :
    G.conn ω1 p q ↔ G.conn ω0 p q := by
  classical
  constructor
  · intro hc
    let S : Set V₀ := {w | w ∈ G.members e_add ∨ G.conn ω0 anchor w}
    have hS_inv : ∀ x y, G.conn ω0 x y → (x ∈ S ↔ y ∈ S) := by
      have hleS : G.conn ω0 ≤ Setoid.ker (fun x => decide (x ∈ S)) :=
        Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ => by
          change decide (a ∈ S) = decide (b ∈ S)
          have hab : G.conn ω0 a b := Network.conn_of_mem_members he ha hb
          have hiff : a ∈ S ↔ b ∈ S :=
            ⟨fun ha' => ha'.elim
                (fun h => .inr ((G.conn ω0).trans' (htouch e he a ha h) hab))
                (fun h => .inr ((G.conn ω0).trans' h hab)),
             fun hb' => hb'.elim
                (fun h => .inr ((G.conn ω0).trans' (htouch e he b hb h) ((G.conn ω0).symm' hab)))
                (fun h => .inr ((G.conn ω0).trans' h ((G.conn ω0).symm' hab)))⟩
          simp [hiff]
      intro x y hxy
      have hR := hleS hxy
      change decide (x ∈ S) = decide (y ∈ S) at hR
      simpa using hR
    let R : Setoid V₀ :=
      { r := fun x y => G.conn ω0 x y ∨ (x ∈ S ∧ y ∈ S)
        iseqv := ⟨fun _ => .inl (Setoid.refl' _ _),
          fun h => h.elim (fun h1 => .inl ((G.conn ω0).symm' h1)) (fun ⟨h1, h2⟩ => .inr ⟨h2, h1⟩),
          fun h1 h2 => by
            rcases h1 with h1 | ⟨hx, hy⟩ <;> rcases h2 with h2 | ⟨hy', hz⟩
            · exact .inl ((G.conn ω0).trans' h1 h2)
            · exact .inr ⟨(hS_inv _ _ h1).2 hy', hz⟩
            · exact .inr ⟨hx, (hS_inv _ _ h2).1 hy⟩
            · exact .inr ⟨hx, hz⟩⟩ }
    have hleR : G.conn ω1 ≤ R := Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ => by
      by_cases heq : e = e_add
      · subst heq; exact .inr ⟨.inl ha, .inl hb⟩
      · rw [hne e heq] at he; exact .inl (Network.conn_of_mem_members he ha hb)
    rcases hleR hc with h0 | ⟨hpS, hqS⟩
    · exact h0
    · have hpA : G.conn ω0 anchor p := hpS.elim (fun h => hp h ▸ Setoid.refl' _ _) id
      have hqA : G.conn ω0 anchor q := hqS.elim (fun h => hq h ▸ Setoid.refl' _ _) id
      exact (G.conn ω0).trans' ((G.conn ω0).symm' hpA) hqA
  · exact fun hc => G.conn_mono hle hc

/-- Every member of `armM j` touching an open edge of `ω00` connects to `armRoot j`. -/
private lemma cleanStar_touch_armM [DecidableEq V₀] [DecidableEq E₀]
    (hh : 0 < h) (sd : StarData h lL lR T) (G₀ : Network V₀ E₀) (f₀ : T → V₀)
    (ω : E₀ ⊕ CleanStarSite h lL lR → Bool)
    (hsw : ω (.inr .switch) = false)
    (hmM : ∀ k, ω (.inr (.monM k)) = false) (hmH : ∀ k, ω (.inr (.monH k)) = false)
    (hmSw : ω (.inr .monSwitch) = false)
    (hmL : ∀ a, ω (.inr (.monL a)) = false) (hmR : ∀ b, ω (.inr (.monR b)) = false)
    (j : Fin h) :
    let G' := cleanStarNet hh sd G₀ f₀
    let f' := cleanStarEmb sd f₀
    let ω00 := Function.update (Function.update ω (.inr (.armM j)) false) (.inr (.armH j)) false
    ∀ e, ω00 e = true → ∀ w ∈ G'.members e, w ∈ G'.members (.inr (.armM j)) →
      G'.conn ω00 (f' (sd.armRoot j)) w := by
  classical
  dsimp only
  set G' := cleanStarNet hh sd G₀ f₀
  set f' := cleanStarEmb sd f₀
  set ω00 := Function.update (Function.update ω (.inr (.armM j)) false) (.inr (.armH j)) false
  have hroot_emb : f' (sd.armRoot j) = .inr (if (sd.arm j).side then .rootD else .rootC) := by
    unfold StarData.armRoot; split_ifs <;> simp [f', StarData.c, StarData.d]
  have hfalse : ∀ s₀, ω (.inr s₀) = false → s₀ ≠ .armM j → s₀ ≠ .armH j →
      ω00 (.inr s₀) = false := fun s₀ h0 h1 h2 => by
    simp [ω00, h1, h2, h0]
  intro e he w hwe hwj
  rcases w with v₀ | s
  · rw [show G'.members (.inr (.armM j)) = cleanStarMembers hh sd f₀ (.armM j) from rfl,
      inl_mem_cleanStarMembers_iff] at hwj
    exact False.elim hwj
  · rw [show G'.members (.inr (.armM j)) = cleanStarMembers hh sd f₀ (.armM j) from rfl,
      inr_mem_cleanStarMembers_iff] at hwj
    rcases e with e₀ | s'
    · simp [G', cleanStarNet] at hwe
    · rw [show G'.members (.inr s') = cleanStarMembers hh sd f₀ s' from rfl,
        inr_mem_cleanStarMembers_iff] at hwe
      cases s' with
      | armM k =>
        have hkj : k ≠ j := fun hEq => by subst hEq; simp [ω00] at he
        rcases hwj with rfl | rfl | rfl | rfl | rfl | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
        · rw [hroot_emb]
        · simp only [reduceCtorEq, and_false, exists_false, or_false] at hwe
          rcases hwe with h1 | h2
          · split_ifs at h1
          · exact absurd (StarSlot.mid.inj h2).symm hkj
        · simp only [reduceCtorEq, false_or, and_false, exists_false, or_false] at hwe
          rcases hwe with h1 | h2
          · split_ifs at h1
          · exact absurd (StarSlot.markM.inj h2).symm hkj
        · simp only [reduceCtorEq, false_or, and_false, exists_false, or_false] at hwe
          rcases hwe with h1 | h2
          · split_ifs at h1
          · exact absurd (StarSlot.sockM.inj h2).symm hkj
        · simp only [reduceCtorEq, false_or, and_false, exists_false, or_false] at hwe
          rcases hwe with h1 | h2
          · split_ifs at h1
          · exact absurd (StarSlot.witM.inj h2).symm hkj
        · simp only [reduceCtorEq, false_or, and_false, exists_false, or_false] at hwe
          rcases hwe with h1 | ⟨a', ha', hEq⟩
          · split_ifs at h1
          · have haEq : a = a' := StarSlot.tagL.inj hEq; subst haEq
            have hmem1 : f' (sd.armRoot j) ∈ G'.members (.inr (.armM k)) := by
              rw [hroot_emb, sd.setL_side a j ha,
                show G'.members (.inr (.armM k)) = cleanStarMembers hh sd f₀ (.armM k) from rfl,
                inr_mem_cleanStarMembers_iff]
              left; simp [sd.setL_side a k ha']
            have hmem2 : (Sum.inr (.tagL a) : V₀ ⊕ StarSlot h lL lR) ∈
                G'.members (.inr (.armM k)) := by
              rw [show G'.members (.inr (.armM k)) = cleanStarMembers hh sd f₀ (.armM k) from rfl,
                inr_mem_cleanStarMembers_iff]
              exact .inr (.inr (.inr (.inr (.inr (.inl ⟨a, ha', rfl⟩)))))
            exact Network.conn_of_mem_members he hmem1 hmem2
        · simp only [reduceCtorEq, false_or, and_false, exists_false] at hwe
          rcases hwe with h1 | ⟨b', hb', hEq⟩
          · split_ifs at h1
          · have hbEq : b = b' := StarSlot.tagR.inj hEq; subst hbEq
            have hmem1 : f' (sd.armRoot j) ∈ G'.members (.inr (.armM k)) := by
              rw [hroot_emb, sd.setR_side b j hb,
                show G'.members (.inr (.armM k)) = cleanStarMembers hh sd f₀ (.armM k) from rfl,
                inr_mem_cleanStarMembers_iff]
              left; simp [sd.setR_side b k hb']
            have hmem2 : (Sum.inr (.tagR b) : V₀ ⊕ StarSlot h lL lR) ∈
                G'.members (.inr (.armM k)) := by
              rw [show G'.members (.inr (.armM k)) = cleanStarMembers hh sd f₀ (.armM k) from rfl,
                inr_mem_cleanStarMembers_iff]
              exact .inr (.inr (.inr (.inr (.inr (.inr ⟨b, hb', rfl⟩)))))
            exact Network.conn_of_mem_members he hmem1 hmem2
      | armH k =>
        have hkj : k ≠ j := fun hEq => by subst hEq; simp [ω00] at he
        rcases hwj with rfl | rfl | rfl | rfl | rfl | ⟨a, _, rfl⟩ | ⟨b, _, rfl⟩
        · split_ifs at hwe <;> simp at hwe
        · simp only [reduceCtorEq, or_false] at hwe
          exact absurd (StarSlot.mid.inj hwe).symm hkj
        · simp at hwe
        · simp at hwe
        · simp at hwe
        · simp at hwe
        · simp at hwe
      | switch =>
        rw [hfalse .switch hsw (by simp) (by simp)] at he; exact absurd he Bool.false_ne_true
      | monM k =>
        rw [hfalse (.monM k) (hmM k) (by simp) (by simp)] at he; exact absurd he Bool.false_ne_true
      | monH k =>
        rw [hfalse (.monH k) (hmH k) (by simp) (by simp)] at he; exact absurd he Bool.false_ne_true
      | monSwitch =>
        rw [hfalse .monSwitch hmSw (by simp) (by simp)] at he; exact absurd he Bool.false_ne_true
      | monL a =>
        rw [hfalse (.monL a) (hmL a) (by simp) (by simp)] at he; exact absurd he Bool.false_ne_true
      | monR b =>
        rw [hfalse (.monR b) (hmR b) (by simp) (by simp)] at he; exact absurd he Bool.false_ne_true

/-- Every member of `armH j` touching an open edge of `ω00` connects to `endpt j`. -/
private lemma cleanStar_touch_armH [DecidableEq V₀] [DecidableEq E₀]
    (hh : 0 < h) (sd : StarData h lL lR T) (G₀ : Network V₀ E₀) (f₀ : T → V₀)
    (ω : E₀ ⊕ CleanStarSite h lL lR → Bool)
    (hsw : ω (.inr .switch) = false)
    (hmM : ∀ k, ω (.inr (.monM k)) = false) (hmH : ∀ k, ω (.inr (.monH k)) = false)
    (hmSw : ω (.inr .monSwitch) = false)
    (hmL : ∀ a, ω (.inr (.monL a)) = false) (hmR : ∀ b, ω (.inr (.monR b)) = false)
    (j : Fin h) :
    let G' := cleanStarNet hh sd G₀ f₀
    let f' := cleanStarEmb sd f₀
    let ω00 := Function.update (Function.update ω (.inr (.armM j)) false) (.inr (.armH j)) false
    ∀ e, ω00 e = true → ∀ w ∈ G'.members e, w ∈ G'.members (.inr (.armH j)) →
      G'.conn ω00 (f' (sd.arm j).endpt) w := by
  classical
  dsimp only
  set G' := cleanStarNet hh sd G₀ f₀
  set f' := cleanStarEmb sd f₀
  set ω00 := Function.update (Function.update ω (.inr (.armM j)) false) (.inr (.armH j)) false
  have hend_emb : f' (sd.arm j).endpt = .inl (f₀ (sd.arm j).endpt) :=
    cleanStarEmb_of_mem_V sd f₀ (sd.arm_endpt_mem j)
  have hfalse : ∀ s₀, ω (.inr s₀) = false → s₀ ≠ .armM j → s₀ ≠ .armH j →
      ω00 (.inr s₀) = false := fun s₀ h0 h1 h2 => by
    simp [ω00, h1, h2, h0]
  intro e he w hwe hwj
  rcases w with v₀ | s
  · rw [show G'.members (.inr (.armH j)) = cleanStarMembers hh sd f₀ (.armH j) from rfl,
      inl_mem_cleanStarMembers_iff] at hwj
    rw [hend_emb, hwj]
  · rw [show G'.members (.inr (.armH j)) = cleanStarMembers hh sd f₀ (.armH j) from rfl,
      inr_mem_cleanStarMembers_iff] at hwj
    rcases e with e₀ | s'
    · simp [G', cleanStarNet] at hwe
    · rw [show G'.members (.inr s') = cleanStarMembers hh sd f₀ s' from rfl,
        inr_mem_cleanStarMembers_iff] at hwe
      cases s' with
      | armM k =>
        have hkj : k ≠ j := fun hEq => by subst hEq; simp [ω00] at he
        rcases hwj with rfl | rfl | rfl | rfl
        · simp only [reduceCtorEq, and_false, exists_false, or_false] at hwe
          rcases hwe with h1 | h2
          · split_ifs at h1
          · exact absurd (StarSlot.mid.inj h2).symm hkj
        · simp only [reduceCtorEq, and_false, exists_false, or_false] at hwe; split_ifs at hwe
        · simp only [reduceCtorEq, and_false, exists_false, or_false] at hwe; split_ifs at hwe
        · simp only [reduceCtorEq, and_false, exists_false, or_false] at hwe; split_ifs at hwe
      | armH k =>
        have hkj : k ≠ j := fun hEq => by subst hEq; simp [ω00] at he
        rcases hwj with rfl | rfl | rfl | rfl <;> simp at hwe <;> exact absurd hwe.symm hkj
      | switch =>
        rw [hfalse .switch hsw (by simp) (by simp)] at he; exact absurd he Bool.false_ne_true
      | monM k =>
        rw [hfalse (.monM k) (hmM k) (by simp) (by simp)] at he; exact absurd he Bool.false_ne_true
      | monH k =>
        rw [hfalse (.monH k) (hmH k) (by simp) (by simp)] at he; exact absurd he Bool.false_ne_true
      | monSwitch =>
        rw [hfalse .monSwitch hmSw (by simp) (by simp)] at he; exact absurd he Bool.false_ne_true
      | monL a =>
        rw [hfalse (.monL a) (hmL a) (by simp) (by simp)] at he; exact absurd he Bool.false_ne_true
      | monR b =>
        rw [hfalse (.monR b) (hmR b) (by simp) (by simp)] at he; exact absurd he Bool.false_ne_true

/-- In `cleanStarNet` with switch and all monitors off, single-arm half-site flips preserve
connectivity on `sd.extSet`. -/
lemma cleanStar_arm_single_pres [DecidableEq T] [DecidableEq V₀] [DecidableEq E₀]
    (hh : 0 < h) (sd : StarData h lL lR T) (G₀ : Network V₀ E₀) (f₀ : T → V₀)
    (ω : E₀ ⊕ CleanStarSite h lL lR → Bool)
    (hsw : ω (.inr .switch) = false)
    (hmM : ∀ k, ω (.inr (.monM k)) = false) (hmH : ∀ k, ω (.inr (.monH k)) = false)
    (hmSw : ω (.inr .monSwitch) = false)
    (hmL : ∀ a, ω (.inr (.monL a)) = false) (hmR : ∀ b, ω (.inr (.monR b)) = false)
    (j : Fin h) :
    let G' := cleanStarNet hh sd G₀ f₀
    let f' := cleanStarEmb sd f₀
    let ω00 := Function.update (Function.update ω (.inr (.armM j)) false) (.inr (.armH j)) false
    let ω10 := Function.update (Function.update ω (.inr (.armM j)) true) (.inr (.armH j)) false
    let ω01 := Function.update (Function.update ω (.inr (.armM j)) false) (.inr (.armH j)) true
    (∀ p ∈ sd.extSet, ∀ q ∈ sd.extSet,
      (G'.conn ω10 (f' p) (f' q) ↔ G'.conn ω00 (f' p) (f' q)) ∧
      (G'.conn ω01 (f' p) (f' q) ↔ G'.conn ω00 (f' p) (f' q))) := by
  dsimp only
  set G' := cleanStarNet hh sd G₀ f₀
  set f' := cleanStarEmb sd f₀
  set ω00 := Function.update (Function.update ω (.inr (.armM j)) false) (.inr (.armH j)) false
  set ω10 := Function.update (Function.update ω (.inr (.armM j)) true) (.inr (.armH j)) false
  set ω01 := Function.update (Function.update ω (.inr (.armM j)) false) (.inr (.armH j)) true
  have hle10 : ω00 ≤ ω10 := fun e => by
    by_cases h1 : e = .inr (.armH j)
    · subst h1; simp [ω00, ω10]
    · by_cases h2 : e = .inr (.armM j)
      · subst h2; simp [ω00, ω10, h1]
      · simp [ω00, ω10, h1, h2]
  have hle01 : ω00 ≤ ω01 := fun e => by
    by_cases h1 : e = .inr (.armH j)
    · subst h1; simp [ω00, ω01]
    · simp [ω00, ω01, h1]
  have hroot_emb : f' (sd.armRoot j) = .inr (if (sd.arm j).side then .rootD else .rootC) := by
    unfold StarData.armRoot; split_ifs <;> simp [f', StarData.c, StarData.d]
  have hend_emb : f' (sd.arm j).endpt = .inl (f₀ (sd.arm j).endpt) :=
    cleanStarEmb_of_mem_V sd f₀ (sd.arm_endpt_mem j)
  have hextM : ∀ x ∈ sd.extSet, f' x ∈ G'.members (.inr (.armM j)) →
      f' x = f' (sd.armRoot j) := by
    intro x hx hm
    simp only [StarData.extSet, mem_union, mem_insert, mem_singleton] at hx
    rcases hx with hxV | rfl | rfl
    · rw [show f' x = .inl (f₀ x) from cleanStarEmb_of_mem_V sd f₀ hxV,
        show G'.members (.inr (.armM j)) = cleanStarMembers hh sd f₀ (.armM j) from rfl,
        inl_mem_cleanStarMembers_iff] at hm
      exact False.elim hm
    · rw [show f' sd.c = .inr .rootC from cleanStarEmb_loc ..,
        show G'.members (.inr (.armM j)) = cleanStarMembers hh sd f₀ (.armM j) from rfl,
        inr_mem_cleanStarMembers_iff] at hm
      simp only [reduceCtorEq, and_false, exists_false, or_false] at hm
      rw [hroot_emb, ← hm]; exact cleanStarEmb_loc ..
    · rw [show f' sd.d = .inr .rootD from cleanStarEmb_loc ..,
        show G'.members (.inr (.armM j)) = cleanStarMembers hh sd f₀ (.armM j) from rfl,
        inr_mem_cleanStarMembers_iff] at hm
      simp only [reduceCtorEq, and_false, exists_false, or_false] at hm
      rw [hroot_emb, ← hm]; exact cleanStarEmb_loc ..
  have hextH : ∀ x ∈ sd.extSet, f' x ∈ G'.members (.inr (.armH j)) →
      f' x = f' (sd.arm j).endpt := by
    intro x hx hm
    simp only [StarData.extSet, mem_union, mem_insert, mem_singleton] at hx
    rcases hx with hxV | rfl | rfl
    · rw [show f' x = .inl (f₀ x) from cleanStarEmb_of_mem_V sd f₀ hxV] at hm ⊢
      rw [show G'.members (.inr (.armH j)) = cleanStarMembers hh sd f₀ (.armH j) from rfl,
        inl_mem_cleanStarMembers_iff] at hm
      rw [hend_emb, hm]
    · rw [show f' sd.c = .inr .rootC from cleanStarEmb_loc ..,
        show G'.members (.inr (.armH j)) = cleanStarMembers hh sd f₀ (.armH j) from rfl,
        inr_mem_cleanStarMembers_iff] at hm
      simp at hm
    · rw [show f' sd.d = .inr .rootD from cleanStarEmb_loc ..,
        show G'.members (.inr (.armH j)) = cleanStarMembers hh sd f₀ (.armH j) from rfl,
        inr_mem_cleanStarMembers_iff] at hm
      simp at hm
  intro p hp q hq
  refine ⟨cleanStar_add_edge_pres G' ω00 ω10 (.inr (.armM j)) (f' (sd.armRoot j)) hle10
      (fun e hne => by
        by_cases hH : e = .inr (.armH j)
        · subst hH; simp [ω00, ω10]
        · simp [ω00, ω10, hne, hH])
      (cleanStar_touch_armM hh sd G₀ f₀ ω hsw hmM hmH hmSw hmL hmR j)
      (f' p) (f' q) (hextM p hp) (hextM q hq),
    cleanStar_add_edge_pres G' ω00 ω01 (.inr (.armH j)) (f' (sd.arm j).endpt) hle01
      (fun e hne => by simp [ω00, ω01, hne])
      (cleanStar_touch_armH hh sd G₀ f₀ ω hsw hmM hmH hmSw hmL hmR j)
      (f' p) (f' q) (hextH p hp) (hextH q hq)⟩

/-- Isolation of `BM j`, `BH j`, `u j`, `tagL a`, `tagR b` in `cleanStarNet` under
`cleanStarBiasClean` when their incident arm half-sites are off. -/
lemma cleanStar_clean_iso [DecidableEq V₀]
    (hh : 0 < h) (sd : StarData h lL lR T) (G₀ : Network V₀ E₀) (f₀ : T → V₀) (p₀ : E₀ → ℝ)
    (ω : E₀ ⊕ CleanStarSite h lL lR → Bool)
    (h0 : ∀ e, cleanStarBiasClean sd p₀ e = 0 → ω e = false) :
    let G' := cleanStarNet hh sd G₀ f₀
    let f' := cleanStarEmb sd f₀
    (∀ j, ω (.inr (.armM j)) = false → ∀ e, ω e = true → f' (sd.BM j) ∉ G'.members e) ∧
    (∀ j, ω (.inr (.armH j)) = false → ∀ e, ω e = true → f' (sd.BH j) ∉ G'.members e) ∧
    (∀ j, ω (.inr (.armM j)) = false → ω (.inr (.armH j)) = false →
      ∀ e, ω e = true → f' (sd.u j) ∉ G'.members e) ∧
    (∀ a, (∀ j ∈ sd.setL a, ω (.inr (.armM j)) = false) →
      ∀ e, ω e = true → f' (sd.tagL a) ∉ G'.members e) ∧
    (∀ b, (∀ j ∈ sd.setR b, ω (.inr (.armM j)) = false) →
      ∀ e, ω e = true → f' (sd.tagR b) ∉ G'.members e) := by
  classical
  dsimp only
  set G' := cleanStarNet hh sd G₀ f₀
  set f' := cleanStarEmb sd f₀
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj e he hm
    rcases e with e₀ | s
    · simp [G', cleanStarNet, f', StarData.BM] at hm
    · simp only [f', StarData.BM, cleanStarEmb_loc, G', cleanStarNet,
        inr_mem_cleanStarMembers_iff] at hm
      cases s with
      | armM k =>
        simp only [reduceCtorEq, false_or, and_false, exists_false, or_false] at hm
        rcases hm with h1 | h2
        · split_ifs at h1
        · have hEq := StarSlot.markM.inj h2; subst hEq; rw [hj] at he; exact Bool.false_ne_true he
      | monM k => have := h0 (.inr (.monM k)) rfl; rw [this] at he; exact Bool.false_ne_true he
      | _ => simp at hm
  · intro j hj e he hm
    rcases e with e₀ | s
    · simp [G', cleanStarNet, f', StarData.BH] at hm
    · simp only [f', StarData.BH, cleanStarEmb_loc, G', cleanStarNet,
        inr_mem_cleanStarMembers_iff] at hm
      cases s with
      | armM k => simp only [reduceCtorEq, and_false, exists_false, or_false] at hm; split_ifs at hm
      | armH k =>
        simp only [reduceCtorEq, false_or, or_false] at hm
        have hEq := StarSlot.markH.inj hm; subst hEq; rw [hj] at he; exact Bool.false_ne_true he
      | monH k => have := h0 (.inr (.monH k)) rfl; rw [this] at he; exact Bool.false_ne_true he
      | _ => simp at hm
  · intro j hjM hjH e he hm
    rcases e with e₀ | s
    · simp [G', cleanStarNet, f', StarData.u] at hm
    · simp only [f', StarData.u, cleanStarEmb_loc, G', cleanStarNet,
        inr_mem_cleanStarMembers_iff] at hm
      cases s with
      | armM k =>
        simp only [reduceCtorEq, and_false, exists_false, or_false] at hm
        rcases hm with h1 | h2
        · split_ifs at h1
        · have hEq := StarSlot.mid.inj h2; subst hEq; rw [hjM] at he; exact Bool.false_ne_true he
      | armH k =>
        simp only [reduceCtorEq, or_false] at hm
        have hEq := StarSlot.mid.inj hm; subst hEq; rw [hjH] at he; exact Bool.false_ne_true he
      | _ => simp at hm
  · intro a ha e he hm
    rcases e with e₀ | s
    · simp [G', cleanStarNet, f', StarData.tagL] at hm
    · simp only [f', StarData.tagL, cleanStarEmb_loc, G', cleanStarNet,
        inr_mem_cleanStarMembers_iff] at hm
      cases s with
      | armM k =>
        simp only [reduceCtorEq, false_or, and_false, exists_false, or_false] at hm
        rcases hm with h1 | ⟨a', ha', hEq⟩
        · split_ifs at h1
        · have hEq' := StarSlot.tagL.inj hEq; subst hEq'
          rw [ha k ha'] at he; exact Bool.false_ne_true he
      | monL a' => have := h0 (.inr (.monL a')) rfl; rw [this] at he; exact Bool.false_ne_true he
      | _ => simp at hm
  · intro b hb e he hm
    rcases e with e₀ | s
    · simp [G', cleanStarNet, f', StarData.tagR] at hm
    · simp only [f', StarData.tagR, cleanStarEmb_loc, G', cleanStarNet,
        inr_mem_cleanStarMembers_iff] at hm
      cases s with
      | armM k =>
        simp only [reduceCtorEq, false_or, and_false, exists_false] at hm
        rcases hm with h1 | ⟨b', hb', hEq⟩
        · split_ifs at h1
        · have hEq' := StarSlot.tagR.inj hEq; subst hEq'
          rw [hb k hb'] at he; exact Bool.false_ne_true he
      | monR b' => have := h0 (.inr (.monR b')) rfl; rw [this] at he; exact Bool.false_ne_true he
      | _ => simp at hm

/-- Arm terminal memberships in `armM j` and `armH j` of `cleanStarNet`. -/
lemma cleanStar_arm_mems [DecidableEq V₀]
    (hh : 0 < h) (sd : StarData h lL lR T) (G₀ : Network V₀ E₀) (f₀ : T → V₀) (j : Fin h) :
    let G' := cleanStarNet hh sd G₀ f₀
    let f' := cleanStarEmb sd f₀
    f' (sd.armRoot j) ∈ G'.members (.inr (.armM j)) ∧
    f' (sd.u j) ∈ G'.members (.inr (.armM j)) ∧
    f' (sd.BM j) ∈ G'.members (.inr (.armM j)) ∧
    f' (sd.u j) ∈ G'.members (.inr (.armH j)) ∧
    f' (sd.BH j) ∈ G'.members (.inr (.armH j)) ∧
    f' (sd.arm j).endpt ∈ G'.members (.inr (.armH j)) := by
  classical
  dsimp only
  set G' := cleanStarNet hh sd G₀ f₀
  set f' := cleanStarEmb sd f₀
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold StarData.armRoot
    split_ifs with hs
    · rw [show f' sd.d = .inr .rootD from cleanStarEmb_loc ..,
        show G'.members (.inr (.armM j)) = cleanStarMembers hh sd f₀ (.armM j) from rfl,
        inr_mem_cleanStarMembers_iff]
      left; simp [hs]
    · rw [show f' sd.c = .inr .rootC from cleanStarEmb_loc ..,
        show G'.members (.inr (.armM j)) = cleanStarMembers hh sd f₀ (.armM j) from rfl,
        inr_mem_cleanStarMembers_iff]
      left; simp [hs]
  · rw [show f' (sd.u j) = .inr (.mid j) from cleanStarEmb_loc ..,
      show G'.members (.inr (.armM j)) = cleanStarMembers hh sd f₀ (.armM j) from rfl,
      inr_mem_cleanStarMembers_iff]
    exact .inr (.inl rfl)
  · rw [show f' (sd.BM j) = .inr (.markM j) from cleanStarEmb_loc ..,
      show G'.members (.inr (.armM j)) = cleanStarMembers hh sd f₀ (.armM j) from rfl,
      inr_mem_cleanStarMembers_iff]
    exact .inr (.inr (.inl rfl))
  · rw [show f' (sd.u j) = .inr (.mid j) from cleanStarEmb_loc ..,
      show G'.members (.inr (.armH j)) = cleanStarMembers hh sd f₀ (.armH j) from rfl,
      inr_mem_cleanStarMembers_iff]
    exact .inl rfl
  · rw [show f' (sd.BH j) = .inr (.markH j) from cleanStarEmb_loc ..,
      show G'.members (.inr (.armH j)) = cleanStarMembers hh sd f₀ (.armH j) from rfl,
      inr_mem_cleanStarMembers_iff]
    exact .inr (.inl rfl)
  · rw [show f' (sd.arm j).endpt = .inl (f₀ (sd.arm j).endpt) from
      cleanStarEmb_of_mem_V sd f₀ (sd.arm_endpt_mem j),
      show G'.members (.inr (.armH j)) = cleanStarMembers hh sd f₀ (.armH j) from rfl,
      inl_mem_cleanStarMembers_iff]

/-- Exact arm half-rate calibrations under `cleanStarBiasClean`. -/
lemma cleanStar_clean_arm_rates [Finite T] [DecidableEq V₀]
    [Fintype E₀] [DecidableEq E₀]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (G₀ : Network V₀ E₀) (f₀ : T → V₀) (p₀ : E₀ → ℝ) (j : Fin h) :
    let G' := cleanStarNet hp.h_pos sd G₀ f₀
    let f' := cleanStarEmb sd f₀
    let μ := G'.termLaw f' (cleanStarBiasClean sd p₀)
    connProb μ (sd.BM j) (sd.armRoot j) = (sd.arm j).rateX ∧
    connProb μ (sd.BM j) (sd.u j) = (sd.arm j).rateX ∧
    connProb μ (sd.BH j) (sd.arm j).endpt = (sd.arm j).rateY ∧
    connProb μ (sd.BH j) (sd.u j) = (sd.arm j).rateY := by
  classical
  dsimp only
  set G' := cleanStarNet hp.h_pos sd G₀ f₀
  set f' := cleanStarEmb sd f₀
  set pC := cleanStarBiasClean sd p₀
  obtain ⟨hroot_mem, hu_memM, hBM_memM, hu_memH, hBH_memH, hend_memH⟩ :=
    cleanStar_arm_mems hp.h_pos sd G₀ f₀ j
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [connProb_termLaw, bernProb_def]
    rw [bernExp_congr_of_pinned (p := pC)
      (g := fun ω => if ω (.inr (.armM j)) = true then 1 else 0) fun ω h0 _ => by
      have hne : f' (sd.BM j) ≠ f' (sd.armRoot j) := by
        unfold StarData.armRoot; split_ifs <;> simp [f', StarData.BM, StarData.c, StarData.d]
      have hiff : G'.conn ω (f' (sd.BM j)) (f' (sd.armRoot j)) ↔ ω (.inr (.armM j)) = true :=
        ⟨fun hc => by
          by_contra h
          have hi := (cleanStar_clean_iso hp.h_pos sd G₀ f₀ p₀ ω h0).1 j (Bool.eq_false_iff.2 h)
          exact hne (conn_eq_self_of_notMem_open G' ω _ hi hc).symm,
         fun ht => Network.conn_of_mem_members ht hBM_memM hroot_mem⟩
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hiff],
      bernExp_ite_one, bernProb_eq_true]; rfl
  · rw [connProb_termLaw, bernProb_def]
    rw [bernExp_congr_of_pinned (p := pC)
      (g := fun ω => if ω (.inr (.armM j)) = true then 1 else 0) fun ω h0 _ => by
      have hne : f' (sd.BM j) ≠ f' (sd.u j) := by simp [f', StarData.BM, StarData.u]
      have hiff : G'.conn ω (f' (sd.BM j)) (f' (sd.u j)) ↔ ω (.inr (.armM j)) = true :=
        ⟨fun hc => by
          by_contra h
          have hi := (cleanStar_clean_iso hp.h_pos sd G₀ f₀ p₀ ω h0).1 j (Bool.eq_false_iff.2 h)
          exact hne (conn_eq_self_of_notMem_open G' ω _ hi hc).symm,
         fun ht => Network.conn_of_mem_members ht hBM_memM hu_memM⟩
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hiff],
      bernExp_ite_one, bernProb_eq_true]; rfl
  · rw [connProb_termLaw, bernProb_def]
    rw [bernExp_congr_of_pinned (p := pC)
      (g := fun ω => if ω (.inr (.armH j)) = true then 1 else 0) fun ω h0 _ => by
      have hne : f' (sd.BH j) ≠ f' (sd.arm j).endpt := by
        rw [show f' (sd.arm j).endpt = .inl (f₀ (sd.arm j).endpt) from
          cleanStarEmb_of_mem_V sd f₀ (sd.arm_endpt_mem j)]
        simp [f', StarData.BH]
      have hiff : G'.conn ω (f' (sd.BH j)) (f' (sd.arm j).endpt) ↔ ω (.inr (.armH j)) = true :=
        ⟨fun hc => by
          by_contra h
          have hi := (cleanStar_clean_iso hp.h_pos sd G₀ f₀ p₀ ω h0).2.1 j (Bool.eq_false_iff.2 h)
          exact hne (conn_eq_self_of_notMem_open G' ω _ hi hc).symm,
         fun ht => Network.conn_of_mem_members ht hBH_memH hend_memH⟩
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hiff],
      bernExp_ite_one, bernProb_eq_true]; rfl
  · rw [connProb_termLaw, bernProb_def]
    rw [bernExp_congr_of_pinned (p := pC)
      (g := fun ω => if ω (.inr (.armH j)) = true then 1 else 0) fun ω h0 _ => by
      have hne : f' (sd.BH j) ≠ f' (sd.u j) := by simp [f', StarData.BH, StarData.u]
      have hiff : G'.conn ω (f' (sd.BH j)) (f' (sd.u j)) ↔ ω (.inr (.armH j)) = true :=
        ⟨fun hc => by
          by_contra h
          have hi := (cleanStar_clean_iso hp.h_pos sd G₀ f₀ p₀ ω h0).2.1 j (Bool.eq_false_iff.2 h)
          exact hne (conn_eq_self_of_notMem_open G' ω _ hi hc).symm,
         fun ht => Network.conn_of_mem_members ht hBH_memH hu_memH⟩
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hiff],
      bernExp_ite_one, bernProb_eq_true]; rfl

end Percolation.SiteStars
