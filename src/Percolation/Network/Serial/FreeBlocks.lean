/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.Serial.Breaks

/-!
# Free blocks and repeated probe incidences

Classify a nontrivial free block with at most one break and locate repeated incidences
of a probe connected to the anchors.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

variable {I : Type*} [DecidableEq I] {m : ℕ}

/-- **At most one break cannot create a free block of `≥ 2` probes** except a single local free
pair itself. -/
theorem projectChain_no_free_block_of_le_one_break {r : Fin m → StageOutcome I}
    (hcnt : (Finset.univ.filter fun z => (r z).isBroken = true).card ≤ 1)
    {B : Finset I} (hB : 2 ≤ B.card)
    (hblk : ∀ i ∈ B, ∀ j ∈ B, StageOutcome.projectChain r (.inr i) (.inr j))
    (hdisjA : ∀ i ∈ B, ¬StageOutcome.projectChain r (.inl false) (.inr i))
    (hdisjB : ∀ i ∈ B, ¬StageOutcome.projectChain r (.inl true) (.inr i)) :
    ∃ (z : Fin m) (L R : Finset I) (e : Sym2 I),
      r z = .broken L R (some e) ∧ ∀ i ∈ B, i ∈ e := by
  set P := ⨆ z : Fin m, StageOutcome.stagePart z (r z)
  set brks := Finset.univ.filter fun z : Fin m => (r z).isBroken = true
  by_cases hempty : brks = ∅
  · -- Zero breaks: all stages intact, so every non-singleton block connects to `inl 0`
    have hall : ∀ z : Fin m, (r z).isBroken = false := by
      intro z
      have hnot : z ∉ brks := hempty ▸ Finset.notMem_empty z
      simp only [brks, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      exact Bool.eq_false_iff.2 hnot
    set C₀ : Set (Fin (m + 1) ⊕ I) := {x | P (.inl 0) x}
    have hPle : P ≤ Setoid.block C₀ := by
      refine iSup_le fun z => ?_
      have hnb := hall z
      cases hrz : r z with
      | broken _ _ _ => simp [hrz, StageOutcome.isBroken] at hnb
      | intact H =>
        refine Setoid.block_mono fun x hx => ?_
        have h0z : P (.inl 0) (.inl z.castSucc) :=
          iSup_stagePart_intact_range (a := 0) (b := m) le_rfl (fun w _ _ => hall w)
            ⟨Nat.zero_le _, Nat.zero_le _⟩ ⟨Nat.zero_le _, Nat.le_of_lt z.isLt⟩
        have hzx : P (.inl z.castSucc) x :=
          (le_iSup (fun w => StageOutcome.stagePart w (r w)) z) (by
            rw [hrz]; exact Or.inr ⟨Set.mem_insert _ _, hx⟩)
        exact P.trans' h0z hzx
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (by omega : 1 < B.card)
    have hrel : Setoid.block C₀ (.inr i) (.inr j) := hPle (hblk i hi j hj)
    rcases Setoid.block_rel.1 hrel with h | ⟨hi0, _⟩
    · exact (hij (Sum.inr.inj h)).elim
    · exact (hdisjA i hi hi0).elim
  · -- Exactly one break at `s`
    have hcard1 : brks.card = 1 :=
      le_antisymm hcnt (Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 hempty))
    obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.1 hcard1
    have hbrk : ∀ z : Fin m, (r z).isBroken = decide (z = s) := by
      intro z
      have hmem : z ∈ brks ↔ z = s := by rw [hs_eq, Finset.mem_singleton]
      simp only [brks, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      by_cases hzs : z = s
      · rw [hmem.2 hzs]; simp [hzs]
      · simp [hzs, Bool.eq_false_iff.2 (mt hmem.1 hzs)]
    have hs_brk : (r s).isBroken = true := by simp [hbrk s]
    cases hrs : r s with
    | intact _ => simp [hrs, StageOutcome.isBroken] at hs_brk
    | broken L R fp =>
      set C₀ : Set (Fin (m + 1) ⊕ I) := {x | P (.inl 0) x}
      set C₁ : Set (Fin (m + 1) ⊕ I) := {x | P (.inl (Fin.last m)) x}
      let F_fp : Setoid (Fin (m + 1) ⊕ I) :=
        fp.elim ⊥ fun e =>
          Setoid.block ((e.toFinset.image Sum.inr : Finset (Fin (m + 1) ⊕ I)) : Set _)
      have h0le : ∀ k : Fin (m + 1), k.val ≤ s.val → P (.inl 0) (.inl k) := fun k hk =>
        iSup_stagePart_intact_range (a := 0) (b := s.val) (Nat.le_of_lt s.isLt)
          (fun w _ hws => by simp [hbrk w, Fin.ne_of_lt hws])
          ⟨Nat.zero_le _, Nat.zero_le _⟩ ⟨Nat.zero_le _, hk⟩
      have h1ge : ∀ k : Fin (m + 1), s.val < k.val → P (.inl (Fin.last m)) (.inl k) :=
        fun k hk =>
          iSup_stagePart_intact_range (a := s.val + 1) (b := m) le_rfl
          (fun w hsw _ => by simp [hbrk w, Fin.ne_of_gt (show s < w from hsw)])
          ⟨s.isLt, le_rfl⟩ ⟨hk, Nat.le_of_lt_succ k.isLt⟩
      have hPle : P ≤ Setoid.block (C₀ ∪ C₁) ⊔ F_fp := by
        refine iSup_le fun z => ?_
        rcases lt_trichotomy z s with hzs | hzeqs | hsz
        · have hnb : (r z).isBroken = false := by simp [hbrk z, hzs.ne]
          cases hrz : r z with
          | broken _ _ _ => simp [hrz, StageOutcome.isBroken] at hnb
          | intact H =>
            refine le_trans (Setoid.block_mono fun x hx => ?_) le_sup_left
            have hzx : P (.inl z.castSucc) x :=
              (le_iSup (fun w => StageOutcome.stagePart w (r w)) z) (by
                rw [hrz]; exact Or.inr ⟨Set.mem_insert _ _, hx⟩)
            exact Or.inl (P.trans' (h0le z.castSucc (Nat.le_of_lt hzs)) hzx)
        · subst z
          rw [hrs]
          simp only [StageOutcome.stagePart]
          refine sup_le (sup_le ?_ ?_) ?_
          · refine le_trans (Setoid.block_mono fun x hx => ?_) le_sup_left
            have hsx : P (.inl s.castSucc) x :=
              (le_iSup (fun w => StageOutcome.stagePart w (r w)) s) (by
                rw [hrs]
                exact (le_sup_left.trans le_sup_left : Setoid.block _ ≤ _)
                  (Or.inr ⟨Set.mem_insert _ _, hx⟩))
            exact Or.inl (P.trans' (h0le s.castSucc le_rfl) hsx)
          · refine le_trans (Setoid.block_mono fun x hx => ?_) le_sup_left
            have hsx : P (.inl s.succ) x :=
              (le_iSup (fun w => StageOutcome.stagePart w (r w)) s) (by
                rw [hrs]
                exact (le_sup_right.trans le_sup_left : Setoid.block _ ≤ _)
                  (Or.inr ⟨Set.mem_insert _ _, hx⟩))
            exact Or.inr (P.trans' (h1ge s.succ (Nat.lt_succ_self _)) hsx)
          · cases fp with
            | none => exact bot_le
            | some e => exact le_sup_right
        · have hnb : (r z).isBroken = false := by simp [hbrk z, hsz.ne']
          cases hrz : r z with
          | broken _ _ _ => simp [hrz, StageOutcome.isBroken] at hnb
          | intact H =>
            refine le_trans (Setoid.block_mono fun x hx => ?_) le_sup_left
            have hzx : P (.inl z.castSucc) x :=
              (le_iSup (fun w => StageOutcome.stagePart w (r w)) z) (by
                rw [hrz]; exact Or.inr ⟨Set.mem_insert _ _, hx⟩)
            exact Or.inr (P.trans' (h1ge z.castSucc hsz) hzx)
      cases fp with
      | none =>
        have hPle' : P ≤ Setoid.block (C₀ ∪ C₁) := by
          simpa only [F_fp, Option.elim_none, sup_bot_eq] using hPle
        obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (by omega : 1 < B.card)
        rcases Setoid.block_rel.1 (hPle' (hblk i hi j hj)) with h | ⟨hi0 | hi1, _⟩
        · exact (hij (Sum.inr.inj h)).elim
        · exact (hdisjA i hi hi0).elim
        · exact (hdisjB i hi hi1).elim
      | some e =>
        refine ⟨s, L, R, e, hrs, fun i hi => ?_⟩
        have hex : (B.erase i).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hi]; omega
        obtain ⟨j, hj_er⟩ := hex
        have hji : j ≠ i := (Finset.mem_erase.1 hj_er).1
        have hj : j ∈ B := Finset.mem_of_mem_erase hj_er
        have hrel : (Setoid.block (C₀ ∪ C₁) ⊔
            Setoid.block ((e.toFinset.image Sum.inr : Finset (Fin (m + 1) ⊕ I)) : Set _))
            (.inr i) (.inr j) :=
          hPle (hblk i hi j hj)
        have hni : Sum.inr i ∉ C₀ ∪ C₁ := fun h => h.elim (hdisjA i hi) (hdisjB i hi)
        rcases Setoid.block_sup_block_rel_iff.1 hrel with
          h | ⟨hiC, _⟩ | ⟨hiE, _⟩ | ⟨_, hiC | hiE, _⟩
        · exact (hji (Sum.inr.inj h).symm).elim
        · exact (hni hiC).elim
        · obtain ⟨k, hk, heq⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hiE)
          exact (Sum.inr.inj heq) ▸ Sym2.mem_toFinset.1 hk
        · exact (hni hiC).elim
        · obtain ⟨k, hk, heq⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hiE)
          exact (Sum.inr.inj heq) ▸ Sym2.mem_toFinset.1 hk

/-- **Exact block `{a, b, i}` with breaks needs hits of `i` in at least two distinct stages**, even
allowing free pairs elsewhere (assuming each broken stage has disjoint left and right hit sets, as
holds for every `SerialStage.outcome`). -/
theorem projectChain_anchor_probe_two_stages {r : Fin m → StageOutcome I}
    (hdisj : ∀ z L R fp, r z = .broken L R fp → Disjoint L R)
    (hbrk : ∃ z, (r z).isBroken = true) {i : I}
    (hcon : StageOutcome.projectChain r (.inl false) (.inl true))
    (honly : ∀ k, StageOutcome.projectChain r (.inl false) (.inr k) → k = i) :
    ∃ z₁ z₂ : Fin m, z₁ ≠ z₂ ∧
      (StageOutcome.incidenceCount {i} (r z₁) = 1) ∧
      (StageOutcome.incidenceCount {i} (r z₂) = 1) := by
  classical
  by_contra hno
  have huniq : ∀ z₁ z₂ : Fin m, StageOutcome.incidenceCount {i} (r z₁) = 1 →
      StageOutcome.incidenceCount {i} (r z₂) = 1 → z₁ = z₂ := by
    intro z₁ z₂ h1 h2
    by_contra hne
    exact hno ⟨z₁, z₂, hne, h1, h2⟩
  obtain ⟨s, hs_brk⟩ := hbrk
  cases hrs : r s with
  | intact _ => simp [hrs, StageOutcome.isBroken] at hs_brk
  | broken L_s R_s fp_s =>
    have hLRs : Disjoint L_s R_s := hdisj s L_s R_s fp_s hrs
    set P := ⨆ z : Fin m, StageOutcome.stagePart z (r z)
    have hinc_intact : ∀ (z : Fin m) (H : Finset I), r z = .intact H → i ∈ H →
        StageOutcome.incidenceCount {i} (r z) = 1 := by
      intro z H hrz hiH
      rw [hrz, StageOutcome.incidenceCount]
      have : H ∩ {i} = {i} := Finset.inter_eq_right.2 (Finset.singleton_subset_iff.2 hiH)
      rw [this, Finset.card_singleton]
    have hinc_broken : ∀ (z : Fin m) (L R : Finset I) (fp : Option (Sym2 I)),
        r z = .broken L R fp → (i ∈ L ∨ i ∈ R) →
        StageOutcome.incidenceCount {i} (r z) = 1 := by
      intro z L R fp hrz hiLR
      rw [hrz]
      cases fp with
      | none =>
        rw [StageOutcome.incidenceCount]
        have : (L ∪ R) ∩ {i} = {i} := Finset.inter_eq_right.2
          (Finset.singleton_subset_iff.2 (Finset.mem_union.2 hiLR))
        rw [this, Finset.card_singleton]
      | some e =>
        rw [StageOutcome.incidenceCount]
        have : (L ∪ R ∪ e.toFinset) ∩ {i} = {i} := Finset.inter_eq_right.2
          (Finset.singleton_subset_iff.2 (Finset.mem_union_left _ (Finset.mem_union.2 hiLR)))
        rw [this, Finset.card_singleton]
    let side : Bool :=
      if h : ∃ z₀ : Fin m, StageOutcome.incidenceCount {i} (r z₀) = 1 then
        if h.choose < s then false
        else if s < h.choose then true
        else decide (i ∉ L_s)
      else false
    have hside_lt : ∀ z : Fin m, z < s → StageOutcome.incidenceCount {i} (r z) = 1 →
        side = false := by
      intro z hzs hinc
      have hex : ∃ z₀ : Fin m, StageOutcome.incidenceCount {i} (r z₀) = 1 := ⟨z, hinc⟩
      have hch : hex.choose = z := huniq _ _ hex.choose_spec hinc
      simp only [side, hex, ↓reduceDIte, hch, hzs, ↓reduceIte]
    have hside_gt : ∀ z : Fin m, s < z → StageOutcome.incidenceCount {i} (r z) = 1 →
        side = true := by
      intro z hsz hinc
      have hex : ∃ z₀ : Fin m, StageOutcome.incidenceCount {i} (r z₀) = 1 := ⟨z, hinc⟩
      have hch : hex.choose = z := huniq _ _ hex.choose_spec hinc
      simp only [side, hex, ↓reduceDIte, hch, not_lt_of_gt hsz, hsz, ↓reduceIte]
    have hside_eq : StageOutcome.incidenceCount {i} (r s) = 1 → side = decide (i ∉ L_s) := by
      intro hinc
      have hex : ∃ z₀ : Fin m, StageOutcome.incidenceCount {i} (r z₀) = 1 := ⟨s, hinc⟩
      have hch : hex.choose = s := huniq _ _ hex.choose_spec hinc
      simp only [side, hex, ↓reduceDIte, hch, lt_irrefl, ↓reduceIte]
    let color : Fin (m + 1) ⊕ I → Option Bool := fun x =>
      if P (.inl 0) x then
        match x with
        | .inl k => some (decide (s.val < k.val))
        | .inr _ => some side
      else none
    have hblock_ker : ∀ (S : Set (Fin (m + 1) ⊕ I)) (b : Bool),
        Setoid.block S ≤ P → (∀ x ∈ S, P (.inl 0) x → color x = some b) →
        Setoid.block S ≤ Setoid.ker color := by
      intro S b hSP hcol
      refine Setoid.block_le_iff.2 fun x hx y hy => ?_
      change color x = color y
      have hxy : P x y := hSP (Or.inr ⟨hx, hy⟩)
      by_cases h0x : P (.inl 0) x
      · have h0y : P (.inl 0) y := P.trans' h0x hxy
        rw [hcol x hx h0x, hcol y hy h0y]
      · have h0y : ¬P (.inl 0) y := fun h => h0x (P.trans' h (P.symm' hxy))
        simp [color, h0x, h0y]
    have hPle : P ≤ Setoid.ker color := by
      refine iSup_le fun z => ?_
      have hzP : StageOutcome.stagePart z (r z) ≤ P :=
        le_iSup (fun w => StageOutcome.stagePart w (r w)) z
      cases hrz : r z with
      | intact H =>
        have hnes : z ≠ s := fun h => by rw [h, hrs] at hrz; cases hrz
        rcases lt_or_gt_of_ne hnes with hzs | hsz
        · refine hblock_ker _ false (by rwa [hrz] at hzP) fun x hx h0x => ?_
          simp only [color, h0x, ↓reduceIte]
          rcases Set.mem_insert_iff.1 hx with rfl | hx
          · simp [not_lt_of_gt hzs]
          · rcases Set.mem_insert_iff.1 hx with rfl | hx
            · have : ¬s.val < z.val + 1 := by omega
              simp [this]
            · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
              have hki : k = i := honly k h0x
              subst hki
              exact congrArg some (hside_lt z hzs (hinc_intact z H hrz hk))
        · refine hblock_ker _ true (by rwa [hrz] at hzP) fun x hx h0x => ?_
          simp only [color, h0x, ↓reduceIte]
          rcases Set.mem_insert_iff.1 hx with rfl | hx
          · simp [hsz]
          · rcases Set.mem_insert_iff.1 hx with rfl | hx
            · have : s.val < z.val + 1 := by omega
              simp [this]
            · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
              have hki : k = i := honly k h0x
              subst hki
              exact congrArg some (hside_gt z hsz (hinc_intact z H hrz hk))
      | broken L R fp =>
        rw [hrz] at hzP
        simp only [StageOutcome.stagePart] at hzP ⊢
        refine sup_le (sup_le ?_ ?_) ?_
        · rcases lt_trichotomy z s with hzs | hzeqs | hsz
          · refine hblock_ker _ false (le_sup_left.trans (le_sup_left.trans hzP))
              fun x hx h0x => ?_
            simp only [color, h0x, ↓reduceIte]
            rcases Set.mem_insert_iff.1 hx with rfl | hx
            · simp [not_lt_of_gt hzs]
            · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
              have hki : k = i := honly k h0x
              subst hki
              exact congrArg some (hside_lt z hzs (hinc_broken z L R fp hrz (Or.inl hk)))
          · subst z
            have hL : L = L_s := by rw [hrs] at hrz; cases hrz; rfl
            refine hblock_ker _ false (le_sup_left.trans (le_sup_left.trans hzP)) fun x hx h0x => ?_
            simp only [color, h0x, ↓reduceIte]
            rcases Set.mem_insert_iff.1 hx with rfl | hx
            · simp
            · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
              have hki : k = i := honly k h0x
              subst hki
              rw [hside_eq (hinc_broken s L R fp hrz (Or.inl hk))]
              simp [hL ▸ hk]
          · refine hblock_ker _ true (le_sup_left.trans (le_sup_left.trans hzP)) fun x hx h0x => ?_
            simp only [color, h0x, ↓reduceIte]
            rcases Set.mem_insert_iff.1 hx with rfl | hx
            · simp [hsz]
            · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
              have hki : k = i := honly k h0x
              subst hki
              exact congrArg some (hside_gt z hsz (hinc_broken z L R fp hrz (Or.inl hk)))
        · rcases lt_trichotomy z s with hzs | hzeqs | hsz
          · refine hblock_ker _ false (le_sup_right.trans (le_sup_left.trans hzP))
              fun x hx h0x => ?_
            simp only [color, h0x, ↓reduceIte]
            rcases Set.mem_insert_iff.1 hx with rfl | hx
            · have : ¬s.val < z.val + 1 := by omega
              simp [this]
            · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
              have hki : k = i := honly k h0x
              subst hki
              exact congrArg some (hside_lt z hzs (hinc_broken z L R fp hrz (Or.inr hk)))
          · subst z
            have hR : R = R_s := by rw [hrs] at hrz; cases hrz; rfl
            refine hblock_ker _ true (le_sup_right.trans (le_sup_left.trans hzP)) fun x hx h0x => ?_
            simp only [color, h0x, ↓reduceIte]
            rcases Set.mem_insert_iff.1 hx with rfl | hx
            · simp
            · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
              have hki : k = i := honly k h0x
              subst k
              have hniL : i ∉ L_s := Finset.disjoint_right.1 hLRs (hR ▸ hk)
              rw [hside_eq (hinc_broken s L R fp hrz (Or.inr hk))]
              simp [hniL]
          · refine hblock_ker _ true (le_sup_right.trans (le_sup_left.trans hzP))
              fun x hx h0x => ?_
            simp only [color, h0x, ↓reduceIte]
            rcases Set.mem_insert_iff.1 hx with rfl | hx
            · have : s.val < z.val + 1 := by omega
              simp [this]
            · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
              have hki : k = i := honly k h0x
              subst hki
              exact congrArg some (hside_gt z hsz (hinc_broken z L R fp hrz (Or.inr hk)))
        · cases fp with
          | none => exact bot_le
          | some e =>
            refine hblock_ker _ side (le_sup_right.trans hzP) fun x hx h0x => ?_
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
            simp [color, h0x]
    have hce : color (.inl 0) = color (.inl (Fin.last m)) := hPle hcon
    have h0 : color (.inl 0) = some false := by
      simp [color]
    have hm : color (.inl (Fin.last m)) = some true := by
      have h0m : P (.inl 0) (.inl (Fin.last m)) := hcon
      simp [color, h0m, s.isLt]
    rw [h0, hm] at hce
    cases hce

end Percolation
