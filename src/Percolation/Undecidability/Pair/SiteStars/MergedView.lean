/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteStars.Defs
public import Percolation.Undecidability.Contact.Views

/-!
# Merging external classes

Opening the two halves of an arm merges the classes at its ends under the single-view
preservation hypotheses. Repeated mergers compose by taking the union of the active arms. See
`GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteStars

section

variable {h lL lR : ℕ} {T : Type*} [DecidableEq T]

/-- Expected single-view connectivity on `sd.extSet` obtained from base equivalence `π₀` on
`sd.extSet` by merging `{armRoot j, endpt j}` for each arm `j` with `active j = true`. -/
def mergedExtConn (sd : StarData h lL lR T) (π₀ : Setoid sd.extSet) (active : Fin h → Bool) :
    Setoid sd.extSet :=
  Relation.EqvGen.setoid fun u v =>
    π₀ u v ∨ ∃ j : Fin h, active j = true ∧
      ((u.val = sd.armRoot j ∧ v.val = (sd.arm j).endpt) ∨
       (u.val = (sd.arm j).endpt ∧ v.val = sd.armRoot j))

/-- The set of half-port indices belonging to arms in `F : Finset (Fin h)`. -/
def armHalfPorts (sd : StarData h lL lR T) (F : Finset (Fin h)) : Finset (Fin (2 * h)) :=
  (F.image sd.idxM) ∪ (F.image sd.idxH)

end

variable {m h lL lR N : ℕ} {T L : Type*}

/-- Single-port contact lemma: if `σ₁` activates only port `i₀` relative to `σ₀` (where `i₀` is
off) and mark `i₀` reaches `a` in `σ₁`, then every new connection in `σ₁` passes through the
`σ₁`-component of `a`. -/
lemma siteConn_single_add_le {t : Fin m → ℝ} (ce : ContactExperiment m L t)
    (z : ce.Env) {σ₀ σ₁ : ce.SiteIdx z → Bool} {i₀ : Fin m} {a : L}
    (hother : ∀ u : ce.SiteIdx z, u.fst ≠ i₀ → σ₁ u = σ₀ u)
    (hoff : ∀ s : Fin (ce.numSites z i₀), σ₀ ⟨i₀, s⟩ = false)
    (hhit : (ce.obs z σ₁).snd (.inr i₀) (.inl a)) :
    let C₀ := siteConn (ce.fullGraph z) (Sum.elim (fun _ => true) σ₀)
    let C₁ := siteConn (ce.fullGraph z) (Sum.elim (fun _ => true) σ₁)
    ∀ x y, C₁ x y → C₀ x y ∨ (C₁ x (.inl (.inl a)) ∧ C₁ y (.inl (.inl a))) := by
  dsimp only
  set open0 : (L ⊕ Fin m) ⊕ ce.SiteIdx z → Bool := Sum.elim (fun _ => true) σ₀
  set open1 : (L ⊕ Fin m) ⊕ ce.SiteIdx z → Bool := Sum.elim (fun _ => true) σ₁
  set C₀ := siteConn (ce.fullGraph z) open0
  set C₁ := siteConn (ce.fullGraph z) open1
  have hle_open : open0 ≤ open1 := by
    rintro (v | ⟨i, s⟩)
    · exact le_rfl
    · dsimp only [open0, open1, Sum.elim_inr]
      by_cases hi : i = i₀
      · subst hi; rw [hoff s]; exact Bool.false_le _
      · rw [hother ⟨i, s⟩ hi]
  have hC01 : C₀ ≤ C₁ := siteConn_mono (ce.fullGraph z) hle_open
  let R : Setoid ((L ⊕ Fin m) ⊕ ce.SiteIdx z) :=
    { r := fun u v => C₀ u v ∨ (C₁ u (.inl (.inl a)) ∧ C₁ v (.inl (.inl a)))
      iseqv := ⟨fun u => .inl (C₀.refl' u),
        fun h => h.elim (fun h0 => .inl (C₀.symm' h0)) (fun ⟨h1, h2⟩ => .inr ⟨h2, h1⟩),
        fun {u v w} h1 h2 => by
          rcases h1 with h10 | ⟨hu, hv⟩
          · rcases h2 with h20 | ⟨hv', hw⟩
            · exact .inl (C₀.trans' h10 h20)
            · exact .inr ⟨C₁.trans' (hC01 h10) hv', hw⟩
          · rcases h2 with h20 | ⟨_, hw⟩
            · exact .inr ⟨hu, C₁.trans' (C₁.symm' (hC01 h20)) hv⟩
            · exact .inr ⟨hu, hw⟩⟩ }
  have hsite_to_a : ∀ u : (L ⊕ Fin m) ⊕ ce.SiteIdx z,
      open0 u = false → open1 u = true → C₁ u (.inl (.inl a)) := by
    rintro (v | ⟨i, s⟩) h0 h1
    · cases h0
    · have hi : i = i₀ := by
        by_contra hne
        have hEq := hother ⟨i, s⟩ hne
        dsimp only [open0, open1, Sum.elim_inr] at h0 h1
        rw [hEq, h0] at h1; exact Bool.false_ne_true h1
      subst i
      have hadj : (ce.fullGraph z).Adj (.inl (.inr i₀)) (.inr ⟨i₀, s⟩) :=
        (SimpleGraph.fromRel_adj ..).2 ⟨by simp, .inl rfl⟩
      have hmark : C₁ (.inr ⟨i₀, s⟩) (.inl (.inr i₀)) :=
        C₁.symm' (.rel _ _ ⟨hadj, rfl, h1⟩)
      exact C₁.trans' hmark hhit
  have hle : C₁ ≤ R := Setoid.eqvGen_le fun u v ⟨hab, hu1, hv1⟩ => by
    by_cases hu0 : open0 u = true
    · by_cases hv0 : open0 v = true
      · exact .inl (.rel _ _ ⟨hab, hu0, hv0⟩)
      · have hva := hsite_to_a v (Bool.eq_false_iff.2 hv0) hv1
        exact .inr ⟨C₁.trans' (.rel _ _ ⟨hab, hu1, hv1⟩) hva, hva⟩
    · have hua := hsite_to_a u (Bool.eq_false_iff.2 hu0) hu1
      exact .inr ⟨hua, C₁.trans' (C₁.symm' (.rel _ _ ⟨hab, hu1, hv1⟩)) hua⟩
  exact fun x y h => hle h

/-- Double-port merger lemma: under the deterministic good event on four coupled configurations
`(σ00, σ10, σ01, σ11)` for arm `j`, the double view `σ11` produces precisely the merger of
`armRoot j` and `(sd.arm j).endpt` on `sd.extSet`. -/
lemma double_view_eq_merged [DecidableEq T]
    (sd : StarData h lL lR T) (ce : ContactExperiment (2 * h) sd.probeL sd.halfRate)
    (z : ce.Env) (j : Fin h)
    {σ00 σ10 σ01 σ11 : ce.SiteIdx z → Bool}
    (h00M : ∀ s, σ00 ⟨sd.idxM j, s⟩ = false)
    (h00H : ∀ s, σ00 ⟨sd.idxH j, s⟩ = false)
    (h10_other : ∀ u, u.fst ≠ sd.idxM j → σ10 u = σ00 u)
    (h01_other : ∀ u, u.fst ≠ sd.idxH j → σ01 u = σ00 u)
    (h11_M : ∀ s, σ11 ⟨sd.idxM j, s⟩ = σ10 ⟨sd.idxM j, s⟩)
    (h11_H : ∀ s, σ11 ⟨sd.idxH j, s⟩ = σ01 ⟨sd.idxH j, s⟩)
    (h11_other : ∀ u, u.fst ≠ sd.idxM j → u.fst ≠ sd.idxH j → σ11 u = σ00 u)
    (hMa : (ce.obs z σ10).snd (.inr (sd.idxM j)) (.inl ⟨sd.armRoot j, by
      unfold StarData.armRoot StarData.probeL StarData.extSet; split_ifs <;> simp⟩))
    (hMu : (ce.obs z σ10).snd (.inr (sd.idxM j)) (.inl ⟨sd.u j, by unfold StarData.probeL; simp⟩))
    (hHb : (ce.obs z σ01).snd (.inr (sd.idxH j)) (.inl ⟨(sd.arm j).endpt, by
      unfold StarData.probeL StarData.extSet; simp [sd.arm_endpt_mem j]⟩))
    (hHu : (ce.obs z σ01).snd (.inr (sd.idxH j)) (.inl ⟨sd.u j, by unfold StarData.probeL; simp⟩))
    (hpresA : ∀ v : sd.extSet,
      (ce.obs z σ10).snd (.inl ⟨sd.armRoot j, by
          unfold StarData.armRoot StarData.probeL StarData.extSet; split_ifs <;> simp⟩)
        (.inl ⟨v.val, mem_union_left _ v.property⟩) →
      (ce.obs z σ00).snd (.inl ⟨sd.armRoot j, by
          unfold StarData.armRoot StarData.probeL StarData.extSet; split_ifs <;> simp⟩)
        (.inl ⟨v.val, mem_union_left _ v.property⟩))
    (hpresB : ∀ v : sd.extSet,
      (ce.obs z σ01).snd (.inl ⟨(sd.arm j).endpt, by
          unfold StarData.probeL StarData.extSet; simp [sd.arm_endpt_mem j]⟩)
        (.inl ⟨v.val, mem_union_left _ v.property⟩) →
      (ce.obs z σ00).snd (.inl ⟨(sd.arm j).endpt, by
          unfold StarData.probeL StarData.extSet; simp [sd.arm_endpt_mem j]⟩)
        (.inl ⟨v.val, mem_union_left _ v.property⟩)) :
    let extOf (y : PortObs (2 * h) sd.probeL) : Setoid sd.extSet :=
      y.snd.comap fun v : sd.extSet => .inl ⟨v.val, mem_union_left _ v.property⟩
    extOf (ce.obs z σ11) = mergedExtConn sd (extOf (ce.obs z σ00)) (fun k => decide (k = j)) := by
  dsimp only
  set extOf : PortObs (2 * h) sd.probeL → Setoid sd.extSet :=
    fun y => y.snd.comap fun v : sd.extSet => .inl ⟨v.val, mem_union_left _ v.property⟩
  set pa : sd.probeL := ⟨sd.armRoot j, by
    unfold StarData.armRoot StarData.probeL StarData.extSet; split_ifs <;> simp⟩
  set pb : sd.probeL := ⟨(sd.arm j).endpt, by
    unfold StarData.probeL StarData.extSet; simp [sd.arm_endpt_mem j]⟩
  set pu : sd.probeL := ⟨sd.u j, by unfold StarData.probeL; simp⟩
  set open00 := Sum.elim (fun _ : sd.probeL ⊕ Fin (2 * h) => true) σ00
  set open10 := Sum.elim (fun _ : sd.probeL ⊕ Fin (2 * h) => true) σ10
  set open01 := Sum.elim (fun _ : sd.probeL ⊕ Fin (2 * h) => true) σ01
  set open11 := Sum.elim (fun _ : sd.probeL ⊕ Fin (2 * h) => true) σ11
  set C00 := siteConn (ce.fullGraph z) open00
  set C10 := siteConn (ce.fullGraph z) open10
  set C01 := siteConn (ce.fullGraph z) open01
  set C11 := siteConn (ce.fullGraph z) open11
  have hneMH : sd.idxM j ≠ sd.idxH j := fun hEq => by
    have := congrArg Fin.val hEq; dsimp [StarData.idxM, StarData.idxH] at this; omega
  have h00_le_10 : σ00 ≤ σ10 := fun ⟨i, s⟩ => by
    by_cases hi : i = sd.idxM j
    · subst hi; rw [h00M s]; exact Bool.false_le _
    · rw [h10_other ⟨i, s⟩ hi]
  have h00_le_01 : σ00 ≤ σ01 := fun ⟨i, s⟩ => by
    by_cases hi : i = sd.idxH j
    · subst hi; rw [h00H s]; exact Bool.false_le _
    · rw [h01_other ⟨i, s⟩ hi]
  have h10_le_11 : σ10 ≤ σ11 := fun ⟨i, s⟩ => by
    by_cases hiM : i = sd.idxM j
    · subst hiM; rw [h11_M s]
    · by_cases hiH : i = sd.idxH j
      · subst hiH; rw [h10_other ⟨sd.idxH j, s⟩ hneMH.symm, h00H s]; exact Bool.false_le _
      · rw [h10_other ⟨i, s⟩ hiM, h11_other ⟨i, s⟩ hiM hiH]
  have h01_le_11 : σ01 ≤ σ11 := fun ⟨i, s⟩ => by
    by_cases hiH : i = sd.idxH j
    · subst hiH; rw [h11_H s]
    · by_cases hiM : i = sd.idxM j
      · subst hiM; rw [h01_other ⟨sd.idxM j, s⟩ hneMH, h00M s]; exact Bool.false_le _
      · rw [h01_other ⟨i, s⟩ hiH, h11_other ⟨i, s⟩ hiM hiH]
  have h00_le_11 : σ00 ≤ σ11 := h00_le_10.trans h10_le_11
  have hC00_10 : C00 ≤ C10 :=
    siteConn_mono _ (fun v => by rcases v with _ | s <;> [exact le_rfl; exact h00_le_10 s])
  have hC00_01 : C00 ≤ C01 :=
    siteConn_mono _ (fun v => by rcases v with _ | s <;> [exact le_rfl; exact h00_le_01 s])
  ext v₁ v₂
  constructor
  · intro hc
    let inS : (sd.probeL ⊕ Fin (2 * h)) ⊕ ce.SiteIdx z → Prop := fun w =>
      C10 w (.inl (.inl pa)) ∨ C01 w (.inl (.inl pb))
    let R : Setoid ((sd.probeL ⊕ Fin (2 * h)) ⊕ ce.SiteIdx z) :=
      { r := fun x y => C00 x y ∨ (inS x ∧ inS y)
        iseqv := ⟨fun x => .inl (C00.refl' x),
          fun h => h.elim (fun h0 => .inl (C00.symm' h0)) (fun ⟨h1, h2⟩ => .inr ⟨h2, h1⟩),
          fun {x y w} h1 h2 => by
            have hstep : ∀ a b, C00 a b → inS b → inS a := fun a b h0 hb =>
              hb.elim (fun h10 => .inl (C10.trans' (hC00_10 h0) h10))
                (fun h01 => .inr (C01.trans' (hC00_01 h0) h01))
            rcases h1 with h10 | ⟨hx, hy⟩
            · rcases h2 with h20 | ⟨hy', hw⟩
              · exact .inl (C00.trans' h10 h20)
              · exact .inr ⟨hstep x y h10 hy', hw⟩
            · rcases h2 with h20 | ⟨_, hw⟩
              · exact .inr ⟨hx, hstep w y (C00.symm' h20) hy⟩
              · exact .inr ⟨hx, hw⟩⟩ }
    have h11_site_inS : ∀ u, open00 u = false → open11 u = true →
        (∃ s, u = .inr ⟨sd.idxM j, s⟩ ∧ open10 u = true ∧ C10 u (.inl (.inl pa))) ∨
        (∃ s, u = .inr ⟨sd.idxH j, s⟩ ∧ open01 u = true ∧ C01 u (.inl (.inl pb))) := by
      rintro (x | ⟨i, s⟩) h0 h1
      · cases h0
      · by_cases hiM : i = sd.idxM j
        · subst hiM
          have h10 : open10 (.inr ⟨sd.idxM j, s⟩) = true := by
            dsimp only [open10, open11, Sum.elim_inr] at h1 ⊢; rwa [← h11_M s]
          have hadj : (ce.fullGraph z).Adj (.inl (.inr (sd.idxM j))) (.inr ⟨sd.idxM j, s⟩) :=
            (SimpleGraph.fromRel_adj ..).2 ⟨by simp, .inl rfl⟩
          exact .inl ⟨s, rfl, h10, C10.trans' (C10.symm' (.rel _ _ ⟨hadj, rfl, h10⟩)) hMa⟩
        · by_cases hiH : i = sd.idxH j
          · subst hiH
            have h01 : open01 (.inr ⟨sd.idxH j, s⟩) = true := by
              dsimp only [open01, open11, Sum.elim_inr] at h1 ⊢; rwa [← h11_H s]
            have hadj : (ce.fullGraph z).Adj (.inl (.inr (sd.idxH j))) (.inr ⟨sd.idxH j, s⟩) :=
              (SimpleGraph.fromRel_adj ..).2 ⟨by simp, .inl rfl⟩
            exact .inr ⟨s, rfl, h01, C01.trans' (C01.symm' (.rel _ _ ⟨hadj, rfl, h01⟩)) hHb⟩
          · dsimp only [open00, open11, Sum.elim_inr] at h0 h1
            rw [h11_other ⟨i, s⟩ hiM hiH, h0] at h1; exact absurd h1 Bool.false_ne_true
    have hedge_inS : ∀ x y, (ce.fullGraph z).Adj x y → open11 x = true → open11 y = true →
        open00 x = false → inS x ∧ inS y := fun x y hab hx1 hy1 hx0 => by
      rcases h11_site_inS x hx0 hx1 with ⟨s, rfl, hx10, hxA⟩ | ⟨s, rfl, hx01, hxB⟩
      · refine ⟨.inl hxA, ?_⟩
        by_cases hy0 : open00 y = true
        · have hy10 : open10 y = true := by
            rcases y with _ | u
            · rfl
            · exact Bool.le_iff_imp.1 (h00_le_10 u) hy0
          exact .inl (C10.trans' (C10.symm' (.rel _ _ ⟨hab, hx10, hy10⟩)) hxA)
        · rcases h11_site_inS y (Bool.eq_false_iff.2 hy0) hy1 with
            ⟨_, _, _, hyA⟩ | ⟨_, _, _, hyB⟩
          · exact .inl hyA
          · exact .inr hyB
      · refine ⟨.inr hxB, ?_⟩
        by_cases hy0 : open00 y = true
        · have hy01 : open01 y = true := by
            rcases y with _ | u
            · rfl
            · exact Bool.le_iff_imp.1 (h00_le_01 u) hy0
          exact .inr (C01.trans' (C01.symm' (.rel _ _ ⟨hab, hx01, hy01⟩)) hxB)
        · rcases h11_site_inS y (Bool.eq_false_iff.2 hy0) hy1 with
            ⟨_, _, _, hyA⟩ | ⟨_, _, _, hyB⟩
          · exact .inl hyA
          · exact .inr hyB
    have hle : C11 ≤ R := Setoid.eqvGen_le fun x y ⟨hab, hx1, hy1⟩ => by
      by_cases hx0 : open00 x = true
      · by_cases hy0 : open00 y = true
        · exact .inl (.rel _ _ ⟨hab, hx0, hy0⟩)
        · have h := hedge_inS y x hab.symm hy1 hx1 (Bool.eq_false_iff.2 hy0)
          exact .inr ⟨h.2, h.1⟩
      · exact .inr (hedge_inS x y hab hx1 hy1 (Bool.eq_false_iff.2 hx0))
    have hR := hle hc
    rcases hR with h0 | ⟨h1, h2⟩
    · exact .rel _ _ (.inl h0)
    · set ea : sd.extSet :=
        ⟨sd.armRoot j, by unfold StarData.armRoot StarData.extSet; split_ifs <;> simp⟩
      set eb : sd.extSet := ⟨(sd.arm j).endpt, mem_union_left _ (sd.arm_endpt_mem j)⟩
      have hab_m : mergedExtConn sd (extOf (ce.obs z σ00)) (fun k => decide (k = j)) ea eb :=
        .rel _ _ (.inr ⟨j, by simp, .inl ⟨rfl, rfl⟩⟩)
      have hv_to_ea : ∀ v : sd.extSet, inS (.inl (.inl ⟨v.val, mem_union_left _ v.property⟩)) →
          mergedExtConn sd (extOf (ce.obs z σ00)) (fun k => decide (k = j)) v ea := fun v hv => by
        rcases hv with hA | hB
        · exact .rel _ _ (.inl ((ce.obs z σ00).snd.symm' (hpresA v ((ce.obs z σ10).snd.symm' hA))))
        · have hv0 : extOf (ce.obs z σ00) v eb :=
            (ce.obs z σ00).snd.symm' (hpresB v ((ce.obs z σ01).snd.symm' hB))
          exact Setoid.trans' _ (.rel _ _ (.inl hv0)) (Setoid.symm' _ hab_m)
      exact Setoid.trans' _ (hv_to_ea v₁ h1) (Setoid.symm' _ (hv_to_ea v₂ h2))
  · intro hm
    have hle_m : mergedExtConn sd (extOf (ce.obs z σ00)) (fun k => decide (k = j)) ≤
        extOf (ce.obs z σ11) := Setoid.eqvGen_le fun x y hxy => by
      rcases hxy with h0 | ⟨k, hk, hpair⟩
      · exact (ce.obs_mono z h00_le_11).2 h0
      · have hkj : k = j := of_decide_eq_true hk; subst k
        have hMa11 : (ce.obs z σ11).snd (.inr (sd.idxM j)) (.inl pa) :=
          (ce.obs_mono z h10_le_11).2 hMa
        have hMu11 : (ce.obs z σ11).snd (.inr (sd.idxM j)) (.inl pu) :=
          (ce.obs_mono z h10_le_11).2 hMu
        have hHb11 : (ce.obs z σ11).snd (.inr (sd.idxH j)) (.inl pb) :=
          (ce.obs_mono z h01_le_11).2 hHb
        have hHu11 : (ce.obs z σ11).snd (.inr (sd.idxH j)) (.inl pu) :=
          (ce.obs_mono z h01_le_11).2 hHu
        have hab11 : (ce.obs z σ11).snd (.inl pa) (.inl pb) :=
          Setoid.trans' _ (Setoid.symm' _ hMa11)
            (Setoid.trans' _ hMu11 (Setoid.trans' _ (Setoid.symm' _ hHu11) hHb11))
        rcases hpair with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have hx' : (⟨x.val, mem_union_left _ x.property⟩ : sd.probeL) = pa := Subtype.ext hx
          have hy' : (⟨y.val, mem_union_left _ y.property⟩ : sd.probeL) = pb := Subtype.ext hy
          change (ce.obs z σ11).snd (.inl ⟨x.val, mem_union_left _ x.property⟩)
            (.inl ⟨y.val, mem_union_left _ y.property⟩)
          rw [hx', hy']; exact hab11
        · have hx' : (⟨x.val, mem_union_left _ x.property⟩ : sd.probeL) = pb := Subtype.ext hx
          have hy' : (⟨y.val, mem_union_left _ y.property⟩ : sd.probeL) = pa := Subtype.ext hy
          change (ce.obs z σ11).snd (.inl ⟨x.val, mem_union_left _ x.property⟩)
            (.inl ⟨y.val, mem_union_left _ y.property⟩)
          rw [hx', hy']; exact Setoid.symm' _ hab11
    exact hle_m hm

/-- `mergedExtConn` with all arms inactive is the identity. -/
lemma mergedExtConn_false [DecidableEq T] (sd : StarData h lL lR T)
    (π₀ : Setoid sd.extSet) : mergedExtConn sd π₀ (fun _ => false) = π₀ := by
  ext u v
  constructor
  · intro h
    have hle : mergedExtConn sd π₀ (fun _ => false) ≤ π₀ :=
      Setoid.eqvGen_le fun x y hxy => by
        rcases hxy with h0 | ⟨j, hj, _⟩
        · exact h0
        · exact absurd hj Bool.false_ne_true
    exact hle h
  · exact fun h => .rel _ _ (.inl h)

/-- Composing two `mergedExtConn` operations merges the union of the two active arm masks. -/
lemma mergedExtConn_mergedExtConn [DecidableEq T] (sd : StarData h lL lR T)
    (π₀ : Setoid sd.extSet) (a₁ a₂ : Fin h → Bool) :
    mergedExtConn sd (mergedExtConn sd π₀ a₁) a₂ =
      mergedExtConn sd π₀ (fun j => a₁ j || a₂ j) := by
  ext u v
  constructor
  · intro h
    have hle1 : mergedExtConn sd π₀ a₁ ≤ mergedExtConn sd π₀ (fun j => a₁ j || a₂ j) :=
      Setoid.eqvGen_le fun a b hab => by
        rcases hab with h0 | ⟨k, hk, hkp⟩
        · exact .rel _ _ (.inl h0)
        · exact .rel _ _ (.inr ⟨k, by simp [hk], hkp⟩)
    have hle2 : mergedExtConn sd (mergedExtConn sd π₀ a₁) a₂ ≤
        mergedExtConn sd π₀ (fun j => a₁ j || a₂ j) :=
      Setoid.eqvGen_le fun x y hxy => by
        rcases hxy with h1 | ⟨j, hj, hp⟩
        · exact hle1 h1
        · exact .rel _ _ (.inr ⟨j, by simp [hj], hp⟩)
    exact hle2 h
  · intro h
    have hle : mergedExtConn sd π₀ (fun j => a₁ j || a₂ j) ≤
        mergedExtConn sd (mergedExtConn sd π₀ a₁) a₂ :=
      Setoid.eqvGen_le fun x y hxy => by
        rcases hxy with h0 | ⟨j, hj, hp⟩
        · exact .rel _ _ (.inl (.rel _ _ (.inl h0)))
        · rcases Bool.or_eq_true_iff.1 hj with h1 | h2
          · exact .rel _ _ (.inl (.rel _ _ (.inr ⟨j, h1, hp⟩)))
          · exact .rel _ _ (.inr ⟨j, h2, hp⟩)
    exact hle h

end Percolation.SiteStars
