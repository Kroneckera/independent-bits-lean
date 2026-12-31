/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteStars.CleanArms

/-!
# Tags and directional arm identities

The two directional identities compare a midpoint with an endpoint. A tag reports an open root
half in its designated set, and a full tag detects every exit from the root. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteStars

variable {h lL lR N : ℕ} {T V₀ E₀ : Type*}

/-- Exact arm identity `(1)` under `cleanStarBiasClean`. -/
lemma cleanStar_clean_arm_eq1 [Finite T] [DecidableEq T] [DecidableEq V₀]
    [Fintype E₀] [DecidableEq E₀]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (G₀ : Network V₀ E₀) (f₀ : T → V₀) (p₀ : E₀ → ℝ) (j : Fin h) {v : T} (hv : v ∈ sd.extSet) :
    let G' := cleanStarNet hp.h_pos sd G₀ f₀
    let f' := cleanStarEmb sd f₀
    let μ := G'.termLaw f' (cleanStarBiasClean sd p₀)
    (1 - (sd.arm j).rateX) * (connProb μ (sd.u j) v - connProb μ (sd.BH j) v) =
      (sd.arm j).rateX * (1 - (sd.arm j).rateY) *
        (connProb μ (sd.armRoot j) v - connProb μ (sd.BM j) v) ∧
    (1 - (sd.arm j).rateY) * (connProb μ (sd.u j) v - connProb μ (sd.BM j) v) =
      (sd.arm j).rateY * (1 - (sd.arm j).rateX) *
        (connProb μ (sd.arm j).endpt v - connProb μ (sd.BH j) v) := by
  classical
  dsimp only
  set G' := cleanStarNet hp.h_pos sd G₀ f₀
  set f' := cleanStarEmb sd f₀
  set pC := cleanStarBiasClean sd p₀
  set x := (sd.arm j).rateX
  set y := (sd.arm j).rateY
  obtain ⟨hroot_mem, hu_memM, hBM_memM, hu_memH, hBH_memH, hend_memH⟩ :=
    cleanStar_arm_mems hp.h_pos sd G₀ f₀ j
  have ha_mem : sd.armRoot j ∈ sd.extSet := by
    unfold StarData.armRoot StarData.extSet; split_ifs <;> simp
  have hb_mem : (sd.arm j).endpt ∈ sd.extSet := mem_union_left _ (sd.arm_endpt_mem j)
  have hne_ext : f' (sd.u j) ≠ f' v ∧ f' (sd.BM j) ≠ f' v ∧ f' (sd.BH j) ≠ f' v := by
    simp only [StarData.extSet, mem_union, mem_insert, mem_singleton] at hv
    rcases hv with hV | rfl | rfl
    · rw [show f' v = .inl (f₀ v) from cleanStarEmb_of_mem_V sd f₀ hV]
      simp [f', StarData.u, StarData.BM, StarData.BH]
    · simp [f', StarData.u, StarData.BM, StarData.BH, StarData.c]
    · simp [f', StarData.u, StarData.BM, StarData.BH, StarData.d]
  let upd (ω : E₀ ⊕ CleanStarSite h lL lR → Bool) (b1 b2 : Bool) :
      E₀ ⊕ CleanStarSite h lL lR → Bool :=
    Function.update (Function.update ω (.inr (.armM j)) b1) (.inr (.armH j)) b2
  have hsplit2 : ∀ F : (E₀ ⊕ CleanStarSite h lL lR → Bool) → ℝ,
      bernExp pC F =
        x * y * bernExp pC (fun ω => F (upd ω true true)) +
        x * (1 - y) * bernExp pC (fun ω => F (upd ω true false)) +
        (1 - x) * y * bernExp pC (fun ω => F (upd ω false true)) +
        (1 - x) * (1 - y) * bernExp pC (fun ω => F (upd ω false false)) := fun F => by
    rw [bernExp_split pC F (.inr (.armM j)),
      bernExp_split pC (fun ω => F (Function.update ω (.inr (.armM j)) true)) (.inr (.armH j)),
      bernExp_split pC (fun ω => F (Function.update ω (.inr (.armM j)) false)) (.inr (.armH j))]
    have hcomm : ∀ (b1 b2 : Bool) (ω : E₀ ⊕ CleanStarSite h lL lR → Bool),
        Function.update (Function.update ω (.inr (.armH j)) b2) (.inr (.armM j)) b1 =
          upd ω b1 b2 :=
      fun b1 b2 ω => Function.update_comm (by simp) _ _ ω
    simp_rw [hcomm]
    have hx' : pC (.inr (.armM j)) = x := rfl
    have hy' : pC (.inr (.armH j)) = y := rfl
    rw [hx', hy']; ring
  have h0_upd : ∀ (ω : E₀ ⊕ CleanStarSite h lL lR → Bool) (b1 b2 : Bool),
      (∀ e, pC e = 0 → ω e = false) → ∀ e, pC e = 0 → upd ω b1 b2 e = false := by
    intro ω b1 b2 h0 e hpe
    by_cases hH : e = .inr (.armH j)
    · subst hH; exfalso; have hpos : 0 < r ^ 2 := sq_pos_of_pos hp.r_pos
      have := (hp.rates_mem j).2.1; change (sd.arm j).rateY = 0 at hpe
      linarith only [hpos, this, hpe]
    · by_cases hM : e = .inr (.armM j)
      · subst hM; exfalso; have hpos : 0 < r ^ 2 := sq_pos_of_pos hp.r_pos
        have := (hp.rates_mem j).1.1; change (sd.arm j).rateX = 0 at hpe
        linarith only [hpos, this, hpe]
      · simp [upd, Function.update_of_ne hH, Function.update_of_ne hM, h0 e hpe]
  let ind (s : T) (ω : E₀ ⊕ CleanStarSite h lL lR → Bool) : ℝ :=
    if G'.conn ω (f' s) (f' v) then 1 else 0
  have hdiff_eq : ∀ s t : T,
      connProb (G'.termLaw f' pC) s v - connProb (G'.termLaw f' pC) t v =
        bernExp pC (fun ω => ind s ω - ind t ω) := fun s t => by
    rw [connProb_termLaw, connProb_termLaw, bernProb_def, bernProb_def, ← bernExp_sub]
    exact bernExp_congr pC fun ω => by simp [ind, Set.indicator_apply]
  have hzero_same : ∀ (s t : T) (b1 b2 : Bool),
      (∀ ω, G'.conn (upd ω b1 b2) (f' s) (f' t)) →
      bernExp pC (fun ω => ind s (upd ω b1 b2) - ind t (upd ω b1 b2)) = 0 := fun s t b1 b2 hst => by
    rw [← bernExp_const pC 0]; refine bernExp_congr pC fun ω => ?_
    have hiff : G'.conn (upd ω b1 b2) (f' s) (f' v) ↔ G'.conn (upd ω b1 b2) (f' t) (f' v) :=
      ⟨fun h => (G'.conn _).trans' ((G'.conn _).symm' (hst ω)) h,
       fun h => (G'.conn _).trans' (hst ω) h⟩
    simp [ind, hiff]
  set pa0 := bernExp pC (fun ω => ind (sd.armRoot j) (upd ω false false))
  set pb0 := bernExp pC (fun ω => ind (sd.arm j).endpt (upd ω false false))
  have hconnM : ∀ ω b2, G'.conn (upd ω true b2) (f' (sd.u j)) (f' (sd.BM j)) ∧
      G'.conn (upd ω true b2) (f' (sd.armRoot j)) (f' (sd.BM j)) ∧
      G'.conn (upd ω true b2) (f' (sd.u j)) (f' (sd.armRoot j)) := fun ω b2 => by
    have hm : upd ω true b2 (.inr (.armM j)) = true := by simp [upd]
    exact ⟨Network.conn_of_mem_members hm hu_memM hBM_memM,
      Network.conn_of_mem_members hm hroot_mem hBM_memM,
      Network.conn_of_mem_members hm hu_memM hroot_mem⟩
  have hconnH : ∀ ω b1, G'.conn (upd ω b1 true) (f' (sd.u j)) (f' (sd.BH j)) ∧
      G'.conn (upd ω b1 true) (f' (sd.arm j).endpt) (f' (sd.BH j)) ∧
      G'.conn (upd ω b1 true) (f' (sd.u j)) (f' (sd.arm j).endpt) := fun ω b1 => by
    have hm : upd ω b1 true (.inr (.armH j)) = true := by simp [upd]
    exact ⟨Network.conn_of_mem_members hm hu_memH hBH_memH,
      Network.conn_of_mem_members hm hend_memH hBH_memH,
      Network.conn_of_mem_members hm hu_memH hend_memH⟩
  have hpres_at : ∀ ω, (∀ e, pC e = 0 → ω e = false) → ∀ p ∈ sd.extSet,
      (G'.conn (upd ω true false) (f' p) (f' v) ↔ G'.conn (upd ω false false) (f' p) (f' v)) ∧
      (G'.conn (upd ω false true) (f' p) (f' v) ↔ G'.conn (upd ω false false) (f' p) (f' v)) :=
    fun ω h0 p hp' => cleanStar_arm_single_pres hp.h_pos sd G₀ f₀ ω
      (h0 (.inr .switch) rfl) (fun k => h0 (.inr (.monM k)) rfl)
      (fun k => h0 (.inr (.monH k)) rfl) (h0 (.inr .monSwitch) rfl)
      (fun a => h0 (.inr (.monL a)) rfl) (fun b => h0 (.inr (.monR b)) rfl) j p hp' v hv
  have hnM : ∀ ω b2, (∀ e, pC e = 0 → ω e = false) →
      ¬G'.conn (upd ω false b2) (f' (sd.BM j)) (f' v) := fun ω b2 h0 hc =>
    hne_ext.2.1 (conn_eq_self_of_notMem_open G' (upd ω false b2) _
      ((cleanStar_clean_iso hp.h_pos sd G₀ f₀ p₀ (upd ω false b2) (h0_upd ω false b2 h0)).1 j
        (by simp [upd])) hc).symm
  have hnH : ∀ ω b1, (∀ e, pC e = 0 → ω e = false) →
      ¬G'.conn (upd ω b1 false) (f' (sd.BH j)) (f' v) := fun ω b1 h0 hc =>
    hne_ext.2.2 (conn_eq_self_of_notMem_open G' (upd ω b1 false) _
      ((cleanStar_clean_iso hp.h_pos sd G₀ f₀ p₀ (upd ω b1 false) (h0_upd ω b1 false h0)).2.1 j
        (by simp [upd])) hc).symm
  have hnu : ∀ ω, (∀ e, pC e = 0 → ω e = false) →
      ¬G'.conn (upd ω false false) (f' (sd.u j)) (f' v) := fun ω h0 hc =>
    hne_ext.1 (conn_eq_self_of_notMem_open G' (upd ω false false) _
      ((cleanStar_clean_iso hp.h_pos sd G₀ f₀ p₀ (upd ω false false)
        (h0_upd ω false false h0)).2.2.1 j (by simp [upd]) (by simp [upd])) hc).symm
  have h1 : connProb (G'.termLaw f' pC) (sd.u j) v - connProb (G'.termLaw f' pC) (sd.BH j) v =
      x * (1 - y) * pa0 := by
    rw [hdiff_eq, hsplit2, hzero_same _ _ true true (fun ω => (hconnH ω true).1),
      hzero_same _ _ false true (fun ω => (hconnH ω false).1)]
    have h00 : bernExp pC (fun ω => ind (sd.u j) (upd ω false false) -
        ind (sd.BH j) (upd ω false false)) = 0 := by
      rw [← bernExp_const pC 0]; refine bernExp_congr_of_pinned fun ω h0 _ => ?_
      simp [ind, hnu ω h0, hnH ω false h0]
    have h10 : bernExp pC (fun ω => ind (sd.u j) (upd ω true false) -
        ind (sd.BH j) (upd ω true false)) = pa0 := by
      refine bernExp_congr_of_pinned fun ω h0 _ => ?_
      have hiff : G'.conn (upd ω true false) (f' (sd.u j)) (f' v) ↔
          G'.conn (upd ω false false) (f' (sd.armRoot j)) (f' v) :=
        ⟨fun h => (hpres_at ω h0 _ ha_mem).1.1
          ((G'.conn _).trans' ((G'.conn _).symm' (hconnM ω false).2.2) h),
         fun h => (G'.conn _).trans' (hconnM ω false).2.2 ((hpres_at ω h0 _ ha_mem).1.2 h)⟩
      simp [ind, hnH ω true h0, hiff]
    rw [h00, h10]; ring
  have h2 : connProb (G'.termLaw f' pC) (sd.armRoot j) v -
      connProb (G'.termLaw f' pC) (sd.BM j) v = (1 - x) * pa0 := by
    rw [hdiff_eq, hsplit2, hzero_same _ _ true true (fun ω => (hconnM ω true).2.1),
      hzero_same _ _ true false (fun ω => (hconnM ω false).2.1)]
    have h01 : bernExp pC (fun ω => ind (sd.armRoot j) (upd ω false true) -
        ind (sd.BM j) (upd ω false true)) = pa0 :=
      bernExp_congr_of_pinned fun ω h0 _ => by
        simp [ind, hnM ω true h0, (hpres_at ω h0 _ ha_mem).2]
    have h00 : bernExp pC (fun ω => ind (sd.armRoot j) (upd ω false false) -
        ind (sd.BM j) (upd ω false false)) = pa0 :=
      bernExp_congr_of_pinned fun ω h0 _ => by simp [ind, hnM ω false h0]
    rw [h01, h00]; ring
  have h3 : connProb (G'.termLaw f' pC) (sd.u j) v - connProb (G'.termLaw f' pC) (sd.BM j) v =
      y * (1 - x) * pb0 := by
    rw [hdiff_eq, hsplit2, hzero_same _ _ true true (fun ω => (hconnM ω true).1),
      hzero_same _ _ true false (fun ω => (hconnM ω false).1)]
    have h00 : bernExp pC (fun ω => ind (sd.u j) (upd ω false false) -
        ind (sd.BM j) (upd ω false false)) = 0 := by
      rw [← bernExp_const pC 0]; refine bernExp_congr_of_pinned fun ω h0 _ => ?_
      simp [ind, hnu ω h0, hnM ω false h0]
    have h01 : bernExp pC (fun ω => ind (sd.u j) (upd ω false true) -
        ind (sd.BM j) (upd ω false true)) = pb0 := by
      refine bernExp_congr_of_pinned fun ω h0 _ => ?_
      have hiff : G'.conn (upd ω false true) (f' (sd.u j)) (f' v) ↔
          G'.conn (upd ω false false) (f' (sd.arm j).endpt) (f' v) :=
        ⟨fun h => (hpres_at ω h0 _ hb_mem).2.1
          ((G'.conn _).trans' ((G'.conn _).symm' (hconnH ω false).2.2) h),
         fun h => (G'.conn _).trans' (hconnH ω false).2.2 ((hpres_at ω h0 _ hb_mem).2.2 h)⟩
      simp [ind, hnM ω true h0, hiff]
    rw [h00, h01]; ring
  have h4 : connProb (G'.termLaw f' pC) (sd.arm j).endpt v -
      connProb (G'.termLaw f' pC) (sd.BH j) v = (1 - y) * pb0 := by
    rw [hdiff_eq, hsplit2, hzero_same _ _ true true (fun ω => (hconnH ω true).2.1),
      hzero_same _ _ false true (fun ω => (hconnH ω false).2.1)]
    have h10 : bernExp pC (fun ω => ind (sd.arm j).endpt (upd ω true false) -
        ind (sd.BH j) (upd ω true false)) = pb0 :=
      bernExp_congr_of_pinned fun ω h0 _ => by
        simp [ind, hnH ω true h0, (hpres_at ω h0 _ hb_mem).1]
    have h00 : bernExp pC (fun ω => ind (sd.arm j).endpt (upd ω false false) -
        ind (sd.BH j) (upd ω false false)) = pb0 :=
      bernExp_congr_of_pinned fun ω h0 _ => by simp [ind, hnH ω false h0]
    rw [h10, h00]; ring
  exact ⟨by rw [h1, h2]; ring, by rw [h3, h4]; ring⟩

/-- Exact tag-hit identities under `cleanStarBiasClean`. -/
lemma cleanStar_clean_tag_hits [Finite T] [DecidableEq V₀]
    [Fintype E₀] [DecidableEq E₀]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (G₀ : Network V₀ E₀) (f₀ : T → V₀) (p₀ : E₀ → ℝ) :
    let G' := cleanStarNet hp.h_pos sd G₀ f₀
    let f' := cleanStarEmb sd f₀
    let μ := G'.termLaw f' (cleanStarBiasClean sd p₀)
    (∀ a : Fin lL,
      connProb μ (sd.tagL a) sd.c = 1 - ∏ j ∈ sd.setL a, (1 - (sd.arm j).rateX) ∧
      ∀ j ∈ sd.setL a, connProb μ (sd.tagL a) (sd.BM j) = (sd.arm j).rateX) ∧
    (∀ b : Fin lR,
      connProb μ (sd.tagR b) sd.d = 1 - ∏ j ∈ sd.setR b, (1 - (sd.arm j).rateX) ∧
      ∀ j ∈ sd.setR b, connProb μ (sd.tagR b) (sd.BM j) = (sd.arm j).rateX) := by
  classical
  dsimp only
  set G' := cleanStarNet hp.h_pos sd G₀ f₀
  set f' := cleanStarEmb sd f₀
  set pC := cleanStarBiasClean sd p₀
  have hBM_memM : ∀ j, f' (sd.BM j) ∈ G'.members (.inr (.armM j)) := fun j => by
    rw [show f' (sd.BM j) = .inr (.markM j) from cleanStarEmb_loc ..,
      show G'.members (.inr (.armM j)) = cleanStarMembers hp.h_pos sd f₀ (.armM j) from rfl,
      inr_mem_cleanStarMembers_iff]
    exact .inr (.inr (.inl rfl))
  have htagL_mem : ∀ a, ∀ j ∈ sd.setL a,
      f' (sd.tagL a) ∈ G'.members (.inr (.armM j)) ∧ f' sd.c ∈ G'.members (.inr (.armM j)) :=
    fun a j hj => ⟨by
      rw [show f' (sd.tagL a) = .inr (.tagL a) from cleanStarEmb_loc ..,
        show G'.members (.inr (.armM j)) = cleanStarMembers hp.h_pos sd f₀ (.armM j) from rfl,
        inr_mem_cleanStarMembers_iff]
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨a, hj, rfl⟩))))),
    by
      rw [show f' sd.c = .inr .rootC from cleanStarEmb_loc ..,
        show G'.members (.inr (.armM j)) = cleanStarMembers hp.h_pos sd f₀ (.armM j) from rfl,
        inr_mem_cleanStarMembers_iff]
      left; simp [sd.setL_side a j hj]⟩
  have htagR_mem : ∀ b, ∀ j ∈ sd.setR b,
      f' (sd.tagR b) ∈ G'.members (.inr (.armM j)) ∧ f' sd.d ∈ G'.members (.inr (.armM j)) :=
    fun b j hj => ⟨by
      rw [show f' (sd.tagR b) = .inr (.tagR b) from cleanStarEmb_loc ..,
        show G'.members (.inr (.armM j)) = cleanStarMembers hp.h_pos sd f₀ (.armM j) from rfl,
        inr_mem_cleanStarMembers_iff]
      exact .inr (.inr (.inr (.inr (.inr (.inr ⟨b, hj, rfl⟩))))),
    by
      rw [show f' sd.d = .inr .rootD from cleanStarEmb_loc ..,
        show G'.members (.inr (.armM j)) = cleanStarMembers hp.h_pos sd f₀ (.armM j) from rfl,
        inr_mem_cleanStarMembers_iff]
      left; simp [sd.setR_side b j hj]⟩
  refine ⟨fun a => ⟨?_, fun j hj => ?_⟩, fun b => ⟨?_, fun j hj => ?_⟩⟩
  · rw [connProb_termLaw, bernProb_def]
    set S : Finset (E₀ ⊕ CleanStarSite h lL lR) := (sd.setL a).image fun j => .inr (.armM j)
    rw [bernExp_congr_of_pinned (p := pC)
      (g := fun ω => if ∃ e ∈ S, ω e = true then 1 else 0) fun ω h0 _ => by
      have hiff : G'.conn ω (f' (sd.tagL a)) (f' sd.c) ↔ ∃ e ∈ S, ω e = true :=
        ⟨fun hc => by
          by_contra hno
          have hall : ∀ j ∈ sd.setL a, ω (.inr (.armM j)) = false := fun j hj =>
            Bool.eq_false_iff.2 fun ht => hno ⟨.inr (.armM j), mem_image_of_mem _ hj, ht⟩
          have hne : f' (sd.tagL a) ≠ f' sd.c := by simp [f', StarData.tagL, StarData.c]
          exact hne (conn_eq_self_of_notMem_open G' ω _
            ((cleanStar_clean_iso hp.h_pos sd G₀ f₀ p₀ ω h0).2.2.2.1 a hall) hc).symm,
         fun ⟨e, heS, ht⟩ => by
          obtain ⟨j, hj, rfl⟩ := mem_image.1 heS
          exact Network.conn_of_mem_members ht (htagL_mem a j hj).1 (htagL_mem a j hj).2⟩
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hiff], bernExp_exists_true]
    congr 1
    rw [prod_image (fun _ _ _ _ h => CleanStarSite.armM.inj (Sum.inr.inj h))]; rfl
  · rw [connProb_termLaw, bernProb_def]
    rw [bernExp_congr_of_pinned (p := pC)
      (g := fun ω => if ω (.inr (.armM j)) = true then 1 else 0) fun ω h0 _ => by
      have hiff : G'.conn ω (f' (sd.tagL a)) (f' (sd.BM j)) ↔ ω (.inr (.armM j)) = true :=
        ⟨fun hc => by
          by_contra h
          have hne : f' (sd.BM j) ≠ f' (sd.tagL a) := by simp [f', StarData.BM, StarData.tagL]
          exact hne (conn_eq_self_of_notMem_open G' ω _
            ((cleanStar_clean_iso hp.h_pos sd G₀ f₀ p₀ ω h0).1 j (Bool.eq_false_iff.2 h))
            ((G'.conn ω).symm' hc)).symm,
         fun ht => Network.conn_of_mem_members ht (htagL_mem a j hj).1 (hBM_memM j)⟩
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hiff],
      bernExp_ite_one, bernProb_eq_true]; rfl
  · rw [connProb_termLaw, bernProb_def]
    set S : Finset (E₀ ⊕ CleanStarSite h lL lR) := (sd.setR b).image fun j => .inr (.armM j)
    rw [bernExp_congr_of_pinned (p := pC)
      (g := fun ω => if ∃ e ∈ S, ω e = true then 1 else 0) fun ω h0 _ => by
      have hiff : G'.conn ω (f' (sd.tagR b)) (f' sd.d) ↔ ∃ e ∈ S, ω e = true :=
        ⟨fun hc => by
          by_contra hno
          have hall : ∀ j ∈ sd.setR b, ω (.inr (.armM j)) = false := fun j hj =>
            Bool.eq_false_iff.2 fun ht => hno ⟨.inr (.armM j), mem_image_of_mem _ hj, ht⟩
          have hne : f' (sd.tagR b) ≠ f' sd.d := by simp [f', StarData.tagR, StarData.d]
          exact hne (conn_eq_self_of_notMem_open G' ω _
            ((cleanStar_clean_iso hp.h_pos sd G₀ f₀ p₀ ω h0).2.2.2.2 b hall) hc).symm,
         fun ⟨e, heS, ht⟩ => by
          obtain ⟨j, hj, rfl⟩ := mem_image.1 heS
          exact Network.conn_of_mem_members ht (htagR_mem b j hj).1 (htagR_mem b j hj).2⟩
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hiff], bernExp_exists_true]
    congr 1
    rw [prod_image (fun _ _ _ _ h => CleanStarSite.armM.inj (Sum.inr.inj h))]; rfl
  · rw [connProb_termLaw, bernProb_def]
    rw [bernExp_congr_of_pinned (p := pC)
      (g := fun ω => if ω (.inr (.armM j)) = true then 1 else 0) fun ω h0 _ => by
      have hiff : G'.conn ω (f' (sd.tagR b)) (f' (sd.BM j)) ↔ ω (.inr (.armM j)) = true :=
        ⟨fun hc => by
          by_contra h
          have hne : f' (sd.BM j) ≠ f' (sd.tagR b) := by simp [f', StarData.BM, StarData.tagR]
          exact hne (conn_eq_self_of_notMem_open G' ω _
            ((cleanStar_clean_iso hp.h_pos sd G₀ f₀ p₀ ω h0).1 j (Bool.eq_false_iff.2 h))
            ((G'.conn ω).symm' hc)).symm,
         fun ht => Network.conn_of_mem_members ht (htagR_mem b j hj).1 (hBM_memM j)⟩
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hiff],
      bernExp_ite_one, bernProb_eq_true]; rfl

/-- Exact full-tag equivalence identities under `cleanStarBiasClean`. -/
lemma cleanStar_clean_full_tags [Finite T] [DecidableEq T] [DecidableEq V₀]
    [Fintype E₀] [DecidableEq E₀]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (G₀ : Network V₀ E₀) (f₀ : T → V₀) (p₀ : E₀ → ℝ) :
    let G' := cleanStarNet hp.h_pos sd G₀ f₀
    let f' := cleanStarEmb sd f₀
    let μ := G'.termLaw f' (cleanStarBiasClean sd p₀)
    (∀ v ∈ sd.extSet, v ≠ sd.c → connProb μ sd.c v = connProb μ (sd.tagL sd.fullL) v) ∧
    (∀ v ∈ sd.extSet, v ≠ sd.d → connProb μ sd.d v = connProb μ (sd.tagR sd.fullR) v) := by
  classical
  dsimp only
  set G' := cleanStarNet hp.h_pos sd G₀ f₀
  set f' := cleanStarEmb sd f₀
  set pC := cleanStarBiasClean sd p₀
  refine ⟨fun v hv hvc => ?_, fun v hv hvd => ?_⟩
  · rw [connProb_termLaw, connProb_termLaw, bernProb_def, bernProb_def]
    refine bernExp_congr_of_pinned fun ω h0 _ => ?_
    have hiff : G'.conn ω (f' sd.c) (f' v) ↔ G'.conn ω (f' (sd.tagL sd.fullL)) (f' v) := by
      by_cases hex : ∃ j ∈ sd.setL sd.fullL, ω (.inr (.armM j)) = true
      · obtain ⟨j, hj, ht⟩ := hex
        have hcF : G'.conn ω (f' sd.c) (f' (sd.tagL sd.fullL)) :=
          Network.conn_of_mem_members ht
            (by rw [show f' sd.c = .inr .rootC from cleanStarEmb_loc ..,
                  show G'.members (.inr (.armM j)) =
                    cleanStarMembers hp.h_pos sd f₀ (.armM j) from rfl,
                  inr_mem_cleanStarMembers_iff]
                left; simp [sd.setL_side sd.fullL j hj])
            (by rw [show f' (sd.tagL sd.fullL) = .inr (.tagL sd.fullL) from cleanStarEmb_loc ..,
                  show G'.members (.inr (.armM j)) =
                    cleanStarMembers hp.h_pos sd f₀ (.armM j) from rfl,
                  inr_mem_cleanStarMembers_iff]
                exact .inr (.inr (.inr (.inr (.inr (.inl ⟨sd.fullL, hj, rfl⟩))))))
        exact ⟨fun h => (G'.conn ω).trans' ((G'.conn ω).symm' hcF) h,
          fun h => (G'.conn ω).trans' hcF h⟩
      · have hall : ∀ j ∈ sd.setL sd.fullL, ω (.inr (.armM j)) = false := fun j hj =>
          Bool.eq_false_iff.2 fun ht => hex ⟨j, hj, ht⟩
        have hne_c : f' sd.c ≠ f' v := fun hEq => by
          simp only [StarData.extSet, mem_union, mem_insert, mem_singleton] at hv
          rcases hv with hV | rfl | rfl
          · rw [show f' v = .inl (f₀ v) from cleanStarEmb_of_mem_V sd f₀ hV] at hEq
            simp [f', StarData.c] at hEq
          · exact hvc rfl
          · simp [f', StarData.c, StarData.d] at hEq
        have hne_F : f' (sd.tagL sd.fullL) ≠ f' v := fun hEq => by
          simp only [StarData.extSet, mem_union, mem_insert, mem_singleton] at hv
          rcases hv with hV | rfl | rfl
          · rw [show f' v = .inl (f₀ v) from cleanStarEmb_of_mem_V sd f₀ hV] at hEq
            simp [f', StarData.tagL] at hEq
          · exact hvc rfl
          · simp [f', StarData.tagL, StarData.d] at hEq
        have hiso_c : ∀ e, ω e = true → f' sd.c ∉ G'.members e := by
          intro e he hm
          rcases e with e₀ | s
          · simp [G', cleanStarNet, f', StarData.c] at hm
          · simp only [f', StarData.c, cleanStarEmb_loc, G', cleanStarNet,
              inr_mem_cleanStarMembers_iff] at hm
            cases s with
            | armM k =>
              simp only [reduceCtorEq, and_false, exists_false, or_false] at hm
              have hside : (sd.arm k).side = false := by
                cases hs : (sd.arm k).side
                · rfl
                · simp [hs] at hm
              have hk : k ∈ sd.setL sd.fullL := by rw [sd.setL_fullL]; simp [hside]
              rw [hall k hk] at he; exact Bool.false_ne_true he
            | monL a' =>
              have := h0 (.inr (.monL a')) rfl; rw [this] at he; exact Bool.false_ne_true he
            | _ => simp at hm
        have hnc : ¬G'.conn ω (f' sd.c) (f' v) := fun hc =>
          hne_c (conn_eq_self_of_notMem_open G' ω _ hiso_c hc).symm
        have hnF : ¬G'.conn ω (f' (sd.tagL sd.fullL)) (f' v) := fun hc =>
          hne_F (conn_eq_self_of_notMem_open G' ω _
            ((cleanStar_clean_iso hp.h_pos sd G₀ f₀ p₀ ω h0).2.2.2.1 sd.fullL hall) hc).symm
        simp [hnc, hnF]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hiff]
  · rw [connProb_termLaw, connProb_termLaw, bernProb_def, bernProb_def]
    refine bernExp_congr_of_pinned fun ω h0 _ => ?_
    have hiff : G'.conn ω (f' sd.d) (f' v) ↔ G'.conn ω (f' (sd.tagR sd.fullR)) (f' v) := by
      by_cases hex : ∃ j ∈ sd.setR sd.fullR, ω (.inr (.armM j)) = true
      · obtain ⟨j, hj, ht⟩ := hex
        have hdF : G'.conn ω (f' sd.d) (f' (sd.tagR sd.fullR)) :=
          Network.conn_of_mem_members ht
            (by rw [show f' sd.d = .inr .rootD from cleanStarEmb_loc ..,
                  show G'.members (.inr (.armM j)) =
                    cleanStarMembers hp.h_pos sd f₀ (.armM j) from rfl,
                  inr_mem_cleanStarMembers_iff]
                left; simp [sd.setR_side sd.fullR j hj])
            (by rw [show f' (sd.tagR sd.fullR) = .inr (.tagR sd.fullR) from cleanStarEmb_loc ..,
                  show G'.members (.inr (.armM j)) =
                    cleanStarMembers hp.h_pos sd f₀ (.armM j) from rfl,
                  inr_mem_cleanStarMembers_iff]
                exact .inr (.inr (.inr (.inr (.inr (.inr ⟨sd.fullR, hj, rfl⟩))))))
        exact ⟨fun h => (G'.conn ω).trans' ((G'.conn ω).symm' hdF) h,
          fun h => (G'.conn ω).trans' hdF h⟩
      · have hall : ∀ j ∈ sd.setR sd.fullR, ω (.inr (.armM j)) = false := fun j hj =>
          Bool.eq_false_iff.2 fun ht => hex ⟨j, hj, ht⟩
        have hne_d : f' sd.d ≠ f' v := fun hEq => by
          simp only [StarData.extSet, mem_union, mem_insert, mem_singleton] at hv
          rcases hv with hV | rfl | rfl
          · rw [show f' v = .inl (f₀ v) from cleanStarEmb_of_mem_V sd f₀ hV] at hEq
            simp [f', StarData.d] at hEq
          · simp [f', StarData.d, StarData.c] at hEq
          · exact hvd rfl
        have hne_F : f' (sd.tagR sd.fullR) ≠ f' v := fun hEq => by
          simp only [StarData.extSet, mem_union, mem_insert, mem_singleton] at hv
          rcases hv with hV | rfl | rfl
          · rw [show f' v = .inl (f₀ v) from cleanStarEmb_of_mem_V sd f₀ hV] at hEq
            simp [f', StarData.tagR] at hEq
          · simp [f', StarData.tagR, StarData.c] at hEq
          · exact hvd rfl
        have hiso_d : ∀ e, ω e = true → f' sd.d ∉ G'.members e := by
          intro e he hm
          rcases e with e₀ | s
          · simp [G', cleanStarNet, f', StarData.d] at hm
          · simp only [f', StarData.d, cleanStarEmb_loc, G', cleanStarNet,
              inr_mem_cleanStarMembers_iff] at hm
            cases s with
            | armM k =>
              simp only [reduceCtorEq, and_false, exists_false, or_false] at hm
              have hside : (sd.arm k).side = true := by
                cases hs : (sd.arm k).side
                · simp [hs] at hm
                · rfl
              have hk : k ∈ sd.setR sd.fullR := by rw [sd.setR_fullR]; simp [hside]
              rw [hall k hk] at he; exact Bool.false_ne_true he
            | monR b' =>
              have := h0 (.inr (.monR b')) rfl; rw [this] at he; exact Bool.false_ne_true he
            | _ => simp at hm
        have hnd : ¬G'.conn ω (f' sd.d) (f' v) := fun hc =>
          hne_d (conn_eq_self_of_notMem_open G' ω _ hiso_d hc).symm
        have hnF : ¬G'.conn ω (f' (sd.tagR sd.fullR)) (f' v) := fun hc =>
          hne_F (conn_eq_self_of_notMem_open G' ω _
            ((cleanStar_clean_iso hp.h_pos sd G₀ f₀ p₀ ω h0).2.2.2.2 sd.fullR hall) hc).symm
        simp [hnd, hnF]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hiff]

end Percolation.SiteStars
