/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteStars.CleanMonitors

/-!
# Triple and switch calibrations

With the monitors removed, the triple readings reduce to one-coordinate events and the
alternating sum to a switch hit and two misses. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteStars

variable {h lL lR N : ℕ} {T V₀ E₀ : Type*}

private lemma bernExp_pair_true {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    {e₁ e₂ : ι} (hne : e₁ ≠ e₂) :
    bernExp p (fun ω => if ω e₁ = true ∧ ω e₂ = true then (1 : ℝ) else 0) = p e₁ * p e₂ := by
  rw [bernExp_ite_one]
  simpa [Finset.prod_pair hne] using bernProb_forall_mem p {e₁, e₂}

private lemma bernExp_triple_tff {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    {e₀ e₁ e₂ : ι} (h01 : e₀ ≠ e₁) (h02 : e₀ ≠ e₂) (h12 : e₁ ≠ e₂) :
    bernExp p (fun ω => if ω e₀ = true ∧ ω e₁ = false ∧ ω e₂ = false then (1 : ℝ) else 0) =
      p e₀ * (1 - p e₁) * (1 - p e₂) := by
  rw [bernExp_ite_one]
  have hd : Disjoint ({e₀} : Finset ι) {e₁, e₂} := by simp [h01, h02]
  simpa [Finset.prod_pair h12, mul_assoc] using bernProb_forall_true_and_forall_false p hd

/-- Membership and isolation of calibration terminals under `cleanStarBiasNoMon`. -/
private lemma cleanStar_noMon_iso [DecidableEq V₀]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (G₀ : Network V₀ E₀) (f₀ : T → V₀) (p₀ : E₀ → ℝ) :
    let G' := cleanStarNet hp.h_pos sd G₀ f₀
    let f' := cleanStarEmb sd f₀
    let pN := cleanStarBiasNoMon sd p₀ ε
    (∀ i : Fin (2 * h),
      f' (sd.halfB i) ∈ G'.members (.inr (halfSite i)) ∧
      f' (sd.halfA i) ∈ G'.members (.inr (halfSite i)) ∧
      f' (sd.halfC i) ∈ G'.members (.inr (halfSite i)) ∧
      f' (sd.halfA i) ∈ G'.members (.inr .switch)) ∧
    f' sd.U ∈ G'.members (.inr .switch) ∧
    (∀ (ω : E₀ ⊕ CleanStarSite h lL lR → Bool), (∀ e, pN e = 0 → ω e = false) →
      (∀ i, ω (.inr (halfSite i)) = false → ∀ e, ω e = true → f' (sd.halfB i) ∉ G'.members e) ∧
      (∀ i, ω (.inr (halfSite i)) = false → ∀ e, ω e = true → f' (sd.halfC i) ∉ G'.members e) ∧
      (∀ i, ω (.inr (halfSite i)) = false → ω (.inr .switch) = false →
        ∀ e, ω e = true → f' (sd.halfA i) ∉ G'.members e) ∧
      (ω (.inr .switch) = false → ∀ e, ω e = true → f' sd.U ∉ G'.members e)) := by
  classical
  dsimp only
  set G' := cleanStarNet hp.h_pos sd G₀ f₀
  set f' := cleanStarEmb sd f₀
  set pN := cleanStarBiasNoMon sd p₀ ε
  have hmem_half : ∀ i : Fin (2 * h),
      f' (sd.halfB i) ∈ G'.members (.inr (halfSite i)) ∧
      f' (sd.halfA i) ∈ G'.members (.inr (halfSite i)) ∧
      f' (sd.halfC i) ∈ G'.members (.inr (halfSite i)) ∧
      f' (sd.halfA i) ∈ G'.members (.inr .switch) := fun i => by
    unfold StarData.halfB StarData.halfA StarData.halfC halfSite
    split_ifs with hi
    · simp [f', G', cleanStarNet, StarData.BM, StarData.AM, StarData.CM, cleanStarEmb_loc,
        inr_mem_cleanStarMembers_iff]
    · simp [f', G', cleanStarNet, StarData.BH, StarData.AH, StarData.CH, cleanStarEmb_loc,
        inr_mem_cleanStarMembers_iff]
  have hmem_U : f' sd.U ∈ G'.members (.inr .switch) := by
    simp [f', G', cleanStarNet, StarData.U, cleanStarEmb_loc, inr_mem_cleanStarMembers_iff]
  refine ⟨hmem_half, hmem_U, fun ω h0 => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i hbi e he hm
    rcases e with e₀ | s
    · unfold StarData.halfB at hm
      split_ifs at hm <;> simp [G', cleanStarNet, f', StarData.BM, StarData.BH] at hm
    · unfold StarData.halfB at hm; unfold halfSite at hbi
      split_ifs at hm hbi with hi
      · simp only [f', StarData.BM, cleanStarEmb_loc, G', cleanStarNet,
          inr_mem_cleanStarMembers_iff] at hm
        cases s with
        | armM k =>
          simp only [reduceCtorEq, false_or, and_false, exists_false, or_false] at hm
          rcases hm with h1 | h2
          · split_ifs at h1
          · have hEq : (⟨i.val, hi⟩ : Fin h) = k := StarSlot.markM.inj h2
            subst hEq; rw [hbi] at he; exact Bool.false_ne_true he
        | monM k =>
          have := h0 (.inr (.monM k)) rfl; rw [this] at he; exact Bool.false_ne_true he
        | _ => simp at hm
      · simp only [f', StarData.BH, cleanStarEmb_loc, G', cleanStarNet,
          inr_mem_cleanStarMembers_iff] at hm
        cases s with
        | armM k =>
          simp only [reduceCtorEq, and_false, exists_false, or_false] at hm; split_ifs at hm
        | armH k =>
          simp only [reduceCtorEq, false_or, or_false] at hm
          have hEq : (⟨i.val - h, by omega⟩ : Fin h) = k := StarSlot.markH.inj hm
          subst hEq; rw [hbi] at he; exact Bool.false_ne_true he
        | monH k =>
          have := h0 (.inr (.monH k)) rfl; rw [this] at he; exact Bool.false_ne_true he
        | _ => simp at hm
  · intro i hbi e he hm
    rcases e with e₀ | s
    · unfold StarData.halfC at hm
      split_ifs at hm <;> simp [G', cleanStarNet, f', StarData.CM, StarData.CH] at hm
    · unfold StarData.halfC at hm; unfold halfSite at hbi
      split_ifs at hm hbi with hi
      · simp only [f', StarData.CM, cleanStarEmb_loc, G', cleanStarNet,
          inr_mem_cleanStarMembers_iff] at hm
        cases s with
        | armM k =>
          simp only [reduceCtorEq, false_or, and_false, exists_false, or_false] at hm
          rcases hm with h1 | h2
          · split_ifs at h1
          · have hEq : (⟨i.val, hi⟩ : Fin h) = k := StarSlot.witM.inj h2
            subst hEq; rw [hbi] at he; exact Bool.false_ne_true he
        | _ => simp at hm
      · simp only [f', StarData.CH, cleanStarEmb_loc, G', cleanStarNet,
          inr_mem_cleanStarMembers_iff] at hm
        cases s with
        | armM k =>
          simp only [reduceCtorEq, and_false, exists_false, or_false] at hm; split_ifs at hm
        | armH k =>
          simp only [reduceCtorEq, false_or] at hm
          have hEq : (⟨i.val - h, by omega⟩ : Fin h) = k := StarSlot.witH.inj hm
          subst hEq; rw [hbi] at he; exact Bool.false_ne_true he
        | _ => simp at hm
  · intro i hbi hsw e he hm
    rcases e with e₀ | s
    · unfold StarData.halfA at hm
      split_ifs at hm <;> simp [G', cleanStarNet, f', StarData.AM, StarData.AH] at hm
    · unfold StarData.halfA at hm; unfold halfSite at hbi
      split_ifs at hm hbi with hi
      · simp only [f', StarData.AM, cleanStarEmb_loc, G', cleanStarNet,
          inr_mem_cleanStarMembers_iff] at hm
        cases s with
        | armM k =>
          simp only [reduceCtorEq, false_or, and_false, exists_false, or_false] at hm
          rcases hm with h1 | h2
          · split_ifs at h1
          · have hEq : (⟨i.val, hi⟩ : Fin h) = k := StarSlot.sockM.inj h2
            subst hEq; rw [hbi] at he; exact Bool.false_ne_true he
        | switch => rw [hsw] at he; exact Bool.false_ne_true he
        | monM k =>
          have := h0 (.inr (.monM k)) rfl; rw [this] at he; exact Bool.false_ne_true he
        | monSwitch =>
          have := h0 (.inr .monSwitch) rfl; rw [this] at he; exact Bool.false_ne_true he
        | _ => simp at hm
      · simp only [f', StarData.AH, cleanStarEmb_loc, G', cleanStarNet,
          inr_mem_cleanStarMembers_iff] at hm
        cases s with
        | armM k =>
          simp only [reduceCtorEq, and_false, exists_false, or_false] at hm; split_ifs at hm
        | armH k =>
          simp only [reduceCtorEq, false_or, or_false] at hm
          have hEq : (⟨i.val - h, by omega⟩ : Fin h) = k := StarSlot.sockH.inj hm
          subst hEq; rw [hbi] at he; exact Bool.false_ne_true he
        | switch => rw [hsw] at he; exact Bool.false_ne_true he
        | monH k =>
          have := h0 (.inr (.monH k)) rfl; rw [this] at he; exact Bool.false_ne_true he
        | _ => simp at hm
  · intro hsw e he hm
    rcases e with e₀ | s
    · simp [G', cleanStarNet, f', StarData.U] at hm
    · simp only [f', StarData.U, cleanStarEmb_loc, G', cleanStarNet,
        inr_mem_cleanStarMembers_iff] at hm
      cases s <;> simp at hm
      · split_ifs at hm
      · rw [hsw] at he; exact Bool.false_ne_true he
      · have := h0 (.inr .monSwitch) rfl; rw [this] at he; exact Bool.false_ne_true he

/-- Exact single-index calibrations under `cleanStarBiasNoMon`. -/
lemma cleanStar_noMon_cal [Finite T] [DecidableEq V₀]
    [Fintype E₀] [DecidableEq E₀]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (G₀ : Network V₀ E₀) (f₀ : T → V₀) (p₀ : E₀ → ℝ) :
    let G' := cleanStarNet hp.h_pos sd G₀ f₀
    let f' := cleanStarEmb sd f₀
    let μ := G'.termLaw f' (cleanStarBiasNoMon sd p₀ ε)
    ∀ i : Fin (2 * h),
      connProb μ (sd.halfB i) (sd.halfA i) = sd.halfRate i ∧
      connProb μ (sd.halfB i) (sd.halfC i) = sd.halfRate i ∧
      connProb μ (sd.halfA i) (sd.halfC i) = sd.halfRate i ∧
      connProb μ sd.U (sd.halfA i) = ε ^ 10 ∧
      connProb μ sd.U (sd.halfB i) = ε ^ 10 * sd.halfRate i := by
  classical
  dsimp only
  set G' := cleanStarNet hp.h_pos sd G₀ f₀
  set f' := cleanStarEmb sd f₀
  set pN := cleanStarBiasNoMon sd p₀ ε
  obtain ⟨hmem_half, hmem_U, hiso⟩ := cleanStar_noMon_iso sd hp G₀ f₀ p₀
  have hne_loc : ∀ s₁ s₂ : StarSlot h lL lR, s₁ ≠ s₂ → f' (sd.loc s₁) ≠ f' (sd.loc s₂) :=
    fun _ _ hne hEq => hne (by simpa [f'] using hEq)
  have hne_BA : ∀ i, f' (sd.halfB i) ≠ f' (sd.halfA i) := fun i => by
    unfold StarData.halfB StarData.halfA; split_ifs <;> exact hne_loc _ _ (by simp)
  have hne_BC : ∀ i, f' (sd.halfB i) ≠ f' (sd.halfC i) := fun i => by
    unfold StarData.halfB StarData.halfC; split_ifs <;> exact hne_loc _ _ (by simp)
  have hne_AC : ∀ i, f' (sd.halfA i) ≠ f' (sd.halfC i) := fun i => by
    unfold StarData.halfA StarData.halfC; split_ifs <;> exact hne_loc _ _ (by simp)
  have hne_UA : ∀ i, f' sd.U ≠ f' (sd.halfA i) := fun i => by
    unfold StarData.halfA; split_ifs <;> exact hne_loc _ _ (by simp)
  have hne_UB : ∀ i, f' sd.U ≠ f' (sd.halfB i) := fun i => by
    unfold StarData.halfB; split_ifs <;> exact hne_loc _ _ (by simp)
  have hpN_half : ∀ i, pN (.inr (halfSite i)) = sd.halfRate i := fun i => by
    unfold halfSite StarData.halfRate; split_ifs <;> rfl
  intro i
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [connProb_termLaw, bernProb_def]
    rw [bernExp_congr_of_pinned (p := pN)
      (g := fun ω => if ω (.inr (halfSite i)) = true then 1 else 0)
      fun ω h0 _ => by
        have hiff : G'.conn ω (f' (sd.halfB i)) (f' (sd.halfA i)) ↔
            ω (.inr (halfSite i)) = true :=
          ⟨fun hc => by
            by_contra hne; have hf := Bool.eq_false_iff.2 hne
            exact hne_BA i (conn_eq_self_of_notMem_open G' ω _ ((hiso ω h0).1 i hf) hc).symm,
           fun ht => Network.conn_of_mem_members ht (hmem_half i).1 (hmem_half i).2.1⟩
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hiff],
      bernExp_ite_one, bernProb_eq_true, hpN_half]
  · rw [connProb_termLaw, bernProb_def]
    rw [bernExp_congr_of_pinned (p := pN)
      (g := fun ω => if ω (.inr (halfSite i)) = true then 1 else 0)
      fun ω h0 _ => by
        have hiff : G'.conn ω (f' (sd.halfB i)) (f' (sd.halfC i)) ↔
            ω (.inr (halfSite i)) = true :=
          ⟨fun hc => by
            by_contra hne; have hf := Bool.eq_false_iff.2 hne
            exact hne_BC i (conn_eq_self_of_notMem_open G' ω _ ((hiso ω h0).1 i hf) hc).symm,
           fun ht => Network.conn_of_mem_members ht (hmem_half i).1 (hmem_half i).2.2.1⟩
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hiff],
      bernExp_ite_one, bernProb_eq_true, hpN_half]
  · rw [connProb_termLaw, bernProb_def]
    rw [bernExp_congr_of_pinned (p := pN)
      (g := fun ω => if ω (.inr (halfSite i)) = true then 1 else 0)
      fun ω h0 _ => by
        have hiff : G'.conn ω (f' (sd.halfA i)) (f' (sd.halfC i)) ↔
            ω (.inr (halfSite i)) = true :=
          ⟨fun hc => by
            by_contra hne; have hf := Bool.eq_false_iff.2 hne
            exact hne_AC i (conn_eq_self_of_notMem_open G' ω _ ((hiso ω h0).2.1 i hf)
              ((G'.conn ω).symm' hc)),
           fun ht => Network.conn_of_mem_members ht (hmem_half i).2.1 (hmem_half i).2.2.1⟩
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hiff],
      bernExp_ite_one, bernProb_eq_true, hpN_half]
  · rw [connProb_termLaw, bernProb_def]
    rw [bernExp_congr_of_pinned (p := pN)
      (g := fun ω => if ω (.inr .switch) = true then 1 else 0)
      fun ω h0 _ => by
        have hiff : G'.conn ω (f' sd.U) (f' (sd.halfA i)) ↔ ω (.inr .switch) = true :=
          ⟨fun hc => by
            by_contra hne; have hf := Bool.eq_false_iff.2 hne
            exact hne_UA i (conn_eq_self_of_notMem_open G' ω _ ((hiso ω h0).2.2.2 hf) hc).symm,
           fun ht => Network.conn_of_mem_members ht hmem_U (hmem_half i).2.2.2⟩
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hiff],
      bernExp_ite_one, bernProb_eq_true]; rfl
  · rw [connProb_termLaw, bernProb_def]
    rw [bernExp_congr_of_pinned (p := pN)
      (g := fun ω => if ω (.inr .switch) = true ∧ ω (.inr (halfSite i)) = true then 1 else 0)
      fun ω h0 _ => by
        have hiff : G'.conn ω (f' sd.U) (f' (sd.halfB i)) ↔
            ω (.inr .switch) = true ∧ ω (.inr (halfSite i)) = true :=
          ⟨fun hc => ⟨by
              by_contra hne; have hf := Bool.eq_false_iff.2 hne
              exact hne_UB i (conn_eq_self_of_notMem_open G' ω _ ((hiso ω h0).2.2.2 hf) hc).symm,
            by
              by_contra hne; have hf := Bool.eq_false_iff.2 hne
              exact hne_UB i (conn_eq_self_of_notMem_open G' ω _ ((hiso ω h0).1 i hf)
                ((G'.conn ω).symm' hc))⟩,
           fun ⟨hsw, hi⟩ => (G'.conn ω).trans'
            (Network.conn_of_mem_members hsw hmem_U (hmem_half i).2.2.2)
            (Network.conn_of_mem_members hi (hmem_half i).2.1 (hmem_half i).1)⟩
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hiff]]
    have hne_sw : (Sum.inr CleanStarSite.switch : E₀ ⊕ CleanStarSite h lL lR) ≠
        .inr (halfSite i) := by unfold halfSite; split_ifs <;> simp
    rw [bernExp_pair_true pN hne_sw, hpN_half]; rfl

/-- Exact alternating 4-term identity under `cleanStarBiasNoMon`. -/
lemma cleanStar_noMon_alt [Finite T] [DecidableEq V₀]
    [Fintype E₀] [DecidableEq E₀]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (G₀ : Network V₀ E₀) (f₀ : T → V₀) (p₀ : E₀ → ℝ) :
    let G' := cleanStarNet hp.h_pos sd G₀ f₀
    let f' := cleanStarEmb sd f₀
    let μ := G'.termLaw f' (cleanStarBiasNoMon sd p₀ ε)
    ∀ i j : Fin (2 * h), i < j →
      connProb μ (sd.halfA i) (sd.halfA j) - connProb μ (sd.halfA i) (sd.halfB j) -
        connProb μ (sd.halfB i) (sd.halfA j) + connProb μ (sd.halfB i) (sd.halfB j) =
        ε ^ 10 * (1 - sd.halfRate i) * (1 - sd.halfRate j) := by
  classical
  dsimp only
  set G' := cleanStarNet hp.h_pos sd G₀ f₀
  set f' := cleanStarEmb sd f₀
  set pN := cleanStarBiasNoMon sd p₀ ε
  obtain ⟨hmem_half, _, hiso⟩ := cleanStar_noMon_iso sd hp G₀ f₀ p₀
  have hpN_half : ∀ i, pN (.inr (halfSite i)) = sd.halfRate i := fun i => by
    unfold halfSite StarData.halfRate; split_ifs <;> rfl
  intro i j hij
  simp only [connProb_termLaw, bernProb_def, ← bernExp_sub, ← bernExp_add]
  have hneij : i ≠ j := ne_of_lt hij
  have hneAA : f' (sd.halfA i) ≠ f' (sd.halfA j) := fun hEq => by
    unfold StarData.halfA at hEq
    split_ifs at hEq with hi hj hj <;>
      simp only [f', StarData.AM, StarData.AH, cleanStarEmb_loc, Sum.inr.injEq, reduceCtorEq,
        StarSlot.sockM.injEq, StarSlot.sockH.injEq, Fin.mk.injEq] at hEq
    · exact hneij (Fin.ext hEq)
    · exact hneij (Fin.ext (by omega))
  have hneAB : f' (sd.halfA i) ≠ f' (sd.halfB j) := fun hEq => by
    unfold StarData.halfA StarData.halfB at hEq
    split_ifs at hEq <;> simp [f', StarData.AM, StarData.AH, StarData.BM, StarData.BH] at hEq
  have hneBA' : f' (sd.halfB i) ≠ f' (sd.halfA j) := fun hEq => by
    unfold StarData.halfB StarData.halfA at hEq
    split_ifs at hEq <;> simp [f', StarData.AM, StarData.AH, StarData.BM, StarData.BH] at hEq
  have hneBB : f' (sd.halfB i) ≠ f' (sd.halfB j) := fun hEq => by
    unfold StarData.halfB at hEq
    split_ifs at hEq with hi hj hj <;>
      simp only [f', StarData.BM, StarData.BH, cleanStarEmb_loc, Sum.inr.injEq, reduceCtorEq,
        StarSlot.markM.injEq, StarSlot.markH.injEq, Fin.mk.injEq] at hEq
    · exact hneij (Fin.ext hEq)
    · exact hneij (Fin.ext (by omega))
  rw [bernExp_congr_of_pinned (p := pN)
    (g := fun ω => if ω (.inr .switch) = true ∧ ω (.inr (halfSite i)) = false ∧
        ω (.inr (halfSite j)) = false then (1 : ℝ) else 0)
    fun ω h0 _ => by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    by_cases hi : ω (.inr (halfSite i)) = true
    · have hBAi := Network.conn_of_mem_members hi (hmem_half i).1 (hmem_half i).2.1
      have e1 : G'.conn ω (f' (sd.halfB i)) (f' (sd.halfA j)) ↔
          G'.conn ω (f' (sd.halfA i)) (f' (sd.halfA j)) :=
        ⟨fun h => (G'.conn ω).trans' ((G'.conn ω).symm' hBAi) h,
         fun h => (G'.conn ω).trans' hBAi h⟩
      have e2 : G'.conn ω (f' (sd.halfB i)) (f' (sd.halfB j)) ↔
          G'.conn ω (f' (sd.halfA i)) (f' (sd.halfB j)) :=
        ⟨fun h => (G'.conn ω).trans' ((G'.conn ω).symm' hBAi) h,
         fun h => (G'.conn ω).trans' hBAi h⟩
      simp [hi, e1, e2]
    · by_cases hj : ω (.inr (halfSite j)) = true
      · have hBAj := Network.conn_of_mem_members hj (hmem_half j).1 (hmem_half j).2.1
        have e1 : G'.conn ω (f' (sd.halfA i)) (f' (sd.halfB j)) ↔
            G'.conn ω (f' (sd.halfA i)) (f' (sd.halfA j)) :=
          ⟨fun h => (G'.conn ω).trans' h hBAj,
           fun h => (G'.conn ω).trans' h ((G'.conn ω).symm' hBAj)⟩
        have e2 : G'.conn ω (f' (sd.halfB i)) (f' (sd.halfB j)) ↔
            G'.conn ω (f' (sd.halfB i)) (f' (sd.halfA j)) :=
          ⟨fun h => (G'.conn ω).trans' h hBAj,
           fun h => (G'.conn ω).trans' h ((G'.conn ω).symm' hBAj)⟩
        simp [hi, hj, e1, e2]
      · have hfi := Bool.eq_false_iff.2 hi
        have hfj := Bool.eq_false_iff.2 hj
        have hnab : ¬G'.conn ω (f' (sd.halfA i)) (f' (sd.halfB j)) := fun hc =>
          hneAB (conn_eq_self_of_notMem_open G' ω _ ((hiso ω h0).1 j hfj) ((G'.conn ω).symm' hc))
        have hnba : ¬G'.conn ω (f' (sd.halfB i)) (f' (sd.halfA j)) := fun hc =>
          hneBA' (conn_eq_self_of_notMem_open G' ω _ ((hiso ω h0).1 i hfi) hc).symm
        have hnbb : ¬G'.conn ω (f' (sd.halfB i)) (f' (sd.halfB j)) := fun hc =>
          hneBB (conn_eq_self_of_notMem_open G' ω _ ((hiso ω h0).1 i hfi) hc).symm
        have haa : G'.conn ω (f' (sd.halfA i)) (f' (sd.halfA j)) ↔ ω (.inr .switch) = true :=
          ⟨fun hc => by
            by_contra hsw; have hfsw := Bool.eq_false_iff.2 hsw
            exact hneAA (conn_eq_self_of_notMem_open G' ω _
              ((hiso ω h0).2.2.1 i hfi hfsw) hc).symm,
           fun hsw => Network.conn_of_mem_members hsw
            (hmem_half i).2.2.2 (hmem_half j).2.2.2⟩
        simp [hfi, hfj, hnab, hnba, hnbb, haa]]
  have hne01 : (Sum.inr CleanStarSite.switch : E₀ ⊕ CleanStarSite h lL lR) ≠
      .inr (halfSite i) := by unfold halfSite; split_ifs <;> simp
  have hne02 : (Sum.inr CleanStarSite.switch : E₀ ⊕ CleanStarSite h lL lR) ≠
      .inr (halfSite j) := by unfold halfSite; split_ifs <;> simp
  have hne12 : (Sum.inr (halfSite i) : E₀ ⊕ CleanStarSite h lL lR) ≠ .inr (halfSite j) :=
    fun h => hneij (halfSite_injective (Sum.inr.inj h))
  rw [bernExp_triple_tff pN hne01 hne02 hne12, hpN_half, hpN_half]; rfl

end Percolation.SiteStars
