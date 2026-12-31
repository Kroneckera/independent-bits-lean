/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.TwoBreakErrors

/-!
# The two-break count rule through degree three

See `GUIDE.md` §10. Expand the conditional product in centered indicators, keeping the
ordered contributions of each boundary. A pair contributes one covariance per boundary;
a triple has one further factor, the middle rate of the remaining probe.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.NeutralCtx

private lemma finset_powersetCard_two_triple {α : Type*} [DecidableEq α] {i j l : α}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (B_m : α → ℝ) (M : Finset α → ℝ) :
    ∑ S ∈ ({i, j, l} : Finset α).powersetCard 2, (∏ a ∈ ({i, j, l} : Finset α) \ S, B_m a) * M S =
      B_m l * M {i, j} + B_m j * M {i, l} + B_m i * M {j, l} := by
  have hp2 : ({i, j, l} : Finset α).powersetCard 2 = {{i, j}, {i, l}, {j, l}} := by
    ext S; simp only [mem_powersetCard, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hsub, hS2⟩
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hS2
      have ha : a = i ∨ a = j ∨ a = l := by simpa using hsub (mem_insert_self a {b})
      have hb : b = i ∨ b = j ∨ b = l := by
        simpa using hsub (mem_insert_of_mem (mem_singleton_self b))
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (pair_comm _ _)
      · exact (hab rfl).elim
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (pair_comm _ _))
      · exact Or.inr (Or.inr (pair_comm _ _))
      · exact (hab rfl).elim
    · rintro (rfl | rfl | rfl)
      · exact ⟨by intro x hx; simp at hx ⊢; tauto, card_pair hij⟩
      · exact ⟨by intro x hx; simp at hx ⊢; tauto, card_pair hil⟩
      · exact ⟨by intro x hx; simp at hx ⊢; tauto, card_pair hjl⟩
  have hne1 : ({i, j} : Finset α) ≠ {i, l} := fun h => by
    have : j ∈ ({i, l} : Finset α) := h ▸ mem_insert_of_mem (mem_singleton_self j)
    simp [hij.symm, hjl] at this
  have hne2 : ({i, j} : Finset α) ≠ {j, l} := fun h => by
    have : i ∈ ({j, l} : Finset α) := h ▸ mem_insert_self i {j}
    simp [hij, hil] at this
  have hne3 : ({i, l} : Finset α) ≠ {j, l} := fun h => by
    have : i ∈ ({j, l} : Finset α) := h ▸ mem_insert_self i {l}
    simp [hij, hil] at this
  have hs1 : ({i, j, l} : Finset α) \ {i, j} = {l} := by
    ext x; simp only [mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun ⟨hx, h⟩ => by rcases hx with rfl | rfl | rfl <;> simp_all,
      fun hx => ⟨Or.inr (Or.inr hx), by subst hx; simp [hil.symm, hjl.symm]⟩⟩
  have hs2 : ({i, j, l} : Finset α) \ {i, l} = {j} := by
    ext x; simp only [mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun ⟨hx, h⟩ => by rcases hx with rfl | rfl | rfl <;> simp_all,
      fun hx => ⟨Or.inr (Or.inl hx), by subst hx; simp [hij.symm, hjl]⟩⟩
  have hs3 : ({i, j, l} : Finset α) \ {j, l} = {i} := by
    ext x; simp only [mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun ⟨hx, h⟩ => by rcases hx with rfl | rfl | rfl <;> simp_all,
      fun hx => ⟨Or.inl hx, by subst hx; simp [hij, hil]⟩⟩
  rw [hp2, sum_insert (by simp [hne1, hne2]), sum_pair hne3, hs1, hs2, hs3,
    prod_singleton, prod_singleton, prod_singleton]
  ring

open scoped Classical in
private lemma two_break_mid_I_full2_expand (ctx : NeutralCtx) {s t : Fin ctx.C.len}
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) (ht : 0 < (ctx.C.stages t).breakNoHitsProb)
    (B : Finset (Fin 4)) (hB3 : B.card ≤ 3) :
    let S_s := ctx.C.stages s; let S_t := ctx.C.stages t; let h := scaleH ctx.μ
    let P0_s := breakNoScreensProb ctx.C s; let P0_t := breakNoScreensProb ctx.C t
    let U_M : Finset (Fin ctx.C.len) := univ.filter fun z => s < z ∧ z < t
    let β (i : Fin 4) : ℝ :=
      (1 - ∏ z ∈ U_M, (ctx.C.stages z).missProb (weakProbe i)) /
        ((∏ z ∈ U_M, (ctx.C.stages z).missProb (weakProbe i)) * h)
    let E0_s (ω : Fin S_s.numEdges → Bool) : Prop :=
      ω ∈ S_s.breakEvent ∧ ∀ sc : Fin 2, ¬S_s.hitsEnd (screenProbe sc) ω
    let E0_t (ω : Fin S_t.numEdges → Bool) : Prop :=
      ω ∈ S_t.breakEvent ∧ ∀ sc : Fin 2, ¬S_t.hitsEnd (screenProbe sc) ω
    let η_s (i : Fin 4) (ω : Fin S_s.numEdges → Bool) : ℝ :=
      (if ω ∈ S_s.hitEvent true (weakProbe i) then (1 : ℝ) else 0) / h
    let ξ_t (i : Fin 4) (ω : Fin S_t.numEdges → Bool) : ℝ :=
      (if ω ∈ S_t.hitEvent false (weakProbe i) then (1 : ℝ) else 0) / h
    let B_m (i : Fin 4) : ℝ := β i + localRightRate ctx.C h s i + localLeftRate ctx.C h t i
    let Ms (A : Finset (Fin 4)) : ℝ := (bernExp S_s.bias fun ω_s =>
      if E0_s ω_s then ∏ i ∈ A, (η_s i ω_s - localRightRate ctx.C h s i) else 0) / P0_s
    let Mt (A : Finset (Fin 4)) : ℝ := (bernExp S_t.bias fun ω_t =>
      if E0_t ω_t then ∏ i ∈ A, (ξ_t i ω_t - localLeftRate ctx.C h t i) else 0) / P0_t
    (bernExp S_s.bias fun ω_s => bernExp S_t.bias fun ω_t =>
      if E0_s ω_s ∧ E0_t ω_t then ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) else 0) / (P0_s * P0_t) =
    (∏ i ∈ B, B_m i) +
      (∑ S_1 ∈ B.powersetCard 2, (∏ i ∈ B \ S_1, B_m i) * Ms S_1) +
      (∑ S_2 ∈ B.powersetCard 2, (∏ i ∈ B \ S_2, B_m i) * Mt S_2) := by
  intro S_s S_t h P0_s P0_t U_M β E0_s E0_t η_s ξ_t B_m Ms Mt
  have hP0s_pos : 0 < P0_s := hs.trans_le
    (bernProb_mono S_s.isBias fun _ hω => ⟨hω.1, fun sc => hω.2 (screenProbe sc)⟩)
  have hP0t_pos : 0 < P0_t := ht.trans_le
    (bernProb_mono S_t.isBias fun _ hω => ⟨hω.1, fun sc => hω.2 (screenProbe sc)⟩)
  let Δη (i : Fin 4) (ω_s : Fin S_s.numEdges → Bool) : ℝ := η_s i ω_s - localRightRate ctx.C h s i
  let Δξ (i : Fin 4) (ω_t : Fin S_t.numEdges → Bool) : ℝ := ξ_t i ω_t - localLeftRate ctx.C h t i
  have hMs := stage_centered_prod_exp ctx.C h ctx.h_pos s hs true
  have hMt := stage_centered_prod_exp ctx.C h ctx.h_pos t ht false
  have hI_exp : (bernExp S_s.bias fun ω_s => bernExp S_t.bias fun ω_t =>
      if E0_s ω_s ∧ E0_t ω_t then ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) else 0) / (P0_s * P0_t) =
    ∑ S_1 ∈ B.powerset, ∑ S_2 ∈ (B \ S_1).powerset,
      (∏ i ∈ (B \ S_1) \ S_2, B_m i) * Ms S_1 * Mt S_2 := by
    have hpt : ∀ ω_s ω_t, (if E0_s ω_s ∧ E0_t ω_t then ∏ i ∈ B,
      (β i + η_s i ω_s + ξ_t i ω_t) else 0) =
      ∑ S_1 ∈ B.powerset, ∑ S_2 ∈ (B \ S_1).powerset,
        (∏ i ∈ (B \ S_1) \ S_2, B_m i) *
        (if E0_s ω_s then ∏ i ∈ S_1, Δη i ω_s else 0) *
        (if E0_t ω_t then ∏ j ∈ S_2, Δξ j ω_t else 0) := fun ω_s ω_t => by
      by_cases h1 : E0_s ω_s <;> by_cases h2 : E0_t ω_t
      · simp only [h1, h2, and_self, ↓reduceIte]
        have hrew : (∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t)) =
            ∏ i ∈ B, (B_m i + Δη i ω_s + Δξ i ω_t) :=
          prod_congr rfl fun i _ => by dsimp only [B_m, Δη, Δξ]; ring
        rw [hrew, prod_add_add]
      all_goals simp [h1, h2]
    have hinner : ∀ ω_s, (bernExp S_t.bias fun ω_t =>
        if E0_s ω_s ∧ E0_t ω_t then ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) else 0) =
      ∑ S_1 ∈ B.powerset, ∑ S_2 ∈ (B \ S_1).powerset,
        ((∏ i ∈ (B \ S_1) \ S_2, B_m i) * (if E0_s ω_s then ∏ i ∈ S_1, Δη i ω_s else 0)) *
        bernExp S_t.bias fun ω_t => if E0_t ω_t then ∏ j ∈ S_2, Δξ j ω_t else 0 := fun ω_s => by
      rw [bernExp_congr S_t.bias (hpt ω_s), bernExp_finset_sum]
      refine sum_congr rfl fun S_1 _ => ?_
      rw [bernExp_finset_sum]
      exact sum_congr rfl fun S_2 _ => bernExp_const_mul _ _ _
    dsimp only [Ms, Mt]
    rw [bernExp_congr S_s.bias hinner, bernExp_finset_sum, sum_div]
    refine sum_congr rfl fun S_1 _ => ?_
    rw [bernExp_finset_sum, sum_div]
    refine sum_congr rfl fun S_2 _ => ?_
    have hpt2 : (fun ω_s => ((∏ i ∈ (B \ S_1) \ S_2, B_m i) *
        (if E0_s ω_s then ∏ i ∈ S_1, Δη i ω_s else 0)) *
        bernExp S_t.bias fun ω_t => if E0_t ω_t then ∏ j ∈ S_2, Δξ j ω_t else 0) =
      fun ω_s => ((∏ i ∈ (B \ S_1) \ S_2, B_m i) *
        bernExp S_t.bias fun ω_t => if E0_t ω_t then ∏ j ∈ S_2, Δξ j ω_t else 0) *
        (if E0_s ω_s then ∏ i ∈ S_1, Δη i ω_s else 0) := funext fun _ => by ring
    rw [hpt2, bernExp_const_mul]; dsimp only [Δη, Δξ]; field_simp [hP0s_pos.ne', hP0t_pos.ne']
  have hMs0 : Ms ∅ = 1 := hMs.1; have hMt0 : Mt ∅ = 1 := hMt.1
  have hMs1 : ∀ A : Finset (Fin 4), A.card = 1 → Ms A = 0 := fun A hA => by
    obtain ⟨a, rfl⟩ := card_eq_one.1 hA; exact hMs.2.1 a
  have hMt1 : ∀ A : Finset (Fin 4), A.card = 1 → Mt A = 0 := fun A hA => by
    obtain ⟨a, rfl⟩ := card_eq_one.1 hA; exact hMt.2.1 a
  have hMs3 : ∀ A : Finset (Fin 4), A.card = 3 → Ms A = 0 := hMs.2.2.2
  have hMt3 : ∀ A : Finset (Fin 4), A.card = 3 → Mt A = 0 := hMt.2.2.2
  rw [hI_exp]
  have hkill : ∀ S_1 ∈ B.powerset, ∀ S_2 ∈ (B \ S_1).powerset,
      (∏ i ∈ (B \ S_1) \ S_2, B_m i) * Ms S_1 * Mt S_2 =
      (if S_1 = ∅ ∧ S_2 = ∅ then ∏ i ∈ B, B_m i else 0) +
      (if S_1.card = 2 ∧ S_2 = ∅ then (∏ i ∈ B \ S_1, B_m i) * Ms S_1 else 0) +
      (if S_1 = ∅ ∧ S_2.card = 2 then (∏ i ∈ B \ S_2, B_m i) * Mt S_2 else 0) := by
    intro S_1 hS1 S_2 hS2
    have hsub1 : S_1 ⊆ B := mem_powerset.1 hS1
    have hsub2 : S_2 ⊆ B \ S_1 := mem_powerset.1 hS2
    have hcard_sum : S_1.card + S_2.card ≤ 3 := by
      rw [← card_union_of_disjoint (disjoint_sdiff.mono_right hsub2)]
      exact (card_le_card (union_subset hsub1 (hsub2.trans
        sdiff_subset))).trans hB3
    rcases Nat.eq_zero_or_pos S_1.card with hc1 | hc1
    · have hS1e : S_1 = ∅ := card_eq_zero.1 hc1; subst hS1e
      rcases Nat.eq_zero_or_pos S_2.card with hc2 | hc2
      · have hS2e : S_2 = ∅ := card_eq_zero.1 hc2; subst hS2e; simp [hMs0, hMt0]
      · have hS2ne : S_2 ≠ ∅ := (card_pos.1 hc2).ne_empty
        by_cases h2 : S_2.card = 2
        · simp [hS2ne, h2, hMs0]
        · have h13 : S_2.card = 1 ∨ S_2.card = 3 := by omega
          rcases h13 with h13 | h13 <;> simp [hS2ne, hMt1 S_2, hMt3 S_2, h13]
    · have hS1ne : S_1 ≠ ∅ := (card_pos.1 hc1).ne_empty
      rcases Nat.eq_zero_or_pos S_2.card with hc2 | hc2
      · have hS2e : S_2 = ∅ := card_eq_zero.1 hc2; subst hS2e
        by_cases h2 : S_1.card = 2
        · simp [hS1ne, h2, hMt0]
        · have h13 : S_1.card = 1 ∨ S_1.card = 3 := by omega
          rcases h13 with h13 | h13 <;> simp [hS1ne, hMs1 S_1, hMs3 S_1, h13]
      · have hS2ne : S_2 ≠ ∅ := (card_pos.1 hc2).ne_empty
        have h1 : S_1.card = 1 ∨ S_2.card = 1 := by omega
        rcases h1 with h1 | h1 <;> simp [hS1ne, hS2ne, hMs1 S_1, hMt1 S_2, h1]
  rw [sum_congr rfl fun S_1 hS1 => sum_congr rfl fun S_2 hS2 => hkill S_1 hS1 S_2 hS2]
  simp only [sum_add_distrib]
  congr 1
  · congr 1
    · rw [sum_eq_single ∅]
      · rw [sum_eq_single ∅] <;> simp
      · intro S_1 _ hne; exact sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (empty_mem_powerset B) h
    · have hinner : ∀ S_1 ∈ B.powerset, (∑ S_2 ∈ (B \ S_1).powerset,
          if S_1.card = 2 ∧ S_2 = ∅ then (∏ i ∈ B \ S_1, B_m i) * Ms S_1 else 0) =
        if S_1.card = 2 then (∏ i ∈ B \ S_1, B_m i) * Ms S_1 else 0 := fun S_1 _ => by
        rw [sum_eq_single ∅]
        · simp
        · intro S_2 _ hne; simp [hne]
        · intro h; exact absurd (empty_mem_powerset _) h
      rw [sum_congr rfl hinner, ← sum_filter, ← powersetCard_eq_filter]
  · rw [sum_eq_single ∅]
    · simp only [sdiff_empty, true_and, ← sum_filter,
        ← powersetCard_eq_filter]
    · intro S_1 _ hne; exact sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (empty_mem_powerset B) h

open scoped Classical in
private lemma two_break_mid_I_full2_eval (ctx : NeutralCtx) {s t : Fin ctx.C.len}
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) (ht : 0 < (ctx.C.stages t).breakNoHitsProb)
    (B : Finset (Fin 4)) :
    let S_s := ctx.C.stages s; let S_t := ctx.C.stages t; let h := scaleH ctx.μ
    let P0_s := breakNoScreensProb ctx.C s; let P0_t := breakNoScreensProb ctx.C t
    let U_M : Finset (Fin ctx.C.len) := univ.filter fun z => s < z ∧ z < t
    let Q_M (p : Fin 6) : ℝ := ∏ z ∈ U_M, (ctx.C.stages z).missProb p
    let β (i : Fin 4) : ℝ := (1 - Q_M (weakProbe i)) / (Q_M (weakProbe i) * h)
    let E0_s (ω : Fin S_s.numEdges → Bool) : Prop :=
      ω ∈ S_s.breakEvent ∧ ∀ sc : Fin 2, ¬S_s.hitsEnd (screenProbe sc) ω
    let E0_t (ω : Fin S_t.numEdges → Bool) : Prop :=
      ω ∈ S_t.breakEvent ∧ ∀ sc : Fin 2, ¬S_t.hitsEnd (screenProbe sc) ω
    let η_s (i : Fin 4) (ω : Fin S_s.numEdges → Bool) : ℝ :=
      (if ω ∈ S_s.hitEvent true (weakProbe i) then (1 : ℝ) else 0) / h
    let ξ_t (i : Fin 4) (ω : Fin S_t.numEdges → Bool) : ℝ :=
      (if ω ∈ S_t.hitEvent false (weakProbe i) then (1 : ℝ) else 0) / h
    let I_full2 : ℝ := (bernExp S_s.bias fun ω_s => bernExp S_t.bias fun ω_t =>
      if E0_s ω_s ∧ E0_t ω_t then ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) else 0) / (P0_s * P0_t)
    let B_m (i : Fin 4) : ℝ := β i + localRightRate ctx.C h s i + localLeftRate ctx.C h t i
    (∀ i : Fin 4, B = {i} → I_full2 = B_m i) ∧
    (∀ i j : Fin 4, i ≠ j → B = {i, j} →
      I_full2 = B_m i * B_m j + localOrientCov ctx.C h s i j true true +
        localOrientCov ctx.C h t i j false false) ∧
    (∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l → B = {i, j, l} →
      I_full2 = B_m i * B_m j * B_m l +
        B_m l * (localOrientCov ctx.C h s i j true true +
          localOrientCov ctx.C h t i j false false) +
        B_m j * (localOrientCov ctx.C h s i l true true +
          localOrientCov ctx.C h t i l false false) +
        B_m i * (localOrientCov ctx.C h s j l true true +
          localOrientCov ctx.C h t j l false false)) := by
  intro S_s S_t h P0_s P0_t U_M Q_M β E0_s E0_t η_s ξ_t I_full2 B_m
  have hMs2 := (stage_centered_prod_exp ctx.C h ctx.h_pos s hs true).2.2.1
  have hMt2 := (stage_centered_prod_exp ctx.C h ctx.h_pos t ht false).2.2.1
  simp only [↓reduceIte, Bool.false_eq_true] at hMs2 hMt2
  change ∀ i j : Fin 4, i ≠ j → (bernExp (ctx.C.stages s).bias fun ω =>
    if ω ∈ (ctx.C.stages s).breakEvent ∧
      ∀ sc : Fin 2, ¬(ctx.C.stages s).hitsEnd (screenProbe sc) ω then
      ∏ a ∈ ({i, j} : Finset (Fin 4)),
        ((if ω ∈ (ctx.C.stages s).hitEvent true (weakProbe a) then (1 : ℝ) else 0) / h -
        localRightRate ctx.C h s a) else 0) / breakNoScreensProb ctx.C s =
    localOrientCov ctx.C h s i j true true at hMs2
  change ∀ i j : Fin 4, i ≠ j → (bernExp (ctx.C.stages t).bias fun ω =>
    if ω ∈ (ctx.C.stages t).breakEvent ∧
      ∀ sc : Fin 2, ¬(ctx.C.stages t).hitsEnd (screenProbe sc) ω then
      ∏ a ∈ ({i, j} : Finset (Fin 4)),
        ((if ω ∈ (ctx.C.stages t).hitEvent false (weakProbe a) then (1 : ℝ) else 0) / h -
        localLeftRate ctx.C h t a) else 0) / breakNoScreensProb ctx.C t =
    localOrientCov ctx.C h t i j false false at hMt2
  refine ⟨?_, ?_, ?_⟩
  · intro i hB; subst hB
    have h1 := ctx.two_break_mid_I_full2_expand hs ht {i} (by simp)
    have hp2 : ({i} : Finset (Fin 4)).powersetCard 2 = ∅ := powersetCard_eq_empty.2 (by simp)
    dsimp only [I_full2, B_m, β, Q_M, U_M, E0_s, E0_t, η_s, ξ_t, S_s, S_t, P0_s, P0_t, h]
    dsimp only at h1; rw [h1, hp2]; simp
  · intro i j hij hB; subst hB
    have h1 := ctx.two_break_mid_I_full2_expand hs ht {i, j} (by rw [card_pair hij]; omega)
    have hp2 : ({i, j} : Finset (Fin 4)).powersetCard 2 = {{i, j}} := by
      rw [← card_pair hij, powersetCard_self]
    dsimp only [I_full2, B_m, β, Q_M, U_M, E0_s, E0_t, η_s, ξ_t, S_s, S_t, P0_s, P0_t, h]
    dsimp only at h1
    rw [h1, hp2, sum_singleton, sum_singleton, Finset.sdiff_self, prod_empty,
      one_mul, one_mul, hMs2 i j hij, hMt2 i j hij, prod_pair hij]
  · intro i j l hij hil hjl hB; subst hB
    have hcard : ({i, j, l} : Finset (Fin 4)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hij, hil]), card_pair hjl]
    have h1 := ctx.two_break_mid_I_full2_expand hs ht {i, j, l} (by omega)
    dsimp only [I_full2, B_m, β, Q_M, U_M, E0_s, E0_t, η_s, ξ_t, S_s, S_t, P0_s, P0_t, h]
    dsimp only at h1
    rw [h1, finset_powersetCard_two_triple hij hil hjl, finset_powersetCard_two_triple hij hil hjl,
      prod_insert (by simp [hij, hil]), prod_pair hjl,
      hMs2 i j hij, hMs2 i l hil, hMs2 j l hjl, hMt2 i j hij, hMt2 i l hil, hMt2 j l hjl]
    ring

open scoped Classical in
private lemma comp_two_break_mid_rule_combine (ctx : NeutralCtx) {s t : Fin ctx.C.len} (hst : s < t)
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) (ht : 0 < (ctx.C.stages t).breakNoHitsProb)
    (d : ℕ) (B : Finset (Fin 4)) (hd : B.card = d) (T_target I_f : ℝ)
    (hIf_bd : |I_f| ≤ 2000) (hIf_T : |I_f - T_target| ≤ 30000 * scaleH ctx.μ)
    (hev : (bernExp (ctx.C.stages s).bias fun ω_s => bernExp (ctx.C.stages t).bias fun ω_t =>
      if (ω_s ∈ (ctx.C.stages s).breakEvent ∧ ∀ sc : Fin 2,
        ¬(ctx.C.stages s).hitsEnd (screenProbe sc) ω_s) ∧
         (ω_t ∈ (ctx.C.stages t).breakEvent ∧ ∀ sc : Fin 2,
           ¬(ctx.C.stages t).hitsEnd (screenProbe sc) ω_t) then
        ∏ i ∈ B, ((1 - ∏ z ∈ univ.filter fun z => s < z ∧ z < t,
              (ctx.C.stages z).missProb (weakProbe i)) /
            ((∏ z ∈ univ.filter fun z => s < z ∧ z < t,
              (ctx.C.stages z).missProb (weakProbe i)) * scaleH ctx.μ) +
          (if ω_s ∈ (ctx.C.stages s).hitEvent true (weakProbe i) then
            (1 : ℝ) else 0) / scaleH ctx.μ +
          (if ω_t ∈ (ctx.C.stages t).hitEvent false (weakProbe i) then
            (1 : ℝ) else 0) / scaleH ctx.μ) else
            0) /
      (breakNoScreensProb ctx.C s * breakNoScreensProb ctx.C t) = I_f) :
    |twoBreakMidWeight ctx.C s t B /
        (ctx.C.aStar * (ctx.C.stages s).alpha * (ctx.C.stages t).alpha * scaleH ctx.μ ^ d) -
        T_target| ≤ 1000000000 * scaleH ctx.μ := by
  set h := scaleH ctx.μ
  have hh_pos : 0 < h := ctx.h_pos
  have hP0s_pos : 0 < breakNoScreensProb ctx.C s := hs.trans_le
    (bernProb_mono (ctx.C.stages s).isBias fun _ hω => ⟨hω.1, fun sc => hω.2 (screenProbe sc)⟩)
  have hP0t_pos : 0 < breakNoScreensProb ctx.C t := ht.trans_le
    (bernProb_mono (ctx.C.stages t).isBias fun _ hω => ⟨hω.1, fun sc => hω.2 (screenProbe sc)⟩)
  obtain ⟨hrs_ge, hrs_le⟩ := ctx.breakNoScreensProb_div_breakNoHitsProb_le s hs
  obtain ⟨hrt_ge, hrt_le⟩ := ctx.breakNoScreensProb_div_breakNoHitsProb_le t ht
  set rs := breakNoScreensProb ctx.C s / (ctx.C.stages s).breakNoHitsProb
  set rt := breakNoScreensProb ctx.C t / (ctx.C.stages t).breakNoHitsProb
  have hρ16 : ratioRho ctx.μ ≤ 1 / 16 :=
    ctx.ρ_le_y2.trans (by
      have := mul_le_mul ctx.bounds.hy16 ctx.bounds.hy16 ctx.hW.y_pos.le (by norm_num)
      linarith only [this, ctx.hW.y_pos])
  have hh16 : h ≤ 1 / 65536 :=
    (pow_le_pow_left₀ ctx.ρ_pos.le hρ16 4).trans (by norm_num)
  have hrr_ge : 1 ≤ rs * rt := one_le_mul_of_one_le_of_one_le hrs_ge hrt_ge
  have hrr_le : rs * rt ≤ 1 + 49 * h := by
    have hprod := mul_le_mul hrs_le hrt_le (by linarith only [hrt_ge]) (by positivity)
    have hhsq : h * h ≤ (1 / 65536 : ℝ) * h := mul_le_mul_of_nonneg_right hh16 hh_pos.le
    have hexp : (1 + 24 * h) * (1 + 24 * h) = 1 + 48 * h + 576 * (h * h) := by ring
    linarith only [hprod, hhsq, hexp, hh_pos]
  have hrr_diff : |rs * rt - 1| ≤ 49 * h :=
    abs_le.2 ⟨by linarith only [hrr_ge, hh_pos], by linarith only [hrr_le]⟩
  have htr := ctx.two_break_mid_trunc_err hs ht B
  dsimp only at htr
  set E_val := bernExp (ctx.C.stages s).bias fun ω_s => bernExp (ctx.C.stages t).bias fun ω_t =>
    if (ω_s ∈ (ctx.C.stages s).breakEvent ∧ ∀ sc : Fin 2,
      ¬(ctx.C.stages s).hitsEnd (screenProbe sc) ω_s) ∧
       ((∀ i ∈ B, ω_s ∉ (ctx.C.stages s).hitEvent false (weakProbe i)) ∧
        (∀ k : Fin 4, k ∉ B → ¬(ctx.C.stages s).hitsEnd (weakProbe k) ω_s)) ∧
       (ω_t ∈ (ctx.C.stages t).breakEvent ∧ ∀ sc : Fin 2,
         ¬(ctx.C.stages t).hitsEnd (screenProbe sc) ω_t) ∧
       ((∀ i ∈ B, ω_t ∉ (ctx.C.stages t).hitEvent true (weakProbe i)) ∧
        (∀ k : Fin 4, k ∉ B → ¬(ctx.C.stages t).hitsEnd (weakProbe k) ω_t)) then
      ∏ i ∈ B, ((1 - ∏ z ∈ univ.filter fun z => s < z ∧ z < t,
            (ctx.C.stages z).missProb (weakProbe i)) /
          ((∏ z ∈ univ.filter fun z => s < z ∧ z < t,
            (ctx.C.stages z).missProb (weakProbe i)) * h) +
        (if ω_s ∈ (ctx.C.stages s).hitEvent true (weakProbe i) then (1 : ℝ) else 0) / h +
        (if ω_t ∈ (ctx.C.stages t).hitEvent false (weakProbe i) then (1 : ℝ) else 0) / h -
        h * ((if ω_s ∈ (ctx.C.stages s).hitEvent true (weakProbe i) then (1 : ℝ) else 0) / h) *
          ((if ω_t ∈ (ctx.C.stages t).hitEvent false (weakProbe i) then (1 : ℝ) else 0) / h)) else 0
  set I_m := E_val / (breakNoScreensProb ctx.C s * breakNoScreensProb ctx.C t)
  have hEq : twoBreakMidWeight ctx.C s t B /
      (ctx.C.aStar * (ctx.C.stages s).alpha * (ctx.C.stages t).alpha * h ^ d) = rs * rt * I_m := by
    rw [← hd, comp_two_break_mid_exact ctx.C h hh_pos hst B]
    set a_s := ctx.C.aStar
    set D_s := (ctx.C.stages s).allMissProd
    set D_t := (ctx.C.stages t).allMissProd
    set b_s := (ctx.C.stages s).breakNoHitsProb
    set b_t := (ctx.C.stages t).breakNoHitsProb
    set p_s := breakNoScreensProb ctx.C s
    set p_t := breakNoScreensProb ctx.C t
    set hd_v := h ^ B.card
    have hDs : D_s ≠ 0 := (ctx.C.allMissProd_pos s).ne'
    have hDt : D_t ≠ 0 := (ctx.C.allMissProd_pos t).ne'
    have ha : a_s ≠ 0 := ctx.C.aStar_pos.ne'
    have hhd : hd_v ≠ 0 := (pow_pos hh_pos B.card).ne'
    change a_s / (D_s * D_t) * hd_v * E_val / (a_s * (b_s / D_s) * (b_t / D_t) * hd_v) =
      (p_s / b_s) * (p_t / b_t) * (E_val / (p_s * p_t))
    field_simp [hDs, hDt, ha, hs.ne', ht.ne', hP0s_pos.ne', hP0t_pos.ne', hhd]
  rw [hEq]
  have hIm_nn : 0 ≤ I_m := htr.2.1
  have hIm_le : I_m ≤ I_f := hev ▸ htr.2.2.1
  have hdiff_m : I_f - I_m ≤ 600000000 * h := hev ▸ htr.2.2.2
  have hIm_abs : |I_m| ≤ 2000 := by
    rw [abs_of_nonneg hIm_nn]; exact hIm_le.trans (le_abs_self I_f |>.trans hIf_bd)
  have h1 : |rs * rt * I_m - I_m| ≤ 98000 * h := by
    rw [show rs * rt * I_m - I_m = (rs * rt - 1) * I_m by ring, abs_mul]
    calc _ ≤ (49 * h) * 2000 := mul_le_mul hrr_diff hIm_abs (abs_nonneg _) (by positivity)
      _ = 98000 * h := by ring
  have h2 : |I_m - I_f| ≤ 600000000 * h := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hIm_le)]; exact hdiff_m
  have ht1 := abs_sub_le (rs * rt * I_m) I_m T_target
  have ht2 := abs_sub_le I_m I_f T_target
  linarith only [ht1, ht2, h1, h2, hIf_T, hh_pos]

/-- Bounds on the middle rate, its approximation, and the corresponding deficit. -/
lemma comp_two_break_mid_Bm_props (ctx : NeutralCtx) {s t : Fin ctx.C.len} (hst : s < t)
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) (ht : 0 < (ctx.C.stages t).breakNoHitsProb)
    (i : Fin 4) :
    let h := scaleH ctx.μ
    let B_m := (1 - ∏ z ∈ univ.filter fun z => s < z ∧ z < t,
          (ctx.C.stages z).missProb (weakProbe i)) /
        ((∏ z ∈ univ.filter fun z => s < z ∧ z < t,
          (ctx.C.stages z).missProb (weakProbe i)) * h) +
      localRightRate ctx.C h s i + localLeftRate ctx.C h t i
    0 ≤ midRateB ctx.C h i s t ∧ midRateB ctx.C h i s t ≤ 2 ∧
    |B_m - midRateB ctx.C h i s t| ≤ 9 * h ∧ 0 ≤ B_m ∧ B_m ≤ 3 := by
  intro h B_m
  have hh_pos : 0 < h := ctx.h_pos
  have hρ16 : ratioRho ctx.μ ≤ 1 / 16 :=
    ctx.ρ_le_y2.trans (by nlinarith only [ctx.hW.y_pos, ctx.bounds.hy16])
  have hh16 : h ≤ 1 / 65536 :=
    (pow_le_pow_left₀ ctx.ρ_pos.le hρ16 4).trans (by norm_num)
  have hbs := ctx.basic_stage_rates i s hs; have hbt := ctx.basic_stage_rates i t ht
  have hb_nn : 0 ≤ midRateB ctx.C h i s t :=
    add_nonneg (add_nonneg hbs.2.1 (sum_nonneg fun z _ =>
      div_nonneg (bernProb_nonneg (ctx.C.stages z).isBias _) hh_pos.le)) hbt.1
  have hb_le : midRateB ctx.C h i s t ≤ 2 := by
    rw [midRateB_eq_sub_cumX ctx.C h i hst]
    have hXt : cumX ctx.C h i t ≤ 2 :=
      hbt.2.2.2.2.2.1.trans ((ctx.lambda_bounds i).2.trans (by norm_num))
    linarith only [hXt, hbs.2.2.2.2.1, hbs.2.2.1]
  have htr := ctx.two_break_mid_beta_bd s t i
  have hdiff : |B_m - midRateB ctx.C h i s t| ≤ 9 * h := by
    have heq : B_m - midRateB ctx.C h i s t =
      (1 - ∏ z ∈ univ.filter fun z => s < z ∧ z < t,
            (ctx.C.stages z).missProb (weakProbe i)) /
          ((∏ z ∈ univ.filter fun z => s < z ∧ z < t,
            (ctx.C.stages z).missProb (weakProbe i)) * h) -
        ∑ z ∈ univ.filter fun z => s < z ∧ z < t, stageRateM ctx.C h z i := by
      dsimp only [B_m]; rw [midRateB]; ring
    rw [heq]; exact htr.2.2
  have hd := abs_le.1 hdiff
  exact ⟨hb_nn, hb_le, hdiff, by dsimp only [B_m, h]; linarith only [htr.1, hbs.2.1, hbt.1],
    by linarith only [hd.2, hb_le, hh16]⟩

private lemma comp_two_break_mid_rule_triple (ctx : NeutralCtx) {s t : Fin ctx.C.len} (hst : s < t)
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) (ht : 0 < (ctx.C.stages t).breakNoHitsProb)
    {i j l : Fin 4} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    let h := scaleH ctx.μ
    let W := ctx.C.aStar * (ctx.C.stages s).alpha * (ctx.C.stages t).alpha
    |twoBreakMidWeight ctx.C s t {i, j, l} / (W * h ^ 3) -
      (midRateB ctx.C h i s t * midRateB ctx.C h j s t * midRateB ctx.C h l s t +
        midRateB ctx.C h l s t * (localOrientCov ctx.C h s i j true true +
          localOrientCov ctx.C h t i j false false) +
        midRateB ctx.C h j s t * (localOrientCov ctx.C h s i l true true +
          localOrientCov ctx.C h t i l false false) +
        midRateB ctx.C h i s t * (localOrientCov ctx.C h s j l true true +
          localOrientCov ctx.C h t j l false false))| ≤ 1000000000 * h := by
  intro h W
  have hh_pos : 0 < h := ctx.h_pos
  have hcard3 : ({i, j, l} : Finset (Fin 4)).card = 3 := by
    rw [card_insert_of_notMem (by simp [hij, hil]), card_pair hjl]
  have hev := (ctx.two_break_mid_I_full2_eval hs ht {i, j, l}).2.2 i j l hij hil hjl rfl
  dsimp only at hev
  have hpi := ctx.comp_two_break_mid_Bm_props hst hs ht i
  have hpj := ctx.comp_two_break_mid_Bm_props hst hs ht j
  have hpl := ctx.comp_two_break_mid_Bm_props hst hs ht l
  dsimp only at hpi hpj hpl
  set Bi := (1 - ∏ z ∈ univ.filter fun z => s < z ∧ z < t,
        (ctx.C.stages z).missProb (weakProbe i)) /
      ((∏ z ∈ univ.filter fun z => s < z ∧ z < t,
        (ctx.C.stages z).missProb (weakProbe i)) * h) +
    localRightRate ctx.C h s i + localLeftRate ctx.C h t i
  set Bj := (1 - ∏ z ∈ univ.filter fun z => s < z ∧ z < t,
        (ctx.C.stages z).missProb (weakProbe j)) /
      ((∏ z ∈ univ.filter fun z => s < z ∧ z < t,
        (ctx.C.stages z).missProb (weakProbe j)) * h) +
    localRightRate ctx.C h s j + localLeftRate ctx.C h t j
  set Bl := (1 - ∏ z ∈ univ.filter fun z => s < z ∧ z < t,
        (ctx.C.stages z).missProb (weakProbe l)) /
      ((∏ z ∈ univ.filter fun z => s < z ∧ z < t,
        (ctx.C.stages z).missProb (weakProbe l)) * h) +
    localRightRate ctx.C h s l + localLeftRate ctx.C h t l
  set cij := localOrientCov ctx.C h s i j true true + localOrientCov ctx.C h t i j false false
  set cil := localOrientCov ctx.C h s i l true true + localOrientCov ctx.C h t i l false false
  set cjl := localOrientCov ctx.C h s j l true true + localOrientCov ctx.C h t j l false false
  have hcij : |cij| ≤ 182 :=
    (abs_add_le _ _).trans ((add_le_add (ctx.abs_localOrientCov_le s hs hij true true)
      (ctx.abs_localOrientCov_le t ht hij false false)).trans_eq (by norm_num))
  have hcil : |cil| ≤ 182 :=
    (abs_add_le _ _).trans ((add_le_add (ctx.abs_localOrientCov_le s hs hil true true)
      (ctx.abs_localOrientCov_le t ht hil false false)).trans_eq (by norm_num))
  have hcjl : |cjl| ≤ 182 :=
    (abs_add_le _ _).trans ((add_le_add (ctx.abs_localOrientCov_le s hs hjl true true)
      (ctx.abs_localOrientCov_le t ht hjl false false)).trans_eq (by norm_num))
  have hIf_bd : |Bi * Bj * Bl + Bl * cij + Bj * cil + Bi * cjl| ≤ 2000 := by
    have hp : |Bi * Bj * Bl| ≤ 27 := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hpi.2.2.2.1 hpj.2.2.2.1) hpl.2.2.2.1)]
      have h1 : Bi * Bj ≤ 9 := (mul_le_mul hpi.2.2.2.2 hpj.2.2.2.2 hpj.2.2.2.1 (by norm_num)).trans
                                                                                   (by norm_num)
      exact (mul_le_mul h1 hpl.2.2.2.2 hpl.2.2.2.1 (by norm_num)).trans (by norm_num)
    have h1 : |Bl * cij| ≤ 546 := by
      rw [abs_mul, abs_of_nonneg hpl.2.2.2.1]
      exact (mul_le_mul hpl.2.2.2.2 hcij (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have h2 : |Bj * cil| ≤ 546 := by
      rw [abs_mul, abs_of_nonneg hpj.2.2.2.1]
      exact (mul_le_mul hpj.2.2.2.2 hcil (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have h3 : |Bi * cjl| ≤ 546 := by
      rw [abs_mul, abs_of_nonneg hpi.2.2.2.1]
      exact (mul_le_mul hpi.2.2.2.2 hcjl (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have t1 := abs_add_le (Bi * Bj * Bl + Bl * cij + Bj * cil) (Bi * cjl)
    have t2 := abs_add_le (Bi * Bj * Bl + Bl * cij) (Bj * cil)
    have t3 := abs_add_le (Bi * Bj * Bl) (Bl * cij)
    linarith only [t1, t2, t3, hp, h1, h2, h3]
  have hIf_T : |(Bi * Bj * Bl + Bl * cij + Bj * cil + Bi * cjl) -
      (midRateB ctx.C h i s t * midRateB ctx.C h j s t * midRateB ctx.C h l s t +
        midRateB ctx.C h l s t * cij + midRateB ctx.C h j s t * cil +
        midRateB ctx.C h i s t * cjl)| ≤ 30000 * h := by
    set bi := midRateB ctx.C h i s t; set bj := midRateB ctx.C h j s t; set bl :=
      midRateB ctx.C h l s t
    have hrew : (Bi * Bj * Bl + Bl * cij + Bj * cil + Bi * cjl) -
        (bi * bj * bl + bl * cij + bj * cil + bi * cjl) =
      ((Bi - bi) * (Bj * Bl) + (Bj - bj) * (bi * Bl) + (Bl - bl) * (bi * bj)) +
      ((Bl - bl) * cij + (Bj - bj) * cil + (Bi - bi) * cjl) := by ring
    rw [hrew]
    have h1 : |(Bi - bi) * (Bj * Bl)| ≤ 81 * h := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hpj.2.2.2.1 hpl.2.2.2.1)]
      have hp : Bj * Bl ≤ 9 := (mul_le_mul hpj.2.2.2.2 hpl.2.2.2.2 hpl.2.2.2.1 (by norm_num)).trans
                                                                                   (by norm_num)
      exact (mul_le_mul hpi.2.2.1 hp (mul_nonneg hpj.2.2.2.1 hpl.2.2.2.1) (by positivity)).trans_eq
                                                                              (by ring)
    have h2 : |(Bj - bj) * (bi * Bl)| ≤ 54 * h := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hpi.1 hpl.2.2.2.1)]
      have hp : bi * Bl ≤ 6 := (mul_le_mul hpi.2.1 hpl.2.2.2.2 hpl.2.2.2.1 (by norm_num)).trans
                                                                               (by norm_num)
      exact (mul_le_mul hpj.2.2.1 hp (mul_nonneg hpi.1 hpl.2.2.2.1) (by positivity)).trans_eq
                                                                        (by ring)
    have h3 : |(Bl - bl) * (bi * bj)| ≤ 36 * h := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hpi.1 hpj.1)]
      have hp : bi * bj ≤ 4 := (mul_le_mul hpi.2.1 hpj.2.1 hpj.1 (by norm_num)).trans (by norm_num)
      exact (mul_le_mul hpl.2.2.1 hp (mul_nonneg hpi.1 hpj.1) (by positivity)).trans_eq (by ring)
    have h4 : |(Bl - bl) * cij| ≤ 1638 * h := by
      rw [abs_mul]
      exact (mul_le_mul hpl.2.2.1 hcij (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h5 : |(Bj - bj) * cil| ≤ 1638 * h := by
      rw [abs_mul]
      exact (mul_le_mul hpj.2.2.1 hcil (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h6 : |(Bi - bi) * cjl| ≤ 1638 * h := by
      rw [abs_mul]
      exact (mul_le_mul hpi.2.2.1 hcjl (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have t0 := abs_add_le ((Bi - bi) * (Bj * Bl) + (Bj - bj) * (bi * Bl) + (Bl - bl) * (bi * bj))
      ((Bl - bl) * cij + (Bj - bj) * cil + (Bi - bi) * cjl)
    have t1 := abs_add_le ((Bi - bi) * (Bj * Bl) + (Bj - bj) * (bi * Bl)) ((Bl - bl) * (bi * bj))
    have t2 := abs_add_le ((Bi - bi) * (Bj * Bl)) ((Bj - bj) * (bi * Bl))
    have t3 := abs_add_le ((Bl - bl) * cij + (Bj - bj) * cil) ((Bi - bi) * cjl)
    have t4 := abs_add_le ((Bl - bl) * cij) ((Bj - bj) * cil)
    linarith only [t0, t1, t2, t3, t4, h1, h2, h3, h4, h5, h6, hh_pos]
  exact ctx.comp_two_break_mid_rule_combine hst hs ht 3 {i, j, l} hcard3 _ _ hIf_bd hIf_T hev

/-- Two-break count rule for middle-segment subsets of size `1, 2, 3`. -/
lemma comp_two_break_mid_rule (ctx : NeutralCtx) {s t : Fin ctx.C.len} (hst : s < t)
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) (ht : 0 < (ctx.C.stages t).breakNoHitsProb) :
    let h := scaleH ctx.μ
    let W := ctx.C.aStar * (ctx.C.stages s).alpha * (ctx.C.stages t).alpha
    let C_mid : ℝ := 1000000000
    (∀ i : Fin 4,
      |twoBreakMidWeight ctx.C s t {i} / (W * h) - midRateB ctx.C h i s t| ≤ C_mid * h) ∧
    (∀ i j : Fin 4, i ≠ j →
      |twoBreakMidWeight ctx.C s t {i, j} / (W * h ^ 2) -
        (midRateB ctx.C h i s t * midRateB ctx.C h j s t +
          localOrientCov ctx.C h s i j true true +
          localOrientCov ctx.C h t i j false false)| ≤ C_mid * h) ∧
    (∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
      |twoBreakMidWeight ctx.C s t {i, j, l} / (W * h ^ 3) -
        (midRateB ctx.C h i s t * midRateB ctx.C h j s t * midRateB ctx.C h l s t +
          midRateB ctx.C h l s t * (localOrientCov ctx.C h s i j true true +
            localOrientCov ctx.C h t i j false false) +
          midRateB ctx.C h j s t * (localOrientCov ctx.C h s i l true true +
            localOrientCov ctx.C h t i l false false) +
          midRateB ctx.C h i s t * (localOrientCov ctx.C h s j l true true +
            localOrientCov ctx.C h t j l false false))| ≤ C_mid * h) := by
  intro h W C_mid
  have hh_pos : 0 < h := ctx.h_pos
  refine ⟨?_, ?_, fun i j l hij hil hjl => ctx.comp_two_break_mid_rule_triple hst hs ht hij hil hjl⟩
  · intro i
    have hev := (ctx.two_break_mid_I_full2_eval hs ht {i}).1 i rfl
    dsimp only at hev
    have hpi := ctx.comp_two_break_mid_Bm_props hst hs ht i
    dsimp only at hpi
    have hIf_bd : |(1 - ∏ z ∈ univ.filter fun z => s < z ∧ z < t,
            (ctx.C.stages z).missProb (weakProbe i)) /
          ((∏ z ∈ univ.filter fun z => s < z ∧ z < t,
            (ctx.C.stages z).missProb (weakProbe i)) * h) +
        localRightRate ctx.C h s i + localLeftRate ctx.C h t i| ≤ 2000 := by
      rw [abs_of_nonneg hpi.2.2.2.1]; linarith only [hpi.2.2.2.2]
    have hIf_T : |(1 - ∏ z ∈ univ.filter fun z => s < z ∧ z < t,
            (ctx.C.stages z).missProb (weakProbe i)) /
          ((∏ z ∈ univ.filter fun z => s < z ∧ z < t,
            (ctx.C.stages z).missProb (weakProbe i)) * h) +
        localRightRate ctx.C h s i + localLeftRate ctx.C h t i - midRateB ctx.C h i s t| ≤
        30000 * h := hpi.2.2.1.trans (by linarith only [hh_pos])
    simpa only [pow_one] using ctx.comp_two_break_mid_rule_combine hst hs ht 1 {i}
      (card_singleton i) (midRateB ctx.C h i s t) _ hIf_bd hIf_T hev
  · intro i j hij
    have hev := (ctx.two_break_mid_I_full2_eval hs ht {i, j}).2.1 i j hij rfl
    dsimp only at hev
    have hpi := ctx.comp_two_break_mid_Bm_props hst hs ht i
    have hpj := ctx.comp_two_break_mid_Bm_props hst hs ht j
    dsimp only at hpi hpj
    set Bi := (1 - ∏ z ∈ univ.filter fun z => s < z ∧ z < t,
            (ctx.C.stages z).missProb (weakProbe i)) /
          ((∏ z ∈ univ.filter fun z => s < z ∧ z < t,
            (ctx.C.stages z).missProb (weakProbe i)) * h) +
        localRightRate ctx.C h s i + localLeftRate ctx.C h t i
    set Bj := (1 - ∏ z ∈ univ.filter fun z => s < z ∧ z < t,
            (ctx.C.stages z).missProb (weakProbe j)) /
          ((∏ z ∈ univ.filter fun z => s < z ∧ z < t,
            (ctx.C.stages z).missProb (weakProbe j)) * h) +
        localRightRate ctx.C h s j + localLeftRate ctx.C h t j
    have hc1 := ctx.abs_localOrientCov_le s hs hij true true
    have hc2 := ctx.abs_localOrientCov_le t ht hij false false
    have hIf_bd : |Bi * Bj + localOrientCov ctx.C h s i j true true +
        localOrientCov ctx.C h t i j false false| ≤ 2000 := by
      have hp : |Bi * Bj| ≤ 9 := by
        rw [abs_of_nonneg (mul_nonneg hpi.2.2.2.1 hpj.2.2.2.1)]
        exact (mul_le_mul hpi.2.2.2.2 hpj.2.2.2.2 hpj.2.2.2.1 (by norm_num)).trans (by norm_num)
      have ht1 := abs_add_le (Bi * Bj + localOrientCov ctx.C h s i j true true)
        (localOrientCov ctx.C h t i j false false)
      have ht2 := abs_add_le (Bi * Bj) (localOrientCov ctx.C h s i j true true)
      linarith only [ht1, ht2, hp, hc1, hc2]
    have hIf_T : |(Bi * Bj + localOrientCov ctx.C h s i j true true +
        localOrientCov ctx.C h t i j false false) -
        (midRateB ctx.C h i s t * midRateB ctx.C h j s t +
          localOrientCov ctx.C h s i j true true + localOrientCov ctx.C h t i j false false)| ≤
        30000 * h := by
      rw [show (Bi * Bj + localOrientCov ctx.C h s i j true true +
        localOrientCov ctx.C h t i j false false) -
        (midRateB ctx.C h i s t * midRateB ctx.C h j s t + localOrientCov ctx.C h s i j true true +
          localOrientCov ctx.C h t i j false false) =
        (Bi - midRateB ctx.C h i s t) * Bj + midRateB ctx.C h i s t *
          (Bj - midRateB ctx.C h j s t) by ring]
      have h1 : |(Bi - midRateB ctx.C h i s t) * Bj| ≤ 27 * h := by
        rw [abs_mul, abs_of_nonneg hpj.2.2.2.1]
        exact (mul_le_mul hpi.2.2.1 hpj.2.2.2.2 hpj.2.2.2.1 (by positivity)).trans_eq (by ring)
      have h2 : |midRateB ctx.C h i s t * (Bj - midRateB ctx.C h j s t)| ≤ 18 * h := by
        rw [abs_mul, abs_of_nonneg hpi.1]
        exact (mul_le_mul hpi.2.1 hpj.2.2.1 (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      have ht := abs_add_le ((Bi - midRateB ctx.C h i s t) * Bj)
        (midRateB ctx.C h i s t * (Bj - midRateB ctx.C h j s t))
      linarith only [ht, h1, h2, hh_pos]
    exact ctx.comp_two_break_mid_rule_combine hst hs ht 2 {i, j} (card_pair hij) _ _
      hIf_bd hIf_T hev

end Percolation.BondChain.NeutralCtx
