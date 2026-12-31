/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Ruler.Realize.Synchronization
public import Percolation.Undecidability.Ruler.Realize.WordAsymptotics
public import PosetLaws.Tools.Algebra.ProductEstimates

/-!
# Marginalization with prescribed names

See `GUIDE.md` §10. Fix singleton words on a group of ports and average over the remaining
coordinates. Separating singletons and pairs from larger words prepares the error estimates.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteRuler

open SiteRegister

/-! ### Exact marginalization and counting helpers -/

/-- Active probability of a word of names, independent of the chosen port. -/
noncomputable def rulerWordProb (k : ℕ) (t : ℝ) (w : Finset (Fin k)) : ℝ :=
  if w.Nonempty then siteProb k t ^ w.card * (1 - siteProb k t) ^ (k - w.card) / t else 0

/-- Identify the port marginal with the name law. -/
lemma ruler_activeWordProb_eq_wordProb (k : ℕ) (hk : 0 < k) {L : Type} (x₀ y₀ : Port18)
    (thresh : L → Fin (k + 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (i : Fin 18)
    (w : Finset (Fin k)) :
    (rulerContactExp k hk x₀ y₀ thresh t ht0 ht1).activeWordProb () i w = rulerWordProb k t w := by
  by_cases hw : w.Nonempty
  · rw [ruler_activeWordProb_eq k hk x₀ y₀ thresh ht0 ht1 i hw]
    unfold rulerWordProb
    exact (ite_eq_left_iff.2 fun h => absurd hw h).symm
  · change (if w.Nonempty then _ else 0) = _
    unfold rulerWordProb
    rw [ite_eq_right_iff.2 (fun h => absurd h hw), ite_eq_right_iff.2 (fun h => absurd h hw)]

/-- Each active name word has nonnegative mass. -/
lemma rulerWordProb_nonneg {k : ℕ} (hk : 0 < k) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (w : Finset (Fin k)) : 0 ≤ rulerWordProb k t w := by
  have hp := siteProb_mem_Ioo hk ht0 ht1
  unfold rulerWordProb
  split_ifs
  · exact div_nonneg (mul_nonneg (pow_nonneg hp.1.le _) (pow_nonneg (by linarith [hp.2]) _)) ht0.le
  · exact le_rfl

private lemma rulerWordProb_singleton {k : ℕ} {t : ℝ} (c : Fin k) :
    rulerWordProb k t {c} = rulerSingletonProb k t := by
  unfold rulerWordProb rulerSingletonProb
  rw [ite_eq_left_iff.2 (fun h => absurd (singleton_nonempty c) h)]
  simp

private lemma rulerWordProb_pair {k : ℕ} {t : ℝ} {c₁ c₂ : Fin k} (hne : c₁ ≠ c₂) :
    rulerWordProb k t {c₁, c₂} = rulerPairProb k t := by
  unfold rulerWordProb rulerPairProb
  rw [ite_eq_left_iff.2 (fun h => absurd (insert_nonempty c₁ {c₂}) h), card_pair hne]

/-- Bound the total mass of words with at least two names. -/
lemma sum_rulerWordProb_card_ge_two {k : ℕ} (hk : 0 < k) {t : ℝ} (ht0 : 0 < t)
    (ht : t ≤ 1 / 2) :
    ∑ w : Finset (Fin k) with 2 ≤ w.card, rulerWordProb k t w ≤ (k : ℝ) ^ 2 * t := by
  have h := (ruler_activeWord_asymptotics k hk (0, false, 0) (0, true, 0)
    (fun _ : Unit => ⟨0, Nat.succ_pos k⟩) ht0 ht 0).2.2.1
  have heq : ∑ w : Finset (Fin k) with 2 ≤ w.card, rulerWordProb k t w =
      ∑ w : Finset (Fin k) with 2 ≤ w.card,
        (rulerContactExp k hk (0, false, 0) (0, true, 0)
          (fun _ : Unit => ⟨0, Nat.succ_pos k⟩) t ht0 (by linarith)).activeWordProb () 0 w :=
    sum_congr rfl fun w _ => (ruler_activeWordProb_eq_wordProb ..).symm
  rw [heq]; exact h

/-- Bound the total mass of words with at least three names. -/
lemma sum_rulerWordProb_card_ge_three {k : ℕ} (hk : 0 < k) {t : ℝ} (ht0 : 0 < t)
    (ht : t ≤ 1 / 2) :
    ∑ w : Finset (Fin k) with 3 ≤ w.card, rulerWordProb k t w ≤ (k : ℝ) ^ 3 * t ^ 2 := by
  have h := (ruler_activeWord_asymptotics k hk (0, false, 0) (0, true, 0)
    (fun _ : Unit => ⟨0, Nat.succ_pos k⟩) ht0 ht 0).2.2.2
  have heq : ∑ w : Finset (Fin k) with 3 ≤ w.card, rulerWordProb k t w =
      ∑ w : Finset (Fin k) with 3 ≤ w.card,
        (rulerContactExp k hk (0, false, 0) (0, true, 0)
          (fun _ : Unit => ⟨0, Nat.succ_pos k⟩) t ht0 (by linarith)).activeWordProb () 0 w :=
    sum_congr rfl fun w _ => (ruler_activeWordProb_eq_wordProb ..).symm
  rw [heq]; exact h

/-- Prescribing a singleton at each of a set of ports gives a power of its mass. -/
lemma ruler_sum_pinned (k : ℕ) (hk : 0 < k) {L : Type} (x₀ y₀ : Port18)
    (thresh : L → Fin (k + 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (A : Finset (Fin 18)) (c : Fin 18 → Fin k) :
    let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
    ∑ W : (i : Fin 18) → Finset (Fin k) with (∀ i, (W i).Nonempty),
      (∏ i : Fin 18, ce.activeWordProb () i (W i)) *
        (if ∀ i ∈ A, W i = {c i} then 1 else 0) =
      rulerSingletonProb k t ^ A.card := by
  dsimp only
  let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
  let awp : Fin 18 → Finset (Fin k) → ℝ := fun i w => ce.activeWordProb () i w
  change ∑ W : Fin 18 → Finset (Fin k) with (∀ i, (W i).Nonempty),
      (∏ i, awp i (W i)) * (if ∀ i ∈ A, W i = {c i} then 1 else 0) = _
  have hfull : ∑ W : Fin 18 → Finset (Fin k) with (∀ i, (W i).Nonempty),
        (∏ i, awp i (W i)) * (if ∀ i ∈ A, W i = {c i} then 1 else 0) =
      ∑ W : Fin 18 → Finset (Fin k),
        (∏ i, awp i (W i)) * (if ∀ i ∈ A, W i = {c i} then 1 else 0) := by
    rw [← sum_filter_add_sum_filter_not univ (fun W : Fin 18 → Finset (Fin k) =>
      ∀ i, (W i).Nonempty)]
    suffices h0 : ∑ W : Fin 18 → Finset (Fin k) with ¬∀ i, (W i).Nonempty,
        (∏ i, awp i (W i)) * (if ∀ i ∈ A, W i = {c i} then 1 else 0) = 0 by linarith
    refine sum_eq_zero fun W hW => ?_
    have hnot : ¬∀ i, (W i).Nonempty := (mem_filter.1 hW).2
    push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    have hp0 : awp i₀ (W i₀) = 0 := by
      have hne : ¬(W i₀).Nonempty := not_nonempty_iff_eq_empty.2 hi₀
      change (if (W i₀).Nonempty then ce.wordWeight () i₀ (W i₀) / t else 0) = 0
      exact ite_eq_right_iff.2 fun h => absurd h hne
    rw [prod_eq_zero (mem_univ i₀) hp0, zero_mul]
  rw [hfull]
  let g : Fin 18 → Finset (Fin k) → ℝ := fun i w =>
    if i ∈ A then (if w = {c i} then awp i w else 0) else awp i w
  have hterm : ∀ W : Fin 18 → Finset (Fin k),
      (∏ i, awp i (W i)) * (if ∀ i ∈ A, W i = {c i} then 1 else 0) = ∏ i, g i (W i) := by
    intro W
    by_cases h : ∀ i ∈ A, W i = {c i}
    · rw [ite_eq_left_iff.2 (fun hn => absurd h hn), mul_one]
      refine prod_congr rfl fun i _ => ?_
      dsimp only [g]
      by_cases hi : i ∈ A
      · rw [ite_eq_left_iff.2 (fun hn => absurd hi hn),
          ite_eq_left_iff.2 (fun hn => absurd (h i hi) hn)]
      · rw [ite_eq_right_iff.2 (fun hp => absurd hp hi)]
    · rw [ite_eq_right_iff.2 (fun hp => absurd hp h), mul_zero]
      push Not at h
      obtain ⟨i₀, hi₀A, hi₀ne⟩ := h
      refine (prod_eq_zero (mem_univ i₀) ?_).symm
      dsimp only [g]
      rw [ite_eq_left_iff.2 (fun hn => absurd hi₀A hn),
        ite_eq_right_iff.2 (fun hp => absurd hp hi₀ne)]
  simp_rw [hterm]
  rw [← Fintype.prod_sum]
  have hinner : ∀ i : Fin 18, ∑ w : Finset (Fin k), g i w =
      if i ∈ A then rulerSingletonProb k t else 1 := by
    intro i
    dsimp only [g]
    by_cases hi : i ∈ A
    · simp only [ite_eq_left_iff.2 (fun hn => absurd hi hn)]
      rw [sum_eq_single {c i}]
      · rw [ite_eq_left_iff.2 (fun hn => absurd rfl hn)]
        exact ruler_activeWordProb_singleton k hk x₀ y₀ thresh ht0 ht1 i (c i)
      · intro w _ hne; exact ite_eq_right_iff.2 fun hp => absurd hp hne
      · intro h; exact absurd (mem_univ _) h
    · simp only [ite_eq_right_iff.2 (fun hp => absurd hp hi)]
      exact ce.sum_activeWordProb () i ht0
  simp_rw [hinner]
  rw [← prod_filter_mul_prod_filter_not univ (fun i : Fin 18 => i ∈ A)]
  have hflt : univ.filter (fun i : Fin 18 => i ∈ A) = A := by ext i; simp
  rw [hflt]
  have h1 : ∏ i ∈ A, (if i ∈ A then rulerSingletonProb k t else 1) =
      rulerSingletonProb k t ^ A.card := by
    calc ∏ i ∈ A, (if i ∈ A then rulerSingletonProb k t else 1)
        = ∏ _i ∈ A, rulerSingletonProb k t := prod_congr rfl fun i hi =>
            ite_eq_left_iff.2 fun hn => absurd hi hn
      _ = rulerSingletonProb k t ^ A.card := by simp
  have h2 : ∏ i ∈ univ.filter (fun i : Fin 18 => i ∉ A),
      (if i ∈ A then rulerSingletonProb k t else 1) = 1 :=
    prod_eq_one fun i hi => ite_eq_right_iff.2 fun hp => absurd hp (mem_filter.1 hi).2
  rw [h1, h2, mul_one]

/-- Average one free centre word while fixing singleton names elsewhere. -/
lemma ruler_sum_pinned_center (k : ℕ) (hk : 0 < k) {L : Type} (x₀ y₀ : Port18)
    (thresh : L → Fin (k + 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (A : Finset (Fin 18)) (i₀ : Fin 18) (hi₀ : i₀ ∉ A) (c : Fin 18 → Fin k)
    (f : Finset (Fin k) → ℝ) :
    let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
    ∑ W : (i : Fin 18) → Finset (Fin k) with (∀ i, (W i).Nonempty),
      (∏ i : Fin 18, ce.activeWordProb () i (W i)) *
        ((if ∀ i ∈ A, W i = {c i} then (1 : ℝ) else 0) * f (W i₀)) =
      rulerSingletonProb k t ^ A.card *
        ∑ w : Finset (Fin k), ce.activeWordProb () i₀ w * f w := by
  dsimp only
  let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
  let awp : Fin 18 → Finset (Fin k) → ℝ := fun i w => ce.activeWordProb () i w
  change ∑ W : Fin 18 → Finset (Fin k) with (∀ i, (W i).Nonempty),
      (∏ i, awp i (W i)) * ((if ∀ i ∈ A, W i = {c i} then (1 : ℝ) else 0) * f (W i₀)) =
    rulerSingletonProb k t ^ A.card * ∑ w : Finset (Fin k), awp i₀ w * f w
  have hfull : ∑ W : Fin 18 → Finset (Fin k) with (∀ i, (W i).Nonempty),
        (∏ i, awp i (W i)) * ((if ∀ i ∈ A, W i = {c i} then (1 : ℝ) else 0) * f (W i₀)) =
      ∑ W : Fin 18 → Finset (Fin k),
        (∏ i, awp i (W i)) * ((if ∀ i ∈ A, W i = {c i} then (1 : ℝ) else 0) * f (W i₀)) := by
    rw [← sum_filter_add_sum_filter_not univ (fun W : Fin 18 → Finset (Fin k) =>
      ∀ i, (W i).Nonempty)]
    suffices h0 : ∑ W : Fin 18 → Finset (Fin k) with ¬∀ i, (W i).Nonempty,
        (∏ i, awp i (W i)) *
          ((if ∀ i ∈ A, W i = {c i} then (1 : ℝ) else 0) * f (W i₀)) = 0 by linarith
    refine sum_eq_zero fun W hW => ?_
    have hnot : ¬∀ i, (W i).Nonempty := (mem_filter.1 hW).2
    push Not at hnot
    obtain ⟨j₀, hj₀⟩ := hnot
    have hp0 : awp j₀ (W j₀) = 0 := by
      have hne : ¬(W j₀).Nonempty := not_nonempty_iff_eq_empty.2 hj₀
      change (if (W j₀).Nonempty then ce.wordWeight () j₀ (W j₀) / t else 0) = 0
      exact ite_eq_right_iff.2 fun h => absurd h hne
    rw [prod_eq_zero (mem_univ j₀) hp0, zero_mul]
  rw [hfull]
  let g : Fin 18 → Finset (Fin k) → ℝ := fun i w =>
    if i ∈ A then (if w = {c i} then awp i w else 0)
    else if i = i₀ then awp i w * f w
    else awp i w
  have hterm : ∀ W : Fin 18 → Finset (Fin k),
      (∏ i, awp i (W i)) * ((if ∀ i ∈ A, W i = {c i} then (1 : ℝ) else 0) * f (W i₀)) =
        ∏ i, g i (W i) := by
    intro W
    by_cases hA : ∀ i ∈ A, W i = {c i}
    · rw [ite_eq_left_iff.2 (fun hn => absurd hA hn), one_mul]
      rw [← mul_prod_erase univ (fun i => awp i (W i)) (mem_univ i₀),
        ← mul_prod_erase univ (fun i => g i (W i)) (mem_univ i₀)]
      have hg0 : g i₀ (W i₀) = awp i₀ (W i₀) * f (W i₀) := by
        dsimp only [g]
        rw [ite_eq_right_iff.2 (fun hp => absurd hp hi₀),
          ite_eq_left_iff.2 (fun hn => absurd rfl hn)]
      have hrest : ∏ i ∈ univ.erase i₀, g i (W i) = ∏ i ∈ univ.erase i₀, awp i (W i) := by
        refine prod_congr rfl fun i hi_er => ?_
        have hne : i ≠ i₀ := (mem_erase.1 hi_er).1
        dsimp only [g]
        by_cases hi : i ∈ A
        · rw [ite_eq_left_iff.2 (fun hn => absurd hi hn),
            ite_eq_left_iff.2 (fun hn => absurd (hA i hi) hn)]
        · rw [ite_eq_right_iff.2 (fun hp => absurd hp hi),
            ite_eq_right_iff.2 (fun hp => absurd hp hne)]
      rw [hg0, hrest]; ring
    · rw [ite_eq_right_iff.2 (fun hp => absurd hp hA), zero_mul, mul_zero]
      push Not at hA
      obtain ⟨j₀, hj₀A, hj₀ne⟩ := hA
      refine (prod_eq_zero (mem_univ j₀) ?_).symm
      dsimp only [g]
      rw [ite_eq_left_iff.2 (fun hn => absurd hj₀A hn),
        ite_eq_right_iff.2 (fun hp => absurd hp hj₀ne)]
  simp_rw [hterm]
  rw [← Fintype.prod_sum, ← mul_prod_erase univ _ (mem_univ i₀)]
  have hcenter : ∑ w : Finset (Fin k), g i₀ w = ∑ w : Finset (Fin k), awp i₀ w * f w := by
    refine sum_congr rfl fun w _ => ?_
    dsimp only [g]
    rw [ite_eq_right_iff.2 (fun hp => absurd hp hi₀),
      ite_eq_left_iff.2 (fun hn => absurd rfl hn)]
  have hrest : ∏ i ∈ univ.erase i₀, ∑ w : Finset (Fin k), g i w =
      rulerSingletonProb k t ^ A.card := by
    have hinner : ∀ i ∈ univ.erase i₀, ∑ w : Finset (Fin k), g i w =
        if i ∈ A then rulerSingletonProb k t else 1 := by
      intro i hi_er
      have hne : i ≠ i₀ := (mem_erase.1 hi_er).1
      dsimp only [g]
      by_cases hi : i ∈ A
      · simp only [ite_eq_left_iff.2 (fun hn => absurd hi hn)]
        rw [sum_eq_single {c i}]
        · rw [ite_eq_left_iff.2 (fun hn => absurd rfl hn)]
          exact ruler_activeWordProb_singleton k hk x₀ y₀ thresh ht0 ht1 i (c i)
        · intro w _ hwne; exact ite_eq_right_iff.2 fun hp => absurd hp hwne
        · intro h; exact absurd (mem_univ _) h
      · simp only [ite_eq_right_iff.2 (fun hp => absurd hp hi),
          ite_eq_right_iff.2 (fun hp => absurd hp hne)]
        exact ce.sum_activeWordProb () i ht0
    rw [prod_congr rfl hinner,
      ← prod_filter_mul_prod_filter_not (univ.erase i₀) (fun i : Fin 18 => i ∈ A)]
    have hflt : (univ.erase i₀).filter (fun i : Fin 18 => i ∈ A) = A := by
      ext i
      simp only [mem_filter, mem_erase, mem_univ, and_true]
      exact ⟨fun h => h.2, fun hiA => ⟨fun heq => hi₀ (heq ▸ hiA), hiA⟩⟩
    rw [hflt]
    have h1 : ∏ i ∈ A, (if i ∈ A then rulerSingletonProb k t else 1) =
        rulerSingletonProb k t ^ A.card := by
      calc ∏ i ∈ A, (if i ∈ A then rulerSingletonProb k t else 1)
          = ∏ _i ∈ A, rulerSingletonProb k t := prod_congr rfl fun i hi =>
              ite_eq_left_iff.2 fun hn => absurd hi hn
        _ = rulerSingletonProb k t ^ A.card := by simp
    have h2 : ∏ i ∈ (univ.erase i₀).filter (fun i : Fin 18 => i ∉ A),
        (if i ∈ A then rulerSingletonProb k t else 1) = 1 :=
      prod_eq_one fun i hi => ite_eq_right_iff.2 fun hp => absurd hp (mem_filter.1 hi).2
    rw [h1, h2, mul_one]
  rw [hcenter, hrest, mul_comm]

/-- Synchronization on two groups is simultaneous pinning on their union. -/
lemma groupSync_pair_iff {k : ℕ} {P Q : Fin 3} (hPQ : P ≠ Q)
    (W : Fin 18 → Finset (Fin k)) (cP cQ : Fin k) :
    (GroupSync W P cP ∧ GroupSync W Q cQ) ↔
      ∀ i ∈ (groupPorts P ∪ groupPorts Q).map port18Equiv.toEmbedding,
        W i = {if (port18Equiv.symm i).1 = P then cP else cQ} := by
  simp only [GroupSync, SyncOn, mem_map, Equiv.coe_toEmbedding, mem_union, mem_groupPorts]
  constructor
  · rintro ⟨hP, hQ⟩ i ⟨p, hpP | hpQ, rfl⟩
    · simp only [Equiv.symm_apply_apply, hpP, ↓reduceIte]
      exact hP p hpP
    · have hne : p.1 ≠ P := hpQ.symm ▸ hPQ.symm
      simp only [Equiv.symm_apply_apply, hne, ↓reduceIte]
      exact hQ p hpQ
  · intro h
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · have h1 := h (port18Equiv p) ⟨p, .inl hp, rfl⟩
      simpa only [Equiv.symm_apply_apply, hp, ↓reduceIte] using h1
    · have h1 := h (port18Equiv p) ⟨p, .inr hp, rfl⟩
      have hne : p.1 ≠ P := hp.symm ▸ hPQ.symm
      simpa only [Equiv.symm_apply_apply, hne, ↓reduceIte] using h1

/-- Count ordered name pairs of any prescribed comparison sign. -/
lemma card_rankSignZ_eq {k : ℕ} (hk : 0 < k) (r : ZMod 3) :
    ((univ.filter fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r).card : ℝ) =
      (k : ℝ) ^ 2 * pairWeightZ ((k : ℝ)⁻¹) r := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have h0 : (univ.filter fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 0).card = k := by
    have hbij : (univ.filter fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 0) =
        (univ : Finset (Fin k)).image (fun c => (c, c)) := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_univ, true_and, rankSignZ_eq_zero_iff, mem_image, Prod.mk.injEq]
      exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨c, h1, h2⟩ => h1.symm.trans h2⟩
    rw [hbij, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), card_univ,
      Fintype.card_fin]
  have h12 : (univ.filter fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 1).card =
      (univ.filter fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 2).card := by
    refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      have h1 : rankSignZ a b = 1 := (mem_filter.1 hp).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [rankSignZ_comm, h1]; decide
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      have := Prod.mk.inj h; exact Prod.ext this.2 this.1
    · intro ⟨a, b⟩ hp
      have h2 : rankSignZ a b = 2 := (mem_filter.1 hp).2
      refine ⟨(b, a), mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
      rw [rankSignZ_comm, h2]; decide
  have hsum : (univ.filter fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 0).card +
      (univ.filter fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 1).card +
      (univ.filter fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 2).card = k ^ 2 := by
    have hpart : ∑ u : ZMod 3,
        (univ.filter fun p : Fin k × Fin k => rankSignZ p.1 p.2 = u).card =
        (univ : Finset (Fin k × Fin k)).card := by
      rw [← card_biUnion]
      · congr 1; ext p; simp
      · intro u _ v _ huv
        exact disjoint_left.2 fun p hp1 hp2 =>
          huv ((mem_filter.1 hp1).2.symm.trans (mem_filter.1 hp2).2)
    have hZ3 : (univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [hZ3, sum_insert (by decide), sum_insert (by decide), sum_singleton,
      card_univ, Fintype.card_prod, Fintype.card_fin] at hpart
    linarith [sq k]
  have hhr : r = 0 ∨ r = 1 ∨ r = 2 := by
    fin_cases r
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  rcases hhr with rfl | rfl | rfl
  · simp only [pairWeightZ, ↓reduceIte, h0]
    field_simp [hk0]
  · simp only [pairWeightZ, show (1 : ZMod 3) ≠ 0 by decide, ↓reduceIte]
    have hnat : 2 * (univ.filter fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 1).card + k =
        k ^ 2 := by omega
    have hreal : 2 * ((univ.filter fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 1).card : ℝ) +
        (k : ℝ) = (k : ℝ) ^ 2 := by exact_mod_cast hnat
    have : (k : ℝ) ^ 2 * ((1 - (k : ℝ)⁻¹) / 2) = ((k : ℝ) ^ 2 - (k : ℝ)) / 2 := by
      field_simp [hk0]
    linarith
  · simp only [pairWeightZ, show (2 : ZMod 3) ≠ 0 by decide, ↓reduceIte, ← h12]
    have hnat : 2 * (univ.filter fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 1).card + k =
        k ^ 2 := by omega
    have hreal : 2 * ((univ.filter fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 1).card : ℝ) +
        (k : ℝ) = (k : ℝ) ^ 2 := by exact_mod_cast hnat
    have : (k : ℝ) ^ 2 * ((1 - (k : ℝ)⁻¹) / 2) = ((k : ℝ) ^ 2 - (k : ℝ)) / 2 := by
      field_simp [hk0]
    linarith

/-- On the unit interval the power map has Lipschitz constant its exponent. -/
lemma abs_pow_sub_pow_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (n : ℕ) : |x ^ n - y ^ n| ≤ (n : ℝ) * |x - y| := by
  simpa [mul_comm] using Finset.abs_prod_sub_prod_le_of_mem_Icc (univ : Finset (Fin n))
    (f := fun _ => x) (g := fun _ => y) (fun _ _ => ⟨hx0, hx1⟩) (fun _ _ => ⟨hy0, hy1⟩)

/-- A prescribed singleton has conditional probability in the unit interval. -/
lemma rulerSingletonProb_mem_Icc {k : ℕ} (hk : 0 < k) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) : rulerSingletonProb k t ∈ Set.Icc (0 : ℝ) 1 := by
  let ce := rulerContactExp k hk (0, false, 0) (0, true, 0) (fun _ : Unit => ⟨0, Nat.succ_pos k⟩)
    t ht0 ht1
  have heq := ruler_activeWordProb_singleton k hk (0, false, 0) (0, true, 0)
    (fun _ : Unit => ⟨0, Nat.succ_pos k⟩) ht0 ht1 0 ⟨0, hk⟩
  refine ⟨?_, ?_⟩
  · rw [← heq]; exact ce.activeWordProb_nonneg () 0 ht0.le _
  · rw [← heq]
    calc ce.activeWordProb () 0 {⟨0, hk⟩}
        ≤ ∑ w : Finset (Fin k), ce.activeWordProb () 0 w :=
          single_le_sum (f := fun w => ce.activeWordProb () 0 w)
            (fun w _ => ce.activeWordProb_nonneg () 0 ht0.le w) (mem_univ _)
      _ = 1 := ce.sum_activeWordProb () 0 ht0

/-- Split a name event into singletons and a multiple-hit remainder. -/
lemma sum_rulerWordProb_split_one {k : ℕ} {t : ℝ} (Ψ : Finset (Fin k) → Prop)
    [DecidablePred Ψ] :
    ∑ w : Finset (Fin k) with Ψ w, rulerWordProb k t w =
      rulerSingletonProb k t * ((univ.filter fun c : Fin k => Ψ {c}).card : ℝ) +
        ∑ w : Finset (Fin k) with Ψ w ∧ 2 ≤ w.card, rulerWordProb k t w := by
  rw [← sum_filter_add_sum_filter_not (univ.filter Ψ) (fun w : Finset (Fin k) => w.card = 1)]
  have h1 : ∑ w ∈ (univ.filter Ψ).filter (fun w : Finset (Fin k) => w.card = 1),
      rulerWordProb k t w =
      rulerSingletonProb k t * ((univ.filter fun c : Fin k => Ψ {c}).card : ℝ) := by
    have hbij : ∑ w ∈ (univ.filter Ψ).filter (fun w : Finset (Fin k) => w.card = 1),
        rulerWordProb k t w =
        ∑ c ∈ univ.filter (fun c : Fin k => Ψ {c}), rulerSingletonProb k t := by
      refine (Finset.sum_nbij (fun c : Fin k => ({c} : Finset (Fin k))) ?_ ?_ ?_ ?_).symm
      · intro c hc
        simp only [mem_filter, mem_univ, true_and] at hc ⊢
        exact ⟨hc, card_singleton c⟩
      · intro c₁ _ c₂ _ h
        exact singleton_injective h
      · intro w hw
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hw
        obtain ⟨c, rfl⟩ := card_eq_one.1 hw.2
        exact ⟨c, mem_coe.2 (mem_filter.2 ⟨mem_univ _, hw.1⟩), rfl⟩
      · intro c _
        exact (rulerWordProb_singleton c).symm
    rw [hbij, sum_const, nsmul_eq_mul, mul_comm]
  have h2 : ∑ w ∈ (univ.filter Ψ).filter (fun w : Finset (Fin k) => w.card ≠ 1),
      rulerWordProb k t w =
      ∑ w : Finset (Fin k) with Ψ w ∧ 2 ≤ w.card, rulerWordProb k t w := by
    rw [← sum_filter_add_sum_filter_not
      ((univ.filter Ψ).filter (fun w : Finset (Fin k) => w.card ≠ 1))
      (fun w : Finset (Fin k) => 2 ≤ w.card)]
    have hge : ((univ.filter Ψ).filter (fun w : Finset (Fin k) => w.card ≠ 1)).filter
        (fun w => 2 ≤ w.card) = univ.filter (fun w : Finset (Fin k) => Ψ w ∧ 2 ≤ w.card) := by
      ext w
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨⟨hΨ, _⟩, h2⟩ => ⟨hΨ, h2⟩, fun ⟨hΨ, h2⟩ => ⟨⟨hΨ, by omega⟩, h2⟩⟩
    have hlt : ∑ w ∈ ((univ.filter Ψ).filter (fun w : Finset (Fin k) => w.card ≠ 1)).filter
        (fun w => ¬2 ≤ w.card), rulerWordProb k t w = 0 := by
      refine sum_eq_zero fun w hw => ?_
      simp only [mem_filter, mem_univ, true_and] at hw
      have hempty : w = ∅ := card_eq_zero.1 (by omega)
      subst hempty
      unfold rulerWordProb
      exact ite_eq_right_iff.2 fun h => absurd h not_nonempty_empty
    rw [hge, hlt, add_zero]
  rw [h1, h2]

/-- Separate the two-name contribution from larger words. -/
lemma sum_rulerWordProb_split_two {k : ℕ} {t : ℝ} (Ψ : Finset (Fin k) → Prop)
    [DecidablePred Ψ] (hno1 : ∀ c : Fin k, ¬Ψ {c}) :
    ∑ w : Finset (Fin k) with Ψ w, rulerWordProb k t w =
      rulerPairProb k t *
        ((univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧ Ψ {p.1, p.2}).card : ℝ) +
        ∑ w : Finset (Fin k) with Ψ w ∧ 3 ≤ w.card, rulerWordProb k t w := by
  rw [← sum_filter_add_sum_filter_not (univ.filter Ψ) (fun w : Finset (Fin k) => w.card = 2)]
  have h1 : ∑ w ∈ (univ.filter Ψ).filter (fun w : Finset (Fin k) => w.card = 2),
      rulerWordProb k t w =
      rulerPairProb k t *
        ((univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧ Ψ {p.1, p.2}).card : ℝ) := by
    have hbij : ∑ w ∈ (univ.filter Ψ).filter (fun w : Finset (Fin k) => w.card = 2),
        rulerWordProb k t w =
        ∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 < p.2 ∧ Ψ {p.1, p.2}),
          rulerPairProb k t := by
      refine (Finset.sum_nbij (fun p : Fin k × Fin k => ({p.1, p.2} : Finset (Fin k)))
        ?_ ?_ ?_ ?_).symm
      · intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp ⊢
        exact ⟨hp.2, card_pair (ne_of_lt hp.1)⟩
      · intro p₁ hp₁ p₂ hp₂ h
        dsimp only at h
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hp₁ hp₂
        have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin k)) := h ▸ mem_insert_self _ _
        have hm2 : p₂.1 ∈ ({p₁.1, p₁.2} : Finset (Fin k)) := h.symm ▸ mem_insert_self _ _
        simp only [mem_insert, mem_singleton] at hm1 hm2
        have hfst : p₁.1 = p₂.1 := by
          rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
          · exact h1
          · exact h1
          · exact h2.symm
          · exact absurd (h1 ▸ h2 ▸ hp₁.1) (lt_asymm hp₂.1)
        have hm3 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin k)) :=
          h ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hm3
        have hsnd : p₁.2 = p₂.2 := by
          rcases hm3 with h3 | h3
          · exact absurd (hfst.symm ▸ h3) (ne_of_gt hp₁.1)
          · exact h3
        exact Prod.ext hfst hsnd
      · intro w hw
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hw
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hw.2
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), mem_coe.2 (mem_filter.2 ⟨mem_univ _, hlt, hw.1⟩), rfl⟩
        · refine ⟨(b, a), mem_coe.2 (mem_filter.2 ⟨mem_univ _, hgt, ?_⟩), pair_comm b a⟩
          rw [pair_comm b a]; exact hw.1
      · intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp
        exact (rulerWordProb_pair (ne_of_lt hp.1)).symm
    rw [hbij, sum_const, nsmul_eq_mul, mul_comm]
  have h2 : ∑ w ∈ (univ.filter Ψ).filter (fun w : Finset (Fin k) => w.card ≠ 2),
      rulerWordProb k t w =
      ∑ w : Finset (Fin k) with Ψ w ∧ 3 ≤ w.card, rulerWordProb k t w := by
    rw [← sum_filter_add_sum_filter_not
      ((univ.filter Ψ).filter (fun w : Finset (Fin k) => w.card ≠ 2))
      (fun w : Finset (Fin k) => 3 ≤ w.card)]
    have hge : ((univ.filter Ψ).filter (fun w : Finset (Fin k) => w.card ≠ 2)).filter
        (fun w => 3 ≤ w.card) = univ.filter (fun w : Finset (Fin k) => Ψ w ∧ 3 ≤ w.card) := by
      ext w
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨⟨hΨ, _⟩, h3⟩ => ⟨hΨ, h3⟩, fun ⟨hΨ, h3⟩ => ⟨⟨hΨ, by omega⟩, h3⟩⟩
    have hlt : ∑ w ∈ ((univ.filter Ψ).filter (fun w : Finset (Fin k) => w.card ≠ 2)).filter
        (fun w => ¬3 ≤ w.card), rulerWordProb k t w = 0 := by
      refine sum_eq_zero fun w hw => ?_
      simp only [mem_filter, mem_univ, true_and] at hw
      have h01 : w.card = 0 ∨ w.card = 1 := by omega
      rcases h01 with h0 | h1
      · have hempty : w = ∅ := card_eq_zero.1 h0
        subst hempty
        unfold rulerWordProb
        exact ite_eq_right_iff.2 fun h => absurd h not_nonempty_empty
      · obtain ⟨c, rfl⟩ := card_eq_one.1 h1
        exact absurd hw.1.1 (hno1 c)
    rw [hge, hlt, add_zero]
  rw [h1, h2]

end Percolation.SiteRuler
