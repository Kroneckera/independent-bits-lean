/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Ruler.Realize.Pinning
public import Percolation.Undecidability.Ruler.Realize.ReportCuts

/-!
# Exact readings in the ordered-name network

See `GUIDE.md` §10. Sum over common names to evaluate display and agreement probabilities.
Inclusion-exclusion gives the report brackets. A single marginal formula evaluates both
threshold outputs.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteRuler

open SiteRegister

/-! ### Exact closed-form formulas for cuts and brackets -/

/-- The display probability counts the possible common names. -/
lemma ruler_cutProb_displayCut (k : ℕ) (hk : 0 < k) {L : Type} {x₀ y₀ : Port18}
    (hxy : x₀ ≠ y₀) (hg : x₀.1 = y₀.1) (thresh : L → Fin (k + 1))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (P : Fin 3) :
    cutProb (rulerContactExp k hk x₀ y₀ thresh t ht0 ht1) (displayCut P) =
      (k : ℝ) * rulerSingletonProb k t ^ 6 := by
  classical
  let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
  rw [ruler_cutProb_eq_sum k hk hxy hg thresh ht0 ht1]
  let A : Finset (Fin 18) := (groupPorts P).map port18Equiv.toEmbedding
  have hAcard : A.card = 6 := by rw [card_map, card_groupPorts]
  have hind : ∀ W : Fin 18 → Finset (Fin k), (∀ i, (W i).Nonempty) →
      (if directCutHolds W (displayCut P) then (1 : ℝ) else 0) =
        ∑ c : Fin k, if ∀ i ∈ A, W i = {c} then 1 else 0 := by
    intro W hall
    have hsync_iff : ∀ c : Fin k, GroupSync W P c ↔ ∀ i ∈ A, W i = {c} := fun c => by
      simp only [GroupSync, SyncOn, A, mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun h i ⟨p, hp, heq⟩ => heq ▸ h p hp, fun h p hp => h _ ⟨p, hp, rfl⟩⟩
    by_cases hd : directCutHolds W (displayCut P)
    · rw [ite_eq_left_iff.2 (fun hn => absurd hd hn)]
      obtain ⟨c, hc⟩ := (directCutHolds_displayCut_iff hall P).1 hd
      rw [sum_eq_single c]
      · exact (ite_eq_left_iff.2 fun hn => absurd ((hsync_iff c).1 hc) hn).symm
      · intro c' _ hne
        exact ite_eq_right_iff.2 fun h' => absurd (hc.unique ((hsync_iff c').2 h')) hne.symm
      · intro h; exact absurd (mem_univ _) h
    · rw [ite_eq_right_iff.2 (fun hp => absurd hp hd)]
      refine (sum_eq_zero fun c _ => ite_eq_right_iff.2 fun h => absurd ?_ hd).symm
      exact (directCutHolds_displayCut_iff hall P).2 ⟨c, (hsync_iff c).2 h⟩
  calc ∑ W : Fin 18 → Finset (Fin k) with (∀ i, (W i).Nonempty),
        (∏ i, ce.activeWordProb () i (W i)) *
          (if directCutHolds W (displayCut P) then 1 else 0)
      = ∑ W : Fin 18 → Finset (Fin k) with (∀ i, (W i).Nonempty),
          ∑ c : Fin k, (∏ i, ce.activeWordProb () i (W i)) *
            (if ∀ i ∈ A, W i = {c} then 1 else 0) := by
        refine sum_congr rfl fun W hW => ?_
        rw [hind W (mem_filter.1 hW).2, mul_sum]
    _ = ∑ c : Fin k, ∑ W : Fin 18 → Finset (Fin k) with (∀ i, (W i).Nonempty),
          (∏ i, ce.activeWordProb () i (W i)) * (if ∀ i ∈ A, W i = {c} then 1 else 0) :=
        sum_comm
    _ = ∑ _c : Fin k, rulerSingletonProb k t ^ A.card :=
        sum_congr rfl fun c _ => ruler_sum_pinned k hk x₀ y₀ thresh ht0 ht1 A (fun _ => c)
    _ = (k : ℝ) * rulerSingletonProb k t ^ 6 := by simp [hAcard]

/-- Two displays contribute independent choices of a name in each group. -/
lemma ruler_cutProb_twoGroupDisplayCut (k : ℕ) (hk : 0 < k) {L : Type} {x₀ y₀ : Port18}
    (hxy : x₀ ≠ y₀) (hg : x₀.1 = y₀.1) (thresh : L → Fin (k + 1))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {P Q : Fin 3} (hPQ : P < Q) :
    cutProb (rulerContactExp k hk x₀ y₀ thresh t ht0 ht1) (twoGroupDisplayCut P Q) =
      (k : ℝ) ^ 2 * rulerSingletonProb k t ^ 12 := by
  classical
  let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
  have hnePQ : P ≠ Q := ne_of_lt hPQ
  rw [ruler_cutProb_eq_sum k hk hxy hg thresh ht0 ht1]
  let A : Finset (Fin 18) := (groupPorts P ∪ groupPorts Q).map port18Equiv.toEmbedding
  have hdisj : Disjoint (groupPorts P) (groupPorts Q) :=
    disjoint_left.2 fun p hp hq => hnePQ ((mem_groupPorts.1 hp).symm.trans (mem_groupPorts.1 hq))
  have hAcard : A.card = 12 := by
    rw [card_map, card_union_of_disjoint hdisj, card_groupPorts, card_groupPorts]
  let cf (cP cQ : Fin k) : Fin 18 → Fin k :=
    fun i => if (port18Equiv.symm i).1 = P then cP else cQ
  have hind : ∀ W : Fin 18 → Finset (Fin k), (∀ i, (W i).Nonempty) →
      (if directCutHolds W (twoGroupDisplayCut P Q) then (1 : ℝ) else 0) =
        ∑ pq : Fin k × Fin k, if ∀ i ∈ A, W i = {cf pq.1 pq.2 i} then 1 else 0 := by
    intro W hall
    by_cases hd : directCutHolds W (twoGroupDisplayCut P Q)
    · rw [ite_eq_left_iff.2 (fun hn => absurd hd hn)]
      obtain ⟨⟨cP, hP⟩, ⟨cQ, hQ⟩⟩ := (directCutHolds_twoGroupDisplayCut_iff hall hnePQ).1 hd
      rw [sum_eq_single (cP, cQ)]
      · exact (ite_eq_left_iff.2 fun hn =>
          absurd ((groupSync_pair_iff hnePQ W cP cQ).1 ⟨hP, hQ⟩) hn).symm
      · intro ⟨cP', cQ'⟩ _ hne
        refine ite_eq_right_iff.2 fun h' => absurd ?_ hne
        obtain ⟨hP', hQ'⟩ := (groupSync_pair_iff hnePQ W cP' cQ').2 h'
        exact Prod.ext (hP'.unique hP) (hQ'.unique hQ)
      · intro h; exact absurd (mem_univ _) h
    · rw [ite_eq_right_iff.2 (fun hp => absurd hp hd)]
      refine (sum_eq_zero fun ⟨cP, cQ⟩ _ => ite_eq_right_iff.2 fun h => absurd ?_ hd).symm
      obtain ⟨hP, hQ⟩ := (groupSync_pair_iff hnePQ W cP cQ).2 h
      exact (directCutHolds_twoGroupDisplayCut_iff hall hnePQ).2 ⟨⟨cP, hP⟩, ⟨cQ, hQ⟩⟩
  calc ∑ W : Fin 18 → Finset (Fin k) with (∀ i, (W i).Nonempty),
        (∏ i, ce.activeWordProb () i (W i)) *
          (if directCutHolds W (twoGroupDisplayCut P Q) then 1 else 0)
      = ∑ W : Fin 18 → Finset (Fin k) with (∀ i, (W i).Nonempty),
          ∑ pq : Fin k × Fin k, (∏ i, ce.activeWordProb () i (W i)) *
            (if ∀ i ∈ A, W i = {cf pq.1 pq.2 i} then 1 else 0) := by
        refine sum_congr rfl fun W hW => ?_
        rw [hind W (mem_filter.1 hW).2, mul_sum]
    _ = ∑ pq : Fin k × Fin k, ∑ W : Fin 18 → Finset (Fin k) with (∀ i, (W i).Nonempty),
          (∏ i, ce.activeWordProb () i (W i)) *
            (if ∀ i ∈ A, W i = {cf pq.1 pq.2 i} then 1 else 0) := sum_comm
    _ = ∑ _pq : Fin k × Fin k, rulerSingletonProb k t ^ A.card :=
        sum_congr rfl fun pq _ => ruler_sum_pinned k hk x₀ y₀ thresh ht0 ht1 A (cf pq.1 pq.2)
    _ = (k : ℝ) ^ 2 * rulerSingletonProb k t ^ 12 := by
        simp [hAcard, Fintype.card_prod, sq]

/-- A tree reading counts ordered pairs of a given comparison sign. -/
lemma ruler_cutMr_eq (k : ℕ) (hk : 0 < k) {L : Type} {x₀ y₀ : Port18}
    (hxy : x₀ ≠ y₀) (hg : x₀.1 = y₀.1) (thresh : L → Fin (k + 1))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {P Q : Fin 3} (hPQ : P < Q) (r : ZMod 3) :
    cutMr (cutProb (rulerContactExp k hk x₀ y₀ thresh t ht0 ht1)) P Q r =
      (k : ℝ) ^ 2 * rulerSingletonProb k t ^ 12 * pairWeightZ ((k : ℝ)⁻¹) r := by
  classical
  let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
  have hnePQ : P ≠ Q := ne_of_lt hPQ
  unfold cutMr
  rw [ruler_cutProb_eq_sum k hk hxy hg thresh ht0 ht1]
  let A : Finset (Fin 18) := (groupPorts P ∪ groupPorts Q).map port18Equiv.toEmbedding
  have hdisj : Disjoint (groupPorts P) (groupPorts Q) :=
    disjoint_left.2 fun p hp hq => hnePQ ((mem_groupPorts.1 hp).symm.trans (mem_groupPorts.1 hq))
  have hAcard : A.card = 12 := by
    rw [card_map, card_union_of_disjoint hdisj, card_groupPorts, card_groupPorts]
  let cf (cP cQ : Fin k) : Fin 18 → Fin k :=
    fun i => if (port18Equiv.symm i).1 = P then cP else cQ
  have hind : ∀ W : Fin 18 → Finset (Fin k), (∀ i, (W i).Nonempty) →
      (if directCutHolds W (treeEdgeCut P Q (fixedTreeEdge P) r) then (1 : ℝ) else 0) =
        ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r),
          if ∀ i ∈ A, W i = {cf pq.1 pq.2 i} then 1 else 0 := by
    intro W hall
    by_cases hd : directCutHolds W (treeEdgeCut P Q (fixedTreeEdge P) r)
    · rw [ite_eq_left_iff.2 (fun hn => absurd hd hn)]
      obtain ⟨cP, cQ, hP, hQ, hr⟩ :=
        (directCutHolds_treeEdgeCut_iff hall hPQ (fixedTreeEdge_mem P) r).1 hd
      rw [sum_eq_single (cP, cQ)]
      · exact (ite_eq_left_iff.2 fun hn =>
          absurd ((groupSync_pair_iff hnePQ W cP cQ).1 ⟨hP, hQ⟩) hn).symm
      · intro ⟨cP', cQ'⟩ _ hne
        refine ite_eq_right_iff.2 fun h' => absurd ?_ hne
        obtain ⟨hP', hQ'⟩ := (groupSync_pair_iff hnePQ W cP' cQ').2 h'
        exact Prod.ext (hP'.unique hP) (hQ'.unique hQ)
      · intro h; exact absurd (mem_filter.2 ⟨mem_univ (cP, cQ), hr⟩) h
    · rw [ite_eq_right_iff.2 (fun hp => absurd hp hd)]
      refine (sum_eq_zero fun ⟨cP, cQ⟩ hpq => ite_eq_right_iff.2 fun h => absurd ?_ hd).symm
      obtain ⟨hP, hQ⟩ := (groupSync_pair_iff hnePQ W cP cQ).2 h
      exact (directCutHolds_treeEdgeCut_iff hall hPQ (fixedTreeEdge_mem P) r).2
        ⟨cP, cQ, hP, hQ, (mem_filter.1 hpq).2⟩
  calc ∑ W : Fin 18 → Finset (Fin k) with (∀ i, (W i).Nonempty),
        (∏ i, ce.activeWordProb () i (W i)) *
          (if directCutHolds W (treeEdgeCut P Q (fixedTreeEdge P) r) then 1 else 0)
      = ∑ W : Fin 18 → Finset (Fin k) with (∀ i, (W i).Nonempty),
          ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r),
            (∏ i, ce.activeWordProb () i (W i)) *
              (if ∀ i ∈ A, W i = {cf pq.1 pq.2 i} then 1 else 0) := by
        refine sum_congr rfl fun W hW => ?_
        rw [hind W (mem_filter.1 hW).2, mul_sum]
    _ = ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r),
          ∑ W : Fin 18 → Finset (Fin k) with (∀ i, (W i).Nonempty),
            (∏ i, ce.activeWordProb () i (W i)) *
              (if ∀ i ∈ A, W i = {cf pq.1 pq.2 i} then 1 else 0) := sum_comm
    _ = ∑ _pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r),
          rulerSingletonProb k t ^ A.card :=
        sum_congr rfl fun pq _ => ruler_sum_pinned k hk x₀ y₀ thresh ht0 ht1 A (cf pq.1 pq.2)
    _ = ((univ.filter fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r).card : ℝ) *
          rulerSingletonProb k t ^ 12 := by
        rw [sum_const, nsmul_eq_mul, hAcard]
    _ = (k : ℝ) ^ 2 * rulerSingletonProb k t ^ 12 * pairWeightZ ((k : ℝ)⁻¹) r := by
        rw [card_rankSignZ_eq hk r]; ring

/-- The all-port display has one common name. -/
lemma ruler_cutProb_fullAgreeCut (k : ℕ) (hk : 0 < k) {L : Type} {x₀ y₀ : Port18}
    (hxy : x₀ ≠ y₀) (hg : x₀.1 = y₀.1) (thresh : L → Fin (k + 1))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    cutProb (rulerContactExp k hk x₀ y₀ thresh t ht0 ht1) fullAgreeCut =
      (k : ℝ) * rulerSingletonProb k t ^ 18 := by
  classical
  let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
  rw [ruler_cutProb_eq_sum k hk hxy hg thresh ht0 ht1]
  have hind : ∀ W : Fin 18 → Finset (Fin k), (∀ i, (W i).Nonempty) →
      (if directCutHolds W fullAgreeCut then (1 : ℝ) else 0) =
        ∑ c : Fin k, if ∀ i ∈ (univ : Finset (Fin 18)), W i = {c} then 1 else 0 := by
    intro W hall
    have hall_iff : ∀ c : Fin k, (∀ p : Port18, W (port18Equiv p) = {c}) ↔
        (∀ i ∈ (univ : Finset (Fin 18)), W i = {c}) := fun c =>
      ⟨fun h i _ => by simpa using h (port18Equiv.symm i), fun h p => h _ (mem_univ _)⟩
    by_cases hd : directCutHolds W fullAgreeCut
    · rw [ite_eq_left_iff.2 (fun hn => absurd hd hn)]
      obtain ⟨c, hc⟩ := (directCutHolds_fullAgreeCut_iff hall).1 hd
      rw [sum_eq_single c]
      · exact (ite_eq_left_iff.2 fun hn => absurd ((hall_iff c).1 hc) hn).symm
      · intro c' _ hne
        refine ite_eq_right_iff.2 fun h' => absurd ?_ hne.symm
        have eq1 := hc (0, false, 0)
        have eq2 := (hall_iff c').2 h' (0, false, 0)
        exact singleton_injective (eq1.symm.trans eq2)
      · intro h; exact absurd (mem_univ _) h
    · rw [ite_eq_right_iff.2 (fun hp => absurd hp hd)]
      refine (sum_eq_zero fun c _ => ite_eq_right_iff.2 fun h => absurd ?_ hd).symm
      exact (directCutHolds_fullAgreeCut_iff hall).2 ⟨c, (hall_iff c).2 h⟩
  calc ∑ W : Fin 18 → Finset (Fin k) with (∀ i, (W i).Nonempty),
        (∏ i, ce.activeWordProb () i (W i)) *
          (if directCutHolds W fullAgreeCut then 1 else 0)
      = ∑ W : Fin 18 → Finset (Fin k) with (∀ i, (W i).Nonempty),
          ∑ c : Fin k, (∏ i, ce.activeWordProb () i (W i)) *
            (if ∀ i ∈ (univ : Finset (Fin 18)), W i = {c} then 1 else 0) := by
        refine sum_congr rfl fun W hW => ?_
        rw [hind W (mem_filter.1 hW).2, mul_sum]
    _ = ∑ c : Fin k, ∑ W : Fin 18 → Finset (Fin k) with (∀ i, (W i).Nonempty),
          (∏ i, ce.activeWordProb () i (W i)) *
            (if ∀ i ∈ (univ : Finset (Fin 18)), W i = {c} then 1 else 0) := sum_comm
    _ = ∑ _c : Fin k, rulerSingletonProb k t ^ (univ : Finset (Fin 18)).card :=
        sum_congr rfl fun c _ => ruler_sum_pinned k hk x₀ y₀ thresh ht0 ht1 univ (fun _ => c)
    _ = (k : ℝ) * rulerSingletonProb k t ^ 18 := by simp

/-- Subtracting a one-opponent cut counts the selected reports. -/
lemma ruler_oneOpp_sub_eq (k : ℕ) (hk : 0 < k) {L : Type} {x₀ y₀ : Port18}
    (hxy : x₀ ≠ y₀) (hg : x₀.1 = y₀.1) (thresh : L → Fin (k + 1))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {x : Port18} {P : Fin 3} (hP : P ≠ x.1)
    {S : Finset (ZMod 3)} (hSne : S.Nonempty) :
    let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
    cutProb ce (displayCut P) - cutProb ce (oneOppCut x P S) =
      rulerSingletonProb k t ^ 6 * ∑ cP : Fin k,
        ∑ w : Finset (Fin k) with (∃ c ∈ w, rankSignZ c cP ∈ S),
          rulerWordProb k t w := by
  classical
  dsimp only
  let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
  rw [ruler_cutProb_eq_sum k hk hxy hg thresh ht0 ht1 (displayCut P),
    ruler_cutProb_eq_sum k hk hxy hg thresh ht0 ht1 (oneOppCut x P S), ← sum_sub_distrib]
  let A : Finset (Fin 18) := (groupPorts P).map port18Equiv.toEmbedding
  have hAcard : A.card = 6 := by rw [card_map, card_groupPorts]
  have hxA : port18Equiv x ∉ A := by
    simp only [A, mem_map, Equiv.coe_toEmbedding, mem_groupPorts]
    rintro ⟨p, hp, heq⟩
    exact hP (hp.symm.trans (congrArg Prod.fst (port18Equiv.injective heq)))
  have hsync_iff : ∀ W (cP : Fin k), GroupSync W P cP ↔ ∀ i ∈ A, W i = {cP} := fun W cP => by
    simp only [GroupSync, SyncOn, A, mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun h i ⟨p, hp, heq⟩ => heq ▸ h p hp, fun h p hp => h _ ⟨p, hp, rfl⟩⟩
  let f (cP : Fin k) (w : Finset (Fin k)) : ℝ :=
    if ∃ c ∈ w, rankSignZ c cP ∈ S then 1 else 0
  have hind : ∀ W : Fin 18 → Finset (Fin k), (∀ i, (W i).Nonempty) →
      (if directCutHolds W (displayCut P) then (1 : ℝ) else 0) -
        (if directCutHolds W (oneOppCut x P S) then 1 else 0) =
        ∑ cP : Fin k,
          (if ∀ i ∈ A, W i = {cP} then (1 : ℝ) else 0) * f cP (W (port18Equiv x)) := by
    intro W hall
    by_cases hd : directCutHolds W (displayCut P)
    · rw [ite_eq_left_iff.2 (fun hn => absurd hd hn)]
      obtain ⟨cP, hcP⟩ := (directCutHolds_displayCut_iff hall P).1 hd
      by_cases hhit : ∃ c ∈ W (port18Equiv x), rankSignZ c cP ∈ S
      · have hnot1 : ¬directCutHolds W (oneOppCut x P S) := by
          intro h1
          obtain ⟨cP', hcP', hmiss⟩ := (directCutHolds_oneOppCut_iff hall hP hSne).1 h1
          obtain ⟨c, hcW, hS⟩ := hhit
          exact hmiss c hcW (hcP'.unique hcP ▸ hS)
        rw [ite_eq_right_iff.2 (fun hp => absurd hp hnot1), sub_zero, sum_eq_single cP]
        · dsimp only [f]
          rw [ite_eq_left_iff.2 (fun hn => absurd ((hsync_iff W cP).1 hcP) hn),
            ite_eq_left_iff.2 (fun hn => absurd hhit hn), mul_one]
        · intro c' _ hne
          rw [ite_eq_right_iff.2 (fun h => absurd (hcP.unique ((hsync_iff W c').2 h)) hne.symm),
            zero_mul]
        · intro h; exact absurd (mem_univ _) h
      · have h1 : directCutHolds W (oneOppCut x P S) :=
          (directCutHolds_oneOppCut_iff hall hP hSne).2 ⟨cP, hcP, fun c hcW hS => hhit ⟨c, hcW, hS⟩⟩
        rw [ite_eq_left_iff.2 (fun hn => absurd h1 hn), sub_self]
        refine (sum_eq_zero fun c' _ => ?_).symm
        by_cases hA : ∀ i ∈ A, W i = {c'}
        · have heq := hcP.unique ((hsync_iff W c').2 hA)
          dsimp only [f]
          rw [← heq, ite_eq_right_iff.2 (fun hp => absurd hp hhit), mul_zero]
        · rw [ite_eq_right_iff.2 (fun hp => absurd hp hA), zero_mul]
    · have hnot1 : ¬directCutHolds W (oneOppCut x P S) := by
        intro h1
        obtain ⟨cP, hcP, _⟩ := (directCutHolds_oneOppCut_iff hall hP hSne).1 h1
        exact hd ((directCutHolds_displayCut_iff hall P).2 ⟨cP, hcP⟩)
      rw [ite_eq_right_iff.2 (fun hp => absurd hp hd),
        ite_eq_right_iff.2 (fun hp => absurd hp hnot1), sub_self]
      refine (sum_eq_zero fun c' _ => ?_).symm
      rw [ite_eq_right_iff.2 (fun h => absurd ((directCutHolds_displayCut_iff hall P).2
        ⟨c', (hsync_iff W c').2 h⟩) hd), zero_mul]
  calc ∑ W : Fin 18 → Finset (Fin k) with (∀ i, (W i).Nonempty),
        ((∏ i, ce.activeWordProb () i (W i)) *
            (if directCutHolds W (displayCut P) then 1 else 0) -
          (∏ i, ce.activeWordProb () i (W i)) *
            (if directCutHolds W (oneOppCut x P S) then 1 else 0))
      = ∑ W : Fin 18 → Finset (Fin k) with (∀ i, (W i).Nonempty),
          ∑ cP : Fin k, (∏ i, ce.activeWordProb () i (W i)) *
            ((if ∀ i ∈ A, W i = {cP} then (1 : ℝ) else 0) * f cP (W (port18Equiv x))) := by
        refine sum_congr rfl fun W hW => ?_
        rw [← mul_sub, hind W (mem_filter.1 hW).2, mul_sum]
    _ = ∑ cP : Fin k, ∑ W : Fin 18 → Finset (Fin k) with (∀ i, (W i).Nonempty),
          (∏ i, ce.activeWordProb () i (W i)) *
            ((if ∀ i ∈ A, W i = {cP} then (1 : ℝ) else 0) * f cP (W (port18Equiv x))) := sum_comm
    _ = ∑ cP : Fin k, rulerSingletonProb k t ^ A.card *
          ∑ w : Finset (Fin k), ce.activeWordProb () (port18Equiv x) w * f cP w :=
        sum_congr rfl fun cP _ =>
          ruler_sum_pinned_center k hk x₀ y₀ thresh ht0 ht1 A (port18Equiv x) hxA
            (fun _ => cP) (f cP)
    _ = rulerSingletonProb k t ^ 6 * ∑ cP : Fin k,
          ∑ w : Finset (Fin k) with (∃ c ∈ w, rankSignZ c cP ∈ S),
            rulerWordProb k t w := by
        rw [hAcard, mul_sum]
        refine sum_congr rfl fun cP _ => congrArg _ ?_
        rw [sum_filter]
        refine sum_congr rfl fun w _ => ?_
        have hw := ruler_activeWordProb_eq_wordProb k hk x₀ y₀ thresh ht0 ht1 (port18Equiv x) w
        change ce.activeWordProb () (port18Equiv x) w * f cP w = _
        rw [hw]
        dsimp only [f]; split_ifs <;> ring

private lemma ruler_cutKr_eq (k : ℕ) (hk : 0 < k) {L : Type} {x₀ y₀ : Port18}
    (hxy : x₀ ≠ y₀) (hg : x₀.1 = y₀.1) (thresh : L → Fin (k + 1))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (x : Port18) (r : ZMod 3)
    {S T : Finset (ZMod 3)} (hS : S ≠ univ) (hT : T ≠ univ) :
    let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
    cutKr (cutProb ce) x r S T =
      rulerSingletonProb k t ^ 12 *
        ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r),
          ∑ w : Finset (Fin k) with
            (∀ c ∈ w, rankSignZ c pq.1 ∉ S) ∧ (∀ c ∈ w, rankSignZ c pq.2 ∉ T),
            rulerWordProb k t w := by
  classical
  dsimp only
  let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
  set P := (opponents x.1).1
  set Q := (opponents x.1).2
  obtain ⟨hPQ, hxP, hxQ⟩ := opponents_spec x.1
  have hnePQ : P ≠ Q := ne_of_lt hPQ
  let A : Finset (Fin 18) := (groupPorts P ∪ groupPorts Q).map port18Equiv.toEmbedding
  have hdisj : Disjoint (groupPorts P) (groupPorts Q) :=
    disjoint_left.2 fun p hp hq => hnePQ ((mem_groupPorts.1 hp).symm.trans (mem_groupPorts.1 hq))
  have hAcard : A.card = 12 := by
    rw [card_map, card_union_of_disjoint hdisj, card_groupPorts, card_groupPorts]
  have hxA : port18Equiv x ∉ A := by
    simp only [A, mem_map, Equiv.coe_toEmbedding, mem_union, mem_groupPorts]
    rintro ⟨p, hp | hp, heq⟩
    · exact hxP ((congrArg Prod.fst (port18Equiv.injective heq)).symm.trans hp)
    · exact hxQ ((congrArg Prod.fst (port18Equiv.injective heq)).symm.trans hp)
  let cf (cP cQ : Fin k) : Fin 18 → Fin k :=
    fun i => if (port18Equiv.symm i).1 = P then cP else cQ
  by_cases hempty : S = ∅ ∧ T = ∅
  · rcases hempty with ⟨rfl, rfl⟩
    unfold cutKr
    rw [ite_eq_left_iff.2 (fun hn => absurd ⟨rfl, rfl⟩ hn)]
    rw [ruler_cutMr_eq k hk hxy hg thresh ht0 ht1 hPQ r]
    have hinner : ∀ pq : Fin k × Fin k,
        ∑ w : Finset (Fin k) with
          (∀ c ∈ w, rankSignZ c pq.1 ∉ (∅ : Finset (ZMod 3))) ∧
          (∀ c ∈ w, rankSignZ c pq.2 ∉ (∅ : Finset (ZMod 3))), rulerWordProb k t w = 1 := by
      intro pq
      have hflt : univ.filter (fun w : Finset (Fin k) =>
          (∀ c ∈ w, rankSignZ c pq.1 ∉ (∅ : Finset (ZMod 3))) ∧
          (∀ c ∈ w, rankSignZ c pq.2 ∉ (∅ : Finset (ZMod 3)))) = univ := by ext w; simp
      rw [hflt]
      have hsum : ∑ w : Finset (Fin k), rulerWordProb k t w =
          ∑ w : Finset (Fin k), ce.activeWordProb () (port18Equiv x) w :=
        sum_congr rfl fun w _ => (ruler_activeWordProb_eq_wordProb ..).symm
      rw [hsum]
      exact ce.sum_activeWordProb () (port18Equiv x) ht0
    simp_rw [hinner, sum_const, nsmul_eq_mul, mul_one, card_rankSignZ_eq hk r]
    ring
  · have hST : S.Nonempty ∨ T.Nonempty := by
      by_contra h
      push Not at h
      exact hempty h
    unfold cutKr
    rw [ite_eq_right_iff.2 (fun hp => absurd hp hempty)]
    rw [ruler_cutProb_eq_sum k hk hxy hg thresh ht0 ht1]
    let f (pq : Fin k × Fin k) (w : Finset (Fin k)) : ℝ :=
      if (∀ c ∈ w, rankSignZ c pq.1 ∉ S) ∧ (∀ c ∈ w, rankSignZ c pq.2 ∉ T) then 1 else 0
    have hind : ∀ W : Fin 18 → Finset (Fin k), (∀ i, (W i).Nonempty) →
        (if directCutHolds W (twoOppCut x r S T) then (1 : ℝ) else 0) =
          ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r),
            (if ∀ i ∈ A, W i = {cf pq.1 pq.2 i} then (1 : ℝ) else 0) *
              f pq (W (port18Equiv x)) := by
      intro W hall
      by_cases hd : directCutHolds W (twoOppCut x r S T)
      · rw [ite_eq_left_iff.2 (fun hn => absurd hd hn)]
        obtain ⟨cP, cQ, hP, hQ, hr, hmP, hmQ⟩ :=
          (directCutHolds_twoOppCut_iff hall x r hS hT hST).1 hd
        rw [sum_eq_single (cP, cQ)]
        · dsimp only [f]
          rw [ite_eq_left_iff.2 (fun hn =>
              absurd ((groupSync_pair_iff hnePQ W cP cQ).1 ⟨hP, hQ⟩) hn),
            ite_eq_left_iff.2 (fun hn => absurd ⟨hmP, hmQ⟩ hn), mul_one]
        · intro ⟨cP', cQ'⟩ _ hne
          rw [ite_eq_right_iff.2 (fun h' => by
            obtain ⟨hP', hQ'⟩ := (groupSync_pair_iff hnePQ W cP' cQ').2 h'
            exact absurd (Prod.ext (hP'.unique hP) (hQ'.unique hQ)) hne), zero_mul]
        · intro h; exact absurd (mem_filter.2 ⟨mem_univ (cP, cQ), hr⟩) h
      · rw [ite_eq_right_iff.2 (fun hp => absurd hp hd)]
        refine (sum_eq_zero fun ⟨cP, cQ⟩ hpq => ?_).symm
        by_cases hA : ∀ i ∈ A, W i = {cf cP cQ i}
        · obtain ⟨hP, hQ⟩ := (groupSync_pair_iff hnePQ W cP cQ).2 hA
          have hnotf : ¬((∀ c ∈ W (port18Equiv x), rankSignZ c cP ∉ S) ∧
              (∀ c ∈ W (port18Equiv x), rankSignZ c cQ ∉ T)) := fun ⟨hmP, hmQ⟩ =>
            hd ((directCutHolds_twoOppCut_iff hall x r hS hT hST).2
              ⟨cP, cQ, hP, hQ, (mem_filter.1 hpq).2, hmP, hmQ⟩)
          dsimp only [f]
          rw [ite_eq_right_iff.2 (fun hp => absurd hp hnotf), mul_zero]
        · rw [ite_eq_right_iff.2 (fun hp => absurd hp hA), zero_mul]
    calc ∑ W : Fin 18 → Finset (Fin k) with (∀ i, (W i).Nonempty),
          (∏ i, ce.activeWordProb () i (W i)) *
            (if directCutHolds W (twoOppCut x r S T) then 1 else 0)
        = ∑ W : Fin 18 → Finset (Fin k) with (∀ i, (W i).Nonempty),
            ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r),
              (∏ i, ce.activeWordProb () i (W i)) *
                ((if ∀ i ∈ A, W i = {cf pq.1 pq.2 i} then (1 : ℝ) else 0) *
                  f pq (W (port18Equiv x))) := by
          refine sum_congr rfl fun W hW => ?_
          rw [hind W (mem_filter.1 hW).2, mul_sum]
      _ = ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r),
            ∑ W : Fin 18 → Finset (Fin k) with (∀ i, (W i).Nonempty),
              (∏ i, ce.activeWordProb () i (W i)) *
                ((if ∀ i ∈ A, W i = {cf pq.1 pq.2 i} then (1 : ℝ) else 0) *
                  f pq (W (port18Equiv x))) := sum_comm
      _ = ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r),
            rulerSingletonProb k t ^ A.card *
              ∑ w : Finset (Fin k), ce.activeWordProb () (port18Equiv x) w * f pq w :=
          sum_congr rfl fun pq _ =>
            ruler_sum_pinned_center k hk x₀ y₀ thresh ht0 ht1 A (port18Equiv x) hxA
              (cf pq.1 pq.2) (f pq)
      _ = rulerSingletonProb k t ^ 12 *
            ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r),
              ∑ w : Finset (Fin k) with
                (∀ c ∈ w, rankSignZ c pq.1 ∉ S) ∧ (∀ c ∈ w, rankSignZ c pq.2 ∉ T),
                rulerWordProb k t w := by
          rw [hAcard, mul_sum]
          refine sum_congr rfl fun pq _ => congrArg _ ?_
          rw [sum_filter]
          refine sum_congr rfl fun w _ => ?_
          have hw := ruler_activeWordProb_eq_wordProb k hk x₀ y₀ thresh ht0 ht1 (port18Equiv x) w
          change ce.activeWordProb () (port18Equiv x) w * f pq w = _
          rw [hw]
          dsimp only [f]; split_ifs <;> ring

/-- The first bracket reads a comparison with the first opponent. -/
lemma ruler_brU_eq (k : ℕ) (hk : 0 < k) {L : Type} {x₀ y₀ : Port18}
    (hxy : x₀ ≠ y₀) (hg : x₀.1 = y₀.1) (thresh : L → Fin (k + 1))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (x : Port18) (r : ZMod 3)
    {S : Finset (ZMod 3)} (hS : S ≠ univ) :
    let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
    brU (cutProb ce) x r S =
      rulerSingletonProb k t ^ 12 *
        ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r),
          ∑ w : Finset (Fin k) with (∃ c ∈ w, rankSignZ c pq.1 ∈ S),
            rulerWordProb k t w := by
  dsimp only
  let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
  have hne_u : (∅ : Finset (ZMod 3)) ≠ univ := by decide
  have h1 := ruler_cutKr_eq k hk hxy hg thresh ht0 ht1 x r hne_u hne_u
  have h2 := ruler_cutKr_eq k hk hxy hg thresh ht0 ht1 x r hS hne_u
  unfold brU
  have hmr : cutMr (cutProb ce) (opponents x.1).1 (opponents x.1).2 r =
      cutKr (cutProb ce) x r ∅ ∅ := by simp [cutKr]
  rw [hmr, h1, h2, ← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun pq _ => ?_
  have hflt1 : univ.filter (fun w : Finset (Fin k) =>
      (∀ c ∈ w, rankSignZ c pq.1 ∉ (∅ : Finset (ZMod 3))) ∧
      (∀ c ∈ w, rankSignZ c pq.2 ∉ (∅ : Finset (ZMod 3)))) = univ := by ext w; simp
  have hflt2 : univ.filter (fun w : Finset (Fin k) =>
      (∀ c ∈ w, rankSignZ c pq.1 ∉ S) ∧
      (∀ c ∈ w, rankSignZ c pq.2 ∉ (∅ : Finset (ZMod 3)))) =
      univ.filter (fun w : Finset (Fin k) => ¬∃ c ∈ w, rankSignZ c pq.1 ∈ S) := by
    ext w; simp
  rw [hflt1, hflt2]
  have hsp := sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin k)))
    (fun w => ∃ c ∈ w, rankSignZ c pq.1 ∈ S) (rulerWordProb k t)
  linarith

/-- The second bracket reads a comparison with the second opponent. -/
lemma ruler_brV_eq (k : ℕ) (hk : 0 < k) {L : Type} {x₀ y₀ : Port18}
    (hxy : x₀ ≠ y₀) (hg : x₀.1 = y₀.1) (thresh : L → Fin (k + 1))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (x : Port18) (r : ZMod 3)
    {T : Finset (ZMod 3)} (hT : T ≠ univ) :
    let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
    brV (cutProb ce) x r T =
      rulerSingletonProb k t ^ 12 *
        ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r),
          ∑ w : Finset (Fin k) with (∃ c ∈ w, rankSignZ c pq.2 ∈ T),
            rulerWordProb k t w := by
  dsimp only
  let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
  have hne_u : (∅ : Finset (ZMod 3)) ≠ univ := by decide
  have h1 := ruler_cutKr_eq k hk hxy hg thresh ht0 ht1 x r hne_u hne_u
  have h2 := ruler_cutKr_eq k hk hxy hg thresh ht0 ht1 x r hne_u hT
  unfold brV
  have hmr : cutMr (cutProb ce) (opponents x.1).1 (opponents x.1).2 r =
      cutKr (cutProb ce) x r ∅ ∅ := by simp [cutKr]
  rw [hmr, h1, h2, ← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun pq _ => ?_
  have hflt1 : univ.filter (fun w : Finset (Fin k) =>
      (∀ c ∈ w, rankSignZ c pq.1 ∉ (∅ : Finset (ZMod 3))) ∧
      (∀ c ∈ w, rankSignZ c pq.2 ∉ (∅ : Finset (ZMod 3)))) = univ := by ext w; simp
  have hflt2 : univ.filter (fun w : Finset (Fin k) =>
      (∀ c ∈ w, rankSignZ c pq.1 ∉ (∅ : Finset (ZMod 3))) ∧
      (∀ c ∈ w, rankSignZ c pq.2 ∉ T)) =
      univ.filter (fun w : Finset (Fin k) => ¬∃ c ∈ w, rankSignZ c pq.2 ∈ T) := by
    ext w; simp
  rw [hflt1, hflt2]
  have hsp := sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin k)))
    (fun w => ∃ c ∈ w, rankSignZ c pq.2 ∈ T) (rulerWordProb k t)
  linarith

/-- Inclusion-exclusion counts simultaneous comparisons with both opponents. -/
lemma ruler_brUV_eq (k : ℕ) (hk : 0 < k) {L : Type} {x₀ y₀ : Port18}
    (hxy : x₀ ≠ y₀) (hg : x₀.1 = y₀.1) (thresh : L → Fin (k + 1))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (x : Port18) (r : ZMod 3)
    {S T : Finset (ZMod 3)} (hS : S ≠ univ) (hT : T ≠ univ) :
    let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
    brUV (cutProb ce) x r S T =
      rulerSingletonProb k t ^ 12 *
        ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r),
          ∑ w : Finset (Fin k) with
            (∃ c ∈ w, rankSignZ c pq.1 ∈ S) ∧ (∃ c ∈ w, rankSignZ c pq.2 ∈ T),
            rulerWordProb k t w := by
  dsimp only
  let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
  have hne_u : (∅ : Finset (ZMod 3)) ≠ univ := by decide
  have h00 := ruler_cutKr_eq k hk hxy hg thresh ht0 ht1 x r hne_u hne_u
  have hS0 := ruler_cutKr_eq k hk hxy hg thresh ht0 ht1 x r hS hne_u
  have h0T := ruler_cutKr_eq k hk hxy hg thresh ht0 ht1 x r hne_u hT
  have hST := ruler_cutKr_eq k hk hxy hg thresh ht0 ht1 x r hS hT
  unfold brUV
  have hmr : cutMr (cutProb ce) (opponents x.1).1 (opponents x.1).2 r =
      cutKr (cutProb ce) x r ∅ ∅ := by simp [cutKr]
  rw [hmr, h00, hS0, h0T, hST]
  have hcomb : ∀ a b c d : ℝ,
      rulerSingletonProb k t ^ 12 * a - rulerSingletonProb k t ^ 12 * b -
        rulerSingletonProb k t ^ 12 * c + rulerSingletonProb k t ^ 12 * d =
      rulerSingletonProb k t ^ 12 * (a - b - c + d) := fun _ _ _ _ => by ring
  rw [hcomb, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun pq _ => ?_
  simp_rw [sum_filter]
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  have hE1 : ∀ c ∈ w, rankSignZ c pq.1 ∉ (∅ : Finset (ZMod 3)) := fun _ _ => notMem_empty _
  have hE2 : ∀ c ∈ w, rankSignZ c pq.2 ∉ (∅ : Finset (ZMod 3)) := fun _ _ => notMem_empty _
  rw [ite_eq_left_iff.2 (fun hn => absurd ⟨hE1, hE2⟩ hn)]
  by_cases hU : ∃ c ∈ w, rankSignZ c pq.1 ∈ S <;>
    by_cases hV : ∃ c ∈ w, rankSignZ c pq.2 ∈ T
  · have hU' : ¬∀ c ∈ w, rankSignZ c pq.1 ∉ S := fun h => let ⟨c, hc, hS⟩ := hU; h c hc hS
    have hV' : ¬∀ c ∈ w, rankSignZ c pq.2 ∉ T := fun h => let ⟨c, hc, hT⟩ := hV; h c hc hT
    rw [ite_eq_right_iff.2 (fun h => absurd h.1 hU'),
      ite_eq_right_iff.2 (fun h => absurd h.2 hV'),
      ite_eq_right_iff.2 (fun h => absurd h.1 hU'),
      ite_eq_left_iff.2 (fun hn => absurd ⟨hU, hV⟩ hn)]
    ring
  · have hU' : ¬∀ c ∈ w, rankSignZ c pq.1 ∉ S := fun h => let ⟨c, hc, hS⟩ := hU; h c hc hS
    have hV' : ∀ c ∈ w, rankSignZ c pq.2 ∉ T := fun c hc hT => hV ⟨c, hc, hT⟩
    rw [ite_eq_right_iff.2 (fun h => absurd h.1 hU'),
      ite_eq_left_iff.2 (fun hn => absurd ⟨hE1, hV'⟩ hn),
      ite_eq_right_iff.2 (fun h => absurd h.1 hU'),
      ite_eq_right_iff.2 (fun h => absurd h.2 hV)]
    ring
  · have hU' : ∀ c ∈ w, rankSignZ c pq.1 ∉ S := fun c hc hS => hU ⟨c, hc, hS⟩
    have hV' : ¬∀ c ∈ w, rankSignZ c pq.2 ∉ T := fun h => let ⟨c, hc, hT⟩ := hV; h c hc hT
    rw [ite_eq_left_iff.2 (fun hn => absurd ⟨hU', hE2⟩ hn),
      ite_eq_right_iff.2 (fun h => absurd h.2 hV'),
      ite_eq_right_iff.2 (fun h => absurd h.2 hV'),
      ite_eq_right_iff.2 (fun h => absurd h.1 hU)]
    ring
  · have hU' : ∀ c ∈ w, rankSignZ c pq.1 ∉ S := fun c hc hS => hU ⟨c, hc, hS⟩
    have hV' : ∀ c ∈ w, rankSignZ c pq.2 ∉ T := fun c hc hT => hV ⟨c, hc, hT⟩
    rw [ite_eq_left_iff.2 (fun hn => absurd ⟨hU', hE2⟩ hn),
      ite_eq_left_iff.2 (fun hn => absurd ⟨hE1, hV'⟩ hn),
      ite_eq_left_iff.2 (fun hn => absurd ⟨hU', hV'⟩ hn),
      ite_eq_right_iff.2 (fun h => absurd h.1 hU)]
    ring

private lemma ruler_outputHit_eq (k : ℕ) (hk : 0 < k) {L : Type} {x₀ y₀ : Port18}
    (thresh : L → Fin (k + 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (l : L) (x : Port18)
    (P : Fin k → Prop) [DecidablePred P]
    (hread : ∀ W : Fin 18 → Finset (Fin k),
      ((rulerContactExp k hk x₀ y₀ thresh t ht0 ht1).viewObs () {port18Equiv x} W).2
        (.inl l) (.inr (port18Equiv x)) ↔ ∃ c ∈ W (port18Equiv x), P c) :
    outputHit (rulerContactExp k hk x₀ y₀ thresh t ht0 ht1) l x =
      ∑ w : Finset (Fin k) with (∃ c ∈ w, P c), rulerWordProb k t w := by
  classical
  let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
  let f : Finset (Fin k) → ℝ := fun w => if ∃ c ∈ w, P c then 1 else 0
  have h1 : outputHit ce l x =
      ∑ W : Fin 18 → Finset (Fin k) with (∀ i, (W i).Nonempty),
        (∏ i, ce.activeWordProb () i (W i)) *
          ((if ∀ i ∈ (∅ : Finset (Fin 18)), W i = {⟨0, hk⟩} then (1 : ℝ) else 0) *
            f (W (port18Equiv x))) := by
    have hraw : outputHit ce l x =
        ∑ W : Fin 18 → Finset (Fin k),
          (∏ i, ce.activeWordProb () i (W i)) *
            (if (ce.viewObs () {port18Equiv x} W).2 (.inl l) (.inr (port18Equiv x))
             then 1 else 0) := by
      change ∑ _z : Unit, (1 : ℝ) * condOutputHit ce l x () = _
      simp only [Fintype.sum_unique, one_mul]
      rfl
    rw [hraw, ← sum_filter_add_sum_filter_not univ (fun W : Fin 18 → Finset (Fin k) =>
      ∀ i, (W i).Nonempty)]
    have hzero : ∑ W : Fin 18 → Finset (Fin k) with ¬∀ i, (W i).Nonempty,
        (∏ i, ce.activeWordProb () i (W i)) *
          (if (ce.viewObs () {port18Equiv x} W).2 (.inl l) (.inr (port18Equiv x))
           then 1 else 0) = 0 := by
      refine sum_eq_zero fun W hW => ?_
      have hnot : ¬∀ i, (W i).Nonempty := (mem_filter.1 hW).2
      push Not at hnot
      obtain ⟨i₀, hi₀⟩ := hnot
      have hp0 : ce.activeWordProb () i₀ (W i₀) = 0 := by
        have hne : ¬(W i₀).Nonempty := not_nonempty_iff_eq_empty.2 hi₀
        change (if (W i₀).Nonempty then ce.wordWeight () i₀ (W i₀) / t else 0) = 0
        exact ite_eq_right_iff.2 fun h => absurd h hne
      rw [prod_eq_zero (mem_univ i₀) hp0, zero_mul]
    rw [hzero, add_zero]
    refine sum_congr rfl fun W _ => ?_
    congr 1
    rw [ite_eq_left_iff.2 (fun hn => absurd (fun _ hm => absurd hm (notMem_empty _)) hn), one_mul]
    have hiff := hread W
    dsimp only [f]
    by_cases h : ∃ c ∈ W (port18Equiv x), P c
    · rw [ite_eq_left_iff.2 (fun hn => absurd (hiff.2 h) hn),
        ite_eq_left_iff.2 (fun hn => absurd h hn)]
    · rw [ite_eq_right_iff.2 (fun hp => absurd (hiff.1 hp) h),
        ite_eq_right_iff.2 (fun hp => absurd hp h)]
  have h2 := ruler_sum_pinned_center k hk x₀ y₀ thresh ht0 ht1 ∅ (port18Equiv x)
    (notMem_empty _) (fun _ => ⟨0, hk⟩) f
  have h3 : rulerSingletonProb k t ^ (∅ : Finset (Fin 18)).card *
      ∑ w : Finset (Fin k), ce.activeWordProb () (port18Equiv x) w * f w =
      ∑ w : Finset (Fin k) with (∃ c ∈ w, P c), rulerWordProb k t w := by
    rw [card_empty, pow_zero, one_mul, sum_filter]
    refine sum_congr rfl fun w _ => ?_
    have hw := ruler_activeWordProb_eq_wordProb k hk x₀ y₀ thresh ht0 ht1 (port18Equiv x) w
    change ce.activeWordProb () (port18Equiv x) w * f w = _
    rw [hw]
    dsimp only [f]; split_ifs <;> ring
  exact h1.trans (h2.trans h3)

/-- The lower output reads words meeting the initial segment. -/
lemma ruler_outputHit_x₀_eq (k : ℕ) (hk : 0 < k) {L : Type} {x₀ y₀ : Port18}
    (hxy : x₀ ≠ y₀) (thresh : L → Fin (k + 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (l : L) :
    let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
    outputHit ce l x₀ =
      ∑ w : Finset (Fin k) with (∃ c ∈ w, c.val < (thresh l).val), rulerWordProb k t w := by
  exact ruler_outputHit_eq k hk thresh ht0 ht1 l x₀ (fun c => c.val < (thresh l).val)
    (fun W => ruler_viewObs_outputHit_x₀_iff k hk hxy thresh ht0 ht1 W l)

/-- The upper output reads words meeting the final segment. -/
lemma ruler_outputHit_y₀_eq (k : ℕ) (hk : 0 < k) {L : Type} {x₀ y₀ : Port18}
    (hxy : x₀ ≠ y₀) (thresh : L → Fin (k + 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (l : L) :
    let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
    outputHit ce l y₀ =
      ∑ w : Finset (Fin k) with (∃ c ∈ w, (thresh l).val ≤ c.val), rulerWordProb k t w := by
  exact ruler_outputHit_eq k hk thresh ht0 ht1 l y₀ (fun c => (thresh l).val ≤ c.val)
    (fun W => ruler_viewObs_outputHit_y₀_iff k hk hxy thresh ht0 ht1 W l)

end Percolation.SiteRuler
