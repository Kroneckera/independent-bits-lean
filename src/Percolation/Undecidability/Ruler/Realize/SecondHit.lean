/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Ruler.Realize.LeadingCuts
public import Percolation.Undecidability.Ruler.Realize.RankCounts

/-!
# Second hits and realization of the ruler

See `GUIDE.md` §10. The two-name contribution gives the required quadratic correction. Together
with the leading estimates it realizes every positive reciprocal at all sufficiently small
positive scales.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteRuler

open SiteRegister

private lemma rulerJ_approx (k : ℕ) (hk : 0 < k) {L : Type} {x₀ y₀ : Port18}
    (hxy : x₀ ≠ y₀) (hg : x₀.1 = y₀.1) (thresh : L → Fin (k + 1))
    {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) (x : Port18) :
    let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 (by linarith)
    |rulerJ (cutProb ce) x - rulerSingletonProb k t ^ 13 * rulerJCnt k| ≤
      6 * (k : ℝ) ^ 4 * t := by
  classical
  dsimp only
  have ht1 : t < 1 := by linarith
  set q₁ : ℝ := rulerSingletonProb k t
  have hq₁ := rulerSingletonProb_mem_Icc hk ht0 ht1
  have hbrU : ∀ (r : ZMod 3) (S : Finset (ZMod 3)), S ≠ univ →
      |brU (cutProb (rulerContactExp k hk x₀ y₀ thresh t ht0 ht1)) x r S -
        q₁ ^ 13 * ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r),
          ((univ.filter fun c : Fin k => rankSignZ c pq.1 ∈ S).card : ℝ)| ≤ (k : ℝ) ^ 4 * t := by
    intro r S hS
    rw [ruler_brU_eq k hk hxy hg thresh ht0 ht1 x r hS]
    rw [sum_congr rfl fun pq _ => sum_rulerWordProb_split_one _]
    simp_rw [mem_singleton, exists_eq_left]
    rw [sum_add_distrib, mul_add, ← mul_sum]
    have heq : q₁ ^ 12 * (q₁ * ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r),
          ((univ.filter fun c : Fin k => rankSignZ c pq.1 ∈ S).card : ℝ)) =
        q₁ ^ 13 * ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r),
          ((univ.filter fun c : Fin k => rankSignZ c pq.1 ∈ S).card : ℝ) := by ring
    rw [heq, add_sub_cancel_left]
    have hnn : 0 ≤ q₁ ^ 12 *
        ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r),
          ∑ w : Finset (Fin k) with (∃ c ∈ w, rankSignZ c pq.1 ∈ S) ∧ 2 ≤ w.card,
            rulerWordProb k t w :=
      mul_nonneg (pow_nonneg hq₁.1 12) (sum_nonneg fun _ _ =>
        sum_nonneg fun w _ => rulerWordProb_nonneg hk ht0 ht1 w)
    rw [abs_of_nonneg hnn]
    calc q₁ ^ 12 * ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r),
          ∑ w : Finset (Fin k) with (∃ c ∈ w, rankSignZ c pq.1 ∈ S) ∧ 2 ≤ w.card,
            rulerWordProb k t w
        ≤ 1 * ∑ _pq : Fin k × Fin k, ((k : ℝ) ^ 2 * t) := by
          refine mul_le_mul (pow_le_one₀ hq₁.1 hq₁.2) ?_
            (sum_nonneg fun _ _ => sum_nonneg fun w _ => rulerWordProb_nonneg hk ht0 ht1 w)
            zero_le_one
          refine (sum_le_univ_sum_of_nonneg fun _ =>
            sum_nonneg fun w _ => rulerWordProb_nonneg hk ht0 ht1 w).trans ?_
          exact sum_le_sum fun _ _ =>
            (sum_le_sum_of_subset_of_nonneg
              (fun w hw => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hw).2.2⟩)
              (fun w _ _ => rulerWordProb_nonneg hk ht0 ht1 w)).trans
            (sum_rulerWordProb_card_ge_two hk ht0 ht)
      _ = (k : ℝ) ^ 4 * t := by simp [Fintype.card_prod]; ring
  have hbrV : ∀ (r : ZMod 3) (T : Finset (ZMod 3)), T ≠ univ →
      |brV (cutProb (rulerContactExp k hk x₀ y₀ thresh t ht0 ht1)) x r T -
        q₁ ^ 13 * ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r),
          ((univ.filter fun c : Fin k => rankSignZ c pq.2 ∈ T).card : ℝ)| ≤ (k : ℝ) ^ 4 * t := by
    intro r T hT
    rw [ruler_brV_eq k hk hxy hg thresh ht0 ht1 x r hT]
    rw [sum_congr rfl fun pq _ => sum_rulerWordProb_split_one _]
    simp_rw [mem_singleton, exists_eq_left]
    rw [sum_add_distrib, mul_add, ← mul_sum]
    have heq : q₁ ^ 12 * (q₁ * ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r),
          ((univ.filter fun c : Fin k => rankSignZ c pq.2 ∈ T).card : ℝ)) =
        q₁ ^ 13 * ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r),
          ((univ.filter fun c : Fin k => rankSignZ c pq.2 ∈ T).card : ℝ) := by ring
    rw [heq, add_sub_cancel_left]
    have hnn : 0 ≤ q₁ ^ 12 *
        ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r),
          ∑ w : Finset (Fin k) with (∃ c ∈ w, rankSignZ c pq.2 ∈ T) ∧ 2 ≤ w.card,
            rulerWordProb k t w :=
      mul_nonneg (pow_nonneg hq₁.1 12) (sum_nonneg fun _ _ =>
        sum_nonneg fun w _ => rulerWordProb_nonneg hk ht0 ht1 w)
    rw [abs_of_nonneg hnn]
    calc q₁ ^ 12 * ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r),
          ∑ w : Finset (Fin k) with (∃ c ∈ w, rankSignZ c pq.2 ∈ T) ∧ 2 ≤ w.card,
            rulerWordProb k t w
        ≤ 1 * ∑ _pq : Fin k × Fin k, ((k : ℝ) ^ 2 * t) := by
          refine mul_le_mul (pow_le_one₀ hq₁.1 hq₁.2) ?_
            (sum_nonneg fun _ _ => sum_nonneg fun w _ => rulerWordProb_nonneg hk ht0 ht1 w)
            zero_le_one
          refine (sum_le_univ_sum_of_nonneg fun _ =>
            sum_nonneg fun w _ => rulerWordProb_nonneg hk ht0 ht1 w).trans ?_
          exact sum_le_sum fun _ _ =>
            (sum_le_sum_of_subset_of_nonneg
              (fun w hw => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hw).2.2⟩)
              (fun w _ _ => rulerWordProb_nonneg hk ht0 ht1 w)).trans
            (sum_rulerWordProb_card_ge_two hk ht0 ht)
      _ = (k : ℝ) ^ 4 * t := by simp [Fintype.card_prod]; ring
  have hJsum : (∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 1),
        ((univ.filter fun c : Fin k => rankSignZ c pq.1 ∈ ({1} : Finset (ZMod 3))).card : ℝ)) +
      (∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 1),
        ((univ.filter fun c : Fin k => rankSignZ c pq.2 ∈ ({2} : Finset (ZMod 3))).card : ℝ)) +
      ((∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 2),
        ((univ.filter fun c : Fin k => rankSignZ c pq.2 ∈ ({1} : Finset (ZMod 3))).card : ℝ)) +
       (∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 2),
        ((univ.filter fun c : Fin k => rankSignZ c pq.1 ∈ ({2} : Finset (ZMod 3))).card : ℝ))) +
      ((∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 0),
        ((univ.filter fun c : Fin k => rankSignZ c pq.1 ∈ ({1} : Finset (ZMod 3))).card : ℝ)) +
       (∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 0),
        ((univ.filter fun c : Fin k => rankSignZ c pq.1 ∈ ({2} : Finset (ZMod 3))).card : ℝ))) =
      rulerJCnt k := by
    simp only [mem_singleton, rankSignZ_eq_one_iff, rankSignZ_eq_two_iff, rankSignZ_eq_zero_iff]
    simp_rw [sum_filter]
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
    unfold rulerJCnt ltCnt gtCnt
    refine sum_congr rfl fun ⟨a, b⟩ _ => ?_
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, h.not_gt, h.ne]
    · simp
    · simp [h, h.not_gt, h.ne']
  have h1 := hbrU 1 {1} (by decide)
  have h2 := hbrV 1 {2} (by decide)
  have h3 := hbrV 2 {1} (by decide)
  have h4 := hbrU 2 {2} (by decide)
  have h5 := hbrU 0 {1} (by decide)
  have h6 := hbrU 0 {2} (by decide)
  unfold rulerJ
  rw [← hJsum]
  rw [abs_le] at h1 h2 h3 h4 h5 h6 ⊢
  constructor <;> linarith

private lemma rulerH_term_approx (k : ℕ) (hk : 0 < k) {L : Type} {x₀ y₀ : Port18}
    (hxy : x₀ ≠ y₀) (hg : x₀.1 = y₀.1) (thresh : L → Fin (k + 1))
    {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) (x : Port18) (r : ZMod 3)
    {S T : Finset (ZMod 3)} (hS : S ≠ univ) (hT : T ≠ univ)
    (hno1 : ∀ pq : Fin k × Fin k, rankSignZ pq.1 pq.2 = r →
      ∀ c : Fin k, ¬(rankSignZ c pq.1 ∈ S ∧ rankSignZ c pq.2 ∈ T)) :
    let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 (by linarith)
    |brUV (cutProb ce) x r S T -
      rulerSingletonProb k t ^ 12 * rulerPairProb k t *
        ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r),
          ((univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧
            (∃ c ∈ ({p.1, p.2} : Finset (Fin k)), rankSignZ c pq.1 ∈ S) ∧
            (∃ c ∈ ({p.1, p.2} : Finset (Fin k)), rankSignZ c pq.2 ∈ T)).card : ℝ)| ≤
      (k : ℝ) ^ 5 * t ^ 2 := by
  classical
  dsimp only
  have ht1 : t < 1 := by linarith
  set q₁ : ℝ := rulerSingletonProb k t
  have hq₁ := rulerSingletonProb_mem_Icc hk ht0 ht1
  rw [ruler_brUV_eq k hk hxy hg thresh ht0 ht1 x r hS hT]
  have hsp : ∀ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r),
      ∑ w : Finset (Fin k) with
        (∃ c ∈ w, rankSignZ c pq.1 ∈ S) ∧ (∃ c ∈ w, rankSignZ c pq.2 ∈ T), rulerWordProb k t w =
      rulerPairProb k t * ((univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧
        (∃ c ∈ ({p.1, p.2} : Finset (Fin k)), rankSignZ c pq.1 ∈ S) ∧
        (∃ c ∈ ({p.1, p.2} : Finset (Fin k)), rankSignZ c pq.2 ∈ T)).card : ℝ) +
      ∑ w : Finset (Fin k) with
        ((∃ c ∈ w, rankSignZ c pq.1 ∈ S) ∧ (∃ c ∈ w, rankSignZ c pq.2 ∈ T)) ∧ 3 ≤ w.card,
        rulerWordProb k t w := by
    intro pq hpq
    refine sum_rulerWordProb_split_two
      (fun w => (∃ c ∈ w, rankSignZ c pq.1 ∈ S) ∧ (∃ c ∈ w, rankSignZ c pq.2 ∈ T))
      fun c ⟨⟨c₁, hc₁, h1⟩, ⟨c₂, hc₂, h2⟩⟩ => ?_
    rw [mem_singleton] at hc₁ hc₂
    exact hno1 pq (mem_filter.1 hpq).2 c ⟨hc₁ ▸ h1, hc₂ ▸ h2⟩
  rw [sum_congr rfl hsp, sum_add_distrib, mul_add, ← mul_sum, ← mul_assoc, add_sub_cancel_left]
  have hnn : 0 ≤ q₁ ^ 12 *
      ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r),
        ∑ w : Finset (Fin k) with
          ((∃ c ∈ w, rankSignZ c pq.1 ∈ S) ∧ (∃ c ∈ w, rankSignZ c pq.2 ∈ T)) ∧ 3 ≤ w.card,
          rulerWordProb k t w :=
    mul_nonneg (pow_nonneg hq₁.1 12) (sum_nonneg fun _ _ =>
      sum_nonneg fun w _ => rulerWordProb_nonneg hk ht0 ht1 w)
  rw [abs_of_nonneg hnn]
  calc q₁ ^ 12 * ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = r),
        ∑ w : Finset (Fin k) with
          ((∃ c ∈ w, rankSignZ c pq.1 ∈ S) ∧ (∃ c ∈ w, rankSignZ c pq.2 ∈ T)) ∧ 3 ≤ w.card,
          rulerWordProb k t w
      ≤ 1 * ∑ _pq : Fin k × Fin k, ((k : ℝ) ^ 3 * t ^ 2) := by
        refine mul_le_mul (pow_le_one₀ hq₁.1 hq₁.2) ?_
          (sum_nonneg fun _ _ => sum_nonneg fun w _ => rulerWordProb_nonneg hk ht0 ht1 w)
          zero_le_one
        refine (sum_le_univ_sum_of_nonneg fun _ =>
          sum_nonneg fun w _ => rulerWordProb_nonneg hk ht0 ht1 w).trans ?_
        exact sum_le_sum fun _ _ =>
          (sum_le_sum_of_subset_of_nonneg
            (fun w hw => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hw).2.2⟩)
            (fun w _ _ => rulerWordProb_nonneg hk ht0 ht1 w)).trans
          (sum_rulerWordProb_card_ge_three hk ht0 ht)
    _ = (k : ℝ) ^ 5 * t ^ 2 := by simp [Fintype.card_prod]; ring

private lemma rulerH_approx (k : ℕ) (hk : 0 < k) {L : Type} {x₀ y₀ : Port18}
    (hxy : x₀ ≠ y₀) (hg : x₀.1 = y₀.1) (thresh : L → Fin (k + 1))
    {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) (x : Port18) :
    let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 (by linarith)
    |rulerH (cutProb ce) x - rulerSingletonProb k t ^ 12 * rulerPairProb k t * rulerHCnt k| ≤
      6 * (k : ℝ) ^ 5 * t ^ 2 := by
  classical
  dsimp only
  have h1 := rulerH_term_approx k hk hxy hg thresh ht0 ht x 1 (S := {1}) (T := {0, 2})
    (by decide) (by decide) (fun ⟨a, b⟩ hab c ⟨h1, h2⟩ => by
      rw [rankSignZ_eq_one_iff] at hab
      rw [mem_singleton, rankSignZ_eq_one_iff] at h1
      rw [rankSignZ_mem_ge_iff] at h2
      exact lt_asymm (h1.trans hab) (lt_of_lt_of_le (h1.trans hab) h2 |> fun _ => by omega))
  have h2 := rulerH_term_approx k hk hxy hg thresh ht0 ht x 1 (S := {0, 1}) (T := {2})
    (by decide) (by decide) (fun ⟨a, b⟩ hab c ⟨h1, h2⟩ => by
      rw [rankSignZ_eq_one_iff] at hab
      rw [rankSignZ_mem_le_iff] at h1
      rw [mem_singleton, rankSignZ_eq_two_iff] at h2
      exact not_lt.2 (h1.trans (le_of_lt hab)) h2)
  have h3 := rulerH_term_approx k hk hxy hg thresh ht0 ht x 2 (S := {0, 2}) (T := {1})
    (by decide) (by decide) (fun ⟨a, b⟩ hab c ⟨h1, h2⟩ => by
      rw [rankSignZ_eq_two_iff] at hab
      rw [rankSignZ_mem_ge_iff] at h1
      rw [mem_singleton, rankSignZ_eq_one_iff] at h2
      exact not_lt.2 ((le_of_lt hab).trans h1) h2)
  have h4 := rulerH_term_approx k hk hxy hg thresh ht0 ht x 2 (S := {2}) (T := {0, 1})
    (by decide) (by decide) (fun ⟨a, b⟩ hab c ⟨h1, h2⟩ => by
      rw [rankSignZ_eq_two_iff] at hab
      rw [mem_singleton, rankSignZ_eq_two_iff] at h1
      rw [rankSignZ_mem_le_iff] at h2
      exact not_lt.2 (h2.trans (le_of_lt hab)) h1)
  have h5 := rulerH_term_approx k hk hxy hg thresh ht0 ht x 0 (S := {1}) (T := {2})
    (by decide) (by decide) (fun ⟨a, b⟩ hab c ⟨h1, h2⟩ => by
      dsimp only at hab h1 h2
      rw [rankSignZ_eq_zero_iff] at hab; subst hab
      rw [mem_singleton, rankSignZ_eq_one_iff] at h1
      rw [mem_singleton, rankSignZ_eq_two_iff] at h2
      exact lt_asymm h1 h2)
  have h6 := rulerH_term_approx k hk hxy hg thresh ht0 ht x 0 (S := {2}) (T := {1})
    (by decide) (by decide) (fun ⟨a, b⟩ hab c ⟨h1, h2⟩ => by
      dsimp only at hab h1 h2
      rw [rankSignZ_eq_zero_iff] at hab; subst hab
      rw [mem_singleton, rankSignZ_eq_two_iff] at h1
      rw [mem_singleton, rankSignZ_eq_one_iff] at h2
      exact lt_asymm h2 h1)
  have hc1 : ∀ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 1),
      ((univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧
        (∃ c ∈ ({p.1, p.2} : Finset (Fin k)), rankSignZ c pq.1 ∈ ({1} : Finset (ZMod 3))) ∧
        (∃ c ∈ ({p.1, p.2} : Finset (Fin k)), rankSignZ c pq.2 ∈ ({0, 2} : Finset (ZMod 3)))).card :
        ℝ) = (ltCnt pq.1 : ℝ) * ((k : ℝ) - (ltCnt pq.2 : ℝ)) := by
    intro ⟨a, b⟩ hab
    have hlt : a < b := rankSignZ_eq_one_iff.1 (mem_filter.1 hab).2
    simp_rw [mem_singleton, rankSignZ_eq_one_iff, rankSignZ_mem_ge_iff]
    rw [card_pair_sep (fun c => c < a) (fun c => b ≤ c)
        (fun u v hu hv => (hu.trans hlt).trans_le hv),
      card_ge_eq_sub_ltCnt]
    rfl
  have hc2 : ∀ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 1),
      ((univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧
        (∃ c ∈ ({p.1, p.2} : Finset (Fin k)), rankSignZ c pq.1 ∈ ({0, 1} : Finset (ZMod 3))) ∧
        (∃ c ∈ ({p.1, p.2} : Finset (Fin k)), rankSignZ c pq.2 ∈ ({2} : Finset (ZMod 3)))).card :
        ℝ) = ((k : ℝ) - (gtCnt pq.1 : ℝ)) * (gtCnt pq.2 : ℝ) := by
    intro ⟨a, b⟩ hab
    have hlt : a < b := rankSignZ_eq_one_iff.1 (mem_filter.1 hab).2
    simp_rw [mem_singleton, rankSignZ_mem_le_iff, rankSignZ_eq_two_iff]
    rw [card_pair_sep (fun c => c ≤ a) (fun c => b < c)
        (fun u v hu hv => (hu.trans_lt hlt).trans hv),
      card_le_eq_sub_gtCnt]
    rfl
  have hc3 : ∀ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 2),
      ((univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧
        (∃ c ∈ ({p.1, p.2} : Finset (Fin k)), rankSignZ c pq.1 ∈ ({0, 2} : Finset (ZMod 3))) ∧
        (∃ c ∈ ({p.1, p.2} : Finset (Fin k)), rankSignZ c pq.2 ∈ ({1} : Finset (ZMod 3)))).card :
        ℝ) = (ltCnt pq.2 : ℝ) * ((k : ℝ) - (ltCnt pq.1 : ℝ)) := by
    intro ⟨a, b⟩ hab
    have hgt : b < a := rankSignZ_eq_two_iff.1 (mem_filter.1 hab).2
    simp_rw [mem_singleton, rankSignZ_mem_ge_iff, rankSignZ_eq_one_iff,
      and_comm (a := ∃ c ∈ _, a ≤ c)]
    rw [card_pair_sep (fun c => c < b) (fun c => a ≤ c)
        (fun u v hu hv => (hu.trans hgt).trans_le hv),
      card_ge_eq_sub_ltCnt]
    rfl
  have hc4 : ∀ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 2),
      ((univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧
        (∃ c ∈ ({p.1, p.2} : Finset (Fin k)), rankSignZ c pq.1 ∈ ({2} : Finset (ZMod 3))) ∧
        (∃ c ∈ ({p.1, p.2} : Finset (Fin k)), rankSignZ c pq.2 ∈ ({0, 1} : Finset (ZMod 3)))).card :
        ℝ) = ((k : ℝ) - (gtCnt pq.2 : ℝ)) * (gtCnt pq.1 : ℝ) := by
    intro ⟨a, b⟩ hab
    have hgt : b < a := rankSignZ_eq_two_iff.1 (mem_filter.1 hab).2
    simp_rw [mem_singleton, rankSignZ_eq_two_iff, rankSignZ_mem_le_iff,
      and_comm (a := ∃ c ∈ _, a < c)]
    rw [card_pair_sep (fun c => c ≤ b) (fun c => a < c)
        (fun u v hu hv => (hu.trans_lt hgt).trans hv),
      card_le_eq_sub_gtCnt]
    rfl
  have hc5 : ∀ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 0),
      ((univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧
        (∃ c ∈ ({p.1, p.2} : Finset (Fin k)), rankSignZ c pq.1 ∈ ({1} : Finset (ZMod 3))) ∧
        (∃ c ∈ ({p.1, p.2} : Finset (Fin k)), rankSignZ c pq.2 ∈ ({2} : Finset (ZMod 3)))).card :
        ℝ) = (ltCnt pq.1 : ℝ) * (gtCnt pq.1 : ℝ) := by
    intro ⟨a, b⟩ hab
    have heq : a = b := rankSignZ_eq_zero_iff.1 (mem_filter.1 hab).2
    subst heq
    simp_rw [mem_singleton, rankSignZ_eq_one_iff, rankSignZ_eq_two_iff]
    exact card_pair_sep (fun c => c < a) (fun c => a < c) (fun u v hu hv => hu.trans hv)
  have hc6 : ∀ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 0),
      ((univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧
        (∃ c ∈ ({p.1, p.2} : Finset (Fin k)), rankSignZ c pq.1 ∈ ({2} : Finset (ZMod 3))) ∧
        (∃ c ∈ ({p.1, p.2} : Finset (Fin k)), rankSignZ c pq.2 ∈ ({1} : Finset (ZMod 3)))).card :
        ℝ) = (ltCnt pq.1 : ℝ) * (gtCnt pq.1 : ℝ) := by
    intro ⟨a, b⟩ hab
    have heq : a = b := rankSignZ_eq_zero_iff.1 (mem_filter.1 hab).2
    subst heq
    simp_rw [mem_singleton, rankSignZ_eq_one_iff, rankSignZ_eq_two_iff,
      and_comm (a := ∃ c ∈ _, a < c)]
    exact card_pair_sep (fun c => c < a) (fun c => a < c) (fun u v hu hv => hu.trans hv)
  rw [sum_congr rfl hc1] at h1
  rw [sum_congr rfl hc2] at h2
  rw [sum_congr rfl hc3] at h3
  rw [sum_congr rfl hc4] at h4
  rw [sum_congr rfl hc5] at h5
  rw [sum_congr rfl hc6] at h6
  have hHsum : (∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 1),
        (ltCnt pq.1 : ℝ) * ((k : ℝ) - (ltCnt pq.2 : ℝ))) +
      (∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 1),
        ((k : ℝ) - (gtCnt pq.1 : ℝ)) * (gtCnt pq.2 : ℝ)) +
      ((∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 2),
        (ltCnt pq.2 : ℝ) * ((k : ℝ) - (ltCnt pq.1 : ℝ))) +
       (∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 2),
        ((k : ℝ) - (gtCnt pq.2 : ℝ)) * (gtCnt pq.1 : ℝ))) +
      ((∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 0),
        (ltCnt pq.1 : ℝ) * (gtCnt pq.1 : ℝ)) +
       (∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 0),
        (ltCnt pq.1 : ℝ) * (gtCnt pq.1 : ℝ))) =
      rulerHCnt k := by
    simp only [rankSignZ_eq_one_iff, rankSignZ_eq_two_iff, rankSignZ_eq_zero_iff]
    simp_rw [sum_filter]
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
    unfold rulerHCnt
    refine sum_congr rfl fun ⟨a, b⟩ _ => ?_
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, h.not_gt, h.ne]
    · simp; ring
    · simp [h, h.not_gt, h.ne']
  unfold rulerH
  rw [← hHsum]
  rw [abs_le] at h1 h2 h3 h4 h5 h6 ⊢
  constructor <;> linarith

private lemma ruler_secondHit_algebra {k : ℕ} (hk : 0 < k) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2)
    {H J : ℝ}
    (hH : |H - rulerSingletonProb k t ^ 12 * rulerPairProb k t * rulerHCnt k| ≤
      6 * (k : ℝ) ^ 5 * t ^ 2)
    (hJ : |J - rulerSingletonProb k t ^ 13 * rulerJCnt k| ≤ 6 * (k : ℝ) ^ 4 * t) :
    let s : ℝ := (k : ℝ)⁻¹
    |H - t * (J - s ^ 10 * ((1 - s) ^ 2 / 2 + s ^ 2 * (1 - s)))| ≤ 200 * (k : ℝ) ^ 5 * t ^ 2 := by
  dsimp only
  set s : ℝ := (k : ℝ)⁻¹
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hs0 : 0 ≤ s := inv_nonneg.2 hk0.le
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ hk1
  have hks : (k : ℝ) * s = 1 := mul_inv_cancel₀ hk0.ne'
  set M : ℝ := (1 - s) ^ 2 / 2 + s ^ 2 * (1 - s)
  have hM0 : 0 ≤ M := by
    have : 0 ≤ 1 - s := by linarith
    positivity
  have hM2 : M ≤ 2 := by
    have h1 : (1 - s) ^ 2 ≤ 1 := pow_le_one₀ (by linarith only [hs1]) (by linarith only [hs0])
    have h2 : s ^ 2 * (1 - s) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pow_le_one₀ hs0 hs1) (by linarith only [hs1])).trans
        (by linarith only [hs0])
    dsimp only [M]; linarith only [h1, h2]
  have hkp : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 5 ∧ (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 5 ∧ (k : ℝ) ^ 4 ≤ (k : ℝ) ^ 5 :=
    ⟨pow_le_pow_right₀ hk1 (by decide), pow_le_pow_right₀ hk1 (by decide),
      pow_le_pow_right₀ hk1 (by decide)⟩
  set q₁ : ℝ := rulerSingletonProb k t
  set q₂ : ℝ := rulerPairProb k t
  have hq₁ := rulerSingletonProb_mem_Icc hk ht0 (by linarith only [ht])
  have hq₁_12 : 0 ≤ q₁ ^ 12 ∧ q₁ ^ 12 ≤ 1 := ⟨pow_nonneg hq₁.1 12, pow_le_one₀ hq₁.1 hq₁.2⟩
  have hq₁_err : |q₁ - s| ≤ 2 * s * t := abs_rulerSingletonProb_sub_le hk ht0 ht
  have hq₂_err : |q₂ - t * s ^ 2| ≤ 6 * s ^ 2 * t ^ 2 := abs_rulerPairProb_sub_le hk ht0 ht
  have hHJ := ruler_HJ_exact_identity hk
  have hJ_bd := rulerJCnt_bounds k
  have hk_q2_q1 : |(k : ℝ) * q₂ - t * q₁| ≤ 8 * t ^ 2 := by
    have hsplit : (k : ℝ) * q₂ - t * q₁ = (k : ℝ) * (q₂ - t * s ^ 2) - t * (q₁ - s) := by
      have : (k : ℝ) * (t * s ^ 2) = t * s := by
        calc (k : ℝ) * (t * s ^ 2) = ((k : ℝ) * s) * (t * s) := by ring
          _ = t * s := by rw [hks, one_mul]
      linarith only [this]
    rw [hsplit]
    calc |(k : ℝ) * (q₂ - t * s ^ 2) - t * (q₁ - s)|
        ≤ |(k : ℝ) * (q₂ - t * s ^ 2)| + |t * (q₁ - s)| := abs_sub _ _
      _ = (k : ℝ) * |q₂ - t * s ^ 2| + t * |q₁ - s| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hk0.le, abs_of_nonneg ht0.le]
      _ ≤ (k : ℝ) * (6 * s ^ 2 * t ^ 2) + t * (2 * s * t) := by gcongr
      _ = 6 * ((k : ℝ) * s) * s * t ^ 2 + 2 * s * t ^ 2 := by ring
      _ = 8 * s * t ^ 2 := by rw [hks]; ring
      _ ≤ 8 * t ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hs1]) (sq_nonneg t)
  have hM_coeff : |q₁ ^ 12 * q₂ * (k : ℝ) ^ 4 - t * s ^ 10| ≤ 30 * (k : ℝ) ^ 2 * t ^ 2 := by
    have hs10 : t * s ^ 10 = (k : ℝ) ^ 4 * (s ^ 12 * (t * s ^ 2)) := by
      symm
      calc (k : ℝ) ^ 4 * (s ^ 12 * (t * s ^ 2))
          = ((k : ℝ) * s) ^ 4 * (t * s ^ 10) := by ring
        _ = t * s ^ 10 := by rw [hks, one_pow, one_mul]
    have hsplit : q₁ ^ 12 * q₂ * (k : ℝ) ^ 4 - t * s ^ 10 =
        (k : ℝ) ^ 4 * (q₁ ^ 12 * (q₂ - t * s ^ 2) + (q₁ ^ 12 - s ^ 12) * (t * s ^ 2)) := by
      rw [hs10]; ring
    have hpow12 : |q₁ ^ 12 - s ^ 12| ≤ 24 * s * t := by
      calc |q₁ ^ 12 - s ^ 12| ≤ (12 : ℕ) * |q₁ - s| := abs_pow_sub_pow_le hq₁.1 hq₁.2 hs0 hs1 12
        _ ≤ 12 * (2 * s * t) := by push_cast; linarith only [hq₁_err]
        _ = 24 * s * t := by ring
    rw [hsplit, abs_mul, abs_of_nonneg (pow_nonneg hk0.le 4)]
    have hts2_nn : 0 ≤ t * s ^ 2 := mul_nonneg ht0.le (sq_nonneg s)
    calc (k : ℝ) ^ 4 * |q₁ ^ 12 * (q₂ - t * s ^ 2) + (q₁ ^ 12 - s ^ 12) * (t * s ^ 2)|
        ≤ (k : ℝ) ^ 4 * (|q₁ ^ 12 * (q₂ - t * s ^ 2)| + |(q₁ ^ 12 - s ^ 12) * (t * s ^ 2)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg hk0.le 4)
      _ = (k : ℝ) ^ 4 * (q₁ ^ 12 * |q₂ - t * s ^ 2| + |q₁ ^ 12 - s ^ 12| * (t * s ^ 2)) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hq₁_12.1, abs_of_nonneg hts2_nn]
      _ ≤ (k : ℝ) ^ 4 * (1 * (6 * s ^ 2 * t ^ 2) + (24 * s * t) * (t * s ^ 2)) := by
          gcongr
          exact hq₁_12.2
      _ = (6 * ((k : ℝ) * s) ^ 2 * (k : ℝ) ^ 2 + 24 * ((k : ℝ) * s) ^ 3 * (k : ℝ)) * t ^ 2 := by
          ring
      _ = (6 * (k : ℝ) ^ 2 + 24 * (k : ℝ)) * t ^ 2 := by rw [hks]; ring
      _ ≤ 30 * (k : ℝ) ^ 2 * t ^ 2 := by
          have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
            simpa only [pow_one] using pow_le_pow_right₀ hk1 (by decide : 1 ≤ 2)
          exact mul_le_mul_of_nonneg_right (by linarith only [hk2]) (sq_nonneg t)
  have hmain : |q₁ ^ 12 * q₂ * rulerHCnt k - t * (q₁ ^ 13 * rulerJCnt k - s ^ 10 * M)| ≤
      (16 * (k : ℝ) ^ 3 + 60 * (k : ℝ) ^ 2) * t ^ 2 := by
    have hsplit : q₁ ^ 12 * q₂ * rulerHCnt k - t * (q₁ ^ 13 * rulerJCnt k - s ^ 10 * M) =
        q₁ ^ 12 * ((k : ℝ) * q₂ - t * q₁) * rulerJCnt k -
          (q₁ ^ 12 * q₂ * (k : ℝ) ^ 4 - t * s ^ 10) * M := by
      rw [hHJ]; ring
    rw [hsplit]
    calc |q₁ ^ 12 * ((k : ℝ) * q₂ - t * q₁) * rulerJCnt k -
            (q₁ ^ 12 * q₂ * (k : ℝ) ^ 4 - t * s ^ 10) * M|
        ≤ |q₁ ^ 12 * ((k : ℝ) * q₂ - t * q₁) * rulerJCnt k| +
            |(q₁ ^ 12 * q₂ * (k : ℝ) ^ 4 - t * s ^ 10) * M| := abs_sub _ _
      _ = q₁ ^ 12 * |(k : ℝ) * q₂ - t * q₁| * rulerJCnt k +
            |q₁ ^ 12 * q₂ * (k : ℝ) ^ 4 - t * s ^ 10| * M := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hq₁_12.1, abs_of_nonneg hJ_bd.1,
            abs_of_nonneg hM0]
      _ ≤ 1 * (8 * t ^ 2) * (2 * (k : ℝ) ^ 3) + (30 * (k : ℝ) ^ 2 * t ^ 2) * 2 := by
          gcongr
          · exact hJ_bd.1
          · exact hq₁_12.2
          · exact hJ_bd.2
      _ = (16 * (k : ℝ) ^ 3 + 60 * (k : ℝ) ^ 2) * t ^ 2 := by ring
  have hdecomp : H - t * (J - s ^ 10 * M) =
      (H - q₁ ^ 12 * q₂ * rulerHCnt k) +
      (q₁ ^ 12 * q₂ * rulerHCnt k - t * (q₁ ^ 13 * rulerJCnt k - s ^ 10 * M)) -
      t * (J - q₁ ^ 13 * rulerJCnt k) := by ring
  have htJ : |t * (J - q₁ ^ 13 * rulerJCnt k)| ≤ 6 * (k : ℝ) ^ 4 * t ^ 2 := by
    rw [abs_mul, abs_of_nonneg ht0.le]
    calc t * |J - q₁ ^ 13 * rulerJCnt k| ≤ t * (6 * (k : ℝ) ^ 4 * t) :=
          mul_le_mul_of_nonneg_left hJ ht0.le
      _ = 6 * (k : ℝ) ^ 4 * t ^ 2 := by ring
  have hcoeff : 6 * (k : ℝ) ^ 5 + (16 * (k : ℝ) ^ 3 + 60 * (k : ℝ) ^ 2) + 6 * (k : ℝ) ^ 4 ≤
      200 * (k : ℝ) ^ 5 := by
    have h0 : 0 ≤ (k : ℝ) ^ 5 := pow_nonneg hk0.le 5
    linarith only [hkp.1, hkp.2.1, hkp.2.2, h0]
  rw [hdecomp]
  calc |(H - q₁ ^ 12 * q₂ * rulerHCnt k) +
          (q₁ ^ 12 * q₂ * rulerHCnt k - t * (q₁ ^ 13 * rulerJCnt k - s ^ 10 * M)) -
          t * (J - q₁ ^ 13 * rulerJCnt k)|
      ≤ |(H - q₁ ^ 12 * q₂ * rulerHCnt k) +
          (q₁ ^ 12 * q₂ * rulerHCnt k - t * (q₁ ^ 13 * rulerJCnt k - s ^ 10 * M))| +
          |t * (J - q₁ ^ 13 * rulerJCnt k)| := abs_sub _ _
    _ ≤ |H - q₁ ^ 12 * q₂ * rulerHCnt k| +
          |q₁ ^ 12 * q₂ * rulerHCnt k - t * (q₁ ^ 13 * rulerJCnt k - s ^ 10 * M)| +
          |t * (J - q₁ ^ 13 * rulerJCnt k)| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 6 * (k : ℝ) ^ 5 * t ^ 2 + (16 * (k : ℝ) ^ 3 + 60 * (k : ℝ) ^ 2) * t ^ 2 +
          6 * (k : ℝ) ^ 4 * t ^ 2 := by linarith only [hH, hmain, htJ]
    _ = (6 * (k : ℝ) ^ 5 + (16 * (k : ℝ) ^ 3 + 60 * (k : ℝ) ^ 2) + 6 * (k : ℝ) ^ 4) * t ^ 2 := by
        ring
    _ ≤ 200 * (k : ℝ) ^ 5 * t ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg t)

/-- **Quadratic `O_k(a ^ 4)` second-hit identity `(1)`.**
For fixed `k ≥ 1`, there exists `C ≥ 0` (independent of `a`) such that for all `0 < a ≤ 1 / 2`
(`t = a ^ 2`, `s = (k : ℝ)⁻¹`) and every center port `x : Port18`,
`|rulerH (cutProb ce) x - a ^ 2 * (rulerJ (cutProb ce) x - s ^ 10 * ((1 - s) ^ 2 / 2 +`
`s ^ 2 * (1 - s)))|` is at most `C * a ^ 4`. -/
theorem ruler_secondHit_asymptotic (k : ℕ) (hk : 0 < k) {L : Type} {x₀ y₀ : Port18}
    (hxy : x₀ ≠ y₀) (hg : x₀.1 = y₀.1) (thresh : L → Fin (k + 1)) :
    let s : ℝ := (k : ℝ)⁻¹
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 2),
      let ce := rulerContactExp k hk x₀ y₀ thresh (a ^ 2) (sq_pos_of_pos ha0) (by nlinarith)
      ∀ x : Port18,
        |rulerH (cutProb ce) x -
          a ^ 2 * (rulerJ (cutProb ce) x - s ^ 10 * ((1 - s) ^ 2 / 2 + s ^ 2 * (1 - s)))| ≤
          C * a ^ 4 := by
  dsimp only
  refine ⟨200 * (k : ℝ) ^ 5, by positivity, fun {a} ha0 ha x => ?_⟩
  have ht0 : 0 < a ^ 2 := sq_pos_of_pos ha0
  have ht_half : a ^ 2 ≤ 1 / 2 := by nlinarith
  have hH := rulerH_approx k hk hxy hg thresh ht0 ht_half x
  have hJ := rulerJ_approx k hk hxy hg thresh ht0 ht_half x
  have hres := ruler_secondHit_algebra hk ht0 ht_half hH hJ
  have ha4 : (a ^ 2) ^ 2 = a ^ 4 := by ring
  simpa only [ha4] using hres

/-- **Complete asymptotic realization of the 18-port name ruler**:
for every `k ≥ 1`, `thresh : L → Fin (k + 1)`, and tolerance factor `c > 0`, for all sufficiently
small `a > 0`, `rulerContactExp` satisfies `RulerCutBounds` at tolerances `(c * a, c * a ^ 3)`,
environment covariance `= 0`, and output hits within `c * a` of `thresh l / k` and
`(k - thresh l) / k`. -/
theorem exists_ruler_realization (k : ℕ) (hk : 0 < k) {L : Type} {x₀ y₀ : Port18}
    (hxy : x₀ ≠ y₀) (hg : x₀.1 = y₀.1) (thresh : L → Fin (k + 1)) {c : ℝ} (hc : 0 < c) :
    let s : ℝ := (k : ℝ)⁻¹
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ {a : ℝ} (ha0 : 0 < a), a ≤ a₀ →
      ∃ hlt : a ^ 2 < 1,
        let ce := rulerContactExp k hk x₀ y₀ thresh (a ^ 2) (sq_pos_of_pos ha0) hlt
        RulerCutBounds (cutProb ce) a s (c * a) (c * a ^ 3) ∧
        (∀ c₁ c₂ : RulerCut, ce.envCov (condCutProb ce c₁) (condCutProb ce c₂) = 0) ∧
        (∀ l : L, |outputHit ce l x₀ - ((thresh l).val : ℝ) / (k : ℝ)| ≤ c * a) ∧
        (∀ l : L, |outputHit ce l y₀ - ((k - (thresh l).val : ℕ) : ℝ) / (k : ℝ)| ≤ c * a) := by
  dsimp only
  obtain ⟨C₁, hC₁, hlead⟩ := ruler_leading_cuts_and_outputs k hk hxy hg thresh
  obtain ⟨C₂, hC₂, hsec⟩ := ruler_secondHit_asymptotic k hk hxy hg thresh
  set C := max C₁ C₂
  have hC0 : 0 ≤ C := le_max_of_le_left hC₁
  set a₀ := min (1 / 2) (c / (C + 1))
  have ha₀_pos : 0 < a₀ := lt_min (by norm_num) (by positivity)
  refine ⟨a₀, ha₀_pos, fun {a} ha0 ha => ?_⟩
  have ha_half : a ≤ 1 / 2 := ha.trans (min_le_left _ _)
  have ha_c : a ≤ c / (C + 1) := ha.trans (min_le_right _ _)
  have hCa : C * a ≤ c := by
    have h1 : (C + 1) * a ≤ c := (le_div_iff₀' (by positivity)).1 ha_c
    nlinarith
  have hlt : a ^ 2 < 1 := by nlinarith
  refine ⟨hlt, ?_, fun c₁ c₂ => rulerContactExp_envCov_eq_zero k hk x₀ y₀ thresh _ _ _ _ _, ?_, ?_⟩
  · have hex := ruler_exact_cuts k hk hxy hg thresh (sq_pos_of_pos ha0) hlt
    have hl := hlead ha0 ha_half
    have hs := hsec ha0 ha_half
    have hC₁a : C₁ * a ^ 2 ≤ c * a := by
      have : C₁ * a ≤ C * a := mul_le_mul_of_nonneg_right (le_max_left _ _) ha0.le
      nlinarith
    have hC₂a : C₂ * a ^ 4 ≤ c * a ^ 3 := by
      have : C₂ * a ≤ C * a := mul_le_mul_of_nonneg_right (le_max_right _ _) ha0.le
      have ha3 : 0 ≤ a ^ 3 := pow_nonneg ha0.le 3
      calc C₂ * a ^ 4 = (C₂ * a) * a ^ 3 := by ring
        _ ≤ c * a ^ 3 := mul_le_mul_of_nonneg_right (this.trans hCa) ha3
    have hca3_nn : 0 ≤ c * a ^ 3 := by positivity
    refine
      { forbidden := fun e he => by rw [hex.1 e he, sub_self, abs_zero]; exact hca3_nn
        triple := fun tr htr => by
          obtain ⟨h1, h2, h3⟩ := hex.2.1 tr htr
          rw [h1, h2, h3, sub_self, abs_zero]; exact ⟨hca3_nn, hca3_nn, hca3_nn⟩
        display := fun P => (hl.1 P).trans hC₁a
        twoDisplay := fun P Q hPQ => (hl.2.1 P Q hPQ).trans hC₁a
        isolated := fun P Q hPQ ch v hv => by
          rw [hex.2.2.1 P Q hPQ ch v hv, abs_zero]; exact hca3_nn
        treeSum := fun P Q hPQ e he => by
          rw [hex.2.2.2 P Q hPQ e he, sub_self, abs_zero]; exact hca3_nn
        mr := fun P Q hPQ r => (hl.2.2.1 P Q hPQ r).trans hC₁a
        fullAgree := hl.2.2.2.1.trans hC₁a
        oneOpp := fun x P hP S hSne hSu => (hl.2.2.2.2.1 x P hP S hSne hSu).trans hC₁a
        tieReport := fun x => (hl.2.2.2.2.2.1 x).trans hC₁a
        tieMismatch := fun x => (hl.2.2.2.2.2.2.1 x).trans hC₁a
        secondHit := fun x => (hs x).trans hC₂a }
  · intro l
    have hC₁a : C₁ * a ^ 2 ≤ c * a := by
      have : C₁ * a ≤ C * a := mul_le_mul_of_nonneg_right (le_max_left _ _) ha0.le
      nlinarith
    exact ((hlead ha0 ha_half).2.2.2.2.2.2.2.1 l).trans hC₁a
  · intro l
    have hC₁a : C₁ * a ^ 2 ≤ c * a := by
      have : C₁ * a ≤ C * a := mul_le_mul_of_nonneg_right (le_max_left _ _) ha0.le
      nlinarith
    exact ((hlead ha0 ha_half).2.2.2.2.2.2.2.2 l).trans hC₁a

end Percolation.SiteRuler
