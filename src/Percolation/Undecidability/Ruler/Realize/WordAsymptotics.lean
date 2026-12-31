/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Ruler.Realize.Network
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Small-rate estimates for the active name law

See `GUIDE.md` §10. The geometric sum for the probability of a hit controls the conditional
weights of one and two names. Counting triples bounds the remaining mass.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteRuler

open SiteRegister

private lemma siteProb_div_bounds {k : ℕ} (hk : 0 < k) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) :
    (k : ℝ)⁻¹ ≤ siteProb k t / t ∧ siteProb k t / t ≤ (k : ℝ)⁻¹ * (1 + 2 * t) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hp := siteProb_mem_Ioo hk ht0 (by linarith)
  set p := siteProb k t
  set u := 1 - p
  have hu0 : 0 ≤ u := by linarith [hp.2]
  have hu1 : u ≤ 1 := by linarith [hp.1]
  have huk : u ^ k = 1 - t := by
    exact one_sub_siteProb_pow hk (by linarith : t ≤ 1)
  have hsum : t = p * ∑ j ∈ range k, u ^ j := by
    have h := (mul_neg_geom_sum u k).symm
    rw [huk] at h
    have h1u : 1 - u = p := by simp [u]
    rw [h1u] at h
    linarith
  have hS_le : ∑ j ∈ range k, u ^ j ≤ k := by
    calc ∑ j ∈ range k, u ^ j ≤ ∑ _j ∈ range k, (1 : ℝ) :=
          sum_le_sum fun j _ => pow_le_one₀ hu0 hu1
      _ = k := by simp
  have hS_ge : (k : ℝ) * (1 - t) ≤ ∑ j ∈ range k, u ^ j := by
    calc (k : ℝ) * (1 - t) = ∑ _j ∈ range k, (1 - t) := by
          simp only [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ range k, u ^ j := sum_le_sum fun j hj => by
          rw [← huk]
          exact pow_le_pow_of_le_one hu0 hu1 (mem_range.1 hj).le
  constructor
  · have hpk : t ≤ p * k := by
      calc t = p * ∑ j ∈ range k, u ^ j := hsum
        _ ≤ p * k := mul_le_mul_of_nonneg_left hS_le hp.1.le
    rw [inv_le_iff_one_le_mul₀ hk0, div_mul_eq_mul_div, one_le_div ht0]
    linarith
  · have h1t0 : 0 < 1 - t := by linarith
    have hpk1t : p * ((k : ℝ) * (1 - t)) ≤ t := by
      calc p * ((k : ℝ) * (1 - t)) ≤ p * ∑ j ∈ range k, u ^ j :=
            mul_le_mul_of_nonneg_left hS_ge hp.1.le
        _ = t := hsum.symm
    have h1 : (p / t) * k * (1 - t) ≤ 1 := by
      have : (p / t) * k * (1 - t) = p * ((k : ℝ) * (1 - t)) / t := by ring
      rw [this, div_le_one ht0]
      exact hpk1t
    have h2 : (1 : ℝ) ≤ (1 - t) * (1 + 2 * t) := by nlinarith
    have h3 : (p / t) * k ≤ 1 + 2 * t := by
      nlinarith [h1, h2, h1t0]
    calc p / t = (k : ℝ)⁻¹ * ((p / t) * k) := by field_simp [hk0.ne']
      _ ≤ (k : ℝ)⁻¹ * (1 + 2 * t) :=
        mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hk0.le)

/-- Conditional probability of a prescribed singleton name. -/
noncomputable def rulerSingletonProb (k : ℕ) (t : ℝ) : ℝ :=
  siteProb k t * (1 - siteProb k t) ^ (k - 1) / t

/-- Conditional probability of a prescribed unordered pair of distinct names. -/
noncomputable def rulerPairProb (k : ℕ) (t : ℝ) : ℝ :=
  siteProb k t ^ 2 * (1 - siteProb k t) ^ (k - 2) / t

private lemma ruler_wordWeight_eq (k : ℕ) (hk : 0 < k) {L : Type} (x₀ y₀ : Port18)
    (thresh : L → Fin (k + 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (i : Fin 18)
    (W : Finset (Fin k)) :
    (rulerContactExp k hk x₀ y₀ thresh t ht0 ht1).wordWeight () i W =
      siteProb k t ^ W.card * (1 - siteProb k t) ^ (k - W.card) := by
  unfold ContactExperiment.wordWeight rulerContactExp bernWeight
  dsimp only
  rw [← prod_filter_mul_prod_filter_not univ (fun c : Fin k => c ∈ W)]
  have h1 : ∏ x ∈ univ.filter (fun c : Fin k => c ∈ W),
      (if decide (x ∈ W) = true then siteProb k t else 1 - siteProb k t) =
      siteProb k t ^ W.card := by
    have hflt : univ.filter (fun c : Fin k => c ∈ W) = W := by ext c; simp
    rw [hflt]
    calc ∏ x ∈ W, (if decide (x ∈ W) = true then siteProb k t else 1 - siteProb k t)
        = ∏ _x ∈ W, siteProb k t := prod_congr rfl fun x hx => by simp [hx]
      _ = siteProb k t ^ W.card := by simp
  have h2 : ∏ x ∈ univ.filter (fun c : Fin k => c ∉ W),
      (if decide (x ∈ W) = true then siteProb k t else 1 - siteProb k t) =
      (1 - siteProb k t) ^ (k - W.card) := by
    have hflt : univ.filter (fun c : Fin k => c ∉ W) = Wᶜ := by ext c; simp
    rw [hflt]
    calc ∏ x ∈ Wᶜ, (if decide (x ∈ W) = true then siteProb k t else 1 - siteProb k t)
        = ∏ _x ∈ Wᶜ, (1 - siteProb k t) := prod_congr rfl fun x hx => by
            simp [mem_compl.1 hx]
      _ = (1 - siteProb k t) ^ Wᶜ.card := by simp
      _ = (1 - siteProb k t) ^ (k - W.card) := by rw [card_compl, Fintype.card_fin]
  rw [h1, h2]

/-- An active word has the normalized weight given by its cardinality. -/
lemma ruler_activeWordProb_eq (k : ℕ) (hk : 0 < k) {L : Type} (x₀ y₀ : Port18)
    (thresh : L → Fin (k + 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (i : Fin 18)
    {W : Finset (Fin k)} (hW : W.Nonempty) :
    (rulerContactExp k hk x₀ y₀ thresh t ht0 ht1).activeWordProb () i W =
      siteProb k t ^ W.card * (1 - siteProb k t) ^ (k - W.card) / t := by
  have hw := ruler_wordWeight_eq k hk x₀ y₀ thresh ht0 ht1 i W
  change (if W.Nonempty then
      (rulerContactExp k hk x₀ y₀ thresh t ht0 ht1).wordWeight () i W / t else 0) = _
  rw [ite_eq_left_iff.2 (fun h => absurd hW h), hw]

/-- Every singleton has the same active probability. -/
lemma ruler_activeWordProb_singleton (k : ℕ) (hk : 0 < k) {L : Type} (x₀ y₀ : Port18)
    (thresh : L → Fin (k + 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (i : Fin 18) (c : Fin k) :
    (rulerContactExp k hk x₀ y₀ thresh t ht0 ht1).activeWordProb () i {c} =
      rulerSingletonProb k t := by
  refine (ruler_activeWordProb_eq k hk x₀ y₀ thresh ht0 ht1 i (singleton_nonempty c)).trans ?_
  simp [rulerSingletonProb]

private lemma ruler_activeWordProb_pair (k : ℕ) (hk : 0 < k) {L : Type} (x₀ y₀ : Port18)
    (thresh : L → Fin (k + 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (i : Fin 18)
    {c₁ c₂ : Fin k} (hne : c₁ ≠ c₂) :
    (rulerContactExp k hk x₀ y₀ thresh t ht0 ht1).activeWordProb () i {c₁, c₂} =
      rulerPairProb k t := by
  refine (ruler_activeWordProb_eq k hk x₀ y₀ thresh ht0 ht1 i (insert_nonempty c₁ {c₂})).trans ?_
  rw [card_pair hne]
  rfl

/-- First-order error for the active mass of one name. -/
lemma abs_rulerSingletonProb_sub_le {k : ℕ} (hk : 0 < k) {t : ℝ} (ht0 : 0 < t)
    (ht : t ≤ 1 / 2) :
    |rulerSingletonProb k t - (k : ℝ)⁻¹| ≤ 2 * (k : ℝ)⁻¹ * t := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hs0 : (0 : ℝ) ≤ (k : ℝ)⁻¹ := inv_nonneg.2 hk0.le
  have hp := siteProb_mem_Ioo hk ht0 (by linarith)
  obtain ⟨hlo, hhi⟩ := siteProb_div_bounds hk ht0 ht
  set p := siteProb k t
  set u := 1 - p
  have hu0 : 0 ≤ u := by linarith [hp.2]
  have hu1 : u ≤ 1 := by linarith [hp.1]
  have huk : u ^ k = 1 - t := by
    exact one_sub_siteProb_pow hk (by linarith : t ≤ 1)
  have hu_ge : 1 - t ≤ u ^ (k - 1) := by
    rw [← huk]
    exact pow_le_pow_of_le_one hu0 hu1 (Nat.sub_le k 1)
  have hu_le : u ^ (k - 1) ≤ 1 := pow_le_one₀ hu0 hu1
  have hval : rulerSingletonProb k t = (p / t) * u ^ (k - 1) := by
    unfold rulerSingletonProb; ring
  rw [hval, abs_le]
  constructor
  · have h1 : (k : ℝ)⁻¹ * (1 - t) ≤ (p / t) * u ^ (k - 1) :=
      mul_le_mul hlo hu_ge (by linarith) (div_nonneg hp.1.le ht0.le)
    nlinarith [hs0, ht0]
  · have h2 : (p / t) * u ^ (k - 1) ≤ (k : ℝ)⁻¹ * (1 + 2 * t) * 1 :=
      mul_le_mul hhi hu_le (pow_nonneg hu0 _) (by positivity)
    linarith

/-- Second-order error for the active mass of a specified pair. -/
lemma abs_rulerPairProb_sub_le {k : ℕ} (hk : 0 < k) {t : ℝ} (ht0 : 0 < t)
    (ht : t ≤ 1 / 2) :
    |rulerPairProb k t - t * (k : ℝ)⁻¹ ^ 2| ≤ 6 * (k : ℝ)⁻¹ ^ 2 * t ^ 2 := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hs0 : (0 : ℝ) ≤ (k : ℝ)⁻¹ := inv_nonneg.2 hk0.le
  have hp := siteProb_mem_Ioo hk ht0 (by linarith)
  obtain ⟨hlo, hhi⟩ := siteProb_div_bounds hk ht0 ht
  set p := siteProb k t
  set u := 1 - p
  have hu0 : 0 ≤ u := by linarith [hp.2]
  have hu1 : u ≤ 1 := by linarith [hp.1]
  have huk : u ^ k = 1 - t := by
    exact one_sub_siteProb_pow hk (by linarith : t ≤ 1)
  have hu_ge : 1 - t ≤ u ^ (k - 2) := by
    rw [← huk]
    exact pow_le_pow_of_le_one hu0 hu1 (Nat.sub_le k 2)
  have hu_le : u ^ (k - 2) ≤ 1 := pow_le_one₀ hu0 hu1
  have hval : rulerPairProb k t = t * (p / t) ^ 2 * u ^ (k - 2) := by
    unfold rulerPairProb
    dsimp only [p, u]
    field_simp [ht0.ne']
  have hsq_lo : (k : ℝ)⁻¹ ^ 2 ≤ (p / t) ^ 2 := pow_le_pow_left₀ hs0 hlo 2
  have hsq_hi : (p / t) ^ 2 ≤ (k : ℝ)⁻¹ ^ 2 * (1 + 2 * t) ^ 2 := by
    have h1 : (p / t) ^ 2 ≤ ((k : ℝ)⁻¹ * (1 + 2 * t)) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hp.1.le ht0.le) hhi 2
    linarith only [h1, show ((k : ℝ)⁻¹ * (1 + 2 * t)) ^ 2 = (k : ℝ)⁻¹ ^ 2 * (1 + 2 * t) ^ 2 by ring]
  have h12t : (1 + 2 * t) ^ 2 ≤ 1 + 6 * t := by nlinarith only [ht0, ht]
  rw [hval, abs_le]
  constructor
  · have h1 : t * (k : ℝ)⁻¹ ^ 2 * (1 - t) ≤ t * (p / t) ^ 2 * u ^ (k - 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsq_lo ht0.le) hu_ge (by linarith only [ht])
        (mul_nonneg ht0.le (sq_nonneg _))
    have h0 : 0 ≤ (k : ℝ)⁻¹ ^ 2 * t ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith only [h1, h0]
  · have h2 : t * (p / t) ^ 2 * u ^ (k - 2) ≤ t * ((k : ℝ)⁻¹ ^ 2 * (1 + 2 * t) ^ 2) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsq_hi ht0.le) hu_le (pow_nonneg hu0 _)
        (mul_nonneg ht0.le (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    have h3 : t * ((k : ℝ)⁻¹ ^ 2 * (1 + 2 * t) ^ 2) ≤ t * ((k : ℝ)⁻¹ ^ 2 * (1 + 6 * t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h12t (sq_nonneg _)) ht0.le
    linarith only [h2, h3]

private lemma sum_ruler_wordWeight_superset (k : ℕ) (hk : 0 < k) {L : Type} (x₀ y₀ : Port18)
    (thresh : L → Fin (k + 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (i : Fin 18)
    (A : Finset (Fin k)) :
    ∑ W : Finset (Fin k) with A ⊆ W,
      (rulerContactExp k hk x₀ y₀ thresh t ht0 ht1).wordWeight () i W =
        siteProb k t ^ A.card := by
  set p := siteProb k t
  have hprod : ∑ B ∈ Aᶜ.powerset, p ^ B.card * (1 - p) ^ (Aᶜ \ B).card = 1 := by
    have h := Finset.prod_add (fun _ : Fin k => p) (fun _ : Fin k => 1 - p) Aᶜ
    simp only [add_sub_cancel, prod_const_one, prod_const] at h
    exact h.symm
  calc ∑ W : Finset (Fin k) with A ⊆ W,
        (rulerContactExp k hk x₀ y₀ thresh t ht0 ht1).wordWeight () i W
      = ∑ B ∈ Aᶜ.powerset, p ^ A.card * (p ^ B.card * (1 - p) ^ (Aᶜ \ B).card) := by
        refine (Finset.sum_nbij (fun B => A ∪ B) ?_ ?_ ?_ ?_).symm
        · intro B _
          simp
        · intro B₁ hB₁ B₂ hB₂ hEq
          dsimp only at hEq
          have hd₁ : Disjoint A B₁ := disjoint_compl_right.mono_right (mem_powerset.1 hB₁)
          have hd₂ : Disjoint A B₂ := disjoint_compl_right.mono_right (mem_powerset.1 hB₂)
          have h1 : (A ∪ B₁) \ A = B₁ := union_sdiff_cancel_left hd₁
          have h2 : (A ∪ B₂) \ A = B₂ := union_sdiff_cancel_left hd₂
          rw [← h1, hEq, h2]
        · intro W hW
          have hAW : A ⊆ W := (mem_filter.1 hW).2
          refine ⟨W \ A, mem_powerset.2 ?_, union_sdiff_of_subset hAW⟩
          intro c hc
          exact mem_compl.2 (mem_sdiff.1 hc).2
        · intro B hB
          have hBsub : B ⊆ Aᶜ := mem_powerset.1 hB
          have hd : Disjoint A B := disjoint_compl_right.mono_right hBsub
          have hw := ruler_wordWeight_eq k hk x₀ y₀ thresh ht0 ht1 i (A ∪ B)
          refine (?_ : p ^ A.card * (p ^ B.card * (1 - p) ^ (Aᶜ \ B).card) =
              p ^ (A ∪ B).card * (1 - p) ^ (k - (A ∪ B).card)).trans hw.symm
          rw [card_union_of_disjoint hd, pow_add, mul_assoc]
          congr 1; congr 1; congr 1
          have hc1 : Aᶜ.card = k - A.card := by rw [card_compl, Fintype.card_fin]
          have hc2 : (Aᶜ \ B).card = Aᶜ.card - B.card := by
            rw [card_sdiff, inter_eq_left.2 hBsub]
          have hleA : A.card ≤ k := by simpa using card_le_univ A
          have hleB : B.card ≤ Aᶜ.card := card_le_card hBsub
          rw [hc2, hc1]
          omega
    _ = p ^ A.card * ∑ B ∈ Aᶜ.powerset, p ^ B.card * (1 - p) ^ (Aᶜ \ B).card := by
        rw [mul_sum]
    _ = p ^ A.card := by rw [hprod, mul_one]

private lemma sum_ruler_activeWordProb_card_ge (k : ℕ) (hk : 0 < k) {L : Type} (x₀ y₀ : Port18)
    (thresh : L → Fin (k + 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (i : Fin 18)
    (m : ℕ) (hm : 1 ≤ m) :
    ∑ W : Finset (Fin k) with m ≤ W.card,
      (rulerContactExp k hk x₀ y₀ thresh t ht0 ht1).activeWordProb () i W ≤
        (k.choose m : ℝ) * siteProb k t ^ m / t := by
  let wgt : Finset (Fin k) → ℝ :=
    fun W => (rulerContactExp k hk x₀ y₀ thresh t ht0 ht1).wordWeight () i W
  have hwgt_nn : ∀ W, 0 ≤ wgt W := fun W =>
    (rulerContactExp k hk x₀ y₀ thresh t ht0 ht1).wordWeight_nonneg () i W
  have hle : ∑ W : Finset (Fin k) with m ≤ W.card, wgt W ≤
      (k.choose m : ℝ) * siteProb k t ^ m := by
    calc ∑ W : Finset (Fin k) with m ≤ W.card, wgt W
        ≤ ∑ W : Finset (Fin k) with m ≤ W.card,
            ∑ A ∈ powersetCard m (univ : Finset (Fin k)),
              if A ⊆ W then wgt W else 0 := by
          refine sum_le_sum fun W hW => ?_
          have hmW : m ≤ W.card := (mem_filter.1 hW).2
          obtain ⟨A, hAW, hAcard⟩ := exists_subset_card_eq hmW
          have hAmem : A ∈ powersetCard m (univ : Finset (Fin k)) :=
            mem_powersetCard.2 ⟨subset_univ _, hAcard⟩
          calc wgt W = if A ⊆ W then wgt W else 0 := by simp [hAW]
            _ ≤ ∑ A' ∈ powersetCard m (univ : Finset (Fin k)),
                  if A' ⊆ W then wgt W else 0 :=
                single_le_sum (f := fun A' => if A' ⊆ W then wgt W else 0)
                  (fun A' _ => by
                    split_ifs
                    · exact hwgt_nn W
                    · exact le_rfl) hAmem
      _ ≤ ∑ W : Finset (Fin k),
            ∑ A ∈ powersetCard m (univ : Finset (Fin k)),
              if A ⊆ W then wgt W else 0 :=
          sum_le_univ_sum_of_nonneg fun W => sum_nonneg fun A _ => by
            split_ifs
            · exact hwgt_nn W
            · exact le_rfl
      _ = ∑ A ∈ powersetCard m (univ : Finset (Fin k)),
            ∑ W : Finset (Fin k) with A ⊆ W, wgt W := by
          rw [sum_comm]
          refine sum_congr rfl fun A _ => (sum_filter _ _).symm
      _ = ∑ A ∈ powersetCard m (univ : Finset (Fin k)), siteProb k t ^ m := by
          refine sum_congr rfl fun A hA => ?_
          exact (sum_ruler_wordWeight_superset k hk x₀ y₀ thresh ht0 ht1 i A).trans
            (by rw [(mem_powersetCard.1 hA).2])
      _ = (k.choose m : ℝ) * siteProb k t ^ m := by
          simp [card_powersetCard, Fintype.card_fin]
  have heq : ∑ W : Finset (Fin k) with m ≤ W.card,
      (rulerContactExp k hk x₀ y₀ thresh t ht0 ht1).activeWordProb () i W =
      (∑ W : Finset (Fin k) with m ≤ W.card, wgt W) / t := by
    rw [sum_div]
    refine sum_congr rfl fun W hW => ?_
    have hne : W.Nonempty := card_pos.1 (lt_of_lt_of_le hm (mem_filter.1 hW).2)
    change (if W.Nonempty then wgt W / t else 0) = wgt W / t
    exact ite_eq_left_iff.2 fun h => absurd hne h
  rw [heq]
  exact div_le_div_of_nonneg_right hle ht0.le

private lemma six_mul_choose_three (k : ℕ) : 6 * k.choose 3 = k * (k - 1) * (k - 2) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, mul_add, ih]
    have h2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    cases n with
    | zero => simp
    | succ m =>
      have h6 : 6 * (m + 1).choose 2 = 3 * ((m + 1) * m) := by
        have hm : 2 * (m + 1).choose 2 = (m + 1) * m := by simpa using h2
        omega
      have hs1 : m + 1 + 1 - 1 = m + 1 := by omega
      have hs2 : m + 1 + 1 - 2 = m := by omega
      have hs3 : m + 1 - 1 = m := by omega
      rw [hs1, hs2, hs3, h6]
      cases m with
      | zero => simp
      | succ r =>
        have hs4 : r + 1 - 1 = r := by omega
        have hs5 : r + 1 + 1 - 2 = r := by omega
        rw [hs5]
        ring

/-- **Active-word probability asymptotics.**
For `k ≥ 1`, `s = (k : ℝ)⁻¹`, and `0 < t ≤ 1 / 2`, the active-word probabilities of
`rulerContactExp` satisfy these bounds: singletons have probability `s + O_k(t)`, unordered
pairs have probability `t s² + O_k(t²)`, non-singletons sum to `O_k(t)`, and words of size `≥ 3`
sum to `O_k(t²)`. -/
theorem ruler_activeWord_asymptotics (k : ℕ) (hk : 0 < k) {L : Type} (x₀ y₀ : Port18)
    (thresh : L → Fin (k + 1)) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) (i : Fin 18) :
    let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 (by linarith)
    let s : ℝ := (k : ℝ)⁻¹
    (∀ c : Fin k, |ce.activeWordProb () i {c} - s| ≤ (4 * (k : ℝ) + 4) * t) ∧
    (∀ c₁ c₂ : Fin k, c₁ ≠ c₂ →
      |ce.activeWordProb () i {c₁, c₂} - t * s ^ 2| ≤ (16 * (k : ℝ) ^ 2 + 16) * t ^ 2) ∧
    (∑ W : Finset (Fin k) with 2 ≤ W.card, ce.activeWordProb () i W ≤ (k : ℝ) ^ 2 * t) ∧
    (∑ W : Finset (Fin k) with 3 ≤ W.card, ce.activeWordProb () i W ≤ (k : ℝ) ^ 3 * t ^ 2) := by
  dsimp only
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hs1 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
  have hs0 : (0 : ℝ) ≤ (k : ℝ)⁻¹ := inv_nonneg.2 (by linarith)
  have hp_hi : siteProb k t ≤ 2 * (k : ℝ)⁻¹ * t := by
    have h := (siteProb_div_bounds hk ht0 ht).2
    have h1 : siteProb k t / t ≤ 2 * (k : ℝ)⁻¹ :=
      h.trans ((mul_le_mul_of_nonneg_left (show 1 + 2 * t ≤ 2 by linarith only [ht]) hs0).trans
        (by linarith only))
    exact ((div_le_iff₀ ht0).1 h1).trans (by linarith only)
  have hp0 : 0 ≤ siteProb k t := (siteProb_mem_Ioo hk ht0 (by linarith only [ht])).1.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    have h1 := ruler_activeWordProb_singleton k hk x₀ y₀ thresh ht0 (by linarith only [ht]) i c
    have h := abs_rulerSingletonProb_sub_le hk ht0 ht
    calc |(rulerContactExp k hk x₀ y₀ thresh t ht0 (by linarith)).activeWordProb () i {c} -
            (k : ℝ)⁻¹|
        = |rulerSingletonProb k t - (k : ℝ)⁻¹| := by rw [h1]
      _ ≤ 2 * (k : ℝ)⁻¹ * t := h
      _ ≤ (4 * (k : ℝ) + 4) * t :=
          mul_le_mul_of_nonneg_right (by linarith only [hs1, hk1]) ht0.le
  · intro c₁ c₂ hne
    have h1 := ruler_activeWordProb_pair k hk x₀ y₀ thresh ht0 (by linarith only [ht]) i hne
    have h := abs_rulerPairProb_sub_le hk ht0 ht
    have hs2 : (k : ℝ)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ hs0 hs1
    have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
    calc |(rulerContactExp k hk x₀ y₀ thresh t ht0 (by linarith)).activeWordProb () i {c₁, c₂} -
            t * (k : ℝ)⁻¹ ^ 2|
        = |rulerPairProb k t - t * (k : ℝ)⁻¹ ^ 2| := by rw [h1]
      _ ≤ 6 * (k : ℝ)⁻¹ ^ 2 * t ^ 2 := h
      _ ≤ (16 * (k : ℝ) ^ 2 + 16) * t ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hs2, hk2]) (sq_nonneg t)
  · refine (sum_ruler_activeWordProb_card_ge k hk x₀ y₀ thresh ht0 (by linarith) i 2
      (by omega)).trans ?_
    have hch : 4 * k.choose 2 ≤ k ^ 4 := by
      have h2 : 2 * k.choose 2 = k * (k - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
      rcases lt_or_ge k 2 with hk2 | hk2
      · interval_cases k; decide
      · have h1 : k * (k - 1) ≤ k ^ 2 := by
          calc k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
            _ = k ^ 2 := (sq k).symm
        have h3 : 2 ≤ k ^ 2 := by nlinarith
        nlinarith
    have hchR : (4 : ℝ) * (k.choose 2 : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast hch
    have hpow : siteProb k t ^ 2 ≤ (2 * (k : ℝ)⁻¹ * t) ^ 2 :=
      pow_le_pow_left₀ hp0 hp_hi 2
    calc (k.choose 2 : ℝ) * siteProb k t ^ 2 / t
        ≤ (k.choose 2 : ℝ) * (2 * (k : ℝ)⁻¹ * t) ^ 2 / t :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) ht0.le
      _ = (4 * (k.choose 2 : ℝ)) * (k : ℝ)⁻¹ ^ 2 * t := by field_simp [ht0.ne']; ring
      _ ≤ (k : ℝ) ^ 4 * (k : ℝ)⁻¹ ^ 2 * t :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hchR (sq_nonneg _)) ht0.le
      _ = (k : ℝ) ^ 2 * t := by
          have hk_ne : (k : ℝ) ≠ 0 := by linarith
          field_simp [hk_ne]
  · refine (sum_ruler_activeWordProb_card_ge k hk x₀ y₀ thresh ht0 (by linarith) i 3
      (by omega)).trans ?_
    have hch : 8 * k.choose 3 ≤ k ^ 6 := by
      rcases lt_or_ge k 3 with hk3 | hk3
      · interval_cases k <;> decide
      · have h6 : 6 * k.choose 3 ≤ k ^ 3 := by
          rw [six_mul_choose_three]
          calc k * (k - 1) * (k - 2) ≤ k * k * k :=
                Nat.mul_le_mul (Nat.mul_le_mul_left k (Nat.sub_le k 1)) (Nat.sub_le k 2)
            _ = k ^ 3 := by ring
        have h3 : 2 ≤ k ^ 3 := by
          calc 2 ≤ 3 * 3 * 3 := by decide
            _ ≤ k * k * k := Nat.mul_le_mul (Nat.mul_le_mul hk3 hk3) hk3
            _ = k ^ 3 := by ring
        have h8 : 8 * k.choose 3 ≤ 2 * k ^ 3 := by omega
        calc 8 * k.choose 3 ≤ 2 * k ^ 3 := h8
          _ ≤ k ^ 3 * k ^ 3 := Nat.mul_le_mul_right (k ^ 3) h3
          _ = k ^ 6 := by ring
    have hchR : (8 : ℝ) * (k.choose 3 : ℝ) ≤ (k : ℝ) ^ 6 := by exact_mod_cast hch
    have hpow : siteProb k t ^ 3 ≤ (2 * (k : ℝ)⁻¹ * t) ^ 3 :=
      pow_le_pow_left₀ hp0 hp_hi 3
    calc (k.choose 3 : ℝ) * siteProb k t ^ 3 / t
        ≤ (k.choose 3 : ℝ) * (2 * (k : ℝ)⁻¹ * t) ^ 3 / t :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) ht0.le
      _ = (8 * (k.choose 3 : ℝ)) * (k : ℝ)⁻¹ ^ 3 * t ^ 2 := by field_simp [ht0.ne']; ring
      _ ≤ (k : ℝ) ^ 6 * (k : ℝ)⁻¹ ^ 3 * t ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hchR (pow_nonneg hs0 3)) (sq_nonneg t)
      _ = (k : ℝ) ^ 3 * t ^ 2 := by
          have hk_ne : (k : ℝ) ≠ 0 := by linarith
          field_simp [hk_ne]

end Percolation.SiteRuler
