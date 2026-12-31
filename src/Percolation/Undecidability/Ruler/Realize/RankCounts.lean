/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Ruler.Realize.Pinning

/-!
# Rank counts in the second-hit identity

See `GUIDE.md` §10. Count name pairs and rank comparisons exactly. The resulting identity
relates the quadratic multiple-hit count to the linear reading.
-/

@[expose] public section

open Finset

namespace Percolation.SiteRuler

/-- Positive unit shift means that the first rank is smaller. -/
lemma rankSignZ_eq_one_iff {k : ℕ} {a b : Fin k} : rankSignZ a b = 1 ↔ a < b := by
  unfold rankSignZ
  split_ifs with h1 h2
  · simp [h1, show (0 : ZMod 3) ≠ 1 by decide]
  · simp [h2]
  · simp [h2, show (2 : ZMod 3) ≠ 1 by decide]

/-- Shift two means that the second rank is smaller. -/
lemma rankSignZ_eq_two_iff {k : ℕ} {a b : Fin k} : rankSignZ a b = 2 ↔ b < a := by
  unfold rankSignZ
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h.ne, h, h.not_gt, show (1 : ZMod 3) ≠ 2 by decide]
  · simp [show (0 : ZMod 3) ≠ 2 by decide]
  · simp [h.ne', h.not_gt, h]

/-- The two weakly increasing signs encode weak order. -/
lemma rankSignZ_mem_le_iff {k : ℕ} {a b : Fin k} :
    rankSignZ a b ∈ ({0, 1} : Finset (ZMod 3)) ↔ a ≤ b := by
  simp only [mem_insert, mem_singleton, rankSignZ_eq_zero_iff, rankSignZ_eq_one_iff]
  exact ⟨fun h => h.elim le_of_eq le_of_lt, eq_or_lt_of_le⟩

/-- The two weakly decreasing signs encode reverse weak order. -/
lemma rankSignZ_mem_ge_iff {k : ℕ} {a b : Fin k} :
    rankSignZ a b ∈ ({0, 2} : Finset (ZMod 3)) ↔ b ≤ a := by
  simp only [mem_insert, mem_singleton, rankSignZ_eq_zero_iff, rankSignZ_eq_two_iff]
  exact ⟨fun h => h.elim (fun e => le_of_eq e.symm) le_of_lt,
    fun h => (lt_or_eq_of_le h).elim .inr (fun e => .inl e.symm)⟩

/-- Number of names strictly below a fixed name. -/
def ltCnt {k : ℕ} (c : Fin k) : ℕ :=
  (univ.filter fun a : Fin k => a < c).card

/-- Number of names strictly above a fixed name. -/
def gtCnt {k : ℕ} (c : Fin k) : ℕ :=
  (univ.filter fun a : Fin k => c < a).card

private lemma ltCnt_add_gtCnt {k : ℕ} (c : Fin k) : ltCnt c + 1 + gtCnt c = k := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (p := fun a => a < c)
  have h2 := card_filter_add_card_filter_not
    (s := (univ : Finset (Fin k)).filter (fun a => ¬a < c)) (p := fun a => a = c)
  have heq : ((univ : Finset (Fin k)).filter (fun a => ¬a < c)).filter (fun a => a = c) = {c} := by
    ext a; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨by simp [h], h⟩⟩
  have hgt : ((univ : Finset (Fin k)).filter (fun a => ¬a < c)).filter (fun a => a ≠ c) =
      univ.filter (fun a : Fin k => c < a) := by
    ext a; simp only [mem_filter, mem_univ, true_and, not_lt]
    exact ⟨fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne.symm, fun hlt => ⟨le_of_lt hlt, ne_of_gt hlt⟩⟩
  rw [heq, hgt, card_singleton] at h2
  simp only [card_univ, Fintype.card_fin] at h1
  unfold ltCnt gtCnt
  omega

/-- Count the weak lower segment by its complement. -/
lemma card_le_eq_sub_gtCnt {k : ℕ} (c : Fin k) :
    ((univ.filter fun a : Fin k => a ≤ c).card : ℝ) = (k : ℝ) - (gtCnt c : ℝ) := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (p := fun a => a ≤ c)
  simp only [not_le, card_univ, Fintype.card_fin] at h
  have hR : ((univ.filter fun a : Fin k => a ≤ c).card : ℝ) + (gtCnt c : ℝ) = (k : ℝ) := by
    exact_mod_cast h
  linarith

/-- Count the weak upper segment by its complement. -/
lemma card_ge_eq_sub_ltCnt {k : ℕ} (c : Fin k) :
    ((univ.filter fun a : Fin k => c ≤ a).card : ℝ) = (k : ℝ) - (ltCnt c : ℝ) := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (p := fun a => c ≤ a)
  simp only [not_le, card_univ, Fintype.card_fin] at h
  have hR : ((univ.filter fun a : Fin k => c ≤ a).card : ℝ) + (ltCnt c : ℝ) = (k : ℝ) := by
    exact_mod_cast h
  linarith

private lemma sum_ltCnt_eq {k : ℕ} (hk : 0 < k) :
    ∑ c : Fin k, (ltCnt c : ℝ) = (k : ℝ) ^ 2 * (1 - (k : ℝ)⁻¹) / 2 := by
  have hnat : ∑ c : Fin k, ltCnt c =
      (univ.filter fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 1).card := by
    simp only [ltCnt, card_filter, rankSignZ_eq_one_iff]
    rw [Fintype.sum_prod_type_right]
  have hcast : ∑ c : Fin k, (ltCnt c : ℝ) =
      ((univ.filter fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 1).card : ℝ) := by
    exact_mod_cast hnat
  rw [hcast, card_rankSignZ_eq hk 1]
  simp only [pairWeightZ, show (1 : ZMod 3) ≠ 0 by decide, ↓reduceIte]
  ring

private lemma sum_gtCnt_eq {k : ℕ} (hk : 0 < k) :
    ∑ c : Fin k, (gtCnt c : ℝ) = (k : ℝ) ^ 2 * (1 - (k : ℝ)⁻¹) / 2 := by
  have hnat : ∑ c : Fin k, gtCnt c =
      (univ.filter fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 2).card := by
    simp only [gtCnt, card_filter, rankSignZ_eq_two_iff]
    rw [Fintype.sum_prod_type_right]
  have hcast : ∑ c : Fin k, (gtCnt c : ℝ) =
      ((univ.filter fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 2).card : ℝ) := by
    exact_mod_cast hnat
  rw [hcast, card_rankSignZ_eq hk 2]
  simp only [pairWeightZ, show (2 : ZMod 3) ≠ 0 by decide, ↓reduceIte]
  ring

/-- Count unordered pairs with one element on each side of disjoint sets. -/
lemma card_pair_sep {k : ℕ} (P₁ P₂ : Fin k → Prop) [DecidablePred P₁] [DecidablePred P₂]
    (hsep : ∀ a b : Fin k, P₁ a → P₂ b → a < b) :
    ((univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧
      (∃ c ∈ ({p.1, p.2} : Finset (Fin k)), P₁ c) ∧
      (∃ c ∈ ({p.1, p.2} : Finset (Fin k)), P₂ c)).card : ℝ) =
      ((univ.filter P₁).card : ℝ) * ((univ.filter P₂).card : ℝ) := by
  have hflt : univ.filter (fun p : Fin k × Fin k => p.1 < p.2 ∧
        (∃ c ∈ ({p.1, p.2} : Finset (Fin k)), P₁ c) ∧
        (∃ c ∈ ({p.1, p.2} : Finset (Fin k)), P₂ c)) =
      (univ.filter P₁) ×ˢ (univ.filter P₂) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hab, ⟨c₁, h1 | h1, hc₁⟩, ⟨c₂, h2 | h2, hc₂⟩⟩
      · exact absurd (hsep a a (h1 ▸ hc₁) (h2 ▸ hc₂)) (lt_irrefl a)
      · exact ⟨h1 ▸ hc₁, h2 ▸ hc₂⟩
      · exact absurd (hsep b a (h1 ▸ hc₁) (h2 ▸ hc₂)) (lt_asymm hab)
      · exact absurd (hsep b b (h1 ▸ hc₁) (h2 ▸ hc₂)) (lt_irrefl b)
    · rintro ⟨ha, hb⟩
      exact ⟨hsep a b ha hb, ⟨a, .inl rfl, ha⟩, ⟨b, .inr rfl, hb⟩⟩
  rw [hflt, card_product, Nat.cast_mul]

/-- Number of two-name contributions to the second-hit statistic. -/
noncomputable def rulerHCnt (k : ℕ) : ℝ :=
  ∑ pq : Fin k × Fin k,
    if pq.1 < pq.2 then
      (ltCnt pq.1 : ℝ) * ((k : ℝ) - (ltCnt pq.2 : ℝ)) +
        ((k : ℝ) - (gtCnt pq.1 : ℝ)) * (gtCnt pq.2 : ℝ)
    else if pq.2 < pq.1 then
      (ltCnt pq.2 : ℝ) * ((k : ℝ) - (ltCnt pq.1 : ℝ)) +
        ((k : ℝ) - (gtCnt pq.2 : ℝ)) * (gtCnt pq.1 : ℝ)
    else 2 * (ltCnt pq.1 : ℝ) * (gtCnt pq.1 : ℝ)

/-- Number of singleton contributions to the linear statistic. -/
noncomputable def rulerJCnt (k : ℕ) : ℝ :=
  ∑ pq : Fin k × Fin k,
    if pq.1 < pq.2 then (ltCnt pq.1 : ℝ) + (gtCnt pq.2 : ℝ)
    else if pq.2 < pq.1 then (ltCnt pq.2 : ℝ) + (gtCnt pq.1 : ℝ)
    else (ltCnt pq.1 : ℝ) + (gtCnt pq.1 : ℝ)

/-- Exact count identity relating the two statistics. -/
lemma ruler_HJ_exact_identity {k : ℕ} (hk : 0 < k) :
    let s : ℝ := (k : ℝ)⁻¹
    rulerHCnt k = (k : ℝ) * rulerJCnt k - (k : ℝ) ^ 4 * ((1 - s) ^ 2 / 2 + s ^ 2 * (1 - s)) := by
  dsimp only
  set s : ℝ := (k : ℝ)⁻¹
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hks : (k : ℝ) * s = 1 := mul_inv_cancel₀ hk0
  have hpt : ∀ pq : Fin k × Fin k,
      (if pq.1 < pq.2 then
        (ltCnt pq.1 : ℝ) * ((k : ℝ) - (ltCnt pq.2 : ℝ)) +
          ((k : ℝ) - (gtCnt pq.1 : ℝ)) * (gtCnt pq.2 : ℝ)
      else if pq.2 < pq.1 then
        (ltCnt pq.2 : ℝ) * ((k : ℝ) - (ltCnt pq.1 : ℝ)) +
          ((k : ℝ) - (gtCnt pq.2 : ℝ)) * (gtCnt pq.1 : ℝ)
      else 2 * (ltCnt pq.1 : ℝ) * (gtCnt pq.1 : ℝ)) =
      (k : ℝ) * (if pq.1 < pq.2 then (ltCnt pq.1 : ℝ) + (gtCnt pq.2 : ℝ)
        else if pq.2 < pq.1 then (ltCnt pq.2 : ℝ) + (gtCnt pq.1 : ℝ)
        else (ltCnt pq.1 : ℝ) + (gtCnt pq.1 : ℝ)) -
      ((ltCnt pq.1 : ℝ) * (ltCnt pq.2 : ℝ) + (gtCnt pq.1 : ℝ) * (gtCnt pq.2 : ℝ)) -
      (if pq.1 = pq.2 then (k : ℝ) - 1 else 0) := by
    intro ⟨a, b⟩
    rcases lt_trichotomy a b with h | rfl | h
    · simp only [h, h.ne, ↓reduceIte]; ring
    · have hsum : (ltCnt a : ℝ) + 1 + (gtCnt a : ℝ) = (k : ℝ) := by exact_mod_cast ltCnt_add_gtCnt a
      simp only [lt_irrefl, ↓reduceIte]
      nlinarith [hsum]
    · simp only [h, h.not_gt, h.ne', ↓reduceIte]; ring
  unfold rulerHCnt rulerJCnt
  simp_rw [hpt, sum_sub_distrib, ← mul_sum]
  have hprod_lt : ∑ pq : Fin k × Fin k, (ltCnt pq.1 : ℝ) * (ltCnt pq.2 : ℝ) =
      (k : ℝ) ^ 4 * (1 - s) ^ 2 / 4 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum, ← sum_mul, sum_ltCnt_eq hk]
    ring
  have hprod_gt : ∑ pq : Fin k × Fin k, (gtCnt pq.1 : ℝ) * (gtCnt pq.2 : ℝ) =
      (k : ℝ) ^ 4 * (1 - s) ^ 2 / 4 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum, ← sum_mul, sum_gtCnt_eq hk]
    ring
  have hdiag : ∑ pq : Fin k × Fin k, (if pq.1 = pq.2 then (k : ℝ) - 1 else 0) =
      (k : ℝ) ^ 4 * (s ^ 2 * (1 - s)) := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ a : Fin k, ∑ b : Fin k, (if a = b then (k : ℝ) - 1 else 0) = (k : ℝ) - 1 := by
      intro a
      rw [sum_eq_single a]
      · simp
      · intro b _ hne; exact ite_eq_right_iff.2 fun h => absurd h.symm hne
      · intro h; exact absurd (mem_univ _) h
    simp_rw [hrow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (k : ℝ) * ((k : ℝ) - 1) = (k : ℝ) * ((k : ℝ) - (k : ℝ) * s) := by rw [hks]
      _ = (k : ℝ) ^ 2 * (1 - s) := by ring
      _ = ((k : ℝ) * s) ^ 2 * ((k : ℝ) ^ 2 * (1 - s)) := by rw [hks, one_pow, one_mul]
      _ = (k : ℝ) ^ 4 * (s ^ 2 * (1 - s)) := by ring
  rw [sum_add_distrib, hprod_lt, hprod_gt, hdiag]
  ring

/-- Uniform bounds on the linear count. -/
lemma rulerJCnt_bounds (k : ℕ) : 0 ≤ rulerJCnt k ∧ rulerJCnt k ≤ 2 * (k : ℝ) ^ 3 := by
  unfold rulerJCnt
  have hlt_le : ∀ c : Fin k, (ltCnt c : ℝ) ≤ k := fun c => by
    have : ltCnt c ≤ k := by have := ltCnt_add_gtCnt c; omega
    exact_mod_cast this
  have hgt_le : ∀ c : Fin k, (gtCnt c : ℝ) ≤ k := fun c => by
    have : gtCnt c ≤ k := by have := ltCnt_add_gtCnt c; omega
    exact_mod_cast this
  refine ⟨sum_nonneg fun pq _ => by split_ifs <;> positivity, ?_⟩
  calc ∑ pq : Fin k × Fin k,
        (if pq.1 < pq.2 then (ltCnt pq.1 : ℝ) + (gtCnt pq.2 : ℝ)
         else if pq.2 < pq.1 then (ltCnt pq.2 : ℝ) + (gtCnt pq.1 : ℝ)
         else (ltCnt pq.1 : ℝ) + (gtCnt pq.1 : ℝ))
      ≤ ∑ _pq : Fin k × Fin k, (2 * (k : ℝ)) := sum_le_sum fun pq _ => by
        split_ifs <;> linarith [hlt_le pq.1, hlt_le pq.2, hgt_le pq.1, hgt_le pq.2]
    _ = 2 * (k : ℝ) ^ 3 := by simp [Fintype.card_prod]; ring

end Percolation.SiteRuler
