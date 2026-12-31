/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Ruler.Realize.CutFormulas
public import Mathlib.Order.Interval.Finset.Fin

/-!
# First-order accuracy of ruler readings

See `GUIDE.md` §10. Bound each leading reading by its singleton contribution plus the mass of
words with more than one name. The same bound controls the complementary threshold outputs.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteRuler

open SiteRegister

private lemma ruler_qpow_bound1 {k : ℕ} (hk : 0 < k) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2)
    {n : ℕ} (hn : 1 ≤ n) :
    |(k : ℝ) * rulerSingletonProb k t ^ n - (k : ℝ)⁻¹ ^ (n - 1)| ≤ 2 * (n : ℝ) * t := by
  set s : ℝ := (k : ℝ)⁻¹
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hs0 : 0 ≤ s := inv_nonneg.2 hk0.le
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ hk1
  have hks : (k : ℝ) * s = 1 := mul_inv_cancel₀ hk0.ne'
  have hq := rulerSingletonProb_mem_Icc hk ht0 (by linarith)
  have herr := abs_rulerSingletonProb_sub_le hk ht0 ht
  have hsn : (k : ℝ) * s ^ n = s ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel, pow_succ']; rw [← mul_assoc, hks, one_mul]
  calc |(k : ℝ) * rulerSingletonProb k t ^ n - s ^ (n - 1)|
      = |(k : ℝ) * (rulerSingletonProb k t ^ n - s ^ n)| := by rw [mul_sub, hsn]
    _ = (k : ℝ) * |rulerSingletonProb k t ^ n - s ^ n| := by rw [abs_mul, abs_of_nonneg hk0.le]
    _ ≤ (k : ℝ) * ((n : ℝ) * (2 * s * t)) :=
        mul_le_mul_of_nonneg_left
          ((abs_pow_sub_pow_le hq.1 hq.2 hs0 hs1 n).trans
            (mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg n))) hk0.le
    _ = 2 * (n : ℝ) * ((k : ℝ) * s) * t := by ring
    _ = 2 * (n : ℝ) * t := by rw [hks, mul_one]

private lemma ruler_qpow_bound2 {k : ℕ} (hk : 0 < k) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2)
    {n : ℕ} (hn : 2 ≤ n) :
    |(k : ℝ) ^ 2 * rulerSingletonProb k t ^ n - (k : ℝ)⁻¹ ^ (n - 2)| ≤
      2 * (n : ℝ) * (k : ℝ) * t := by
  set s : ℝ := (k : ℝ)⁻¹
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hs0 : 0 ≤ s := inv_nonneg.2 hk0.le
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ hk1
  have hks : (k : ℝ) * s = 1 := mul_inv_cancel₀ hk0.ne'
  have hq := rulerSingletonProb_mem_Icc hk ht0 (by linarith)
  have herr := abs_rulerSingletonProb_sub_le hk ht0 ht
  have hsn : (k : ℝ) ^ 2 * s ^ n = s ^ (n - 2) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp only [Nat.add_sub_cancel_left, pow_add]
    calc (k : ℝ) ^ 2 * (s ^ 2 * s ^ m) = ((k : ℝ) * s) ^ 2 * s ^ m := by ring
      _ = s ^ m := by rw [hks, one_pow, one_mul]
  calc |(k : ℝ) ^ 2 * rulerSingletonProb k t ^ n - s ^ (n - 2)|
      = |(k : ℝ) ^ 2 * (rulerSingletonProb k t ^ n - s ^ n)| := by rw [mul_sub, hsn]
    _ = (k : ℝ) ^ 2 * |rulerSingletonProb k t ^ n - s ^ n| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    _ ≤ (k : ℝ) ^ 2 * ((n : ℝ) * (2 * s * t)) :=
        mul_le_mul_of_nonneg_left
          ((abs_pow_sub_pow_le hq.1 hq.2 hs0 hs1 n).trans
            (mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg n))) (sq_nonneg _)
    _ = 2 * (n : ℝ) * (k : ℝ) * ((k : ℝ) * s) * t := by ring
    _ = 2 * (n : ℝ) * (k : ℝ) * t := by rw [hks, mul_one]

private lemma ruler_oneOpp_bound (k : ℕ) (hk : 0 < k) {L : Type} {x₀ y₀ : Port18}
    (hxy : x₀ ≠ y₀) (hg : x₀.1 = y₀.1) (thresh : L → Fin (k + 1))
    {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) {x : Port18} {P : Fin 3} (hP : P ≠ x.1)
    {S : Finset (ZMod 3)} (hSne : S.Nonempty) :
    let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 (by linarith)
    let s : ℝ := (k : ℝ)⁻¹
    |(cutProb ce (displayCut P) - cutProb ce (oneOppCut x P S)) -
        s ^ 5 * ∑ u ∈ S, pairWeightZ s u| ≤ (14 * (k : ℝ) + (k : ℝ) ^ 3) * t := by
  classical
  dsimp only
  set s : ℝ := (k : ℝ)⁻¹
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hs0 : 0 ≤ s := inv_nonneg.2 (by linarith)
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ hk1
  let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 (by linarith)
  set q₁ : ℝ := rulerSingletonProb k t
  have hq₁_mem := rulerSingletonProb_mem_Icc hk ht0 (by linarith)
  rw [ruler_oneOpp_sub_eq k hk hxy hg thresh ht0 (by linarith) hP hSne]
  rw [sum_congr rfl fun cP _ => sum_rulerWordProb_split_one _]
  rw [sum_add_distrib, mul_add]
  have hsing : q₁ ^ 6 * ∑ cP : Fin k,
      q₁ * ((univ.filter fun c : Fin k => ∃ c' ∈ ({c} : Finset (Fin k)),
        rankSignZ c' cP ∈ S).card : ℝ) =
      (k : ℝ) ^ 2 * q₁ ^ 7 * ∑ u ∈ S, pairWeightZ s u := by
    have hstep : ∑ cP : Fin k, (univ.filter fun c : Fin k =>
          ∃ c' ∈ ({c} : Finset (Fin k)), rankSignZ c' cP ∈ S).card =
        ∑ u ∈ S, (univ.filter fun p : Fin k × Fin k => rankSignZ p.1 p.2 = u).card := by
      have hL : ∑ cP : Fin k, (univ.filter fun c : Fin k =>
            ∃ c' ∈ ({c} : Finset (Fin k)), rankSignZ c' cP ∈ S).card =
          (univ.filter fun p : Fin k × Fin k => rankSignZ p.1 p.2 ∈ S).card := by
        simp_rw [mem_singleton, exists_eq_left, card_filter]
        rw [Fintype.sum_prod_type_right]
      rw [hL, ← card_biUnion]
      · congr 1; ext p; simp
      · intro u _ v _ huv
        exact disjoint_left.2 fun p hp1 hp2 =>
          huv ((mem_filter.1 hp1).2.symm.trans (mem_filter.1 hp2).2)
    have hcast : (∑ cP : Fin k, ((univ.filter fun c : Fin k =>
          ∃ c' ∈ ({c} : Finset (Fin k)), rankSignZ c' cP ∈ S).card : ℝ)) =
        ∑ u ∈ S, ((univ.filter fun p : Fin k × Fin k => rankSignZ p.1 p.2 = u).card : ℝ) := by
      exact_mod_cast hstep
    calc q₁ ^ 6 * ∑ cP : Fin k, q₁ * ((univ.filter fun c : Fin k =>
            ∃ c' ∈ ({c} : Finset (Fin k)), rankSignZ c' cP ∈ S).card : ℝ)
        = q₁ ^ 7 * ∑ cP : Fin k, ((univ.filter fun c : Fin k =>
            ∃ c' ∈ ({c} : Finset (Fin k)), rankSignZ c' cP ∈ S).card : ℝ) := by
          rw [← mul_sum]; ring
      _ = q₁ ^ 7 * ∑ u ∈ S, ((univ.filter fun p : Fin k × Fin k =>
            rankSignZ p.1 p.2 = u).card : ℝ) := by rw [hcast]
      _ = (k : ℝ) ^ 2 * q₁ ^ 7 * ∑ u ∈ S, pairWeightZ s u := by
          simp_rw [card_rankSignZ_eq hk]; rw [← mul_sum]; ring
  rw [hsing]
  have hsumS : |∑ u ∈ S, pairWeightZ s u| ≤ 1 := by
    have hnn : ∀ u : ZMod 3, 0 ≤ pairWeightZ s u := fun u => by
      unfold pairWeightZ; split_ifs <;> linarith
    rw [abs_of_nonneg (sum_nonneg fun u _ => hnn u)]
    calc ∑ u ∈ S, pairWeightZ s u ≤ ∑ u : ZMod 3, pairWeightZ s u := sum_le_univ_sum_of_nonneg hnn
      _ = 1 := sum_pairWeightZ s
  have herr1 : |((k : ℝ) ^ 2 * q₁ ^ 7 - s ^ 5) * ∑ u ∈ S, pairWeightZ s u| ≤ 14 * (k : ℝ) * t := by
    rw [abs_mul]
    have h := ruler_qpow_bound2 hk ht0 ht (n := 7) (by decide)
    calc |(k : ℝ) ^ 2 * q₁ ^ 7 - s ^ 5| * |∑ u ∈ S, pairWeightZ s u|
        ≤ (2 * (7 : ℕ) * (k : ℝ) * t) * 1 := mul_le_mul h hsumS (abs_nonneg _) (by positivity)
      _ = 14 * (k : ℝ) * t := by push_cast; ring
  have htail : ∀ cP : Fin k,
      0 ≤ ∑ w : Finset (Fin k) with (∃ c ∈ w, rankSignZ c cP ∈ S) ∧ 2 ≤ w.card,
        rulerWordProb k t w ∧
      ∑ w : Finset (Fin k) with (∃ c ∈ w, rankSignZ c cP ∈ S) ∧ 2 ≤ w.card,
        rulerWordProb k t w ≤ (k : ℝ) ^ 2 * t := fun cP =>
    ⟨sum_nonneg fun w _ => rulerWordProb_nonneg hk ht0 (by linarith) w,
     (sum_le_sum_of_subset_of_nonneg
        (fun w hw => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hw).2.2⟩)
        (fun w _ _ => rulerWordProb_nonneg hk ht0 (by linarith) w)).trans
      (sum_rulerWordProb_card_ge_two hk ht0 ht)⟩
  have herr2 : |q₁ ^ 6 * ∑ cP : Fin k,
        ∑ w : Finset (Fin k) with (∃ c ∈ w, rankSignZ c cP ∈ S) ∧ 2 ≤ w.card,
          rulerWordProb k t w| ≤ (k : ℝ) ^ 3 * t := by
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg hq₁_mem.1 6) (sum_nonneg fun cP _ => (htail cP).1))]
    calc q₁ ^ 6 * ∑ cP : Fin k,
          ∑ w : Finset (Fin k) with (∃ c ∈ w, rankSignZ c cP ∈ S) ∧ 2 ≤ w.card,
            rulerWordProb k t w
        ≤ 1 * ∑ _cP : Fin k, ((k : ℝ) ^ 2 * t) :=
          mul_le_mul (pow_le_one₀ hq₁_mem.1 hq₁_mem.2) (sum_le_sum fun cP _ => (htail cP).2)
            (sum_nonneg fun cP _ => (htail cP).1) zero_le_one
      _ = (k : ℝ) ^ 3 * t := by simp; ring
  have hsplit : (k : ℝ) ^ 2 * q₁ ^ 7 * ∑ u ∈ S, pairWeightZ s u +
        q₁ ^ 6 * ∑ cP : Fin k,
          ∑ w : Finset (Fin k) with (∃ c ∈ w, rankSignZ c cP ∈ S) ∧ 2 ≤ w.card,
            rulerWordProb k t w - s ^ 5 * ∑ u ∈ S, pairWeightZ s u =
      ((k : ℝ) ^ 2 * q₁ ^ 7 - s ^ 5) * ∑ u ∈ S, pairWeightZ s u +
        q₁ ^ 6 * ∑ cP : Fin k,
          ∑ w : Finset (Fin k) with (∃ c ∈ w, rankSignZ c cP ∈ S) ∧ 2 ≤ w.card,
            rulerWordProb k t w := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

private lemma ruler_tieReport_bound (k : ℕ) (hk : 0 < k) {L : Type} {x₀ y₀ : Port18}
    (hxy : x₀ ≠ y₀) (hg : x₀.1 = y₀.1) (thresh : L → Fin (k + 1))
    {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) (x : Port18) :
    let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 (by linarith)
    let s : ℝ := (k : ℝ)⁻¹
    |brU (cutProb ce) x 0 {0} - s ^ 10 * s ^ 2| ≤ (26 + (k : ℝ) ^ 3) * t := by
  classical
  dsimp only
  set s : ℝ := (k : ℝ)⁻¹
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hks : (k : ℝ) * s = 1 := mul_inv_cancel₀ hk0.ne'
  set q₁ : ℝ := rulerSingletonProb k t
  have hq₁_mem := rulerSingletonProb_mem_Icc hk ht0 (by linarith)
  rw [ruler_brU_eq k hk hxy hg thresh ht0 (by linarith) x 0 (by decide)]
  rw [sum_congr rfl fun pq _ => sum_rulerWordProb_split_one _]
  rw [sum_add_distrib, mul_add]
  have hcard0 : ((univ.filter fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 0).card : ℝ) =
      (k : ℝ) ^ 2 * s := by
    have h := card_rankSignZ_eq hk 0; simpa [pairWeightZ] using h
  have hsing : q₁ ^ 12 * ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 0),
      q₁ * ((univ.filter fun c : Fin k => ∃ c' ∈ ({c} : Finset (Fin k)),
        rankSignZ c' pq.1 ∈ ({0} : Finset (ZMod 3))).card : ℝ) =
      (k : ℝ) * q₁ ^ 13 := by
    have h1 : ∀ pq : Fin k × Fin k,
        (univ.filter fun c : Fin k => ∃ c' ∈ ({c} : Finset (Fin k)),
          rankSignZ c' pq.1 ∈ ({0} : Finset (ZMod 3))).card = 1 := fun pq => by
      have hflt : univ.filter (fun c : Fin k => ∃ c' ∈ ({c} : Finset (Fin k)),
          rankSignZ c' pq.1 ∈ ({0} : Finset (ZMod 3))) = {pq.1} := by
        ext c; simp [rankSignZ_eq_zero_iff]
      rw [hflt, card_singleton]
    simp_rw [h1, Nat.cast_one, mul_one, sum_const, nsmul_eq_mul, hcard0]
    calc q₁ ^ 12 * ((k : ℝ) ^ 2 * s * q₁) = ((k : ℝ) * s) * ((k : ℝ) * q₁ ^ 13) := by ring
      _ = (k : ℝ) * q₁ ^ 13 := by rw [hks, one_mul]
  rw [hsing]
  have htail : ∀ pq : Fin k × Fin k,
      0 ≤ ∑ w : Finset (Fin k) with
        (∃ c ∈ w, rankSignZ c pq.1 ∈ ({0} : Finset (ZMod 3))) ∧ 2 ≤ w.card,
        rulerWordProb k t w ∧
      ∑ w : Finset (Fin k) with
        (∃ c ∈ w, rankSignZ c pq.1 ∈ ({0} : Finset (ZMod 3))) ∧ 2 ≤ w.card,
        rulerWordProb k t w ≤ (k : ℝ) ^ 2 * t := fun pq =>
    ⟨sum_nonneg fun w _ => rulerWordProb_nonneg hk ht0 (by linarith) w,
     (sum_le_sum_of_subset_of_nonneg
        (fun w hw => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hw).2.2⟩)
        (fun w _ _ => rulerWordProb_nonneg hk ht0 (by linarith) w)).trans
      (sum_rulerWordProb_card_ge_two hk ht0 ht)⟩
  have htail_bound : |q₁ ^ 12 *
      ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 0),
        ∑ w : Finset (Fin k) with
          (∃ c ∈ w, rankSignZ c pq.1 ∈ ({0} : Finset (ZMod 3))) ∧ 2 ≤ w.card,
          rulerWordProb k t w| ≤ (k : ℝ) ^ 3 * t := by
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg hq₁_mem.1 12) (sum_nonneg fun pq _ => (htail pq).1))]
    calc q₁ ^ 12 * ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 0),
          ∑ w : Finset (Fin k) with
            (∃ c ∈ w, rankSignZ c pq.1 ∈ ({0} : Finset (ZMod 3))) ∧ 2 ≤ w.card,
            rulerWordProb k t w
        ≤ 1 * ∑ _pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 0),
            ((k : ℝ) ^ 2 * t) :=
          mul_le_mul (pow_le_one₀ hq₁_mem.1 hq₁_mem.2) (sum_le_sum fun pq _ => (htail pq).2)
            (sum_nonneg fun pq _ => (htail pq).1) zero_le_one
      _ = (k : ℝ) ^ 2 * s * ((k : ℝ) ^ 2 * t) := by
          rw [one_mul, sum_const, nsmul_eq_mul, hcard0]
      _ = ((k : ℝ) * s) * ((k : ℝ) ^ 3 * t) := by ring
      _ = (k : ℝ) ^ 3 * t := by rw [hks, one_mul]
  have hpow := ruler_qpow_bound1 hk ht0 ht (n := 13) (by decide)
  have hsplit : (k : ℝ) * q₁ ^ 13 + q₁ ^ 12 *
        ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 0),
          ∑ w : Finset (Fin k) with
            (∃ c ∈ w, rankSignZ c pq.1 ∈ ({0} : Finset (ZMod 3))) ∧ 2 ≤ w.card,
            rulerWordProb k t w - s ^ 10 * s ^ 2 =
      ((k : ℝ) * q₁ ^ 13 - s ^ 12) + q₁ ^ 12 *
        ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 0),
          ∑ w : Finset (Fin k) with
            (∃ c ∈ w, rankSignZ c pq.1 ∈ ({0} : Finset (ZMod 3))) ∧ 2 ≤ w.card,
            rulerWordProb k t w := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by push_cast at hpow; linarith)

/-- **Leading `O_k(a ^ 2)` cut tests and output hit readings.**
For fixed `k ≥ 1`, there exists `C ≥ 0` (independent of `a`) such that for all `0 < a ≤ 1 / 2`
(`t = a ^ 2`, `s = (k : ℝ)⁻¹`), every `≃` cut test of `RulerCutBounds` and both output hit readings
`outputHit l x₀`, `outputHit l y₀` hold within `C * a ^ 2`. -/
theorem ruler_leading_cuts_and_outputs (k : ℕ) (hk : 0 < k) {L : Type} {x₀ y₀ : Port18}
    (hxy : x₀ ≠ y₀) (hg : x₀.1 = y₀.1) (thresh : L → Fin (k + 1)) :
    let s : ℝ := (k : ℝ)⁻¹
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 2),
      let ce := rulerContactExp k hk x₀ y₀ thresh (a ^ 2) (sq_pos_of_pos ha0) (by nlinarith)
      (∀ P : Fin 3, |cutProb ce (displayCut P) - s ^ 5| ≤ C * a ^ 2) ∧
      (∀ P Q : Fin 3, P < Q → |cutProb ce (twoGroupDisplayCut P Q) - s ^ 10| ≤ C * a ^ 2) ∧
      (∀ P Q : Fin 3, P < Q → ∀ r : ZMod 3,
        |cutMr (cutProb ce) P Q r - s ^ 10 * pairWeightZ s r| ≤ C * a ^ 2) ∧
      (|cutProb ce fullAgreeCut - s ^ 17| ≤ C * a ^ 2) ∧
      (∀ (x : Port18) (P : Fin 3), P ≠ x.1 →
        ∀ S : Finset (ZMod 3), S.Nonempty → S ≠ univ →
          |(cutProb ce (displayCut P) - cutProb ce (oneOppCut x P S)) -
            s ^ 5 * ∑ u ∈ S, pairWeightZ s u| ≤ C * a ^ 2) ∧
      (∀ x : Port18, |brU (cutProb ce) x 0 {0} - s ^ 10 * s ^ 2| ≤ C * a ^ 2) ∧
      (∀ x : Port18,
        |brU (cutProb ce) x 0 {0} + brV (cutProb ce) x 0 {0} -
          2 * brUV (cutProb ce) x 0 {0} {0}| ≤ C * a ^ 2) ∧
      (∀ l : L, |outputHit ce l x₀ - ((thresh l).val : ℝ) / (k : ℝ)| ≤ C * a ^ 2) ∧
      (∀ l : L, |outputHit ce l y₀ - ((k - (thresh l).val : ℕ) : ℝ) / (k : ℝ)| ≤ C * a ^ 2) := by
  classical
  dsimp only
  set s : ℝ := (k : ℝ)⁻¹
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hs0 : 0 ≤ s := inv_nonneg.2 hk0.le
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ hk1
  have hks : (k : ℝ) * s = 1 := mul_inv_cancel₀ hk0.ne'
  have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hk3a : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
  have hk3 : (k : ℝ) ≤ (k : ℝ) ^ 3 ∧ (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 ∧ (1 : ℝ) ≤ (k : ℝ) ^ 3 :=
    ⟨hk2.trans hk3a, hk3a, hk1.trans (hk2.trans hk3a)⟩
  refine ⟨100 * (k : ℝ) ^ 3, by positivity, fun {a} ha0 ha => ?_⟩
  set t : ℝ := a ^ 2
  have ht0 : 0 < t := sq_pos_of_pos ha0
  have ht_half : t ≤ 1 / 2 := by nlinarith
  have ht1 : t < 1 := by linarith
  have hq₁_err : |rulerSingletonProb k t - s| ≤ 2 * s * t :=
    abs_rulerSingletonProb_sub_le hk ht0 ht_half
  have card_below (m : Fin (k + 1)) :
      (univ.filter fun c : Fin k => c.val < m.val).card = m.val := by
    refine Fin.lastCases ?_ (fun i => ?_) m
    · simp [Fin.val_last]
    · have h : (univ.filter fun c : Fin k => c.val < i.castSucc.val) = Iio i := by
        ext c
        simp only [mem_filter, mem_univ, true_and, mem_Iio, Fin.val_castSucc, Fin.lt_def]
      rw [h, Fin.card_Iio, Fin.val_castSucc]
  have htail2 : ∀ (Ψ : Finset (Fin k) → Prop) [DecidablePred Ψ],
      |∑ w : Finset (Fin k) with Ψ w ∧ 2 ≤ w.card, rulerWordProb k t w| ≤ (k : ℝ) ^ 2 * t := by
    intro Ψ _
    rw [abs_of_nonneg (sum_nonneg fun w _ => rulerWordProb_nonneg hk ht0 ht1 w)]
    exact (sum_le_sum_of_subset_of_nonneg
        (fun w hw => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hw).2.2⟩)
        (fun w _ _ => rulerWordProb_nonneg hk ht0 ht1 w)).trans
      (sum_rulerWordProb_card_ge_two hk ht0 ht_half)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P
    rw [ruler_cutProb_displayCut k hk hxy hg thresh ht0 ht1 P]
    have h := ruler_qpow_bound1 hk ht0 ht_half (n := 6) (by decide)
    push_cast at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hk3.2.2]) ht0.le)
  · intro P Q hPQ
    rw [ruler_cutProb_twoGroupDisplayCut k hk hxy hg thresh ht0 ht1 hPQ]
    have h := ruler_qpow_bound2 hk ht0 ht_half (n := 12) (by decide)
    push_cast at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hk3.1, hk0]) ht0.le)
  · intro P Q hPQ r
    rw [ruler_cutMr_eq k hk hxy hg thresh ht0 ht1 hPQ r]
    have hpw : |pairWeightZ s r| ≤ 1 := by
      unfold pairWeightZ; split_ifs <;> rw [abs_le] <;> constructor <;> linarith only [hs0, hs1]
    have h := ruler_qpow_bound2 hk ht0 ht_half (n := 12) (by decide)
    calc |(k : ℝ) ^ 2 * rulerSingletonProb k t ^ 12 * pairWeightZ s r -
            s ^ 10 * pairWeightZ s r|
        = |((k : ℝ) ^ 2 * rulerSingletonProb k t ^ 12 - s ^ 10) * pairWeightZ s r| := by ring_nf
      _ = |(k : ℝ) ^ 2 * rulerSingletonProb k t ^ 12 - s ^ 10| * |pairWeightZ s r| := abs_mul _ _
      _ ≤ (2 * (12 : ℕ) * (k : ℝ) * t) * 1 := mul_le_mul h hpw (abs_nonneg _) (by positivity)
      _ ≤ 100 * (k : ℝ) ^ 3 * t := by
          push_cast
          exact (by ring_nf : _ = 24 * (k : ℝ) * t).le.trans
            (mul_le_mul_of_nonneg_right (by linarith only [hk3.1, hk0]) ht0.le)
  · rw [ruler_cutProb_fullAgreeCut k hk hxy hg thresh ht0 ht1]
    have h := ruler_qpow_bound1 hk ht0 ht_half (n := 18) (by decide)
    push_cast at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hk3.2.2]) ht0.le)
  · intro x P hP S hSne _
    have h := ruler_oneOpp_bound k hk hxy hg thresh ht0 ht_half hP hSne
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hk3.1, hk0]) ht0.le)
  · intro x
    have h := ruler_tieReport_bound k hk hxy hg thresh ht0 ht_half x
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hk3.2.2]) ht0.le)
  · intro x
    rw [ruler_brU_eq k hk hxy hg thresh ht0 ht1 x 0 (by decide),
      ruler_brV_eq k hk hxy hg thresh ht0 ht1 x 0 (by decide),
      ruler_brUV_eq k hk hxy hg thresh ht0 ht1 x 0 (by decide) (by decide)]
    have heqV : ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 0),
        ∑ w : Finset (Fin k) with (∃ c ∈ w, rankSignZ c pq.2 ∈ ({0} : Finset (ZMod 3))),
          rulerWordProb k t w =
        ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 0),
          ∑ w : Finset (Fin k) with (∃ c ∈ w, rankSignZ c pq.1 ∈ ({0} : Finset (ZMod 3))),
            rulerWordProb k t w := by
      refine sum_congr rfl fun pq hpq => ?_
      rw [rankSignZ_eq_zero_iff.1 (mem_filter.1 hpq).2]
    have heqUV : ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 0),
        ∑ w : Finset (Fin k) with
          (∃ c ∈ w, rankSignZ c pq.1 ∈ ({0} : Finset (ZMod 3))) ∧
          (∃ c ∈ w, rankSignZ c pq.2 ∈ ({0} : Finset (ZMod 3))),
          rulerWordProb k t w =
        ∑ pq ∈ univ.filter (fun p : Fin k × Fin k => rankSignZ p.1 p.2 = 0),
          ∑ w : Finset (Fin k) with (∃ c ∈ w, rankSignZ c pq.1 ∈ ({0} : Finset (ZMod 3))),
            rulerWordProb k t w := by
      refine sum_congr rfl fun pq hpq => ?_
      rw [rankSignZ_eq_zero_iff.1 (mem_filter.1 hpq).2]
      congr 1; ext w; simp
    rw [heqV, heqUV]
    have h0 : ∀ z : ℝ, z + z - 2 * z = 0 := fun z => by ring
    rw [h0, abs_zero]; positivity
  · intro l
    rw [ruler_outputHit_x₀_eq k hk hxy thresh ht0 ht1 l, sum_rulerWordProb_split_one]
    have hcnt : (univ.filter fun c : Fin k =>
        ∃ c' ∈ ({c} : Finset (Fin k)), c'.val < (thresh l).val).card = (thresh l).val := by
      simp_rw [mem_singleton, exists_eq_left]; exact card_below (thresh l)
    rw [hcnt]
    have hm_le : ((thresh l).val : ℝ) ≤ k := Nat.cast_le.2 (Nat.lt_succ_iff.1 (thresh l).isLt)
    have hdiff : rulerSingletonProb k t * ((thresh l).val : ℝ) +
          ∑ w : Finset (Fin k) with (∃ c ∈ w, c.val < (thresh l).val) ∧ 2 ≤ w.card,
            rulerWordProb k t w - ((thresh l).val : ℝ) / (k : ℝ) =
        ((thresh l).val : ℝ) * (rulerSingletonProb k t - s) +
          ∑ w : Finset (Fin k) with (∃ c ∈ w, c.val < (thresh l).val) ∧ 2 ≤ w.card,
            rulerWordProb k t w := by rw [div_eq_mul_inv]; ring
    rw [hdiff]
    have h1 : |((thresh l).val : ℝ) * (rulerSingletonProb k t - s)| ≤ 2 * t := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc ((thresh l).val : ℝ) * |rulerSingletonProb k t - s| ≤ (k : ℝ) * (2 * s * t) :=
            mul_le_mul hm_le hq₁_err (abs_nonneg _) hk0.le
        _ = 2 * ((k : ℝ) * s) * t := by ring
        _ = 2 * t := by rw [hks, mul_one]
    have h2 := htail2 (fun w => ∃ c ∈ w, c.val < (thresh l).val)
    change _ ≤ 100 * (k : ℝ) ^ 3 * t
    calc |((thresh l).val : ℝ) * (rulerSingletonProb k t - s) +
            ∑ w : Finset (Fin k) with (∃ c ∈ w, c.val < (thresh l).val) ∧ 2 ≤ w.card,
              rulerWordProb k t w|
        ≤ 2 * t + (k : ℝ) ^ 2 * t := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = (2 + (k : ℝ) ^ 2) * t := by ring
      _ ≤ 100 * (k : ℝ) ^ 3 * t :=
          mul_le_mul_of_nonneg_right (by linarith only [hk3.2.1, hk3.2.2]) ht0.le
  · intro l
    rw [ruler_outputHit_y₀_eq k hk hxy thresh ht0 ht1 l, sum_rulerWordProb_split_one]
    have hcnt : (univ.filter fun c : Fin k =>
        ∃ c' ∈ ({c} : Finset (Fin k)), (thresh l).val ≤ c'.val).card = k - (thresh l).val := by
      simp_rw [mem_singleton, exists_eq_left]
      have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
        (p := fun c : Fin k => c.val < (thresh l).val)
      simp only [not_lt, card_univ, Fintype.card_fin, card_below] at htot
      omega
    rw [hcnt]
    have hm_le : ((k - (thresh l).val : ℕ) : ℝ) ≤ k := Nat.cast_le.2 (Nat.sub_le k _)
    have hdiff : rulerSingletonProb k t * ((k - (thresh l).val : ℕ) : ℝ) +
          ∑ w : Finset (Fin k) with (∃ c ∈ w, (thresh l).val ≤ c.val) ∧ 2 ≤ w.card,
            rulerWordProb k t w - ((k - (thresh l).val : ℕ) : ℝ) / (k : ℝ) =
        ((k - (thresh l).val : ℕ) : ℝ) * (rulerSingletonProb k t - s) +
          ∑ w : Finset (Fin k) with (∃ c ∈ w, (thresh l).val ≤ c.val) ∧ 2 ≤ w.card,
            rulerWordProb k t w := by rw [div_eq_mul_inv]; ring
    rw [hdiff]
    have h1 : |((k - (thresh l).val : ℕ) : ℝ) * (rulerSingletonProb k t - s)| ≤ 2 * t := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc ((k - (thresh l).val : ℕ) : ℝ) * |rulerSingletonProb k t - s|
          ≤ (k : ℝ) * (2 * s * t) := mul_le_mul hm_le hq₁_err (abs_nonneg _) hk0.le
        _ = 2 * ((k : ℝ) * s) * t := by ring
        _ = 2 * t := by rw [hks, mul_one]
    have h2 := htail2 (fun w => ∃ c ∈ w, (thresh l).val ≤ c.val)
    change _ ≤ 100 * (k : ℝ) ^ 3 * t
    calc |((k - (thresh l).val : ℕ) : ℝ) * (rulerSingletonProb k t - s) +
            ∑ w : Finset (Fin k) with (∃ c ∈ w, (thresh l).val ≤ c.val) ∧ 2 ≤ w.card,
              rulerWordProb k t w|
        ≤ 2 * t + (k : ℝ) ^ 2 * t := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = (2 + (k : ℝ) ^ 2) * t := by ring
      _ ≤ 100 * (k : ℝ) ^ 3 * t :=
          mul_le_mul_of_nonneg_right (by linarith only [hk3.2.1, hk3.2.2]) ht0.le

end Percolation.SiteRuler
