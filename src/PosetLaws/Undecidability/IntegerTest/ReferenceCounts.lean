/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.IntegerTest.Setup

/-!
# The reference comparison law by count patterns

Outline: GUIDE.md §6.7.

`w₁₂(s, t)` mixes, over the counts `c` of the three types with probabilities
`countProb s t c = ∏ countWeight / D₀³`, the laws `countExp s c` of the reports of the weak
orders of the slots. Statements:
* `refExp = ∑_c countProb · countExp`, and the count tails: for `|φ| ≤ M` and `0 < t ≤ 1` the
  patterns with at least `m` names contribute at most `64 M tᵐ`;
* a coordinate of the counts on which a function does not depend factors out of the sum;
* at `s = 1/n`, `countExp` is the average over the configurations of uniform names;
* marginalization: a function of the report of the pair `{i, j}` and its two guards has the
  same `countExp` whatever the count of the third type; this is checked at every `s = 1/n`
  (`countExp_eq_of_inv_nat`).
-/

@[expose] public section

namespace PosetLaws.Undecidability.IntegerTest

open Finset PosetLaws.Tools

theorem combReport_presBit (c : Counts) (r : Ranking) (i : Fin 3) :
    combReport c r (presBit i) = decide (0 < (c i : ℕ)) := by
  simp [combReport, presBit]

/-- A guard of a pattern report is on iff its type is present. -/
theorem guard_combReport (i : Fin 3) (c : Counts) (r : Ranking) :
    guard i (combReport c r) = if (c i : ℕ) = 0 then 0 else 1 := by
  rw [guard, combReport_presBit]
  by_cases h : (c i : ℕ) = 0 <;> simp [h, Nat.pos_of_ne_zero]

namespace Ref

/-! ### The decomposition by counts -/

/-- The probability of the counts `c` under `w₁₂(s, t)`. -/
noncomputable def countProb (s t : ℝ) (c : Counts) : ℝ :=
  (∏ i, countWeight s t (c i)) / countNorm s t ^ 3

/-- The reference law is the mixture of the pattern laws `countExp s c` with the probabilities
`countProb s t c`. -/
theorem refExp_eq_sum_countExp (s t : ℝ) (φ : Cube 12 → ℝ) :
    refExp s t φ = ∑ c, countProb s t c * countExp s c φ := by
  unfold refExp
  simp only [w12, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  unfold countProb countExp
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  by_cases hV : validRanking c r = true
  · simp [hV, ite_mul, mul_assoc]
  · simp [hV]

theorem countProb_eq (s t : ℝ) (c : Counts) :
    countProb s t c =
      t ^ (∑ i, (c i : ℕ)) * ((1 - s) / 2) ^ doubleCount c / countNorm s t ^ 3 := by
  rw [countProb, prod_countWeight]

theorem countProb_nonneg {s t : ℝ} (hs : s ≤ 1) (ht : 0 ≤ t) (c : Counts) :
    0 ≤ countProb s t c := by
  unfold countProb
  exact div_nonneg (prod_nonneg fun i _ => countWeight_nonneg hs ht _)
    (pow_nonneg (countNorm_pos hs ht).le 3)

/-- A pattern with `m` names has probability at most `tᵐ`. -/
theorem countProb_le {s t : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t) (c : Counts) :
    countProb s t c ≤ t ^ (∑ i, (c i : ℕ)) := by
  rw [countProb_eq]
  refine div_le_of_le_mul₀ (pow_pos (countNorm_pos hs1 ht) 3).le (pow_nonneg ht _)
    (mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht _))
  exact (pow_le_one₀ (by linarith) (by linarith)).trans
    (one_le_pow₀ (one_le_countNorm hs1 ht))

/-! ### Basic properties of `countExp` -/

theorem countExp_congr {s : ℝ} {c : Counts} {φ ψ : Cube 12 → ℝ}
    (h : ∀ r, validRanking c r = true → φ (combReport c r) = ψ (combReport c r)) :
    countExp s c φ = countExp s c ψ := by
  refine sum_congr rfl fun r _ => ?_
  split_ifs with hV
  · rw [h r hV]
  · rfl

theorem countExp_const_mul (s : ℝ) (c : Counts) (v : ℝ) (φ : Cube 12 → ℝ) :
    countExp s c (fun y => v * φ y) = v * countExp s c φ := by
  unfold countExp
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  split_ifs <;> ring

/-- `countExp s c` is a probability law (for `s ≠ 1`). -/
theorem countExp_const {s : ℝ} (hs : s ≠ 1) (c : Counts) (v : ℝ) :
    countExp s c (fun _ => v) = v := by
  have h := sum_orderWeight hs c
  unfold countExp
  conv_rhs => rw [← one_mul v, ← h, sum_mul]
  refine sum_congr rfl fun r _ => ?_
  split_ifs <;> ring

theorem countExp_eq_zero {s : ℝ} {c : Counts} {φ : Cube 12 → ℝ}
    (h : ∀ r, validRanking c r = true → φ (combReport c r) = 0) : countExp s c φ = 0 := by
  refine sum_eq_zero fun r _ => ?_
  split_ifs with hV
  · rw [h r hV, mul_zero]
  · rfl

/-- `countExp s c` is an average (for `0 < s < 1/6`). -/
theorem abs_countExp_le {s : ℝ} (hs : 0 < s) (hs6 : s < 1 / 6) (c : Counts) {φ : Cube 12 → ℝ}
    {M : ℝ} (hφ : ∀ y, |φ y| ≤ M) : |countExp s c φ| ≤ M := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun r =>
    (if validRanking c r = true then orderWeight s c r else 0) * M) fun r _ => ?_).trans_eq
    (by rw [← sum_mul, sum_orderWeight (by linarith : s < 1).ne c, one_mul]))
  have hw := orderWeight_nonneg hs.le hs6 c r
  split_ifs
  · rw [abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (hφ _) hw
  · simp

/-- A guard factors out of a pattern law as the presence of its type. -/
theorem countExp_guard_mul (s : ℝ) (i : Fin 3) (c : Counts) (φ : Cube 12 → ℝ) :
    countExp s c (fun y => guard i y * φ y) =
      (if (c i : ℕ) = 0 then 0 else 1) * countExp s c φ := by
  rw [← countExp_const_mul]
  exact countExp_congr fun r _ => by rw [guard_combReport]

/-! ### Count tails and factorization -/

/-- **Count tails**: for `|φ| ≤ M`, the count patterns with at least `m` names contribute at most
`64 M tᵐ`. -/
theorem abs_refExp_sub_sum_le {s t : ℝ} (hs : 0 < s) (hs6 : s < 1 / 6) (ht : 0 < t)
    (ht1 : t ≤ 1) {φ : Cube 12 → ℝ} {M : ℝ} (hφ : ∀ y, |φ y| ≤ M) (m : ℕ) :
    |refExp s t φ - ∑ c with ∑ i, (c i : ℕ) < m, countProb s t c * countExp s c φ| ≤
      64 * M * t ^ m := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hφ fun _ => false)
  rw [refExp_eq_sum_countExp, ← sum_filter_add_sum_filter_not univ
    (fun c : Counts => ∑ i, (c i : ℕ) < m), add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => t ^ m * M) fun c hc => ?_).trans ?_
  · rw [mem_filter] at hc
    have hm : m ≤ ∑ i, (c i : ℕ) := not_lt.1 hc.2
    have hs1 : s ≤ 1 := by linarith
    rw [abs_mul, abs_of_nonneg (countProb_nonneg hs1 ht.le c)]
    calc countProb s t c * |countExp s c φ| ≤ t ^ (∑ i, (c i : ℕ)) * M :=
          mul_le_mul (countProb_le hs.le hs1 ht.le c) (abs_countExp_le hs hs6 c hφ)
            (abs_nonneg _) (pow_nonneg ht.le _)
      _ ≤ t ^ m * M := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht.le ht1 hm) hM
  · have hc : ∀ S : Finset Counts, (S.card : ℝ) ≤ 64 := fun S => by
      exact_mod_cast (card_le_univ S).trans (by simp)
    rw [sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (hc _) (mul_nonneg (pow_nonneg ht.le m) hM)).trans_eq
      (by ring)

/-- Splitting the coordinate `k` off the counts: a function `G` independent of coordinate `k`
gives a product sum over the other two coordinates. -/
private theorem sum_prod_mul_of_update_aux (w a : Fin 4 → ℝ) (k : Fin 3) {G : Counts → ℝ}
    (hG : ∀ c x, G (Function.update c k x) = G c) :
    ∑ c : Counts, (∏ i, w (c i)) * (a (c k) * G c) =
      (∑ x, w x * a x) * ∑ y : Fin 2 → Fin 4, (∏ j, w (y j)) * G (Fin.insertNth k 0 y) := by
  have hGx : ∀ (x : Fin 4) (y : Fin 2 → Fin 4),
      G (Fin.insertNth k x y) = G (Fin.insertNth k 0 y) := by
    intro x y
    rw [← hG (Fin.insertNth k 0 y) x]
    congr 1
    symm
    rw [Function.update_eq_iff]
    refine ⟨by rw [Fin.insertNth_apply_same], fun i hi => ?_⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  rw [← (Fin.insertNthEquiv (fun _ : Fin 3 => Fin 4) k).sum_comp, Fintype.sum_prod_type,
    sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [Fin.insertNthEquiv_apply, Fin.prod_univ_succAbove _ k, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, hGx]
  ring

/-- A coordinate `k` of the counts on which `F` does not depend factors out of a product sum. -/
theorem sum_prod_mul_of_update (w h : Fin 4 → ℝ) (k : Fin 3) {F : Counts → ℝ}
    (hF : ∀ c x, F (Function.update c k x) = F c) :
    (∑ x, w x) * ∑ c : Counts, (∏ i, w (c i)) * (h (c k) * F c) =
      (∑ x, w x * h x) * ∑ c : Counts, (∏ i, w (c i)) * F c := by
  have h1 := sum_prod_mul_of_update_aux w h k hF
  have h2 := sum_prod_mul_of_update_aux w (fun _ => 1) k hF
  simp only [mul_one, one_mul] at h2
  rw [h1, h2]
  ring

/-! ### Uniform names and marginalization -/

/-- At `s = 1/n`, `countExp` is the average over the configurations of uniform names. -/
theorem countExp_inv_nat_mul {n : ℕ} (hn : 2 ≤ n) (c : Counts) (φ : Cube 12 → ℝ) :
    countExp (1 / n) c φ * ∏ i, (n.choose (slotNum (c i)) : ℝ) =
      ∑ H ∈ cfgSet n c, φ (cfgReport c H) := by
  have hn0 : 0 < n := by omega
  have h1 : ∑ H ∈ cfgSet n c, φ (cfgReport c H) =
      ∑ H ∈ cfgSet n c, φ (combReport c (cfgRank c H)) :=
    sum_congr rfl fun H hH => by rw [combReport_cfgRank hn0 hH]
  have h2 : ∑ H ∈ cfgSet n c, φ (combReport c (cfgRank c H)) =
      ∑ r, if validRanking c r = true then
      n.choose (rankCount c r) • φ (combReport c r) else 0 :=
    sum_cfgSet hn0 c (fun r => φ (combReport c r))
  rw [h1, h2, countExp, sum_mul]
  refine sum_congr rfl fun r _ => ?_
  split_ifs with hv
  · have h := orderWeight_inv_nat hn c r
    simp only [nsmul_eq_mul]
    linear_combination φ (combReport c r) * h
  · simp

/-- Summing over the configurations a function that forgets the names of type `k`. -/
theorem sum_cfgSet_update {n : ℕ} (c : Counts) (k : Fin 3)
    (g : (Fin 3 → Finset (Fin n)) → ℝ) :
    ∑ H ∈ cfgSet n c, g (Function.update H k ∅) =
      (n.choose (slotNum (c k)) : ℝ) * ∑ H ∈ cfgSet n (Function.update c k 0), g H := by
  have hmem : ∀ {c' : Counts} {H : Fin 3 → Finset (Fin n)},
      H ∈ cfgSet n c' ↔ ∀ i, H i ∈ powersetCard (slotNum (c' i)) univ := Fintype.mem_piFinset
  have hfib : ∀ H' ∈ cfgSet n (Function.update c k 0),
      {H ∈ cfgSet n c | Function.update H k ∅ = H'} =
        (powersetCard (slotNum (c k)) univ).image (Function.update H' k) := by
    intro H' hH'
    have hk : H' k = ∅ := by simpa [slotNum] using hmem.1 hH' k
    ext H
    simp only [mem_filter, mem_image, hmem]
    constructor
    · rintro ⟨hH, rfl⟩
      exact ⟨H k, hH k, by simp⟩
    · rintro ⟨A, hA, rfl⟩
      refine ⟨fun i => ?_, by rw [Function.update_idem, ← hk, Function.update_eq_self]⟩
      by_cases hi : i = k
      · subst hi
        simpa using hA
      · simpa [Function.update_of_ne hi] using hmem.1 hH' i
  rw [← sum_fiberwise_of_maps_to (g := fun H => Function.update H k ∅)
    (fun H hH => hmem.2 fun i => ?_), mul_sum]
  · refine sum_congr rfl fun H' hH' => ?_
    rw [sum_congr rfl fun H hH => congrArg g (mem_filter.1 hH).2, sum_const, hfib H' hH',
      card_image_of_injective _ (Function.update_injective _ _), card_powersetCard, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  · by_cases hi : i = k
    · subst hi
      simp [slotNum]
    · simpa [Function.update_of_ne hi] using hmem.1 hH i

theorem prod_choose_update (n : ℕ) (c : Counts) (k : Fin 3) :
    (∏ i, (n.choose (slotNum (c i)) : ℝ)) =
      (n.choose (slotNum (c k)) : ℝ) *
        ∏ i, (n.choose (slotNum (Function.update c k 0 i)) : ℝ) := by
  fin_cases k <;> simp [Fin.prod_univ_three, Function.update_apply, slotNum] <;>
    ring_nf

theorem cfgReport_presBit {n : ℕ} (c : Counts) (H : Fin 3 → Finset (Fin n)) (i : Fin 3) :
    cfgReport c H (presBit i) = decide (0 < (c i : ℕ)) := by
  unfold cfgReport presBit
  simp

theorem cfgReport_signBit {n : ℕ} (c : Counts) (H : Fin 3 → Finset (Fin n)) (π a : Fin 3) :
    cfgReport c H (signBit π a) = cfgSign c H π a := by
  fin_cases π <;> fin_cases a <;> rfl

theorem cfgSign_update_of_ne {n : ℕ} {c : Counts} {H : Fin 3 → Finset (Fin n)} {k π a : Fin 3}
    (h1 : (typePair π).1 ≠ k) (h2 : (typePair π).2 ≠ k) :
    cfgSign (Function.update c k 0) (Function.update H k ∅) π a = cfgSign c H π a := by
  unfold cfgSign
  simp only [Function.update_of_ne h1, Function.update_of_ne h2]

theorem typePair_pairIdx_ne {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (typePair (pairIdx i j)).1 ≠ k ∧ (typePair (pairIdx i j)).2 ≠ k := by
  revert i j k
  decide

/-- A function of the pair `{i, j}` does not see the count and the names of the third type. -/
theorem pairDep_cfgReport_update {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {φ : Cube 12 → ℝ} (hφ : PairDep i j φ) {n : ℕ} (c : Counts) (H : Fin 3 → Finset (Fin n)) :
    φ (cfgReport c H) = φ (cfgReport (Function.update c k 0) (Function.update H k ∅)) := by
  have hp := typePair_pairIdx_ne hij hik hjk
  refine hφ _ _ ?_ ?_ ?_
  · simp only [cfgReport_presBit, Function.update_of_ne hik]
  · simp only [cfgReport_presBit, Function.update_of_ne hjk]
  · intro a
    unfold sgnPos
    rw [cfgReport_signBit, cfgReport_signBit]
    exact (cfgSign_update_of_ne hp.1 hp.2).symm

/-- **Marginalization**: a function of the pair `{i, j}` has the same `countExp` whatever the
count of the third type `k`. -/
theorem countExp_update_of_pairDep {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {φ : Cube 12 → ℝ} (hφ : PairDep i j φ) {s : ℝ} (hs : s ≠ 1) (c : Counts) :
    countExp s c φ = countExp s (Function.update c k 0) φ := by
  refine countExp_eq_of_inv_nat (fun n hn => ?_) hs
  have h1 := countExp_inv_nat_mul hn c φ
  have h2 := countExp_inv_nat_mul hn (Function.update c k 0) φ
  have hsum : ∑ H ∈ cfgSet n c, φ (cfgReport c H) =
      (n.choose (slotNum (c k)) : ℝ) * ∑ H ∈ cfgSet n (Function.update c k 0),
        φ (cfgReport (Function.update c k 0) H) := by
    rw [← sum_cfgSet_update c k (fun H => φ (cfgReport (Function.update c k 0) H))]
    exact sum_congr rfl fun H _ => pairDep_cfgReport_update hij hik hjk hφ c H
  have hpos : ∀ (c' : Counts) i, (0 : ℝ) < n.choose (slotNum (c' i)) := fun c' i => by
    exact_mod_cast Nat.choose_pos (by unfold slotNum; split_ifs <;> omega)
  rw [hsum, ← h2, prod_choose_update n c k] at h1
  have hQ : (0 : ℝ) < ∏ i, (n.choose (slotNum (Function.update c k 0 i)) : ℝ) :=
    prod_pos fun i _ => hpos _ i
  refine mul_right_cancel₀ (mul_pos (hpos c k) hQ).ne' ?_
  rw [h1]
  ring

end Ref

end PosetLaws.Undecidability.IntegerTest
