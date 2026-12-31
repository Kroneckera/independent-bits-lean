/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.CombLaw.Names
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Order.Interval.Set.Infinite

/-!
# The comparison law `w₁₂(s, t)` is a probability law

Outline: GUIDE.md §6.7.

Statement in words: for `s ≠ 1` the order weights of the valid rankings of any counts sum to
one; hence `w₁₂(s, t)` is nonnegative and sums to one for `0 < s < 1/6`, `t > 0`, and the
reports without a presence bit have total weight `1 / D₀³`. At `s = 1/n` the weight of an
order with `k` ranks is `n.choose k` over the number of configurations of the name experiment.

Route: at `s = 1/n` the order weights are the frequencies of the name experiment, so they sum to
one. Let `countExp s c φ` be the mean of a function `φ` of the report, given the counts `c`. Then
`bᵉ · countExp s c φ` is a polynomial in `s` (`numPoly`), so an identity between two values of
`countExp` that holds at every `s = 1/n` holds at every `s ≠ 1` (`countExp_eq_of_inv_nat`).
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset Polynomial

/-! ### The order weights at `s = 1/n` -/

theorem prod_choose_slotNum {n : ℕ} (hn : 0 < n) (c : Counts) :
    (∏ i, (n.choose (slotNum (c i)) : ℝ)) =
      (n : ℝ) ^ slotCount c * ((1 - 1 / (n : ℝ)) / 2) ^ doubleCount c := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have key : ∀ k : Fin 4, (n.choose (slotNum k) : ℝ) =
      (n : ℝ) ^ slotNum k * ((1 - 1 / (n : ℝ)) / 2) ^ (if (k : ℕ) = 2 then 1 else 0) := by
    intro k
    fin_cases k <;> simp [slotNum, Nat.cast_choose_two]
    field_simp
  rw [prod_congr rfl fun i _ => key (c i), prod_mul_distrib, prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum, slotCount_eq_sum, doubleCount, card_filter]

theorem descFactorial_real_eq {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (n : ℝ) ^ k * ∏ l ∈ range k, (1 - (l : ℝ) * (1 / (n : ℝ))) = (n.descFactorial k : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  induction k with
  | zero => simp
  | succ k ih =>
    rcases lt_or_ge k n with hkn | hkn
    · rw [prod_range_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hkn.le, ← ih]
      field_simp
      ring
    · rw [prod_eq_zero (i := n) (mem_range.2 (by omega)) (by simp [hn']), mul_zero,
        Nat.descFactorial_eq_zero_iff_lt.2 (by omega), Nat.cast_zero]

/-- At `s = 1/n` the weight of an order with `k` ranks is `n.choose k` over the number of
configurations. -/
theorem orderWeight_inv_nat {n : ℕ} (hn : 2 ≤ n) (c : Counts) (r : Ranking) :
    orderWeight (1 / n) c r * ∏ i, (n.choose (slotNum (c i)) : ℝ) = n.choose (rankCount c r) := by
  have hn0 : 0 < n := by omega
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0.ne'
  have hB : (1 - 1 / (n : ℝ)) / 2 ≠ 0 := by
    have : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
    exact ne_of_gt (by linarith)
  obtain ⟨m, hm⟩ : ∃ m, slotCount c = rankCount c r + m :=
    ⟨slotCount c - rankCount c r, by have := rankCount_le_slotCount c r; omega⟩
  have hD : (n : ℝ) ^ rankCount c r * ∏ l ∈ range (rankCount c r), (1 - (l : ℝ) * (1 / n))
      = (rankCount c r).factorial * (n.choose (rankCount c r) : ℝ) := by
    rw [descFactorial_real_eq hn0, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  have hpow : (1 / (n : ℝ)) ^ m * (n : ℝ) ^ m = 1 := by
    rw [← mul_pow, one_div_mul_cancel hn', one_pow]
  have hne : ((1 - 1 / (n : ℝ)) / 2) ^ doubleCount c * ((rankCount c r).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hB) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  rw [orderWeight, prod_choose_slotNum hn0 c, hm, Nat.add_sub_cancel_left, div_mul_eq_mul_div,
    div_eq_iff hne]
  linear_combination ((1 - 1 / (n : ℝ)) / 2) ^ doubleCount c * hD +
    ((1 - 1 / (n : ℝ)) / 2) ^ doubleCount c * (n : ℝ) ^ rankCount c r *
      (∏ l ∈ range (rankCount c r), (1 - (l : ℝ) * (1 / (n : ℝ)))) * hpow

theorem prod_choose_slotNum_ne_zero {n : ℕ} (hn : 2 ≤ n) (c : Counts) :
    (∏ i, (n.choose (slotNum (c i)) : ℝ)) ≠ 0 :=
  prod_ne_zero_iff.2 fun _ _ => Nat.cast_ne_zero.2
    (Nat.choose_pos ((slotNum_le_two _).trans hn)).ne'

theorem sum_orderWeight_inv_nat {n : ℕ} (hn : 2 ≤ n) (c : Counts) :
    ∑ r, (if validRanking c r = true then orderWeight (1 / n) c r else 0) = 1 := by
  have h := congrArg (fun m : ℕ => (m : ℝ)) (sum_choose_rankCount (by omega : 0 < n) c)
  push_cast at h
  rw [← mul_left_inj' (prod_choose_slotNum_ne_zero hn c), one_mul]
  conv_rhs => rw [← h]
  rw [sum_mul]
  refine sum_congr rfl fun r _ => ?_
  split_ifs
  · exact orderWeight_inv_nat hn c r
  · simp

/-! ### The mean of a function of the report -/

/-- A real polynomial vanishing at the reciprocals `1/n`, `n ≥ 2`, is zero. -/
private theorem eq_zero_of_eval_inv_nat {p : ℝ[X]}
    (h : ∀ n : ℕ, 2 ≤ n → p.eval (1 / (n : ℝ)) = 0) : p = 0 := by
  have hinj : Set.InjOn (fun n : ℕ => 1 / (n : ℝ)) (Set.Ici 2) := fun a _ b _ hab => by
    simpa using hab
  refine eq_zero_of_infinite_isRoot p (((Set.Ici_infinite 2).image hinj).mono ?_)
  rintro _ ⟨n, hn, rfl⟩
  exact h n hn

/-- The mean of a function `φ` of the report, given the counts `c`: the sum over the valid rankings
with their order weights. -/
noncomputable def countExp (s : ℝ) (c : Counts) (φ : Cube 12 → ℝ) : ℝ :=
  ∑ r : Ranking, if validRanking c r = true then orderWeight s c r * φ (combReport c r) else 0

/-- The numerator `bᵉ · countExp s c φ` as a polynomial in `s`. -/
noncomputable def numPoly (c : Counts) (φ : Cube 12 → ℝ) : ℝ[X] :=
  ∑ r : Ranking, if validRanking c r = true then
    C (φ (combReport c r) / (rankCount c r).factorial) * X ^ (slotCount c - rankCount c r) *
      ∏ l ∈ range (rankCount c r), (1 - C (l : ℝ) * X)
  else 0

/-- `numPoly` evaluates to `bᵉ · countExp s c φ`, `b = (1 - s)/2`, `e = doubleCount c`. -/
theorem eval_numPoly {s : ℝ} (hs : s ≠ 1) (c : Counts) (φ : Cube 12 → ℝ) :
    (numPoly c φ).eval s = ((1 - s) / 2) ^ doubleCount c * countExp s c φ := by
  have hs' : 1 - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  unfold numPoly countExp
  simp only [eval_finsetSum]
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  split_ifs with hv
  · have hf : ((rankCount c r).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    simp only [orderWeight, eval_mul, eval_C, eval_pow, eval_X, eval_prod, eval_sub, eval_one]
    field_simp
    ring_nf
  · simp

/-- An identity between two values of `countExp` that holds at every `s = 1/n` holds at every
`s ≠ 1`. -/
theorem countExp_eq_of_inv_nat {c c' : Counts} {φ ψ : Cube 12 → ℝ}
    (h : ∀ n : ℕ, 2 ≤ n → countExp (1 / n) c φ = countExp (1 / n) c' ψ) {s : ℝ} (hs : s ≠ 1) :
    countExp s c φ = countExp s c' ψ := by
  set P : ℝ[X] := numPoly c φ * (C (1 / 2) * (1 - X)) ^ doubleCount c' -
    numPoly c' ψ * (C (1 / 2) * (1 - X)) ^ doubleCount c with hPdef
  have hev : ∀ x : ℝ, x ≠ 1 → P.eval x = ((1 - x) / 2) ^ doubleCount c *
      ((1 - x) / 2) ^ doubleCount c' * (countExp x c φ - countExp x c' ψ) := by
    intro x hx
    simp only [P, eval_sub, eval_mul, eval_pow, eval_C, eval_one, eval_X, eval_numPoly hx]
    ring
  have hP : P = 0 := eq_zero_of_eval_inv_nat fun n hn => by
    have hx : (1 : ℝ) / n ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq (by positivity)]
      exact_mod_cast (by omega : 1 ≠ n)
    rw [hev _ hx, h n hn, sub_self, mul_zero]
  have h0 := hev s hs
  rw [hP, eval_zero] at h0
  have hb : (1 - s) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.2 hs.symm) two_ne_zero
  exact sub_eq_zero.1 ((mul_eq_zero.1 h0.symm).resolve_left
    (mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ hb)))

/-- The report of the zero count vector is the bottom word. -/
theorem combReport_zero (r : Ranking) : combReport 0 r = ⊥ := by
  funext j
  unfold combReport
  split_ifs <;> simp [signReport]

/-- If no type is present, the report is the bottom word. -/
theorem countExp_zero (s : ℝ) (φ : Cube 12 → ℝ) : countExp s 0 φ = φ ⊥ := by
  have h0 : ∀ (i : Fin 3) (m : Fin 2), slotPresent 0 i m = false := by decide
  have hv : ∀ r : Ranking, validRanking 0 r = true → r = 0 := fun r hr =>
    funext fun i => funext fun m => (of_decide_eq_true hr).1 i m (h0 i m)
  have hs : slotCount 0 = 0 := by decide
  have hr : rankCount 0 0 = 0 := (rankCount_eq_zero_iff 0 0).2 hs
  have hd : doubleCount 0 = 0 := by decide
  rw [countExp, sum_eq_single (0 : Ranking) (fun r _ hr => ite_eq_right fun h => hr (hv r h))
    fun h => absurd (mem_univ _) h, ite_eq_left (by decide), combReport_zero]
  simp [orderWeight, hs, hr, hd]

/-- **The order weights of the valid rankings sum to one**, for all counts and every `s ≠ 1`. -/
theorem sum_orderWeight {s : ℝ} (hs : s ≠ 1) (c : Counts) :
    ∑ r : Ranking, (if validRanking c r = true then orderWeight s c r else 0) = 1 := by
  have h := countExp_eq_of_inv_nat (c := c) (c' := 0) (φ := fun _ => 1) (ψ := fun _ => 1)
    (fun n hn => by simp only [countExp, mul_one, sum_orderWeight_inv_nat hn]) hs
  rw [countExp_zero] at h
  simpa only [countExp, mul_one] using h

/-! ### The law -/

theorem sum_w12_filter (s t : ℝ) (S : Finset (Cube 12)) :
    ∑ y ∈ S, w12 s t y = ∑ c : Counts, ∑ r : Ranking,
      if validRanking c r = true ∧ combReport c r ∈ S then
        (∏ i, countWeight s t (c i)) / countNorm s t ^ 3 * orderWeight s c r
      else 0 := by
  unfold w12
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  by_cases hV : validRanking c r = true <;> simp [hV, sum_ite_eq]

/-- `w₁₂(s, t)` is nonnegative for `0 < s < 1/6`, `t > 0`. -/
theorem w12_nonneg {s t : ℝ} (hs : 0 < s) (hs6 : s < 1 / 6) (ht : 0 < t) (y : Cube 12) :
    0 ≤ w12 s t y :=
  sum_nonneg fun c _ => sum_nonneg fun r _ => by
    split_ifs
    · exact mul_nonneg (div_nonneg (prod_nonneg fun i _ =>
        countWeight_nonneg (by linarith) ht.le _) (pow_nonneg (countNorm_pos (by linarith)
          ht.le).le _)) (orderWeight_nonneg hs.le hs6 c r)
    · exact le_rfl

/-- `w₁₂(s, t)` sums to one for `0 < s < 1/6`, `t > 0`. -/
theorem sum_w12 {s t : ℝ} (hs : 0 < s) (hs6 : s < 1 / 6) (ht : 0 < t) :
    ∑ y, w12 s t y = 1 := by
  have hD : countNorm s t ≠ 0 := (countNorm_pos (by linarith) ht.le).ne'
  have key : ∀ c : Counts, (∑ r : Ranking, if validRanking c r = true ∧ combReport c r ∈ univ then
      (∏ i, countWeight s t (c i)) / countNorm s t ^ 3 * orderWeight s c r else 0) =
      (∏ i, countWeight s t (c i)) / countNorm s t ^ 3 := fun c => by
    conv_rhs => rw [← mul_one ((∏ i, countWeight s t (c i)) / countNorm s t ^ 3),
      ← sum_orderWeight (by linarith : s ≠ 1) c, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    simp only [mem_univ, and_true]
    split_ifs <;> simp
  rw [sum_w12_filter s t univ, sum_congr rfl fun c _ => key c, ← sum_div, sum_prod_countWeight,
    div_self (pow_ne_zero _ hD)]

theorem combReport_mem_noGuard_iff (c : Counts) (r : Ranking) :
    combReport c r ∈ (univ.filter fun y : Cube 12 => ∀ i : Fin 3, y (presBit i) = false) ↔
      c = 0 := by
  have hpres : ∀ i : Fin 3, combReport c r (presBit i) = decide (0 < (c i : ℕ)) := fun i => by
    simp [combReport, presBit]
  simp only [mem_filter, mem_univ, true_and, hpres, decide_eq_false_iff_not, not_lt,
    Nat.le_zero, funext_iff, Fin.ext_iff]
  rfl

/-- The probability that no type is present is `1 / D₀³`. -/
theorem sum_w12_noGuard {s t : ℝ} (hs : 0 < s) (hs6 : s < 1 / 6) :
    ∑ y with ∀ i : Fin 3, y (presBit i) = false, w12 s t y = 1 / countNorm s t ^ 3 := by
  rw [sum_w12_filter]
  simp_rw [combReport_mem_noGuard_iff]
  rw [sum_eq_single (0 : Counts)]
  · have hw : ∏ i, countWeight s t ((0 : Counts) i) = 1 := by simp [countWeight]
    rw [hw, one_div]
    conv_rhs => rw [← mul_one (countNorm s t ^ 3)⁻¹, ← sum_orderWeight (by linarith : s ≠ 1) 0,
      mul_sum]
    refine sum_congr rfl fun r _ => ?_
    by_cases hv : validRanking 0 r = true <;> simp [hv]
  · intro c _ hc
    exact sum_eq_zero fun r _ => by simp [hc]
  · simp

/-! ### The comparison law at `t = 0` and at the bottom word -/

/-- A count weight vanishes at `t = 0` unless the count is zero. -/
theorem countWeight_zero_ne {s : ℝ} {k : Fin 4} (hk : k ≠ 0) : countWeight s 0 k = 0 := by
  fin_cases k <;> simp_all [countWeight]

/-- At `t = 0` the comparison law is the point mass at the bottom word. -/
theorem w12_zero {s : ℝ} (hs : 0 < s) (hs6 : s < 1 / 6) (y : Cube 12) :
    w12 s 0 y = if y = ⊥ then 1 else 0 := by
  have hw : ∏ i, countWeight s 0 ((0 : Counts) i) = 1 := by simp [countWeight]
  have hD : countNorm s 0 = 1 := by simp [countNorm]
  have hs1 : s ≠ 1 := ne_of_lt (by linarith)
  have hprod : ∀ c : Counts, c ≠ 0 → ∏ i, countWeight s 0 (c i) = 0 := by
    intro c hc
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra h
      exact hc (funext fun i => by by_contra hi; exact h ⟨i, hi⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (countWeight_zero_ne hi)
  unfold w12
  rw [Finset.sum_eq_single_of_mem (0 : Counts) (Finset.mem_univ _)]
  · simp only [hw, hD, one_pow, div_one, one_mul, combReport_zero]
    by_cases hy : y = ⊥
    · subst hy
      simp only [and_true, ↓reduceIte]
      exact sum_orderWeight hs1 0
    · have hy' : (⊥ : Cube 12) ≠ y := fun h => hy h.symm
      simp [hy', hy]
  · intro c _ hc
    exact Finset.sum_eq_zero fun r _ => by simp [hprod c hc]

/-- The mass of the bottom word under the comparison law is `D₀(s, t)^(-3)`. -/
theorem w12_bot {s : ℝ} (hs : 0 < s) (hs6 : s < 1 / 6) (t : ℝ) :
    w12 s t ⊥ = (countNorm s t ^ 3)⁻¹ := by
  have hmem : (⊥ : Cube 12) ∈
      univ.filter (fun y : Cube 12 => ∀ i : Fin 3, y (presBit i) = false) := by
    simp
  rw [← one_div, ← sum_w12_noGuard hs hs6, Finset.sum_eq_single_of_mem (⊥ : Cube 12) hmem]
  intro y hy hne
  unfold w12
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun r _ => ?_
  split_ifs with h
  · exfalso
    have hc : c = 0 := (combReport_mem_noGuard_iff c r).1 (by rw [h.2]; exact hy)
    exact hne (by rw [← h.2, hc, combReport_zero])
  · rfl

end PosetLaws.Undecidability
