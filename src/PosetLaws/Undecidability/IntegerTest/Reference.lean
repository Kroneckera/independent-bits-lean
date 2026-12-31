/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.IntegerTest.ReferenceReports

/-!
# The reference comparison law on twelve bits

Outline: GUIDE.md §6.7.

Facts about `w₁₂(s, t)` alone, for `0 < s < 1/6` and `0 < t ≤ 1`, with explicit constants:
* a guard has reference probability `refGuard s t = (t + b t² + t³)/D₀`, `b = (1 - s)/2`;
* the omitted guard is independent of any function of a pair report and its two guards: for
  distinct `i, j, k` and `φ` depending only on the pair `{i, j}`,
  `E_w[Gₖ φ] = refGuard · E_w[φ]` (exact); hence `E_w[allGuard] = refGuard³`;
* the count tails: the event that both guards of a pair are on but the pair does not carry
  exactly one sign has probability `O(t³)`, and `O(t⁴)` jointly with the third guard;
* conditional on all three types present, the report has the law of three singletons up to
  `O(t)`: `|E_w[allGuard · φ] - refGuard³ · singleExp s φ| = O(t⁴)` for `|φ| ≤ 1`;
* the redraw prices: `E_w[priceFn i j k] ≤ t⁴ (1 - s)(1 + 3s)(1 - 2s)/6 + O(t⁵)`.
The law is a mixture over count patterns (`ReferenceCounts`); the independence is proved per
pattern at `s = 1/n` through configurations of uniform names and extended to all `s` as a
polynomial identity; the small patterns are those of `ReferenceReports`.
-/

@[expose] public section

namespace PosetLaws.Undecidability.IntegerTest

open Finset PosetLaws.Tools PosetLaws.Undecidability.IntegerTest.Ref

/-- The sum over the counts of a function forgetting the count `k`, weighted by the presence of
`k`, is `refGuard` times the unweighted sum. -/
private theorem sum_countProb_present_mul {s t : ℝ} (hs : s < 1) (ht : 0 < t) (k : Fin 3)
    {F : Counts → ℝ} (hF : ∀ c x, F (Function.update c k x) = F c) :
    ∑ c, countProb s t c * ((if (c k : ℕ) = 0 then 0 else 1) * F c) =
      refGuard s t * ∑ c, countProb s t c * F c := by
  have key := sum_prod_mul_of_update (countWeight s t) (fun x => if (x : ℕ) = 0 then 0 else 1)
    k hF
  rw [sum_countWeight, show ∑ x : Fin 4, countWeight s t x * (if (x : ℕ) = 0 then 0 else 1) =
    t + (1 - s) / 2 * t ^ 2 + t ^ 3 by simp [Fin.sum_univ_four, countWeight]] at key
  simp only [countProb, div_mul_eq_mul_div, ← sum_div]
  rw [refGuard, div_mul_div_comm, ← key, mul_div_mul_left _ _ (countNorm_pos hs.le ht.le).ne']

/-- An expectation under `w₁₂(s, t)` of a function bounded by `c` is bounded by `c`. -/
theorem abs_refExp_le {s t : ℝ} (hs : 0 < s) (hs' : s < 1 / 6) (ht : 0 < t)
    {φ : Cube 12 → ℝ} {c : ℝ} (hφ : ∀ y, |φ y| ≤ c) : |refExp s t φ| ≤ c := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => ?_).trans_eq
    (by rw [← sum_mul, sum_w12 hs hs' ht, one_mul]))
  rw [abs_mul, abs_of_nonneg (w12_nonneg hs hs' ht y)]
  exact mul_le_mul_of_nonneg_left (hφ y) (w12_nonneg hs hs' ht y)

/-- **The reference guard probability**: `E_w[Gᵢ] = refGuard s t`. -/
theorem refExp_guard {s t : ℝ} (hs : 0 < s) (hs' : s < 1 / 6) (ht : 0 < t) (i : Fin 3) :
    refExp s t (guard i) = refGuard s t := by
  have h1 : ∑ c, countProb s t c * 1 = 1 := by
    simp only [mul_one, countProb, ← sum_div, sum_prod_countWeight]
    exact div_self (pow_ne_zero _ (countNorm_pos (by linarith) ht.le).ne')
  have h := sum_countProb_present_mul (s := s) (by linarith) ht i (F := fun _ => 1)
    fun _ _ => rfl
  rw [h1, mul_one] at h
  rw [refExp_eq_sum_countExp, ← h]
  refine sum_congr rfl fun c _ => ?_
  have hc := countExp_guard_mul s i c (fun _ => 1)
  simp only [mul_one, countExp_const (by linarith : s < 1).ne] at hc ⊢
  rw [hc]

/-- **Independence of the omitted guard** at the reference law. -/
theorem refExp_guard_mul_of_pairDep {s t : ℝ} (hs : 0 < s) (hs' : s < 1 / 6) (ht : 0 < t)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {φ : Cube 12 → ℝ}
    (hφ : PairDep i j φ) :
    refExp s t (fun y => guard k y * φ y) = refGuard s t * refExp s t φ := by
  have hE : ∀ c, countExp s c φ = countExp s (Function.update c k 0) φ := fun c =>
    countExp_update_of_pairDep hij hik hjk hφ (by linarith : s < 1).ne c
  have h := sum_countProb_present_mul (s := s) (by linarith) ht k
    (F := fun c => countExp s (Function.update c k 0) φ) fun c x => by
      simp only [Function.update_idem]
  simp only [← hE] at h
  rw [refExp_eq_sum_countExp, refExp_eq_sum_countExp]
  simpa only [countExp_guard_mul] using h

/-- The reference guard probability lies in `[-1, 1]`. -/
theorem abs_refGuard_le {s t : ℝ} (hs : 0 < s) (hs' : s < 1 / 6) (ht : 0 < t) :
    |refGuard s t| ≤ 1 := by
  rw [← refExp_guard hs hs' ht 0]
  exact abs_refExp_le hs hs' ht (abs_guard_le 0)

/-- All three guards at the reference law: `E_w[G₀ G₁ G₂] = refGuard³`. -/
theorem refExp_allGuard {s t : ℝ} (hs : 0 < s) (hs' : s < 1 / 6) (ht : 0 < t) :
    refExp s t allGuard = refGuard s t ^ 3 := by
  have h1 : allGuard = fun y => guard 2 y * (guard 0 y * guard 1 y) := by
    funext y; unfold allGuard; ring
  have h2 : (fun y => guard 0 y * guard 1 y) = fun y => guard 1 y * guard 0 y := by
    funext y; ring
  rw [h1, refExp_guard_mul_of_pairDep (i := 0) (j := 1) (k := 2) hs hs' ht (by decide)
    (by decide) (by decide) (pairDep_guard_mul 0 1), h2, refExp_guard_mul_of_pairDep (i := 0)
    (j := 2) (k := 1) hs hs' ht (by decide) (by decide) (by decide) (pairDep_guard_left 0 2),
    refExp_guard hs hs' ht 0]
  ring

/-- **The count tails** at the reference law. -/
theorem refExp_tail_le {s t : ℝ} (hs : 0 < s) (hs6 : s < 1 / 6) (ht : 0 < t) (ht1 : t ≤ 1)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    refExp s t (fun y => |∑ a, flag i j a y - guard i y * guard j y|) ≤ 192 * t ^ 3 ∧
      refExp s t (fun y => guard k y * |∑ a, flag i j a y - guard i y * guard j y|) ≤
        192 * t ^ 4 := by
  have hc : ∀ c : Counts, ∑ l, (c l : ℕ) = c i + c j + c k := fun c =>
    Fin.sum_univ_three_of_ne hij hik hjk _
  have h3 : ∀ y, |(|∑ a, flag i j a y - guard i y * guard j y|)| ≤ 3 := fun y => by
    rw [abs_abs]; exact abs_tail_le i j y
  have z3 : ∑ c with ∑ l, (c l : ℕ) < 3, countProb s t c *
      countExp s c (fun y => |∑ a, flag i j a y - guard i y * guard j y|) = 0 := by
    refine sum_eq_zero fun c hc' => ?_
    have := hc c
    simp only [mem_filter, mem_univ, true_and] at hc'
    rw [countExp_eq_zero fun r _ => tail_combReport_eq_zero hij (by omega) r, mul_zero]
  have z4 : ∑ c with ∑ l, (c l : ℕ) < 4, countProb s t c *
      countExp s c (fun y => guard k y * |∑ a, flag i j a y - guard i y * guard j y|) = 0 := by
    refine sum_eq_zero fun c hc' => ?_
    have := hc c
    simp only [mem_filter, mem_univ, true_and] at hc'
    rw [countExp_guard_mul]
    by_cases hk : (c k : ℕ) = 0
    · simp [hk]
    · rw [countExp_eq_zero fun r _ => tail_combReport_eq_zero hij (by omega) r, mul_zero,
        mul_zero]
  have e3 := abs_refExp_sub_sum_le hs hs6 ht ht1 h3 3
  have e4 := abs_refExp_sub_sum_le hs hs6 ht ht1 (abs_guard_mul_tail_le i j k) 4
  rw [z3, sub_zero] at e3
  rw [z4, sub_zero] at e4
  exact ⟨(le_abs_self _).trans (by linarith), (le_abs_self _).trans (by linarith)⟩

/-- The patterns with fewer than four names: only three singletons give weight to
`allGuard · φ`. -/
private theorem sum_lt_four_allGuard_mul (s t : ℝ) (φ : Cube 12 → ℝ) :
    ∑ c with ∑ l, (c l : ℕ) < 4, countProb s t c * countExp s c (fun y => allGuard y * φ y) =
      t ^ 3 / countNorm s t ^ 3 * countExp s c111 φ := by
  rw [sum_eq_single_of_mem c111 (by simp [sum_c111]), countProb_eq, sum_c111, doubleCount_c111,
    pow_zero, mul_one]
  · refine congrArg _ (countExp_congr fun r _ => ?_)
    rw [allGuard_combReport, ite_eq_right (by decide), one_mul]
  · intro c hc hne
    simp only [mem_filter, mem_univ, true_and] at hc
    rcases counts_lt_four c hc with h0 | h0
    · exact absurd h0 hne
    · rw [countExp_eq_zero fun r _ => by rw [allGuard_combReport, ite_eq_left h0, zero_mul],
        mul_zero]

/-- **The conditional singleton law** at the reference law. -/
theorem abs_refExp_allGuard_mul_sub_le {s t : ℝ} (hs : 0 < s) (hs6 : s < 1 / 6) (ht : 0 < t)
    (ht1 : t ≤ 1) {φ : Cube 12 → ℝ} (hφ : ∀ y, |φ y| ≤ 1) :
    |refExp s t (fun y => allGuard y * φ y) - refGuard s t ^ 3 * singleExp s φ| ≤
      128 * t ^ 4 := by
  have h1 := abs_refExp_sub_sum_le hs hs6 ht ht1
    (fun y => abs_mul_le_one (abs_allGuard_le y) (hφ y)) 4
  have h2 := abs_refExp_sub_sum_le hs hs6 ht ht1 (φ := fun y => allGuard y * 1) (M := 1)
    (fun y => by simpa using abs_allGuard_le y) 4
  rw [sum_lt_four_allGuard_mul] at h1
  rw [sum_lt_four_allGuard_mul s t fun _ => 1, countExp_const (by linarith : s < 1).ne] at h2
  simp only [mul_one] at h2
  rw [refExp_allGuard hs hs6 ht] at h2
  have hS := mul_le_of_le_one_right
    (abs_nonneg (t ^ 3 / countNorm s t ^ 3 - refGuard s t ^ 3)) (abs_countExp_le hs hs6 c111 hφ)
  rw [← countExp_c111, show refExp s t (fun y => allGuard y * φ y) -
      refGuard s t ^ 3 * countExp s c111 φ = (refExp s t (fun y => allGuard y * φ y) -
      t ^ 3 / countNorm s t ^ 3 * countExp s c111 φ) +
      (t ^ 3 / countNorm s t ^ 3 - refGuard s t ^ 3) * countExp s c111 φ by ring]
  rw [abs_sub_comm] at h2
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  linarith

/-- **The reference redraw prices.** -/
theorem refExp_priceFn_le {s t : ℝ} (hs : 0 < s) (hs6 : s < 1 / 6) (ht : 0 < t) (ht1 : t ≤ 1)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    refExp s t (priceFn i j k) ≤ t ^ 4 * doubleWeight s + 640 * t ^ 5 := by
  have h := abs_refExp_sub_sum_le hs hs6 ht ht1 (abs_priceFn_le i j k) 5
  have hlow : ∑ c with ∑ l, (c l : ℕ) < 5, countProb s t c * countExp s c (priceFn i j k) =
      t ^ 4 * doubleWeight s / countNorm s t ^ 3 := by
    rw [sum_eq_single_of_mem (cPat i) (by simp [sum_cPat])]
    · rw [countProb_eq, sum_cPat, doubleCount_cPat, pow_one,
        ← countExp_cPat_priceFn hij hik hjk (by linarith : s < 1).ne]
      ring
    · intro c hc hne
      simp only [mem_filter, mem_univ, true_and] at hc
      rcases counts_lt_five c hc with rfl | ⟨d, rfl⟩ | h0
      · rw [countExp_priceFn_of_single hij hik hjk rfl (by simp [c111]) (by simp [c111]),
          mul_zero]
      · have hd : d ≠ i := fun hdi => hne (hdi ▸ rfl)
        rw [countExp_priceFn_of_single hij hik hjk (by simp [cPat, hd.symm]) (cPat_mem d j)
          (cPat_mem d k), mul_zero]
      · rw [countExp_eq_zero fun r _ => priceFn_combReport_of_exists_eq_zero hij hik hjk h0 r,
          mul_zero]
  rw [hlow] at h
  have hlow' : t ^ 4 * doubleWeight s / countNorm s t ^ 3 ≤ t ^ 4 * doubleWeight s :=
    div_le_self (mul_nonneg (by positivity) (doubleWeight_nonneg hs.le (by linarith)))
      (one_le_pow₀ (one_le_countNorm (by linarith) ht.le))
  linarith [le_abs_self (refExp s t (priceFn i j k) - t ^ 4 * doubleWeight s / countNorm s t ^ 3)]

end PosetLaws.Undecidability.IntegerTest
