/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Tools.Analysis.FinnerInequality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A conditional form of Han's inequality for cross entropies

Mathlib-only tool. Outline: `GUIDE.md` §15.

Let `t = (t j)`, `j ∈ J`, be a random family with finitely many values and the law `w`, and let `J`
have `n + 2` elements. For `i ≠ j` let `R i` be nonnegative numbers with sum at most `1` on the
families without the `i`-th member. Then

`E[∑ i ≠ j, log (R i (t without t i)) - log P(t j) - n log P(t)] ≤ 0`

(`sum_mul_sum_log_sub_le_zero`). If `R i` is the law of `t` without its `i`-th member, this is the
inequality `H(t j) + n H(t) ≤ ∑ i ≠ j, H(t without t i)` for entropies, that is, Han's inequality
`n H(t | t j) ≤ ∑ i ≠ j, H(t without t i | t j)` for the conditional law given `t j`.

The proof uses `log x ≤ x - 1` twice. Let `ρ i c` be the sum of `R i` over the families with `j`-th
member `c`. Then the mean of `∑ i ≠ j, log (ρ i (t j) / P(t j))` is at most `0`. What is left is `n`
times the mean of the logarithm of `P(t j) / P(t)` times the product of the numbers
`(R i / ρ i) ^ (1 / n)`, and by the functional Loomis–Whitney inequality for the families with a
given `j`-th member the mean of this number is at most `1`.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {J X : Type*} [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]

/-- The functional Loomis–Whitney inequality for the families with a given `j`-th member `c`: let
`J` have `n + 2` elements, `n ≥ 1`. For `i ≠ j` let `R i` be a nonnegative function of the
families without the `i`-th member, with sum at most `1` over those with `j`-th member `c`. Then the
products of the numbers `R i ^ (1 / n)` have a sum at most `1`. -/
theorem sum_prod_rpow_le_one_of_fiber {n : ℕ} (hn : n ≠ 0) (hJ : Fintype.card J = n + 2) (j : J)
    (c : X) {R : ∀ i : {i // i ≠ j}, ({k // k ≠ i.val} → X) → ℝ} (hR : ∀ i s, 0 ≤ R i s)
    (hR1 : ∀ i, ∑ s with s ⟨j, i.property.symm⟩ = c, R i s ≤ 1) :
    ∑ t : J → X with t j = c, ∏ i, R i (fun k => t k) ^ (n⁻¹ : ℝ) ≤ 1 := by
  have hcard : Fintype.card {i // i ≠ j} - 1 = n := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hJ]; rfl
  -- a family without the members `i` and `j` together with the `j`-th member `c`
  let e (i : {i // i ≠ j}) (y : {k : {k // k ≠ j} // k ≠ i} → X) : {k // k ≠ i.val} → X := fun k =>
    if h : k.val = j then c else y ⟨⟨k, h⟩, fun h' => k.property (congrArg Subtype.val h')⟩
  have h := sum_prod_pow_le_prod_sum_pow (J := {i // i ≠ j}) (X := fun _ => X)
    (f := fun i y => R i (e i y) ^ (n⁻¹ : ℝ)) fun i y => Real.rpow_nonneg (hR _ _) _
  simp only [hcard, Real.rpow_inv_natCast_pow (hR _ _) hn] at h
  have hsum (i) : ∑ y, R i (e i y) = ∑ s with s ⟨j, i.property.symm⟩ = c, R i s := by
    refine sum_nbij' (e i) (fun s k => s ⟨k, fun h => k.property (Subtype.ext h)⟩)
      (fun y _ => by simp [e]) (fun s _ => mem_univ _) (fun y _ => funext fun k => ?_)
      (fun s hs => funext fun k => ?_) fun y _ => rfl
    · simp [e, k.val.property]
    · by_cases hk : k.val = j
      · obtain rfl : k = ⟨j, i.property.symm⟩ := Subtype.ext hk
        simp [e, (mem_filter.1 hs).2]
      · simp [e, hk]
  have hle : (∑ t : J → X with t j = c, ∏ i, R i (fun k => t k) ^ (n⁻¹ : ℝ)) ^ n ≤ 1 := by
    refine le_of_eq_of_le (congrArg (· ^ n) ?_) (h.trans (prod_le_one₀
      (fun i _ => sum_nonneg fun y _ => hR _ _) fun i _ => (hsum i).trans_le (hR1 i)))
    refine sum_nbij' (fun t i => t i) (fun x k => if h : k = j then c else x ⟨k, h⟩)
      (fun t _ => mem_univ _) (fun x _ => by simp) (fun t ht => funext fun k => ?_)
      (fun x _ => funext fun k => by simp [k.property]) fun t ht => prod_congr rfl fun i _ => ?_
    · by_cases hk : k = j
      · subst hk
        simp [(mem_filter.1 ht).2]
      · simp [hk]
    · congr 2
      funext k
      by_cases hk : k.val = j
      · simp [e, hk, (mem_filter.1 ht).2]
      · simp [e, hk]
  exact (pow_le_one_iff_of_nonneg (sum_nonneg fun t _ => prod_nonneg fun i _ =>
    Real.rpow_nonneg (hR _ _) _) hn).1 hle

/-- One term of the mean in `sum_mul_sum_log_sub_le_zero`, bounded by `log x ≤ x - 1`. -/
private theorem mul_sum_log_sub_le {α : Type*} [Fintype α] {n : ℕ}
    (hα : Fintype.card α = n + 1) {w q : ℝ} (hw : 0 < w) (hq : 0 < q) {R ρ : α → ℝ}
    (hR : ∀ i, 0 < R i) (hρ : ∀ i, R i ≤ ρ i) :
    w * (∑ i, Real.log (R i) - Real.log q - n * Real.log w) ≤
      n * (q * ∏ i, (R i / ρ i) ^ (n⁻¹ : ℝ) - w) + ∑ i, (w * (ρ i / q) - w) := by
  replace hRρ := hρ
  replace hρ (i) : 0 < ρ i := (hR i).trans_le (hRρ i)
  have h2 (i) : Real.log (ρ i / q) ≤ ρ i / q - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (hρ i) hq)
  rcases n.eq_zero_or_pos with rfl | hn
  · -- one function `R i`, which is at most `ρ i`
    obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.1 hα
    have := Fintype.sum_eq_single (f := fun i => Real.log (R i)) i fun k hk => absurd (hi k) hk
    rw [this, Fintype.sum_eq_single i fun k hk => absurd (hi k) hk, Nat.cast_zero, zero_mul,
      zero_mul, sub_zero, zero_add, ← mul_sub_one]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (h2 i)) hw.le
    rw [Real.log_div (hρ i).ne' hq.ne']
    exact sub_le_sub_right (Real.log_le_log (hR i) (hRρ i)) _
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set Q := ∏ i, (R i / ρ i) ^ (n⁻¹ : ℝ) with hQ
  have hQpos : 0 < Q := prod_pos fun i _ => Real.rpow_pos_of_pos (div_pos (hR i) (hρ i)) _
  have h1 : Real.log (q / w * Q) ≤ q / w * Q - 1 :=
    Real.log_le_sub_one_of_pos (mul_pos (div_pos hq hw) hQpos)
  have hlogQ : n * Real.log Q = ∑ i, (Real.log (R i) - Real.log (ρ i)) := by
    rw [hQ, Real.log_prod fun i _ => (Real.rpow_pos_of_pos (div_pos (hR i) (hρ i)) _).ne', mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Real.log_rpow (div_pos (hR i) (hρ i)), mul_inv_cancel_left₀ hn'.ne',
      Real.log_div (hR i).ne' (hρ i).ne']
  have h3 : ∑ i, Real.log (R i) - Real.log q - n * Real.log w =
      n * Real.log (q / w * Q) + ∑ i, Real.log (ρ i / q) := by
    rw [Real.log_mul (div_pos hq hw).ne' hQpos.ne', Real.log_div hq.ne' hw.ne', mul_add, hlogQ,
      sum_congr rfl fun i _ => Real.log_div (hρ i).ne' hq.ne', sum_sub_distrib,
      sum_sub_distrib, sum_const, card_univ, hα, nsmul_eq_mul]
    push_cast
    ring
  have h4 : w * (n * (q / w * Q - 1) + ∑ i, (ρ i / q - 1)) =
      n * (q * Q - w) + ∑ i, (w * (ρ i / q) - w) := by
    rw [mul_add, mul_sum]
    congr 1
    · field_simp
    · exact sum_congr rfl fun i _ => by ring
  rw [h3, ← h4]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 hn'.le)
    (sum_le_sum fun i _ => h2 i)) hw.le

/-- **Han's inequality for cross entropies, given one member.** Let `J` have `n + 2` elements, and
let `w` be positive weights with sum `1` on a set `S` of families `t`. For `i ≠ j` let `R i` be
nonnegative numbers with sum at most `1` on the families without the `i`-th member. Then the mean of
`∑ i ≠ j, log (R i (t without t i)) - log P(t j) - n log w t` is at most `0`. -/
theorem sum_mul_sum_log_sub_le_zero {n : ℕ} (hJ : Fintype.card J = n + 2) (j : J)
    {S : Finset (J → X)} {w : (J → X) → ℝ} (hw : ∀ t ∈ S, 0 < w t) (hw1 : ∑ t ∈ S, w t = 1)
    {R : ∀ i : {i // i ≠ j}, ({k // k ≠ i.val} → X) → ℝ} (hR : ∀ i s, 0 ≤ R i s)
    (hR1 : ∀ i, ∑ s, R i s ≤ 1) (hRS : ∀ t ∈ S, ∀ i, 0 < R i fun k => t k) :
    ∑ t ∈ S, w t * (∑ i, Real.log (R i fun k => t k) - Real.log (∑ s ∈ S with s j = t j, w s) -
      n * Real.log (w t)) ≤ 0 := by
  let ρ : {i // i ≠ j} → X → ℝ := fun i c => ∑ s with s ⟨j, i.property.symm⟩ = c, R i s
  let q : X → ℝ := fun c => ∑ s ∈ S with s j = c, w s
  have hcard : Fintype.card {i // i ≠ j} = n + 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hJ]; rfl
  have hρ0 (i c) : 0 ≤ ρ i c := sum_nonneg fun s _ => hR i s
  have hq0 (c) : 0 ≤ q c := sum_nonneg fun s hs => (hw s (mem_filter.1 hs).1).le
  have hρ (t : J → X) (i : {i // i ≠ j}) : R i (fun k => t k) ≤ ρ i (t j) :=
    single_le_sum (f := R i) (fun s _ => hR i s) (mem_filter.2 ⟨mem_univ _, rfl⟩)
  have hq (t) (ht : t ∈ S) : 0 < q (t j) :=
    (hw t ht).trans_le (single_le_sum (f := w) (fun s hs => (hw s (mem_filter.1 hs).1).le)
      (mem_filter.2 ⟨ht, rfl⟩))
  let Q : (J → X) → ℝ := fun t => ∏ i, (R i (fun k => t k) / ρ i (t j)) ^ (n⁻¹ : ℝ)
  have hQ0 (t) : 0 ≤ Q t :=
    prod_nonneg fun i _ => Real.rpow_nonneg (div_nonneg (hR _ _) (hρ0 _ _)) _
  -- one term
  have hterm (t) (ht : t ∈ S) : w t * (∑ i, Real.log (R i fun k => t k) - Real.log (q (t j)) -
      n * Real.log (w t)) ≤
      n * (q (t j) * Q t - w t) + ∑ i, (w t * (ρ i (t j) / q (t j)) - w t) :=
    mul_sum_log_sub_le hcard (hw t ht) (hq t ht) (hRS t ht) (hρ t)
  have hfirst (hn : n ≠ 0) : ∑ t ∈ S, q (t j) * Q t ≤ 1 := by
    calc ∑ t ∈ S, q (t j) * Q t ≤ ∑ t, q (t j) * Q t :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ => mul_nonneg (hq0 _) (hQ0 t)
      _ = ∑ c, q c * ∑ t with t j = c, Q t := by
          rw [← sum_fiberwise univ fun t : J → X => t j]
          refine sum_congr rfl fun c _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2]
      _ ≤ ∑ c, q c * 1 := by
          refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (hq0 c)
          have := sum_prod_rpow_le_one_of_fiber hn hJ j c (R := fun i s => R i s / ρ i c)
            (fun i s => div_nonneg (hR i s) (hρ0 i c)) fun i => by
              rw [← sum_div]
              exact div_self_le_one _
          refine le_of_eq_of_le (sum_congr rfl fun t ht => ?_) this
          simp only [Q, (mem_filter.1 ht).2]
      _ = 1 := by
          simp only [mul_one, q]
          rw [sum_fiberwise S (fun t => t j) w, hw1]
  have hsecond (i) : ∑ t ∈ S, w t * (ρ i (t j) / q (t j)) ≤ 1 := by
    calc ∑ t ∈ S, w t * (ρ i (t j) / q (t j)) = ∑ c, q c * (ρ i c / q c) := by
          rw [← sum_fiberwise S fun t : J → X => t j]
          refine sum_congr rfl fun c _ => ?_
          rw [sum_mul]
          exact sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2]
      _ ≤ ∑ c, ρ i c := by
          refine sum_le_sum fun c _ => ?_
          rcases (hq0 c).eq_or_lt with h | h
          · rw [← h, zero_mul]
            exact hρ0 i c
          · exact (mul_div_cancel₀ _ h.ne').le
      _ ≤ 1 := by
          refine le_of_eq_of_le ?_ (hR1 i)
          exact sum_fiberwise univ (fun s : {k // k ≠ i.val} → X => s ⟨j, i.property.symm⟩) (R i)
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hw1, sum_comm]
  refine add_nonpos ?_ (sum_nonpos fun i _ => ?_)
  · rcases eq_or_ne n 0 with rfl | hn
    · rw [Nat.cast_zero, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (sub_nonpos.2 (hfirst hn))
  · rw [sum_sub_distrib, hw1]
    exact sub_nonpos.2 (hsecond i)

end BernoulliCube
