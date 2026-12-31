/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Combinatorics.ListPieces
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Finite sums and products

Outline: `GUIDE.md` §10.1 (the exact evaluation of the laws of small networks), §10.4 (the
covariance of two pairs of terminals of independent stars), §10.7 (the readings of monomials and
degree vectors by bits), §10.11 (cliques of groups) and §11 (birth windows, the small side).

* `Finset.prod_filter_lt_insert`: a new element of a set contributes to the product of a symmetric
  function over the pairs `i < j` its values with the other elements.
* `Finset.sum_offDiag_mul`: the sum of `f i * g j` over the pairs `i ≠ j` of `s` is
  `(∑ f) (∑ g) - ∑ f g`.
* `Fin.prod_ite_val_lt`: the product over `a : Fin n` of `x` for `a < k` and `y` otherwise is
  `x ^ min n k * y ^ (n - min n k)`.
* `Real.sum_sqrt_div_card_le`: the mean of the square roots is at most the square root of the mean.
* `Real.sum_sqrt_le_sqrt_card_mul`: the Cauchy–Schwarz inequality for a sum of square roots:
  nonnegative terms `xᵢ`, `i ∈ s`, with sum at most `c` satisfy `∑ √xᵢ ≤ √(#s · c)`.
* `MonotoneOn.sum_Ico_sub_le`: the increments of an increasing function over ordered windows add up
  to at most its increment over an interval that contains them.
-/

@[expose] public section

open Finset

/-- The product of a symmetric function over the pairs `i < j` of a set: a new element contributes
its values with the elements of the set. -/
theorem Finset.prod_filter_lt_insert {ι M : Type*} [LinearOrder ι] [CommMonoid M] {T : Finset ι}
    {i : ι} (hi : i ∉ T) {f : ι → ι → M} (hf : ∀ j ∈ T, f i j = f j i) :
    ∏ q ∈ (insert i T ×ˢ insert i T).filter (fun q => q.1 < q.2), f q.1 q.2 =
      (∏ j ∈ T, f i j) * ∏ q ∈ (T ×ˢ T).filter (fun q => q.1 < q.2), f q.1 q.2 := by
  simp only [prod_filter, prod_product, prod_insert hi, lt_irrefl, ite_false, one_mul,
    prod_mul_distrib]
  rw [← mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rcases (ne_of_mem_of_not_mem hj hi).lt_or_gt with h | h
  · rw [ite_eq_right h.not_gt, ite_eq_left h, one_mul, hf j hj]
  · rw [ite_eq_left h, ite_eq_right h.not_gt, mul_one]

/-- The sum of `f i * g j` over the pairs `i ≠ j` of `s` is `(∑ f) (∑ g) - ∑ f g`. -/
theorem Finset.sum_offDiag_mul {ι R : Type*} [CommRing R] (s : Finset ι) (f g : ι → R) :
    ∑ x ∈ s.offDiag, f x.1 * g x.2 = (∑ i ∈ s, f i) * ∑ i ∈ s, g i - ∑ i ∈ s, f i * g i := by
  classical
  rw [sum_mul_sum, ← sum_product', ← diag_union_offDiag, sum_union (disjoint_diag_offDiag s),
    sum_diag]
  ring

/-- The product over `a : Fin n` of `x` for `a < k` and `y` otherwise. -/
theorem Fin.prod_ite_val_lt {M : Type*} [CommMonoid M] (n k : ℕ) (x y : M) :
    ∏ a : Fin n, (if (a : ℕ) < k then x else y) = x ^ min n k * y ^ (n - min n k) := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    fun a : Fin n => (a : ℕ) < k
  rw [Fin.card_filter_val_lt, card_univ, Fintype.card_fin] at h
  rw [prod_ite, Finset.prod_const, Finset.prod_const, Fin.card_filter_val_lt]
  congr 2
  omega

/-- **Cauchy–Schwarz for square roots**: if `xᵢ ≥ 0` for `i ∈ s` and `∑ xᵢ ≤ c`, then
`∑ √xᵢ ≤ √(#s · c)`. -/
theorem Real.sum_sqrt_le_sqrt_card_mul {ι : Type*} {s : Finset ι} {x : ι → ℝ} {c : ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (h : ∑ i ∈ s, x i ≤ c) :
    ∑ i ∈ s, √(x i) ≤ √(#s * c) := by
  refine Real.le_sqrt_of_sq_le (sq_sum_le_card_mul_sum_sq.trans ?_)
  rw [sum_congr rfl fun i hi => Real.sq_sqrt (hx i hi)]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

/-- The mean of square roots is at most the square root of the mean. -/
theorem Real.sum_sqrt_div_card_le {ι : Type*} (s : Finset ι) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, √(x i)) / #s ≤ √((∑ i ∈ s, x i) / #s) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hs : (0 : ℝ) < #s := Nat.cast_pos.2 hs.card_pos
  rw [div_le_iff₀ hs, ← Real.sqrt_sq hs.le, ← Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hs.le]
  refine (Real.sum_sqrt_le_sqrt_card_mul hx le_rfl).trans_eq (congrArg _ ?_)
  field_simp

/-- **Telescoping over ordered windows**: let `f` be increasing on `S`, and let the windows
`[l j, h j]`, with end points in `S`, satisfy `h j ≤ l (j + 1)`. If `t' ≤ t` in `S` satisfy
`t' ≤ l a` and `h j ≤ t` for every `j`, the increments of `f` over the windows `a ≤ j < c` add up to
at most `f t - f t'`. -/
theorem MonotoneOn.sum_Ico_sub_le {f : ℝ → ℝ} {S : Set ℝ} (hf : MonotoneOn f S) {l h : ℕ → ℝ}
    (hl : ∀ j, l j ∈ S) (hh : ∀ j, h j ∈ S) (hhl : ∀ j, h j ≤ l (j + 1)) {a c : ℕ} {t t' : ℝ}
    (ht : t ∈ S) (ht' : t' ∈ S) (htt' : t' ≤ t) (hta : t' ≤ l a) (hht : ∀ j, h j ≤ t) :
    ∑ j ∈ Ico a c, (f (h j) - f (l j)) ≤ f t - f t' := by
  rcases le_or_gt c a with hca | hac
  · rw [Ico_eq_empty_of_le hca, sum_empty]
    exact sub_nonneg.2 (hf ht' ht htt')
  · -- the partial sums are at most `f (l c) - f (l a)`
    have key : ∀ n, a ≤ n → ∑ j ∈ Ico a n, (f (h j) - f (l j)) ≤ f (l n) - f (l a) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [sum_Ico_succ_top hn]
        linarith [hf (hh n) (hl (n + 1)) (hhl n)]
    obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 := ⟨c - 1, by omega⟩
    have hn : a ≤ n := by omega
    rw [sum_Ico_succ_top hn]
    linarith [key n hn, hf (hh n) ht (hht n), hf ht' (hl a) hta]
