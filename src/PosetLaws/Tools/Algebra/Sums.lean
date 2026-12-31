/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring.RingNF

/-!
# Identities and estimates for finite sums

* `Finset.sq_sum_eq_add_two_mul_sum_powersetCard`: `(∑ aᵢ)² = ∑ aᵢ² + 2 ∑_{i < j} aᵢ aⱼ`, with the
  sum over the pairs written as the sum over the two-element subsets.
* `abs_sum_sub_sum_le_card_mul`: if two mass vectors differ by at most `c` at every point, their
  masses of a finite set `s` differ by at most `|s| c`.
* `abs_list_sum_map_sub_le`: two list sums differ by at most the sum of the termwise bounds.
* `sum_mul_sum_sub_sq_eq` (bias–variance): for a probability weighting `w` of vectors `X i` with
  barycenter `u`, the mean squared distance to any `v` is the mean squared distance to `u` plus
  `‖u - v‖²`.
-/

@[expose] public section

/-- The square of a sum is the sum of the squares plus twice the sum of the products of pairs. -/
theorem Finset.sq_sum_eq_add_two_mul_sum_powersetCard {ι R : Type*} [CommRing R] (s : Finset ι)
    (a : ι → R) : (∑ i ∈ s, a i) ^ 2 =
      ∑ i ∈ s, a i ^ 2 + 2 * ∑ t ∈ s.powersetCard 2, ∏ i ∈ t, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [powersetCard_eq_empty.2 (show (∅ : Finset ι).card < 2 by simp)]
  | insert x s hx ih =>
    have hdisj : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert x)) := by
      refine disjoint_left.2 fun t ht ht' => ?_
      obtain ⟨u, -, rfl⟩ := mem_image.1 ht'
      exact hx ((mem_powersetCard.1 ht).1 (mem_insert_self x u))
    have hinj : ∀ t ∈ s.powersetCard 1, ∀ u ∈ s.powersetCard 1, insert x t = insert x u → t = u :=
      fun t ht u hu h => by
        rw [← erase_insert (fun h => hx ((mem_powersetCard.1 ht).1 h)), h,
          erase_insert fun h => hx ((mem_powersetCard.1 hu).1 h)]
    have hpair : ∑ t ∈ s.powersetCard 1, ∏ i ∈ insert x t, a i = a x * ∑ i ∈ s, a i := by
      rw [powersetCard_one, sum_map, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      exact prod_pair fun h => hx (h ▸ hi)
    rw [sum_insert hx, sum_insert hx, powersetCard_succ_insert hx, sum_union hdisj,
      sum_image hinj, hpair]
    linear_combination ih

open Finset

namespace PosetLaws.Tools

/-- Mass vectors within `c` pointwise give masses of `s` within `|s| c`. -/
theorem abs_sum_sub_sum_le_card_mul {α : Type*} {ν ν' : α → ℝ} {c : ℝ}
    (h : ∀ a, |ν a - ν' a| ≤ c) (s : Finset α) :
    |∑ a ∈ s, ν a - ∑ a ∈ s, ν' a| ≤ s.card * c := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => h a).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul]

/-- Two list sums differ by at most the sum of the termwise bounds. -/
theorem abs_list_sum_map_sub_le {α : Type*} (l : List α) (f g c : α → ℝ)
    (h : ∀ t ∈ l, |f t - g t| ≤ c t) : |(l.map f).sum - (l.map g).sum| ≤ (l.map c).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    calc |f a + (l.map f).sum - (g a + (l.map g).sum)|
        = |(f a - g a) + ((l.map f).sum - (l.map g).sum)| := by ring_nf
      _ ≤ c a + (l.map c).sum := (abs_add_le _ _).trans <|
          add_le_add (h a List.mem_cons_self) (ih fun t ht => h t (List.mem_cons_of_mem a ht))

/-- **Bias–variance identity**: for weights `w` of sum one and vectors `X i` with barycenter
`u = ∑ i, w i • X i`, the weighted squared distance to `v` is that to `u` plus `‖u - v‖²`. -/
theorem sum_mul_sum_sub_sq_eq {ι α : Type*} [Fintype ι] [Fintype α] {w : ι → ℝ}
    {X : ι → α → ℝ} {u : α → ℝ} (h1 : ∑ i, w i = 1) (hu : ∀ a, ∑ i, w i * X i a = u a)
    (v : α → ℝ) :
    ∑ i, w i * ∑ a, (X i a - v a) ^ 2 =
      ∑ i, w i * ∑ a, (X i a - u a) ^ 2 + ∑ a, (u a - v a) ^ 2 := by
  have hcross : ∑ i, w i * ∑ a, (2 * (u a - v a) * X i a + (v a ^ 2 - u a ^ 2)) =
      ∑ a, (u a - v a) ^ 2 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    calc ∑ i, w i * (2 * (u a - v a) * X i a + (v a ^ 2 - u a ^ 2))
        = 2 * (u a - v a) * ∑ i, w i * X i a + (v a ^ 2 - u a ^ 2) * ∑ i, w i := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun i _ => by ring
      _ = (u a - v a) ^ 2 := by rw [hu, h1]; ring
  rw [← hcross, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_add, ← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun a _ => by ring)

end PosetLaws.Tools
