/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Finset.SuccPred
public import Mathlib.Tactic.Positivity

/-!
# Extrapolation to one on an arithmetic grid

Over a field of characteristic zero, the values of a polynomial of degree at most `n` at
`s, 2s, …, (n + 1)s` determine its value at one if `s ≠ 0`. Clearing the common denominator
leaves signed binomial coefficients. Over the reals, the absolute weight bound controls the
error in the cut measurements of `GUIDE.md` §10.
-/

@[expose] public section

open Finset

namespace Percolation

/-- Signed binomial numerators for extrapolation on a uniform grid. -/
def lagrangeCoeff (n : ℕ) (j : Fin (n + 1)) : ℤ :=
  (-1 : ℤ) ^ (n - j.val) * (Nat.choose n j.val : ℤ)

/-- The sign alternates with the number of nodes to the right of `j`. -/
theorem lagrangeCoeff_def (n : ℕ) (j : Fin (n + 1)) :
    lagrangeCoeff n j = (-1 : ℤ) ^ (n - j.val) * (Nat.choose n j.val : ℤ) := rfl

/-- The magnitude of a grid coefficient is the corresponding binomial coefficient. -/
@[simp] theorem lagrangeCoeff_natAbs (n : ℕ) (j : Fin (n + 1)) :
    (lagrangeCoeff n j).natAbs = n.choose j.val := by
  simp only [lagrangeCoeff_def, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
    one_pow, one_mul, Int.natAbs_natCast]

/-- The signed numerator is bounded in magnitude by `n!`. -/
theorem lagrangeCoeff_natAbs_le (n : ℕ) (j : Fin (n + 1)) :
    (lagrangeCoeff n j).natAbs ≤ n.factorial := by
  rw [lagrangeCoeff_natAbs, Nat.choose_eq_factorial_div_factorial (Nat.le_of_lt_succ j.isLt)]
  exact Nat.div_le_self _ _

/-- The product of the factors `j - i` over `i ≠ j` is `(-1)^(n-j) j! (n-j)!`. -/
private theorem prod_sub_fin_eq {R : Type*} [CommRing R] (n : ℕ) (j : Fin (n + 1)) :
    ∏ i ∈ univ.erase j, ((j.val : R) - i.val) =
      (-1 : R) ^ (n - j.val) * j.val.factorial * (n - j.val).factorial := by
  have hsplit : univ.erase j = Iio j ∪ Ioi j := by
    ext i
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_Iio, mem_Ioi, lt_or_lt_iff_ne]
  have hmap (t : Finset (Fin (n + 1))) :
      (∏ i ∈ t, ((j.val : R) - i.val)) = ∏ i ∈ t.map Fin.valEmbedding, ((j.val : R) - i) :=
    (prod_map t Fin.valEmbedding (fun i => (j.val : R) - i)).symm
  have hleft : ∏ i ∈ Iio j, ((j.val : R) - i.val) = (j.val.factorial : R) := by
    rw [hmap, Fin.map_valEmbedding_Iio, Nat.Iio_eq_range, ← Nat.descFactorial_self,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact prod_congr rfl fun i hi => (Nat.cast_sub (mem_range.mp hi).le).symm
  have hright : ∏ i ∈ Ioi j, ((j.val : R) - i.val) =
      (-1 : R) ^ (n - j.val) * (n - j.val).factorial := by
    have hsub (i : ℕ) : (j.val : R) - ((j.val + 1 + i : ℕ) : R) = -((i + 1 : ℕ) : R) := by
      rw [Nat.add_right_comm, Nat.add_assoc, Nat.cast_add, ← sub_sub, sub_self, zero_sub]
    rw [hmap, Fin.map_valEmbedding_Ioi, ← Ico_succ_left_eq_Ioo, prod_Ico_eq_prod_range,
      Order.succ_eq_add_one, Nat.add_sub_add_right]
    simp_rw [hsub]
    rw [prod_neg, card_range, ← Nat.cast_prod, prod_range_add_one_eq_factorial]
  rw [hsplit, prod_union (disjoint_Ioi_Iio j).symm, hleft, hright, mul_left_comm, mul_assoc]

/-- Multiplication by the signed coefficient clears the denominator at every grid node. -/
private theorem lagrange_denominator {R : Type*} [CommRing R] (n : ℕ) (j : Fin (n + 1)) (s : R) :
    let v := fun i : Fin (n + 1) => ((i.val + 1 : ℕ) : R) * s
    (lagrangeCoeff n j : R) * ∏ i ∈ univ.erase j, (v j - v i) = (n.factorial : R) * s ^ n := by
  intro v
  have hd (i : Fin (n + 1)) : v j - v i = ((j.val : R) - i.val) * s := by
    simp only [v, Nat.cast_add, Nat.cast_one, ← sub_mul, add_sub_add_right_eq_sub]
  have hc : (univ.erase j).card = n := by
    rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  simp only [hd, prod_mul_distrib, prod_const, hc, prod_sub_fin_eq, lagrangeCoeff_def,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [← mul_assoc, mul_assoc _ (j.val.factorial : R), mul_mul_mul_comm]
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul,
    Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ j.isLt)]

/-- Cleared evaluation on a nonzero grid of step `s` over a field of characteristic zero. -/
theorem lagrange_eval_one {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (P : Polynomial K) (hdeg : P.natDegree ≤ n) {s : K} (hs : s ≠ 0) :
    ∑ j : Fin (n + 1), (lagrangeCoeff n j : K) *
        (∏ i ∈ univ.erase j, (1 - ((i.val + 1 : ℕ) : K) * s)) *
        P.eval (((j.val + 1 : ℕ) : K) * s) =
      (n.factorial : K) * s ^ n * P.eval 1 := by
  let v := fun i : Fin (n + 1) => ((i.val + 1 : ℕ) : K) * s
  have hv : Function.Injective v := by
    intro i j h
    have he : ((i.val + 1 : ℕ) : K) = ((j.val + 1 : ℕ) : K) := mul_right_cancel₀ hs h
    exact Fin.ext (Nat.succ.inj (Nat.cast_injective (R := K) he))
  have hd : P.degree < (univ : Finset (Fin (n + 1))).card := by
    rw [card_univ, Fintype.card_fin]
    exact P.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hdeg))
  conv_rhs =>
    rw [Lagrange.eq_interpolate hv.injOn hd,
      Lagrange.interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C, Polynomial.eval_finsetSum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hne : ∏ i ∈ univ.erase j, (v j - v i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (hv.ne (mem_erase.mp hi).1.symm)
  have hw : (n.factorial : K) * s ^ n * Lagrange.nodalWeight univ v j =
      (lagrangeCoeff n j : K) := by
    rw [Lagrange.nodalWeight, prod_inv_distrib, ← lagrange_denominator n j s,
      mul_inv_cancel_right₀ hne]
  rw [← Lagrange.nodal_erase_eq_nodal_div hj, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_C, Lagrange.eval_nodal, ← mul_assoc, ← mul_assoc, hw]

/-- Absolute mass of the extrapolation weights. -/
theorem sum_abs_lagrange_le {n : ℕ} {s : ℝ} (hs : 0 < s)
    (h : ((n + 1 : ℕ) : ℝ) * s ≤ 1) :
    ∑ j : Fin (n + 1), |(lagrangeCoeff n j : ℝ) *
        (∏ i ∈ univ.erase j, (1 - ((i.val + 1 : ℕ) : ℝ) * s)) /
        ((n.factorial : ℝ) * s ^ n)| ≤ ((n + 1 : ℕ) : ℝ) / s ^ n := by
  have hD : (0 : ℝ) < (n.factorial : ℝ) * s ^ n := by positivity
  refine (sum_le_card_nsmul _ _ (1 / s ^ n) ?_).trans_eq ?_
  · intro j _
    have hcoeff : |(lagrangeCoeff n j : ℝ)| ≤ (n.factorial : ℝ) := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact Nat.cast_le.mpr (lagrangeCoeff_natAbs_le n j)
    have hprod : |∏ i ∈ univ.erase j, (1 - ((i.val + 1 : ℕ) : ℝ) * s)| ≤ 1 := by
      rw [Finset.abs_prod]
      refine prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => ?_
      have hi : ((i.val + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.succ_le_of_lt i.isLt)
      have hx := (mul_le_mul_of_nonneg_right hi hs.le).trans h
      rw [abs_of_nonneg (sub_nonneg.mpr hx)]
      exact sub_le_self _ (by positivity)
    rw [abs_div, abs_mul, abs_of_pos hD]
    refine (div_le_div_of_nonneg_right (le_trans ?_ hcoeff) hD.le).trans_eq ?_
    · exact mul_le_of_le_one_right (abs_nonneg _) hprod
    · rw [div_mul_eq_div_div, div_self (by positivity)]
  · rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc, mul_one]

end Percolation
