/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring.RingNF

/-!
# The packed quartic question

The packed quartic question (GUIDE.md §6.3): the interface between the front end of the register
compiler (from Hatami–Norine, Lemma 5.1, to one quartic equation in many digits) and its packing
into a bounded number of registers.

A datum `(K, M, w)` asks for natural digits `n 0 = 1, n 1, …, n (K - 1)` such that
`∑ a < K⁴, w a · n_i n_j n_r n_q = M · (∑ i < K, n i) ⁴`, where `a = i + K j + K² r + K³ q` is
read in base `K` (`quartMono`, `quartIndex`). With `w a = M + c a`, this is the homogeneous
quartic equation `∑ c a · n_i n_j n_r n_q = 0` with all coefficients nonnegative after the shift
by `M`. A sum over the multi-indices `a < K⁴` is a fourfold sum over their digits
(`sum_range_pow_four`); in particular the monomials add up to `(∑ i < K, n i) ⁴`
(`sum_quartMono`).
-/

@[expose] public section

open Finset

namespace PosetLaws.Undecidability

/-- The quartic monomial `n i * n j * n r * n q` for the multi-index `a = i + K j + K² r + K³ q`
read in base `K`. -/
def quartMono (K : ℕ) (n : ℕ → ℕ) (a : ℕ) : ℕ :=
  n (a % K) * n (a / K % K) * n (a / K ^ 2 % K) * n (a / K ^ 3 % K)

/-- The packed quartic question on `(K, M, w)`: some natural `n` with `n 0 = 1` makes the weighted
sum of the quartic monomials equal to `M` times the fourth power of `∑ i < K, n i`. -/
def QuarticQuestion (d : ℕ × ℕ × List ℕ) : Prop :=
  ∃ n : ℕ → ℕ, n 0 = 1 ∧
    ∑ a ∈ range (d.1 ^ 4), d.2.2.getD a 0 * quartMono d.1 n a =
      d.2.1 * (∑ i ∈ range d.1, n i) ^ 4

/-- The multi-index `i + K j + K² r + K³ q`, in Horner form. -/
def quartIndex (K i j r q : ℕ) : ℕ :=
  i + K * (j + K * (r + K * q))

theorem quartIndex_lt {K i j r q : ℕ} (hi : i < K) (hj : j < K) (hr : r < K) (hq : q < K) :
    quartIndex K i j r q < K ^ 4 := by
  rw [quartIndex, show K ^ 4 = K * (K * (K * K)) by ring]
  exact Nat.add_mul_lt_mul_of_lt_of_lt hi
    (Nat.add_mul_lt_mul_of_lt_of_lt hj (Nat.add_mul_lt_mul_of_lt_of_lt hr hq))

/-- The last base-`K` digit and the rest of `i + K x`. -/
theorem add_mul_mod_div_of_lt {K i x : ℕ} (hi : i < K) :
    (i + K * x) % K = i ∧ (i + K * x) / K = x := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hi, zero_add]
  exact ⟨rfl, rfl⟩

theorem quartMono_quartIndex (n : ℕ → ℕ) {K i j r q : ℕ} (hi : i < K) (hj : j < K)
    (hr : r < K) (hq : q < K) :
    quartMono K n (quartIndex K i j r q) = n i * n j * n r * n q := by
  have hK3 : K ^ 3 = K * K * K := by ring
  obtain ⟨h1, h2⟩ := add_mul_mod_div_of_lt (x := j + K * (r + K * q)) hi
  obtain ⟨h3, h4⟩ := add_mul_mod_div_of_lt (x := r + K * q) hj
  obtain ⟨h5, h6⟩ := add_mul_mod_div_of_lt (x := q) hr
  simp only [quartMono, quartIndex, sq, hK3, ← Nat.div_div_eq_div_mul, h1, h2, h3, h4, h5, h6,
    Nat.mod_eq_of_lt hq]

/-- A sum over `a < K m` is a double sum over the last base-`K` digit `i` and the rest `x` of
`a = i + K x`. -/
theorem sum_range_mul {M : Type*} [AddCommMonoid M] (K m : ℕ) (g : ℕ → M) :
    ∑ a ∈ range (K * m), g a = ∑ i ∈ range K, ∑ x ∈ range m, g (i + K * x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mul_add, mul_one, sum_range_add, ih, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [sum_range_succ, add_comm (K * m) i]

/-- A sum over the multi-indices `a < K ⁴` is a fourfold sum over their base-`K` digits. -/
theorem sum_range_pow_four {M : Type*} [AddCommMonoid M] (K : ℕ) (g : ℕ → M) :
    ∑ a ∈ range (K ^ 4), g a =
      ∑ i ∈ range K, ∑ j ∈ range K, ∑ r ∈ range K, ∑ q ∈ range K, g (quartIndex K i j r q) := by
  rw [show K ^ 4 = K * (K * (K * K)) by ring, sum_range_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_range_mul]
  exact sum_congr rfl fun j _ => sum_range_mul K K _

/-- The quartic monomials add up to the fourth power of the sum of the digits. -/
theorem sum_quartMono (K : ℕ) (n : ℕ → ℕ) :
    ∑ a ∈ range (K ^ 4), quartMono K n a = (∑ i ∈ range K, n i) ^ 4 := by
  rw [sum_range_pow_four, show (∑ i ∈ range K, n i) ^ 4 = (∑ i ∈ range K, n i) *
    (∑ i ∈ range K, n i) * (∑ i ∈ range K, n i) * (∑ i ∈ range K, n i) by ring]
  simp only [sum_mul, mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun r hr =>
    sum_congr rfl fun q hq => ?_
  rw [quartMono_quartIndex n (mem_range.1 hi) (mem_range.1 hj) (mem_range.1 hr) (mem_range.1 hq)]
  ring

end PosetLaws.Undecidability
