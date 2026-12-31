/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.ModEq

/-!
# Base-`b` expansions written as finite sums

A natural number `g < b ^ L` is `∑ j < L, g_j b ^ j` with digits `g_j = g / b ^ j % b < b`, and
the digits of such a sum are its summands' coefficients. Mathlib states these facts for
`Nat.ofDigits` of lists; this file states them for `Finset.sum` over `Finset.range L` and over an
arbitrary finset with an injective place map, the forms used by J. P. Jones, *Universal
Diophantine equation*, J. Symbolic Logic 47 (1982), §2–§5 (codes, masks and Lemma 2.9).

## Main statements

* `Nat.sum_range_mul_pow_lt`: a sum of `L` digits is `< b ^ L`.
* `Nat.sum_range_mul_pow_div_pow_mod`: the digit at place `i` of `∑ j < L, h j b ^ j`.
* `Nat.sum_range_div_pow_mod_mul_pow`: every `g < b ^ L` is the sum of its digits.
* `Nat.eq_of_sum_range_mul_pow_eq`: uniqueness of digits.
* `Nat.sum_mul_pow_eq_sum_range`: a sum over places `e i` regrouped by place.
-/

@[expose] public section

open Finset

namespace Nat

variable {b L : ℕ} {h h' : ℕ → ℕ}

/-- A sum of `L` base-`b` digits is less than `b ^ L`. -/
theorem sum_range_mul_pow_lt (hh : ∀ j < L, h j < b) :
    ∑ j ∈ range L, h j * b ^ j < b ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih (fun j hj => hh j (by omega))
    have h2 : (h L + 1) * b ^ L ≤ b * b ^ L :=
      Nat.mul_le_mul_right _ (hh L (Nat.lt_succ_self L))
    rw [Nat.add_mul, Nat.one_mul] at h2
    rw [pow_succ, Nat.mul_comm (b ^ L) b]
    omega

/-- Peeling off the place `0`: `∑ j < n + 1, f j c ^ j = f 0 + c * ∑ j < n, f (j + 1) c ^ j`. -/
theorem sum_range_succ_mul_pow_eq (f : ℕ → ℕ) (c n : ℕ) :
    ∑ j ∈ range (n + 1), f j * c ^ j = f 0 + c * ∑ j ∈ range n, f (j + 1) * c ^ j := by
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ']
    exact Nat.mul_left_comm _ _ _

/-- The digit at place `i < L` of `∑ j < L, h j b ^ j` is `h i`, if every `h j < b`. -/
theorem sum_range_mul_pow_div_pow_mod (hh : ∀ j < L, h j < b) {i : ℕ} (hi : i < L) :
    (∑ j ∈ range L, h j * b ^ j) / b ^ i % b = h i := by
  induction i generalizing L h with
  | zero =>
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    rw [sum_range_succ_mul_pow_eq, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hh 0 (by omega))]
  | succ i ih =>
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (hh 0 (by omega))
    rw [sum_range_succ_mul_pow_eq, pow_succ', ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hh 0 (by omega)), zero_add]
    exact ih (L := L') (h := fun j => h (j + 1)) (fun j hj => hh (j + 1) (by omega))
      (by omega)

/-- Every `g < b ^ L` is the sum of its `L` base-`b` digits `g / b ^ j % b`. -/
theorem sum_range_div_pow_mod_mul_pow {g : ℕ} (hg : g < b ^ L) :
    ∑ j ∈ range L, g / b ^ j % b * b ^ j = g := by
  induction L generalizing g with
  | zero =>
    simp at hg
    simp [hg]
  | succ L ih =>
    have hb : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · subst h0
        simp [pow_succ] at hg
      · exact h0
    have hgb : g / b < b ^ L := by
      rw [Nat.div_lt_iff_lt_mul hb, ← pow_succ]
      exact hg
    have key : ∑ j ∈ range (L + 1), g / b ^ j % b * b ^ j
        = g % b + b * ∑ j ∈ range L, g / b / b ^ j % b * b ^ j := by
      rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        exact Nat.mul_left_comm _ _ _
    rw [key, ih hgb]
    exact Nat.mod_add_div g b

/-- Uniqueness of base-`b` digits. -/
theorem eq_of_sum_range_mul_pow_eq (hh : ∀ j < L, h j < b) (hh' : ∀ j < L, h' j < b)
    (he : ∑ j ∈ range L, h j * b ^ j = ∑ j ∈ range L, h' j * b ^ j) {i : ℕ} (hi : i < L) :
    h i = h' i := by
  rw [← sum_range_mul_pow_div_pow_mod hh hi, he, sum_range_mul_pow_div_pow_mod hh' hi]

/-- A sum `∑ i ∈ s, d i b ^ e i` with places `e i < L`, regrouped by place: the coefficient of
`b ^ j` is the sum of the `d i` with `e i = j`. -/
theorem sum_mul_pow_eq_sum_range {ι : Type*} {s : Finset ι} {e d : ι → ℕ}
    (hL : ∀ i ∈ s, e i < L) :
    ∑ i ∈ s, d i * b ^ e i = ∑ j ∈ range L, (∑ i ∈ s with e i = j, d i) * b ^ j := by
  have hmaps : ∀ i ∈ s, e i ∈ range L := fun i hi => Finset.mem_range.mpr (hL i hi)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun i => d i * b ^ e i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

/-- If the places `e i` are distinct and every `d i < b`, then the regrouped coefficients
`∑ i ∈ s with e i = j, d i` are digits. -/
theorem sum_filter_eq_lt_of_injOn {ι : Type*} {s : Finset ι} {e d : ι → ℕ} (hb : 0 < b)
    (he : Set.InjOn e s) (hd : ∀ i ∈ s, d i < b) (j : ℕ) :
    ∑ i ∈ s with e i = j, d i < b := by
  rcases (s.filter (fun i => e i = j)).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · rw [h0, Finset.sum_empty]
    exact hb
  · have hsing : s.filter (fun i => e i = j) = {x} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      refine ⟨hx, fun y hy => ?_⟩
      rw [Finset.mem_filter] at hx hy
      exact he hy.1 hx.1 (hy.2.trans hx.2.symm)
    rw [hsing, Finset.sum_singleton]
    exact hd x (Finset.mem_filter.mp hx).1

/-- If `b ≡ b' [MOD n]`, then `∑ i ∈ s, d i b ^ e i ≡ ∑ i ∈ s, d i b' ^ e i [MOD n]`. -/
theorem sum_mul_pow_modEq {ι : Type*} {s : Finset ι} {e : ι → ℕ} {b' n : ℕ} (d : ι → ℕ)
    (hb : b ≡ b' [MOD n]) :
    ∑ i ∈ s, d i * b ^ e i ≡ ∑ i ∈ s, d i * b' ^ e i [MOD n] :=
  Nat.ModEq.sum fun i _ => (hb.pow (e i)).mul_left (d i)

end Nat
