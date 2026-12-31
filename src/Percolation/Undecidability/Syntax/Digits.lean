/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Primrec.Tactic
public import Mathlib.Algebra.BigOperators.Fin
public import Percolation.Tools.Algebra.BigOperators

/-!
# Grids of numbers given by digits

Outline: `GUIDE.md` §10.15.

The points `z` of the grid `{0, …, n - 1}^m` are numbered by `0, …, n ^ m - 1` through the
expansion in base `n`: the number `k` stands for the point with the coordinates `digit n k i`,
`i < m`. So a family indexed by a grid whose side and dimension are parameters is a list over
`List.range (n ^ m)`, and labels at the points of a grid are consecutive natural numbers.

* `gridCode n m z`: the number of the point `z`; `digit_gridCode`, `gridCode_lt`.
* `digit_ext`, `sum_digit_mul_pow`: the coordinates determine the number;
  `sum_mul_pow_lt_and_digit_eq`: the number with given coordinates.
* `digit_add_pow`: the neighbour of `k` in the direction `j` is `k + n ^ j`.
-/

@[expose] public section

namespace Percolation

/-- The `i`-th digit of `k` in base `n`: the `i`-th coordinate of the grid point number `k`. -/
def digit (n k i : ℕ) : ℕ :=
  k / n ^ i % n

/-- The number of the point `z` of the grid `{0, …, n - 1}^m`. -/
def gridCode (n m : ℕ) (z : ℕ → ℕ) : ℕ :=
  ((List.range m).map fun i => z i * n ^ i).sum

variable {n m : ℕ}

/-- Unfolding of `digit`. -/
theorem digit_def (n k i : ℕ) : digit n k i = k / n ^ i % n :=
  rfl

/-- A digit in base `n` is less than `n`. -/
theorem digit_lt (hn : 0 < n) (k i : ℕ) : digit n k i < n :=
  Nat.mod_lt _ hn

/-- A digit in base `n + 1` is at most `n`. -/
theorem digit_le (n k i : ℕ) : digit (n + 1) k i ≤ n :=
  Nat.lt_succ_iff.1 (digit_lt n.succ_pos k i)

/-- The digits of `k < n ^ m` are the values of the function with the number `k`. -/
theorem finFunctionFinEquiv_symm_apply_eq_digit (k : Fin (n ^ m)) (i : Fin m) :
    (finFunctionFinEquiv.symm k i : ℕ) = digit n k i :=
  rfl

/-- A number is the sum of its digits times the powers of the base. -/
theorem sum_digit_mul_pow {k : ℕ} (hk : k < n ^ m) :
    ∑ i : Fin m, digit n k i * n ^ (i : ℕ) = k :=
  congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply (⟨k, hk⟩ : Fin (n ^ m)))

/-- The number with the digits `z`. -/
theorem sum_mul_pow_lt_and_digit_eq {z : Fin m → ℕ} (hz : ∀ i, z i < n) :
    ∑ i, z i * n ^ (i : ℕ) < n ^ m ∧
      ∀ i : Fin m, digit n (∑ i, z i * n ^ (i : ℕ)) i = z i := by
  let f : Fin m → Fin n := fun i => ⟨z i, hz i⟩
  exact ⟨(finFunctionFinEquiv f).isLt, fun i =>
    congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply f) i)⟩

/-- The number of a grid point is its number in the numbering `finFunctionFinEquiv` of functions. -/
theorem gridCode_eq_finFunctionFinEquiv (f : Fin m → Fin n) {z : ℕ → ℕ}
    (hz : ∀ i : Fin m, z i = f i) : gridCode n m z = finFunctionFinEquiv f := by
  rw [finFunctionFinEquiv_apply, gridCode, List.sum_map_range, ← Fin.sum_univ_eq_sum_range
    (fun i => z i * n ^ i)]
  exact Finset.sum_congr rfl fun i _ => by rw [hz]

/-- The number of a point of the grid is less than `n ^ m`. -/
theorem gridCode_lt {z : ℕ → ℕ} (hz : ∀ i < m, z i < n) : gridCode n m z < n ^ m := by
  rw [gridCode_eq_finFunctionFinEquiv (fun i => ⟨z i, hz i i.isLt⟩) fun _ => rfl]
  exact Fin.is_lt _

/-- The digits of the number of a point are its coordinates. -/
theorem digit_gridCode {z : ℕ → ℕ} (hz : ∀ i < m, z i < n) {i : ℕ} (hi : i < m) :
    digit n (gridCode n m z) i = z i := by
  rw [gridCode_eq_finFunctionFinEquiv (fun i => ⟨z i, hz i i.isLt⟩) fun _ => rfl]
  change digit n _ ((⟨i, hi⟩ : Fin m) : ℕ) = _
  rw [← finFunctionFinEquiv_symm_apply_eq_digit, Equiv.symm_apply_apply]

/-- Two numbers below `n ^ m` with the same `m` digits are equal. -/
theorem digit_ext {k k' : ℕ} (hk : k < n ^ m) (hk' : k' < n ^ m)
    (h : ∀ i < m, digit n k i = digit n k' i) : k = k' := by
  have h' : (⟨k, hk⟩ : Fin (n ^ m)) = ⟨k', hk'⟩ :=
    finFunctionFinEquiv.symm.injective (funext fun i => Fin.ext (h i i.isLt))
  exact congrArg Fin.val h'

/-- All digits of `0` are `0`. -/
@[simp]
theorem digit_zero (n i : ℕ) : digit n 0 i = 0 := by
  simp [digit]

/-- **The neighbour of a grid point.** If the `j`-th coordinate of `k` is not the last one, then
`k + n ^ j` is the point with the `j`-th coordinate larger by one. -/
theorem digit_add_pow {k j : ℕ} (h : digit n k j + 1 < n) (i : ℕ) :
    digit n (k + n ^ j) i = digit n k i + if i = j then 1 else 0 := by
  have hn : 0 < n := (Nat.zero_lt_succ _).trans h
  unfold digit at h ⊢
  rcases lt_trichotomy i j with hij | rfl | hij
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have e : n ^ (i + c + 1) = n * n ^ c * n ^ i := by ring
    rw [ite_eq_right hij.ne, add_zero, e, Nat.add_mul_div_right _ _ (pow_pos hn i),
      Nat.add_mul_mod_self_left]
  · rw [ite_eq_left rfl, Nat.add_div_right _ (pow_pos hn i), Nat.add_mod,
      Nat.mod_eq_of_lt (a := 1) (by omega), Nat.mod_eq_of_lt h]
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have e : n ^ (j + c + 1) = n ^ j * n * n ^ c := by ring
    rw [ite_eq_right hij.ne', add_zero, e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_div_right _ (pow_pos hn j),
      Nat.succ_div_of_not_dvd]
    intro hd
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt (a := 1) (by omega),
      Nat.mod_eq_of_lt h] at hd
    exact Nat.succ_ne_zero _ hd

/-- If the `j`-th coordinate of `k < n ^ m` is not the last one, then `k + n ^ j < n ^ m`. -/
theorem add_pow_lt {k j : ℕ} (hk : k < n ^ m) (hj : j < m) (h : digit n k j + 1 < n) :
    k + n ^ j < n ^ m := by
  have hd : ∀ k' i, digit n k' i < n := digit_lt ((Nat.zero_lt_succ _).trans h)
  have hk' : gridCode n m (digit n k) = k :=
    digit_ext (gridCode_lt fun i _ => hd k i) hk fun i hi => digit_gridCode (fun i _ => hd k i) hi
  have hsum : gridCode n m (digit n (k + n ^ j)) = k + n ^ j := by
    conv_rhs => rw [← hk']
    simp only [gridCode, List.sum_map_range, digit_add_pow h, add_mul, Finset.sum_add_distrib,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' (Finset.range m) j, ite_eq_left (Finset.mem_range.2 hj)]
  exact hsum ▸ gridCode_lt fun i _ => hd _ i

section Primrec

variable {α : Type*} [Primcodable α]

/-- `digit` is primitive recursive. -/
@[fun_prop]
theorem primrec_digit {n k i : α → ℕ} (hn : Primrec n) (hk : Primrec k) (hi : Primrec i) :
    Primrec fun x => digit (n x) (k x) (i x) := by
  unfold digit
  primrec

/-- `gridCode` is primitive recursive. -/
@[fun_prop]
theorem primrec_gridCode {n m : α → ℕ} {z : α → ℕ → ℕ} (hn : Primrec n) (hm : Primrec m)
    (hz : Primrec fun y : α × ℕ => z y.1 y.2) :
    Primrec fun x => gridCode (n x) (m x) (z x) := by
  unfold gridCode
  primrec

end Primrec

end Percolation
