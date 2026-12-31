/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.Nat.Bitwise
public import Mrdp.Data.Nat.Digits.FinsetSum
import Mathlib.Algebra.Ring.GeomSum

/-!
# Addition without carries in base `2`

Two natural numbers `a` and `b` are added in base `2` without a carry exactly when
`a &&& b = 0`; J. P. Jones, *Universal Diophantine equation*, J. Symbolic Logic 47 (1982),
549–571, §2, writes this as `τ₂(a, b) = 0`. This file proves the elementary properties of this
relation that Jones states without proof, in blocks of `k` bits, that is, for base-`2 ^ k` digits.

## Main statements

* `Nat.two_pow_mul_land_two_pow_mul`: Jones's Lemma 2.4, `τ₂(N a, N b) = τ₂(a, b)` for
  `N = 2 ^ n`.
* `Nat.land_add_two_pow_mul`, `Nat.land_add_two_pow_mul_eq_zero_iff`: Lemma 2.10 (concatenation);
  Lemma 2.11 is its iterate `Nat.sum_range_mul_two_pow_pow_land`.
* `Nat.land_two_pow_sub_two_pow_eq_zero_iff`: Lemma 2.7, `v < b ↔ τ₂(B - b, v) = 0`.
* `Nat.land_two_pow_sub_one_eq_zero_iff`: Lemma 2.8, in the form `v &&& (2 ^ k - 1) = 0 ↔ v = 2 ^ k`
  for `0 < v < 2 ^ (k + 1)`.
* `Nat.land_mask_eq_zero_iff`: masks, Jones's (M4), (3.9), (U9), (4.8) and (D11): `τ₂(g, M) = 0`
  for the mask `M = B ^ L - 1 - (b - 1) ∑_{j ∈ S} B ^ j` if and only if `g` has base-`B` digits
  `< b` at the places in `S` and `0` elsewhere.
-/

@[expose] public section

open Finset

namespace Nat

variable {n k r L a b c d v : ℕ}

/-- **Jones (1982), Lemma 2.4**: multiplying both arguments by `2 ^ n` shifts their bitwise
conjunction. -/
theorem two_pow_mul_land_two_pow_mul (n a b : ℕ) :
    2 ^ n * a &&& 2 ^ n * b = 2 ^ n * (a &&& b) := by
  simp only [mul_comm (2 ^ n), ← Nat.shiftLeft_eq, Nat.shiftLeft_and_distrib]

/-- Bitwise conjunction of two concatenations: if `a, c < 2 ^ n`, then
`(a + 2 ^ n b) &&& (c + 2 ^ n d) = (a &&& c) + 2 ^ n (b &&& d)`. -/
theorem land_add_two_pow_mul (ha : a < 2 ^ n) (hc : c < 2 ^ n) :
    (a + 2 ^ n * b) &&& (c + 2 ^ n * d) = (a &&& c) + 2 ^ n * (b &&& d) := by
  have hac : a &&& c < 2 ^ n := Nat.and_lt_two_pow a hc
  rw [add_comm a, add_comm c, add_comm (a &&& c)]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_land, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul_add _ hac, Nat.testBit_land]
  by_cases h : i < n <;> simp [h]

/-- **Jones (1982), Lemma 2.10** (concatenation of no-carry conditions): if `a, c < 2 ^ n`, then
`(a + 2 ^ n b) &&& (c + 2 ^ n d) = 0` if and only if `a &&& c = 0` and `b &&& d = 0`. -/
theorem land_add_two_pow_mul_eq_zero_iff (ha : a < 2 ^ n) (hc : c < 2 ^ n) :
    (a + 2 ^ n * b) &&& (c + 2 ^ n * d) = 0 ↔ a &&& c = 0 ∧ b &&& d = 0 := by
  rw [land_add_two_pow_mul ha hc]
  constructor
  · intro h
    have h2 : 2 ^ n * (b &&& d) = 0 := by omega
    exact ⟨by omega, by simpa [Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos n)] using h2⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

/-- **Jones (1982), Lemma 2.11** (iterated concatenation), in base `2 ^ k`: the bitwise
conjunction of two numbers given by base-`2 ^ k` digits is taken digitwise. -/
theorem sum_range_mul_two_pow_pow_land {f g : ℕ → ℕ} (hf : ∀ j < L, f j < 2 ^ k)
    (hg : ∀ j < L, g j < 2 ^ k) :
    (∑ j ∈ range L, f j * (2 ^ k) ^ j) &&& ∑ j ∈ range L, g j * (2 ^ k) ^ j =
      ∑ j ∈ range L, (f j &&& g j) * (2 ^ k) ^ j := by
  induction L generalizing f g with
  | zero => simp
  | succ L ih =>
    rw [Nat.sum_range_succ_mul_pow_eq, Nat.sum_range_succ_mul_pow_eq,
      Nat.sum_range_succ_mul_pow_eq, land_add_two_pow_mul (hf 0 (by omega)) (hg 0 (by omega))]
    have h := ih (f := fun j => f (j + 1)) (g := fun j => g (j + 1))
      (fun j hj => hf (j + 1) (by omega)) (fun j hj => hg (j + 1) (by omega))
    rw [h]

/-- Two numbers given by base-`2 ^ k` digits are added without carry if and only if each pair of
digits is. -/
theorem sum_range_mul_two_pow_pow_land_eq_zero_iff {f g : ℕ → ℕ} (hf : ∀ j < L, f j < 2 ^ k)
    (hg : ∀ j < L, g j < 2 ^ k) :
    (∑ j ∈ range L, f j * (2 ^ k) ^ j) &&& ∑ j ∈ range L, g j * (2 ^ k) ^ j = 0 ↔
      ∀ j < L, f j &&& g j = 0 := by
  rw [sum_range_mul_two_pow_pow_land hf hg, Finset.sum_eq_zero_iff]
  constructor
  · intro h j hj
    have := h j (Finset.mem_range.mpr hj)
    simpa [pow_ne_zero] using this
  · intro h j hj
    simp [h j (Finset.mem_range.mp hj)]

/-- **Jones (1982), Lemma 2.7**: for `b = 2 ^ r ≤ B = 2 ^ k` and `v < B`, `v < b` if and only if
`τ₂(B - b, v) = 0`. -/
theorem land_two_pow_sub_two_pow_eq_zero_iff (hr : r ≤ k) (hv : v < 2 ^ k) :
    v &&& (2 ^ k - 2 ^ r) = 0 ↔ v < 2 ^ r := by
  have h1 : 2 ^ r * 2 ^ (k - r) = 2 ^ k := by
    rw [← pow_add]
    congr 1
    omega
  have hkr : 2 ^ k - 2 ^ r = 2 ^ r * (2 ^ (k - r) - 1) := by
    rw [Nat.mul_sub_one, h1]
  have hdiv : v / 2 ^ r < 2 ^ (k - r) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r), ← pow_add, show k - r + r = k by omega]
    exact hv
  have key := land_add_two_pow_mul (a := v % 2 ^ r) (b := v / 2 ^ r) (c := 0)
    (d := 2 ^ (k - r) - 1) (n := r) (Nat.mod_lt _ (Nat.two_pow_pos r)) (Nat.two_pow_pos r)
  simp only [Nat.mod_add_div, Nat.zero_add, Nat.and_zero] at key
  rw [← hkr] at key
  rw [key, mul_eq_zero, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hdiv,
    Nat.div_eq_zero_iff]
  simp

/-- **Jones (1982), Lemma 2.8**, for natural numbers: if `0 < v < 2 ^ (k + 1)`, then
`v &&& (2 ^ k - 1) = 0` if and only if `v = 2 ^ k`. (Jones's form: for `B = 2 ^ (k + 1)` and
`|V| < B / 2`, `τ₂(B / 2 + V, B / 2 - 1) = 0` if and only if `V = 0`.) -/
theorem land_two_pow_sub_one_eq_zero_iff (hv0 : 0 < v) (hv : v < 2 ^ (k + 1)) :
    v &&& (2 ^ k - 1) = 0 ↔ v = 2 ^ k := by
  have hk : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [pow_succ] at hv
  rw [Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro h
    obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h
    have hq2 : q < 2 := by
      by_contra hc
      have := Nat.mul_le_mul_left (2 ^ k) (show 2 ≤ q by omega)
      omega
    have hq0 : q ≠ 0 := by
      rintro rfl
      omega
    have hq : q = 1 := by omega
    subst hq
    simp
  · rintro rfl
    exact Nat.mod_self _

/-- The digit test behind Lemma 2.8: if every base-`2 ^ (k + 1)` digit `h j` (`j < L`) is
nonzero, then `τ₂(∑_{j < L} h j B ^ j, (2 ^ k - 1) B ^ K) = 0` if and only if the digit at `K` is
`2 ^ k` (or `K ≥ L`). -/
theorem sum_range_mul_pow_land_eq_zero_iff {h : ℕ → ℕ} (hh0 : ∀ j < L, 0 < h j)
    (hh : ∀ j < L, h j < 2 ^ (k + 1)) (K : ℕ) :
    (∑ j ∈ range L, h j * (2 ^ (k + 1)) ^ j) &&& ((2 ^ k - 1) * (2 ^ (k + 1)) ^ K) = 0 ↔
      (K < L → h K = 2 ^ k) := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; omega
  have hk : 0 < 2 ^ k := Nat.two_pow_pos k
  have hN : (2 ^ (k + 1)) ^ K = 2 ^ ((k + 1) * K) := by rw [← pow_mul]
  by_cases hKL : K < L
  · have hrw : (2 ^ k - 1) * (2 ^ (k + 1)) ^ K =
        ∑ j ∈ range L, (if j = K then 2 ^ k - 1 else 0) * (2 ^ (k + 1)) ^ j := by
      simp [ite_mul, Finset.sum_ite_eq', hKL]
    have hgen := sum_range_mul_two_pow_pow_land_eq_zero_iff (k := k + 1) (L := L)
      (f := h) (g := fun j => if j = K then 2 ^ k - 1 else 0) hh (by
        intro j _
        split_ifs <;> omega)
    rw [hrw, hgen]
    constructor
    · intro H
      have H' := H K hKL
      simp only [↓reduceIte] at H'
      exact fun _ => (land_two_pow_sub_one_eq_zero_iff (hh0 K hKL) (hh K hKL)).mp H'
    · intro H j hj
      by_cases hjK : j = K
      · subst hjK
        simp only [↓reduceIte]
        exact (land_two_pow_sub_one_eq_zero_iff (hh0 j hj) (hh j hj)).mpr (H hj)
      · simp [hjK]
  · have hlt : ∑ j ∈ range L, h j * (2 ^ (k + 1)) ^ j < (2 ^ (k + 1)) ^ L :=
      sum_range_mul_pow_lt hh
    have hle : (2 ^ (k + 1)) ^ L ≤ (2 ^ (k + 1)) ^ K :=
      Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega)
    have hx : ∑ j ∈ range L, h j * (2 ^ (k + 1)) ^ j < 2 ^ ((k + 1) * K) := by
      rw [← hN]; omega
    have key := land_add_two_pow_mul (a := ∑ j ∈ range L, h j * (2 ^ (k + 1)) ^ j) (b := 0)
      (c := 0) (d := 2 ^ k - 1) (n := (k + 1) * K) hx (Nat.two_pow_pos _)
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.and_zero, Nat.zero_and] at key
    rw [hN, Nat.mul_comm (2 ^ k - 1) (2 ^ ((k + 1) * K)), key]
    simp [hKL]

/-- The mask `B ^ L - 1 - (b - 1) ∑_{j ∈ S} B ^ j` (`B = 2 ^ k`, `b = 2 ^ r`) has the base-`B`
digit `B - b` at the places in `S` and `B - 1` at the other places below `L`. -/
theorem mask_eq_sum (hr : r ≤ k) {S : Finset ℕ} (hS : S ⊆ range L) :
    (2 ^ k) ^ L - 1 - (2 ^ r - 1) * ∑ j ∈ S, (2 ^ k) ^ j =
      ∑ j ∈ range L, (if j ∈ S then 2 ^ k - 2 ^ r else 2 ^ k - 1) * (2 ^ k) ^ j := by
  have hB : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hb : 2 ^ r ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hr
  have hb1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have h2 : (2 ^ r - 1) * ∑ j ∈ S, (2 ^ k) ^ j =
      ∑ j ∈ range L, (if j ∈ S then (2 ^ r - 1) * (2 ^ k) ^ j else 0) := by
    rw [Finset.mul_sum, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS]
  have key : ∑ j ∈ range L, (if j ∈ S then 2 ^ k - 2 ^ r else 2 ^ k - 1) * (2 ^ k) ^ j
      + (2 ^ r - 1) * ∑ j ∈ S, (2 ^ k) ^ j = ∑ j ∈ range L, (2 ^ k - 1) * (2 ^ k) ^ j := by
    rw [h2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hjS : j ∈ S
    · simp only [hjS, ↓reduceIte]
      rw [← Nat.add_mul]
      congr 1
      omega
    · simp [hjS]
  have hT : ∑ j ∈ range L, (2 ^ k - 1) * (2 ^ k) ^ j + 1 = (2 ^ k) ^ L := by
    have h := geom_sum_mul_add (2 ^ k - 1) L
    rw [Nat.sub_add_cancel hB] at h
    rw [← Finset.mul_sum, Nat.mul_comm, h]
  omega

/-- **Masks** (Jones (1982), Lemma 2.7 digitwise, as in (M4), (3.9), (U9), (4.8), (D11)). Let
`B = 2 ^ k`, `b = 2 ^ r ≤ B`, `S ⊆ {0, …, L - 1}` and `g < B ^ L`. Then
`τ₂(g, B ^ L - 1 - (b - 1) ∑_{j ∈ S} B ^ j) = 0` if and only if `g = ∑_{j ∈ S} f j B ^ j` with
every `f j < b`. -/
theorem land_mask_eq_zero_iff (hr : r ≤ k) {S : Finset ℕ} (hS : S ⊆ range L) {g : ℕ}
    (hg : g < (2 ^ k) ^ L) :
    g &&& ((2 ^ k) ^ L - 1 - (2 ^ r - 1) * ∑ j ∈ S, (2 ^ k) ^ j) = 0 ↔
      ∃ f : ℕ → ℕ, (∀ j, f j < 2 ^ r) ∧ g = ∑ j ∈ S, f j * (2 ^ k) ^ j := by
  have hB : 0 < 2 ^ k := Nat.two_pow_pos k
  have hb : 2 ^ r ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hr
  have hb1 : 0 < 2 ^ r := Nat.two_pow_pos r
  have hm : ∀ j < L, (if j ∈ S then 2 ^ k - 2 ^ r else 2 ^ k - 1) < 2 ^ k := by
    intro j _
    split_ifs <;> omega
  rw [mask_eq_sum hr hS]
  constructor
  · intro h0
    -- digits of g
    have hd : ∑ j ∈ range L, g / (2 ^ k) ^ j % 2 ^ k * (2 ^ k) ^ j = g :=
      sum_range_div_pow_mod_mul_pow hg
    have hdlt : ∀ j, g / (2 ^ k) ^ j % 2 ^ k < 2 ^ k := fun j => Nat.mod_lt _ hB
    have h1 : (∑ j ∈ range L, g / (2 ^ k) ^ j % 2 ^ k * (2 ^ k) ^ j) &&&
        (∑ j ∈ range L, (if j ∈ S then 2 ^ k - 2 ^ r else 2 ^ k - 1) * (2 ^ k) ^ j) = 0 := by
      rw [hd]; exact h0
    have hall := (sum_range_mul_two_pow_pow_land_eq_zero_iff (k := k) (L := L)
      (f := fun j => g / (2 ^ k) ^ j % 2 ^ k)
      (g := fun j => if j ∈ S then 2 ^ k - 2 ^ r else 2 ^ k - 1)
      (fun j _ => hdlt j) hm).mp h1
    have hzero : ∀ j ∈ range L, j ∉ S → g / (2 ^ k) ^ j % 2 ^ k = 0 := by
      intro j hjL hjS
      have := hall j (Finset.mem_range.mp hjL)
      simp only [hjS, ↓reduceIte, Nat.and_two_pow_sub_one_eq_mod] at this
      rw [Nat.mod_eq_of_lt (hdlt j)] at this
      exact this
    have hsub : ∑ j ∈ S, g / (2 ^ k) ^ j % 2 ^ k * (2 ^ k) ^ j =
        ∑ j ∈ range L, g / (2 ^ k) ^ j % 2 ^ k * (2 ^ k) ^ j :=
      Finset.sum_subset hS (fun j hjL hjS => by rw [hzero j hjL hjS, zero_mul])
    refine ⟨fun j => if j ∈ S then g / (2 ^ k) ^ j % 2 ^ k else 0, ?_, ?_⟩
    · intro j
      dsimp only
      split_ifs with hjS
      · have := hall j (Finset.mem_range.mp (hS hjS))
        simp only [hjS, ↓reduceIte] at this
        exact (land_two_pow_sub_two_pow_eq_zero_iff hr (hdlt j)).mp this
      · exact hb1
    · refine hd.symm.trans ?_
      rw [← hsub]
      exact Finset.sum_congr rfl (fun j hj => by simp [hj])
  · rintro ⟨f, hf, rfl⟩
    have e1 : ∑ j ∈ range L, (if j ∈ S then f j * (2 ^ k) ^ j else 0) =
        ∑ j ∈ S, f j * (2 ^ k) ^ j := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS]
    have e2 : ∑ j ∈ range L, (if j ∈ S then f j * (2 ^ k) ^ j else 0) =
        ∑ j ∈ range L, (if j ∈ S then f j else 0) * (2 ^ k) ^ j :=
      Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)
    have e : ∑ j ∈ S, f j * (2 ^ k) ^ j =
        ∑ j ∈ range L, (if j ∈ S then f j else 0) * (2 ^ k) ^ j := e1.symm.trans e2
    have hf' : ∀ j < L, (if j ∈ S then f j else 0) < 2 ^ k := by
      intro j _
      split_ifs
      · exact lt_of_lt_of_le (hf j) hb
      · exact hB
    rw [e]
    refine (sum_range_mul_two_pow_pow_land_eq_zero_iff (k := k) (L := L)
      (f := fun j => if j ∈ S then f j else 0)
      (g := fun j => if j ∈ S then 2 ^ k - 2 ^ r else 2 ^ k - 1) hf' hm).mpr ?_
    intro j hj
    by_cases hjS : j ∈ S
    · simp only [hjS, ↓reduceIte]
      exact (land_two_pow_sub_two_pow_eq_zero_iff hr (lt_of_lt_of_le (hf j) hb)).mpr (hf j)
    · simp [hjS]

end Nat
