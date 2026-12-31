/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Data.Nat.Bitwise.NoCarry

/-!
# Changing the base of a numeral by a congruence and a mask

Let `z = 2 ^ p` and `B = 2 ^ q` be powers of two with `z ^ (m + 1) + z ≤ B`, and let
`y = ∑ d_i z ^ (e_i)` have base-`z` digits `d_i < z` at distinct places `e_i ≤ m`. Reading the
same digits in base `B` gives `Y = ∑ d_i B ^ (e_i)`. Lemma 2.9 of J. P. Jones, *Universal
Diophantine equation*, J. Symbolic Logic 47 (1982), 549–571, characterises `Y` by three
conditions that are Diophantine in `Y`, `y`, `z`, `B`: a congruence `Y ≡ y (mod B - z)`, a bound
`Y < z B ^ m`, and a no-carry condition with the mask `∑_{j < k} (B - z) B ^ j` (`k ≥ m`), which
says that the base-`B` digits of `Y` below `k` are `< z`.

Jones states the lemma with the mask over `j ≤ k`, `k ≥ m`, and `2 z ^ (m + 1) ≤ B`; his §5
applies it with the mask over `j < m`. The form here, the mask over `j < k` with `k ≥ m` and
`z ^ (m + 1) + z ≤ B`, covers both.

## Main statements

* `Nat.land_sum_range_mask_eq_zero_iff`: the base-`B` digits of `Y` below `k` are `< z` if and only
  if `τ₂(Y, ∑_{j < k} (B - z) B ^ j) = 0`.
* `Nat.eq_sum_mul_pow_iff`: Jones's Lemma 2.9.
-/

@[expose] public section

open Finset

namespace Nat

variable {p q m k : ℕ}

/-- The mask `∑_{j < k} (B - z) B ^ j` (`z = 2 ^ p ≤ B = 2 ^ q`) tests the base-`B` digits of `Y`
below `k`: `τ₂(Y, mask) = 0` if and only if each of them is `< z`. -/
theorem land_sum_range_mask_eq_zero_iff (hpq : p ≤ q) (Y : ℕ) :
    Y &&& ∑ j ∈ range k, (2 ^ q - 2 ^ p) * (2 ^ q) ^ j = 0 ↔
      ∀ j < k, Y / (2 ^ q) ^ j % 2 ^ q < 2 ^ p := by
  have hp : 0 < 2 ^ p := Nat.two_pow_pos p
  have hq : 0 < 2 ^ q := Nat.two_pow_pos q
  have hBk : (2 ^ q) ^ k = 2 ^ (q * k) := (pow_mul 2 q k).symm
  have hmask : ∑ j ∈ range k, (2 ^ q - 2 ^ p) * (2 ^ q) ^ j < 2 ^ (q * k) := by
    rw [← hBk]
    exact sum_range_mul_pow_lt (h := fun _ => 2 ^ q - 2 ^ p) (b := 2 ^ q) (L := k)
      (fun _ _ => show 2 ^ q - 2 ^ p < 2 ^ q by omega)
  have hmod_lt : Y % 2 ^ (q * k) < 2 ^ (q * k) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hY : Y = Y % 2 ^ (q * k) + 2 ^ (q * k) * (Y / 2 ^ (q * k)) :=
    (Nat.mod_add_div Y _).symm
  -- the mask is a no-carry partner of `Y % 2 ^ (q * k)`, with zero high part
  have hsplit : Y &&& ∑ j ∈ range k, (2 ^ q - 2 ^ p) * (2 ^ q) ^ j
      = Y % 2 ^ (q * k) &&& ∑ j ∈ range k, (2 ^ q - 2 ^ p) * (2 ^ q) ^ j := by
    have h := land_add_two_pow_mul (n := q * k) (a := Y % 2 ^ (q * k))
      (b := Y / 2 ^ (q * k)) (c := ∑ j ∈ range k, (2 ^ q - 2 ^ p) * (2 ^ q) ^ j) (d := 0)
      hmod_lt hmask
    rw [← hY] at h
    simpa only [mul_zero, add_zero, Nat.and_zero] using h
  -- the base-`B` digits of `Y % B ^ k` are those of `Y`
  have hdig : ∀ j < k, Y % 2 ^ (q * k) / (2 ^ q) ^ j % 2 ^ q = Y / (2 ^ q) ^ j % 2 ^ q := by
    intro j hj
    have hsk : (2 ^ q) ^ k = (2 ^ q) ^ j * (2 ^ q) ^ (k - j) := by
      rw [← pow_add]
      congr 1
      omega
    rw [← hBk, hsk, Nat.mod_mul_right_div_self]
    exact Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))
  have hfull : ∑ j ∈ range k, Y % 2 ^ (q * k) / (2 ^ q) ^ j % 2 ^ q * (2 ^ q) ^ j
      = Y % 2 ^ (q * k) := by
    apply sum_range_div_pow_mod_mul_pow
    rw [hBk]
    exact hmod_lt
  have hzero : (∑ j ∈ range k, Y % 2 ^ (q * k) / (2 ^ q) ^ j % 2 ^ q * (2 ^ q) ^ j) &&&
      (∑ j ∈ range k, (2 ^ q - 2 ^ p) * (2 ^ q) ^ j) = 0 ↔
      ∀ j < k, Y % 2 ^ (q * k) / (2 ^ q) ^ j % 2 ^ q &&& (2 ^ q - 2 ^ p) = 0 :=
    Nat.sum_range_mul_two_pow_pow_land_eq_zero_iff
      (fun j _ => Nat.mod_lt _ hq) (fun _ _ => show 2 ^ q - 2 ^ p < 2 ^ q by omega)
  have hall : (∀ j < k, Y % 2 ^ (q * k) / (2 ^ q) ^ j % 2 ^ q &&& (2 ^ q - 2 ^ p) = 0) ↔
      ∀ j < k, Y / (2 ^ q) ^ j % 2 ^ q < 2 ^ p := by
    refine forall_congr' fun j => imp_congr_right fun hj => ?_
    rw [hdig j hj]
    exact land_two_pow_sub_two_pow_eq_zero_iff hpq (Nat.mod_lt _ hq)
  rw [hsplit, ← hfull]
  exact hzero.trans hall

/-- A number with `m + 1` base-`B` digits all `< z ≤ B` is `< z B ^ m`. -/
theorem sum_range_succ_mul_pow_lt_mul_pow {z B : ℕ} {h : ℕ → ℕ} (hh : ∀ j < m + 1, h j < z)
    (hzB : z ≤ B) :
    ∑ j ∈ range (m + 1), h j * B ^ j < z * B ^ m := by
  rw [Finset.sum_range_succ]
  have h1 : ∑ j ∈ range m, h j * B ^ j < B ^ m :=
    sum_range_mul_pow_lt (fun j hj => (hh j (by omega)).trans_le hzB)
  have hm : h m + 1 ≤ z := by
    have := hh m (by omega)
    omega
  have h2 : (h m + 1) * B ^ m ≤ z * B ^ m := Nat.mul_le_mul_right _ hm
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

/-- **Jones (1982), Lemma 2.9** (base change of digits). Let `z = 2 ^ p` and `B = 2 ^ q` with
`z ^ (m + 1) + z ≤ B`, let `d i < z` and let the places `e i ≤ m` be distinct for `i ∈ s`. Then
`Y = ∑_{i ∈ s} d i B ^ (e i)` if and only if `Y ≡ ∑_{i ∈ s} d i z ^ (e i) (mod B - z)`,
`Y < z B ^ m`, and `τ₂(Y, ∑_{j < k} (B - z) B ^ j) = 0`, for any `k ≥ m`. -/
theorem eq_sum_mul_pow_iff {ι : Type*} {s : Finset ι} {e d : ι → ℕ} {Y : ℕ}
    (he : Set.InjOn e s) (hem : ∀ i ∈ s, e i ≤ m) (hd : ∀ i ∈ s, d i < 2 ^ p) (hmk : m ≤ k)
    (hB : (2 ^ p) ^ (m + 1) + 2 ^ p ≤ 2 ^ q) :
    Y = ∑ i ∈ s, d i * (2 ^ q) ^ e i ↔
      Y ≡ ∑ i ∈ s, d i * (2 ^ p) ^ e i [MOD 2 ^ q - 2 ^ p] ∧ Y < 2 ^ p * (2 ^ q) ^ m ∧
        Y &&& ∑ j ∈ range k, (2 ^ q - 2 ^ p) * (2 ^ q) ^ j = 0 := by
  have hz0 : 0 < 2 ^ p := Nat.two_pow_pos p
  have hB0 : 0 < 2 ^ q := Nat.two_pow_pos q
  have hzm : 2 ^ p ≤ (2 ^ p) ^ (m + 1) := Nat.le_self_pow (Nat.succ_ne_zero m) _
  have hzB : 2 ^ p ≤ 2 ^ q := by omega
  have hpq : p ≤ q := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hzB
  have hemL : ∀ i ∈ s, e i < m + 1 := fun i hi => Nat.lt_succ_of_le (hem i hi)
  have hFz : ∀ j, ∑ i ∈ s with e i = j, d i < 2 ^ p :=
    fun j => sum_filter_eq_lt_of_injOn hz0 he hd j
  have hFB : ∀ j < m + 1, ∑ i ∈ s with e i = j, d i < 2 ^ q := fun j _ => (hFz j).trans_le hzB
  have hy := sum_mul_pow_eq_sum_range (b := 2 ^ p) (d := d) hemL
  have hY := sum_mul_pow_eq_sum_range (b := 2 ^ q) (d := d) hemL
  have hmod : 2 ^ q ≡ 2 ^ p [MOD 2 ^ q - 2 ^ p] := Nat.modEq_sub hzB
  rw [land_sum_range_mask_eq_zero_iff hpq]
  constructor
  · rintro rfl
    refine ⟨sum_mul_pow_modEq d hmod, ?_, ?_⟩
    · rw [hY]
      exact sum_range_succ_mul_pow_lt_mul_pow (fun j _ => hFz j) hzB
    · intro j _
      rw [hY]
      by_cases hjm : j < m + 1
      · rw [sum_range_mul_pow_div_pow_mod hFB hjm]
        exact hFz j
      · have hlt := (sum_range_mul_pow_lt hFB).trans_le
          (Nat.pow_le_pow_right hB0 (by omega : m + 1 ≤ j))
        rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
        exact hz0
  · rintro ⟨hc, hlt, hdig⟩
    have hYB : Y < (2 ^ q) ^ (m + 1) :=
      hlt.trans_le (by rw [pow_succ']; exact Nat.mul_le_mul_right _ hzB)
    have hD : ∀ j < m + 1, Y / (2 ^ q) ^ j % 2 ^ q < 2 ^ p := by
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hdig j (lt_of_lt_of_le hj hmk)
      · exact (Nat.mod_le _ _).trans_lt
          ((Nat.div_lt_iff_lt_mul (Nat.pow_pos hB0)).mpr hlt)
    have hYsum := sum_range_div_pow_mod_mul_pow hYB
    have hc' : Y ≡ ∑ j ∈ range (m + 1), Y / (2 ^ q) ^ j % 2 ^ q * (2 ^ p) ^ j
        [MOD 2 ^ q - 2 ^ p] := by
      conv_lhs => rw [← hYsum]
      exact sum_mul_pow_modEq (e := id) _ hmod
    have hyy : ∑ j ∈ range (m + 1), (∑ i ∈ s with e i = j, d i) * (2 ^ p) ^ j =
        ∑ j ∈ range (m + 1), Y / (2 ^ q) ^ j % 2 ^ q * (2 ^ p) ^ j := by
      rw [← hy]
      refine Nat.ModEq.eq_of_lt_of_lt (hc.symm.trans hc') ?_ ?_
      · rw [hy]
        exact (sum_range_mul_pow_lt (fun j _ => hFz j)).trans_le (by omega)
      · exact (sum_range_mul_pow_lt hD).trans_le (by omega)
    have hFD : ∀ j < m + 1, ∑ i ∈ s with e i = j, d i = Y / (2 ^ q) ^ j % 2 ^ q :=
      fun j hj => eq_of_sum_range_mul_pow_eq (fun j _ => hFz j) hD hyy hj
    rw [hY]
    conv_lhs => rw [← hYsum]
    exact sum_congr rfl fun j hj => by rw [hFD j (mem_range.mp hj)]

end Nat
