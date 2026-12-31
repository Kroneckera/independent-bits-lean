/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.ModEq
public import Mathlib.Data.Nat.Choose.Lucas
public import Mrdp.Data.Nat.Bitwise.NoCarry

/-!
# Digits in a power-of-two radix, bitwise inclusion and the parity of binomial coefficients

Outline: GUIDE.md §6.3.

`BitIncl u m`: every binary digit one of `u` is one in `m`. Statements:
* `odd_choose_iff_bitIncl`: `m.choose u` is odd exactly when `u` is bitwise included in `m`
  (Lucas's theorem modulo `2`);
* `mul_sum_div_pow_mod`: the middle base-`B` digit of a product of two words with small digits is
  their convolution there;
* `bitIncl_add_two_pow_mul`: inclusion of words concatenated in a power-of-two radix is
  inclusion field by field; `bitIncl_mask_iff`: the words included in the mask with `K` radix
  `2 ^ E` digits `2 ^ h - 1` are those with `K` radix `2 ^ E` digits below `2 ^ h`;

The digits of a word `∑ c i * T ^ i` with all `c i < T` are Mrdp's
`Nat.sum_range_mul_pow_div_pow_mod` (`Mrdp.Data.Nat.Digits.FinsetSum`); `bitIncl_iff_land_eq`
turns inclusion into an equation for Mrdp's bitwise conjunction
(`Mrdp.Data.Nat.Bitwise.NoCarry`).
-/

@[expose] public section

open Finset

namespace PosetLaws.Tools

/-- Bitwise inclusion: every binary digit one of `u` is one in `m`. -/
def BitIncl (u m : ℕ) : Prop :=
  ∀ i, u.testBit i = true → m.testBit i = true

/-- Inclusion splits off the lowest binary digit. -/
theorem bitIncl_iff_div_two (u m : ℕ) :
    BitIncl u m ↔ (u.testBit 0 = true → m.testBit 0 = true) ∧ BitIncl (u / 2) (m / 2) := by
  constructor
  · intro h
    refine ⟨h 0, fun i hi => ?_⟩
    rw [Nat.testBit_div_two] at hi ⊢
    exact h (i + 1) hi
  · rintro ⟨h0, h1⟩ i hi
    cases i with
    | zero => exact h0 hi
    | succ j =>
      have := h1 j
      rw [Nat.testBit_div_two, Nat.testBit_div_two] at this
      exact this hi

/-- Zero has no binary digit: `BitIncl u 0` means `u = 0`. -/
theorem bitIncl_zero_iff (u : ℕ) : BitIncl u 0 ↔ u = 0 := by
  refine ⟨fun h => Nat.eq_of_testBit_eq fun i => ?_, fun h i hi => ?_⟩
  · simp only [Nat.zero_testBit]
    exact Bool.eq_false_iff.mpr fun hi => by simpa using h i hi
  · subst h
    simp at hi

/-- **Lucas's theorem modulo `2`**: `m.choose u` is odd exactly when `u` is bitwise included in
`m`. -/
theorem odd_choose_iff_bitIncl (m u : ℕ) : Odd (m.choose u) ↔ BitIncl u m := by
  induction m using Nat.strong_induction_on generalizing u with
  | _ m ih =>
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [bitIncl_zero_iff]
    cases u <;> simp
  · have hmod : m.choose u % 2 = ((m % 2).choose (u % 2) * (m / 2).choose (u / 2)) % 2 :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    have hodd : Odd (m.choose u) ↔
        Odd ((m % 2).choose (u % 2)) ∧ Odd ((m / 2).choose (u / 2)) := by
      rw [Nat.odd_iff, hmod, ← Nat.odd_iff, Nat.odd_mul]
    rw [bitIncl_iff_div_two, hodd, ih (m / 2) (Nat.div_lt_self hm (by norm_num)) (u / 2)]
    rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2 <;>
      rcases Nat.mod_two_eq_zero_or_one u with hu | hu <;> simp [Nat.testBit_zero, hm2, hu]

/-- The middle base-`B` digit of a product of two words with `N` small digits is the
convolution of their digits there. -/
theorem mul_sum_div_pow_mod {B N C V : ℕ} {c v : ℕ → ℕ} (hN : 0 < N) (hc : ∀ a < N, c a ≤ C)
    (hv : ∀ i < N, v i ≤ V) (hB : N * (C * V) < B) :
    (∑ a ∈ range N, c a * B ^ a) * (∑ i ∈ range N, v i * B ^ i) / B ^ (N - 1) % B =
      ∑ a ∈ range N, c a * v (N - 1 - a) := by
  obtain ⟨d, hd_def⟩ : ∃ d : ℕ → ℕ, ∀ k, d k =
      ∑ a ∈ range N, ∑ i ∈ range N, if a + i = k then c a * v i else 0 :=
    ⟨_, fun k => rfl⟩
  have hprod : (∑ a ∈ range N, c a * B ^ a) * (∑ i ∈ range N, v i * B ^ i) =
      ∑ k ∈ range (2 * N - 1), d k * B ^ k := by
    rw [Finset.sum_mul_sum]
    simp only [hd_def, Finset.sum_mul, ite_mul, zero_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at ha hi
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range, show a + i < 2 * N - 1 by omega, ↓reduceIte]
    ring
  have hin : ∀ a < N, ∀ k, ∑ i ∈ range N, (if a + i = k then c a * v i else 0) ≤ C * V := by
    intro a ha k
    by_cases hk : a ≤ k
    · simp only [show ∀ i, a + i = k ↔ i = k - a from fun i => by omega, Finset.sum_ite_eq']
      split_ifs with h
      · exact Nat.mul_le_mul (hc a ha) (hv _ (Finset.mem_range.mp h))
      · exact Nat.zero_le _
    · simp [show ∀ i, a + i ≠ k from fun i => by omega]
  have hd : ∀ k, d k ≤ N * (C * V) := fun k => by
    rw [hd_def]
    refine (Finset.sum_le_card_nsmul _ _ _ fun a ha => hin a (Finset.mem_range.mp ha) k).trans ?_
    simp
  have hmid : d (N - 1) = ∑ a ∈ range N, c a * v (N - 1 - a) := by
    rw [hd_def]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.mp ha
    simp only [show ∀ i, a + i = N - 1 ↔ i = N - 1 - a from fun i => by omega, Finset.sum_ite_eq']
    simp [show N - 1 - a < N by omega]
  rw [hprod, Nat.sum_range_mul_pow_div_pow_mod (L := 2 * N - 1) (i := N - 1)
    (fun k _ => lt_of_le_of_lt (hd k) hB) (by omega), hmid]

/-- Bitwise inclusion `BitIncl u m` is the equation `u &&& m = u`. -/
theorem bitIncl_iff_land_eq {u m : ℕ} : BitIncl u m ↔ u &&& m = u := by
  refine ⟨fun h => Nat.eq_of_testBit_eq fun i => ?_, fun h i hi => ?_⟩
  · rw [Nat.testBit_land]
    cases hu : u.testBit i
    · rfl
    · rw [h i hu]
      rfl
  · rw [← h, Nat.testBit_land, Bool.and_eq_true] at hi
    exact hi.2

/-- Bitwise inclusion of words concatenated in the radix `2 ^ G` is inclusion field by field
(from Mrdp's `Nat.land_add_two_pow_mul`). -/
theorem bitIncl_add_two_pow_mul {G x y x' y' : ℕ} (hx : x < 2 ^ G) (hy : y < 2 ^ G) :
    BitIncl (x + 2 ^ G * x') (y + 2 ^ G * y') ↔ BitIncl x y ∧ BitIncl x' y' := by
  simp only [bitIncl_iff_land_eq, Nat.land_add_two_pow_mul hx hy]
  have hxy : x &&& y < 2 ^ G := Nat.and_lt_two_pow x hy
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have h1 := congrArg (· % 2 ^ G) h
  have h2 := congrArg (· / 2 ^ G) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxy, Nat.mod_eq_of_lt hx] at h1
  simp only [Nat.add_mul_div_left _ _ (Nat.two_pow_pos G), Nat.div_eq_of_lt hxy,
    Nat.div_eq_of_lt hx, zero_add] at h2
  exact ⟨h1, h2⟩

/-- The numbers bitwise included in `2 ^ h - 1` are those below `2 ^ h`. -/
theorem bitIncl_two_pow_sub_one {h u : ℕ} : BitIncl u (2 ^ h - 1) ↔ u < 2 ^ h := by
  constructor
  · intro hu
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    cases hb : u.testBit i
    · rfl
    · have h1 := hu i hb
      simp only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h1
      omega
  · intro hu i hi
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    by_contra hc
    have hlt : u < 2 ^ i := lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow hlt] at hi
    simp at hi

/-- The mask with `K + 1` digits is its lowest digit plus `2 ^ E` times the mask with `K`
digits. -/
theorem bitIncl_mask_succ (h E K : ℕ) :
    (2 ^ h - 1) * ∑ i ∈ range (K + 1), (2 ^ E) ^ i =
      (2 ^ h - 1) + 2 ^ E * ((2 ^ h - 1) * ∑ i ∈ range K, (2 ^ E) ^ i) := by
  rw [Finset.sum_range_succ']
  simp only [pow_succ', pow_zero, ← Finset.mul_sum]
  ring

/-- The words bitwise included in the mask with `K` digits `2 ^ h - 1` in the radix `2 ^ E` are
the words with `K` digits below `2 ^ h` in that radix. -/
theorem bitIncl_mask_iff {h E K U : ℕ} (hhE : h ≤ E) :
    BitIncl U ((2 ^ h - 1) * ∑ i ∈ range K, (2 ^ E) ^ i) ↔
      ∃ u : ℕ → ℕ, (∀ i < K, u i < 2 ^ h) ∧ U = ∑ i ∈ range K, u i * (2 ^ E) ^ i := by
  have hM : 0 < 2 ^ E := by positivity
  have h2hE : 2 ^ h ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hhE
  have hlt : 2 ^ h - 1 < 2 ^ E := by
    have : 0 < 2 ^ h := by positivity
    omega
  induction K generalizing U with
  | zero => simp [bitIncl_zero_iff]
  | succ K ih =>
    rw [bitIncl_mask_succ]
    constructor
    · intro hB
      have hB' : BitIncl (U % 2 ^ E + 2 ^ E * (U / 2 ^ E))
          ((2 ^ h - 1) + 2 ^ E * ((2 ^ h - 1) * ∑ i ∈ range K, (2 ^ E) ^ i)) := by
        rwa [Nat.mod_add_div]
      obtain ⟨hlo, hhi⟩ := (bitIncl_add_two_pow_mul (Nat.mod_lt U hM) hlt).mp hB'
      obtain ⟨u', hu', hU'⟩ := (ih (U := U / 2 ^ E)).mp hhi
      refine ⟨fun i => if i = 0 then U % 2 ^ E else u' (i - 1), fun i hi => ?_, ?_⟩
      · cases i with
        | zero => simpa using bitIncl_two_pow_sub_one.mp hlo
        | succ j => simpa using hu' j (by omega)
      · rw [Nat.sum_range_succ_mul_pow_eq]
        simp only [↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel]
        rw [← hU', Nat.mod_add_div]
    · rintro ⟨u, hu, hUe⟩
      rw [hUe, Nat.sum_range_succ_mul_pow_eq]
      have hu0 : u 0 < 2 ^ h := hu 0 (Nat.succ_pos K)
      refine (bitIncl_add_two_pow_mul (lt_of_lt_of_le hu0 h2hE) hlt).mpr
        ⟨bitIncl_two_pow_sub_one.mpr hu0,
          (ih (U := ∑ i ∈ range K, u (i + 1) * (2 ^ E) ^ i)).mpr
            ⟨fun i => u (i + 1), fun i hi => hu (i + 1) (by omega), rfl⟩⟩

/-- The finite geometric sum in natural numbers. -/
theorem sub_one_mul_sum_pow (D K : ℕ) : (D - 1) * ∑ i ∈ range K, D ^ i = D ^ K - 1 := by
  cases D with
  | zero => cases K <;> simp
  | succ d =>
    have h := geom_sum_mul_add d K
    rw [Nat.add_sub_cancel, mul_comm]
    omega

end PosetLaws.Tools
